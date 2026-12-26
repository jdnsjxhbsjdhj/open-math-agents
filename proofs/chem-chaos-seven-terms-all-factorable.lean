import OMAStatements.S_chem_chaos_seven_terms_all_factorable

/-!
Problem: Can seven-term chemical systems be chaotic when all three equations factor?
Upstream: statements/chem-chaos-seven-terms-all-factorable.lean (declaration OMA.S_chem_chaos_seven_terms_all_factorable.main)
Credit: @agi2029

DISPROOF. The conjectured answer is no; the answer is yes. The system

  x' = x (1149 z - 2156 y) / 1700
  y' = y (-845 + 1207 x - 420 y) / 1700
  z' = x (1726 y - 1634 z) / 1700

is a quadratic chemical system with 7 monomials, all three equations are factorable, and it is chaotic in
the sense of the problem: its flow has a compact invariant set in the nonnegative octant on which the
time-one map has positive entropy.

Outline.
1. (`Sym`, `Link`) On the section `x = 1` take four thin boxes `A`, `B`, `D`, `E` around curves, with return
   maps `A → {A, B}`, `B → D`, `D → E`, `E → {A, B}`, each stretching a box across its targets. Then every
   sequence of the two loops `A` and `B → D → E` is realised by a complete orbit, orbits with different
   sequences separate, and `coverEntropy` of the time-one map is positive.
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
7. Data for the four runs, checked by kernel computation (`decide +kernel`).

Scope. This settles the question as stated, with one explicit system. Every equation is divisible by one of
the variables (x, y and x); no claim is made about systems with fewer monomials.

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
  decide (0 < F.d) && decide (F.f0.sz ≤ 2 * F.d) && decide (F.f1.sz ≤ 2 * F.d) && decide (F.f2.sz ≤ 2 * F.d) &&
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
  s : ∀ i, ((F.row i).sz : ℝ) ≤ 2 * F.d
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

lemma cfld_lip (hF : FdOk F) : LipschitzWith 32 (cfld F) := by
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
  calc ((F.row i).sz : ℝ) * (16 * dist v w) ≤ 2 * F.d * (16 * dist v w) := by gcongr
    _ = _ := by push_cast; ring

lemma cfld_bdd (hF : FdOk F) (v : Fin 3 → ℝ) : ‖cfld F v‖ ≤ (128 : ℝ≥0) := by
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
    |Φ t v i - Φ s v i| ≤ 128 * |t - s| := by
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => Φ τ v i) (C := 128) (fun x _ => (C.comp v x i).hasDerivWithinAt)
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
  decide (5000000 * ex ≤ 2 ^ c.q) && decide (10000 * S.e2 ≤ 2 ^ c.q) &&
  decide (10000 * S.e3 ≤ 2 ^ c.q) &&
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
  x : |w 0 - 1| ≤ 2 / 10000000
  b : ∀ i, 1 / 100 ≤ w i ∧ w i ≤ 79 / 10
  s : 9 / 100 ≤ pf F w 0
  m : ∀ i, |pf F w i| ≤ 3

noncomputable def rh : ℝ := 1 / 200000

variable {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w : Fin 3 → ℝ}

lemma pf_lip (hF : FdOk F) {v w : Fin 3 → ℝ} (hv : v ∈ Box) (hw : w ∈ Box) {D : ℝ} (h : ∀ i, |v i - w i| ≤ D)
    (i : Fin 3) : |pf F v i - pf F w i| ≤ 32 * D := by
  rw [mem_Box] at hv hw
  have h1 := row_lip (F.row i) (hv 0) (hv 1) (hv 2) (hw 0) (hw 1) (hw 2) (h 0) (h 1) (h 2)
  have hD : 0 ≤ D := (abs_nonneg _).trans (h 0)
  simp only [pf]
  rw [← sub_div, abs_div, abs_of_pos hF.d, div_le_iff₀ hF.d]
  refine h1.trans ?_
  have := hF.s i
  calc ((F.row i).sz : ℝ) * (16 * D) ≤ 2 * F.d * (16 * D) := by gcongr
    _ = _ := by ring

lemma Nr.near (C : CF F Φ) (h : Nr F w) {t : ℝ} (ht : |t| ≤ rh) :
    Φ t w ∈ Box ∧ 1 / 25 ≤ cfld F (Φ t w) 0 ∧ ∀ i, |cfld F (Φ t w) i| ≤ 4 := by
  have hm : ∀ i, |Φ t w i - w i| ≤ 7 / 10000 := by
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
lemma nr_of {F : Fd} (hF : FdOk F) {c : Cfg} {w : Fin 3 → ℝ} {y z e : ℝ} (hx : |w 0 - 1| ≤ 2 / 10000000)
    (b1 : BD F (2 ^ c.q) y z)
    (hy : |2 ^ c.q * w 1 - y| ≤ e) (hz : |2 ^ c.q * w 2 - z| ≤ e) (he : 10000 * e ≤ 2 ^ c.q) : Nr F w := by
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
  have hl := pf_lip hF hw hu (D := 2 / 10000) (fun i => by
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
  hh : (1 : ℝ) / 20000 ≤ 2 ^ 20 / 2 ^ c.h
  x : ∀ s, Sq s → |c.val s S'.x - 2 ^ c.q| + S'.e1 ≤ ex
  exb : 5000000 * ex ≤ 2 ^ c.q
  e2 : 10000 * (S'.e2 : ℝ) ≤ 2 ^ c.q
  e3 : 10000 * (S'.e3 : ℝ) ≤ 2 ^ c.q
  bd : ∀ s, Sq s → BD F (2 ^ c.q) (c.val s S'.y) (c.val s S'.z)
  st : ∃ r : ℝ, (∀ s, Sq s → |c.val s S'.z - gam g (2 ^ c.q) (c.val s S'.y)| ≤ r ∧
      |g.k * (c.val s S'.y - g.C) / 2 ^ c.q| ≤ 2) ∧
      r + S'.e3 + 100 * ex + (lp g.G).2 * g.k * (S'.e2 + 100 * ex) / 2 ^ c.q + B0 ≤ d

lemma fin_of {F : Fd} {c : Cfg} {b : Bx} {S S' : St} {T : ℝ × ℝ → ℝ} {g : Crv} {B0 d : ℕ} (I : Ini F c b S)
    (G : Good F c S S' T) (hh : 2 ^ c.h ≤ 2 ^ 20 * 20000) (h : finOk F c S' g B0 d = true) :
    Fin' F c b S S' T g B0 d (exn c S') := by
  have hc := I.hc
  simp only [finOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩ := h
  refine ⟨I, G, ?_, ?_, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8,
    fun s hs => bnd_sound hc hs h5, ⟨(strip c g S'.y S'.z).1, fun s hs => strip_sound hc hs h4, ?_⟩⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ c.h ≤ 2 ^ 20 * 20000 := by exact_mod_cast hh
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
    Enc c Φ (chart c b S s) s S' (T s) ∧ 1 / 20000 ≤ T s ∧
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
  have h5 : 1 / 20000 ≤ T s := R.hh.trans h1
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
    (hh : 2 ^ c.h ≤ 2 ^ 20 * 20000) {T : ℝ × ℝ → ℝ} (hG : Good F c S S' T) (h3 : finOk F c S' g B0 b'.dI = true)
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
  h : 2 ^ c.h ≤ 2 ^ 20 * 20000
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

lemma em_inj : Function.Injective em := fun a b h => by
  have h1 : en a = en b := by
    funext j; rw [← em_apply, h, em_apply]
  have h2 : ∀ a b : Fin 10, en a = en b → a = b := by decide
  exact h2 a b h1

/-- the monomials of the system are the nonzero coefficients of the row -/
lemma sysP_support {F : Fd} (hd : F.d ≠ 0) (i : Fin 3) :
    (sysP F i).support = (Finset.univ.filter fun m => (F.row i).co m ≠ 0).image em := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨m, rfl, hm⟩ := sysP_ne (mem_support_iff.1 h)
    exact Finset.mem_image_of_mem _ (by simpa using hm)
  · intro h
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
    rw [mem_support_iff, sysP_coeff]
    simp only [em_inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h1 : (F.row i).co m ≠ 0 := by simpa using hm
    exact div_ne_zero (by exact_mod_cast h1) (by exact_mod_cast hd)

lemma sysP_card {F : Fd} (hd : F.d ≠ 0) (i : Fin 3) :
    (sysP F i).support.card = (Finset.univ.filter fun m => (F.row i).co m ≠ 0).card := by
  rw [sysP_support hd, Finset.card_image_of_injective _ em_inj]

lemma sysP_card2 {F : Fd} (hd : F.d ≠ 0) (i : Fin 3) :
    ((sysP F i).support.filter fun d => (∑ j, d j) = 2).card =
      (Finset.univ.filter fun m => (F.row i).co m ≠ 0 ∧ ∑ j, en m j = 2).card := by
  rw [sysP_support hd, Finset.filter_image, Finset.card_image_of_injective _ em_inj, Finset.filter_filter]
  rfl

lemma sysP_fac {F : Fd} (h : ∀ i, ∃ j, ∀ m, (F.row i).co m ≠ 0 → 1 ≤ en m j) (i : Fin 3) :
    ∃ j, ∀ d ∈ (sysP F i).support, 1 ≤ d j := by
  obtain ⟨j, hj⟩ := h i
  refine ⟨j, fun d hd => ?_⟩
  obtain ⟨m, rfl, hm⟩ := sysP_ne (mem_support_iff.1 hd)
  exact hj m hm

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
def fd : Fd := ⟨1700,⟨0,0,0,0,0,-2156,1149,0,0,0⟩,⟨0,0,-845,0,0,1207,0,-420,0,0⟩,⟨0,0,0,0,1726,0,-1634,0,0,0⟩⟩
set_option maxRecDepth 100000 in
def cfgA : Cfg := ⟨260,85,8,236,100,34,20,32,3,20,1⟩
set_option maxRecDepth 100000 in
def bxA : Bx := ⟨262403674247667761223512883200,22183885503901780805823758336,12676506002282295051943936⟩
set_option maxRecDepth 100000 in
def ggA : Crv := ⟨235783011642450668678386796200,22,[1064413219701393630970400210944,44125843284766979311284518912,206020380544337655015407616,16581854707725036500811776,-9846556335053631077220352,4228701833381452936380416,-1793606732471270304120832,755934691444863912640512,-243508863973606079594496,95261918809258339598336,-108042822640683924324352,50459786191577150390272]⟩
set_option maxRecDepth 100000 in
def stA_0 : St := ⟨pk2 260 85 [[1267650600228229401496703205376]],pk2 260 85 [[262403674247667761223512883200,22183885503901780805823758336]],pk2 260 85 [[1084844594184696979990749050135,17064632405707770777685463932,32552102683461322478049629,275582344734641200047604,-85279145131337107799485,12695833475382001390598,-1817625056050051905884,85301922149285833855,-30959077203764341890,35026361129150323450,10617519880031256819,1389995616188096116],[12676506002282295051943936]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsA_0 : Sf := ⟨stA_0, idF⟩
set_option maxRecDepth 100000 in
def fsA_1 : Sf := ⟨⟨(2 : ℤ) ^ 24 * pk2 260 85 [[107374404546930272944426,-3294492515970822955888,221724961288292804242,-17599386708810655985,1242873277879522114,-71852835760139546,4478213119858007,-304397407217254,18289818753177,204306071021,404812538163,31695518899,-1470235162,104896898,-11215811,957052,-61246,4925,-375,31,-1],[489949698899014702,-28361004404307586,2287479760398850,-203889139524091,15529388820207,-1083179159697,83942512375,-6223481709,437962114,-24991575,3251022,-35262,135,280,-67,8,-1],[983702807240,-94707117861,9957066739,-1054857002,98932541,-8546769,736386,-60816,4832,-365,30,-2],[1252023,-216353,30692,-3900,440,-45,4]],(2 : ℤ) ^ 24 * pk2 260 85 [[20578100357809544559319,1262844378144098223278,-4125951065577413991,-36802228177822693,-34346057121626415,5187783701927488,-240178624120076,14782442605569,-1369246950415,202165995344,29527082029,4794545563,-48302128,1913218,-618345,19660,2485,-27,6],[42769063909716627,-440464444511132,43978375926399,-4896878902306,-89087220155,31974876777,-1267493833,156332740,-15911044,1790919,51145,23135,-1274,86,-10,1],[105363433858,-6158703379,548723826,-54088053,3185814,-126008,8001,-114,-36,7],[210957,-24311,2742,-305,27,-2]],(2 : ℤ) ^ 24 * pk2 260 85 [[87222573156955711894161,-1487403388162724083172,159275394571194627245,-12511370604988643467,870660450381619417,-48626080593587380,3015824626614725,-208880839017532,12095227439590,595601778768,444791354404,47312056585,-213899437,56099656,-6296325,708386,-55663,3503,-258,18,-1],[506417119612001672,-10552202703852367,1344460909652868,-134759775288539,12100866118524,-873777239309,58231061464,-4196441751,296023534,-20380242,1269146,-147045,715,314,-59,7,-1],[103822568221,-68047155820,8067137046,-850016313,78450148,-6375743,515552,-41885,3319,-249,22,-1],[1442361,-232616,27926,-3210,330,-32,3]],148993564,99043510,166689151⟩,⟨⟨-1024,-481,378⟩,⟨-314,1024,-31⟩,⟨-860,199,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_2 : Sf := ⟨⟨(2 : ℤ) ^ 27 * pk2 260 85 [[19374413745871387807784,-1275284307937292349186,106910956411585124008,-9651478537949604464,810224106119412098,-58173172897914428,4045442127594513,-283016098760358,17799449250115,-586779490368,123379802196,6315472773,-889947572,108068440,-12627520,1378137,-129805,11592,-1004,85,-6],[145780812709966151,-16118595434527631,1822530932078540,-201925995222453,20601319687921,-1906943284390,169582470411,-14560832327,1189571078,-89235303,7204031,-449336,22531,-370,-123,26,-4],[573383584378,-111249700564,16885110759,-2284892776,280975525,-31567989,3332205,-335443,32267,-2957,263,-22,2],[1904275,-585338,114486,-18642,2701,-356,43,-5,1]],(2 : ℤ) ^ 27 * pk2 260 85 [[4067072696746298308052,76079971257879385947,3042383686871866106,-393279560136300560,13862237515150690,1577630240258158,-145996918686054,13959622791418,-1756563079637,242203949221,6696859842,3258071440,-175144612,13319307,-1452133,129690,-6753,479,-27,1],[29167078488228259,-1753321124044222,179587769915471,-19326617124125,1536183628408,-93653425853,6571203487,-330670806,1518321,2900972,-138446,53431,-6080,626,-68,7,-1],[177622678184,-23531661868,3018444198,-372945918,39828448,-3740726,339577,-28571,2169,-139,9],[930807,-197620,32151,-4672,601,-70,7,-1]],(2 : ℤ) ^ 27 * pk2 260 85 [[15699726965223539926791,-836766724200351082668,77287068873618758127,-6983374001874693961,577599669015834532,-40325258957616417,2788617911159216,-193785503588665,11812306625861,-305808171495,93181772392,6441794921,-659971801,82215406,-9500983,1033408,-95208,8328,-717,60,-4],[117910909645581280,-11759017570219449,1366787993133096,-151151829131520,15281333298931,-1387748486646,121762813231,-10388041861,839797462,-62061716,4941390,-308078,12810,23,-117,21,-3],[438173270736,-91786409779,13344695224,-1776595300,214737825,-23777389,2492916,-248832,23690,-2144,190,-16,1],[1990293,-501722,94233,-15117,2159,-281,34,-4]],1362811955,2492689317,3016571467⟩,⟨⟨-243,-1024,-379⟩,⟨1024,-288,34⟩,⟨-124,-369,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_3 : Sf := ⟨⟨(2 : ℤ) ^ 31 * pk2 260 85 [[1708488832737488929724,-175321133085673029587,17734894218823979973,-1789881496459027671,171444071870688654,-15156918683794120,1274568134800407,-103108559299132,7838390268095,-501640681567,39546026731,-1007532117,-113790040,29684452,-4504711,577792,-66651,7149,-729,72,-7,1],[16795300951484293,-2955377115872624,427693903439494,-56034251064564,6809511807971,-771398935837,82748113127,-8503651439,839307418,-79175492,7247113,-630132,51024,-3723,224,-7,-1],[76333311352,-24303729715,4944910840,-828613421,124563395,-17220321,2226374,-273008,32020,-3610,392,-41,4],[-3591,-60388,22629,-5399,1063,-185,29,-4,1]],(2 : ℤ) ^ 31 * pk2 260 85 [[466393135127285197908,-17446337340780413692,2017585135142481550,-215152470715915738,17345870572485929,-1103894853595997,64716570224117,-2311170768292,-190770849023,70791182692,-4198100409,1215168083,-137483443,14712921,-1609273,165155,-15665,1419,-122,10,-1],[6899505790755406,-911354553043472,119271687714966,-14985768147616,1672851617298,-170790348108,16472225037,-1488087297,123546290,-8804805,605396,-18059,-2443,650,-105,14,-2],[74053324181,-17025572071,2964662924,-455083265,62666385,-7911006,934723,-104332,11038,-1103,105,-9,1],[634333,-214549,47976,-8885,1451,-215,30,-4]],(2 : ℤ) ^ 31 * pk2 260 85 [[1427129990388022525036,-129300813226341150818,13399007573353790275,-1354809350195199752,128226904396842557,-11148901634112444,925867726942185,-73644680377312,5440990573770,-322842141162,26187912055,-176979175,-138771855,27234931,-3865679,478050,-53654,5643,-565,55,-5],[14932050286807012,-2477445871510749,353410198761299,-45991309516464,5520506485194,-616887357007,65370091363,-6628919618,644133098,-59523771,5362240,-451479,34826,-2340,113,1,-1],[86700745227,-24750245739,4783869094,-782594933,115002481,-15562481,1972932,-237356,27308,-3017,321,-33,3],[300094,-138363,37246,-7732,1388,-225,34,-5,1]],29080645561,17118008226,30666701051⟩,⟨⟨-390,258,1024⟩,⟨43,-1024,310⟩,⟨1024,142,377⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_4 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 260 85 [[133123945113008119004,-17800120128193747240,2053996283869491267,-222516275612020042,23097002760891951,-2272636155652818,214178418350466,-19538483579887,1723854400834,-143741598045,12070845600,-874928245,53417128,-1701211,-185115,54177,-8955,1238,-157,19,-2],[956391579798317,-212139765870003,35050956194393,-4930456264220,649730702220,-81720937105,9937686989,-1183282412,138951821,-16184330,1846852,-209645,23501,-2591,281,-30,3],[-11449038003,3349493319,-701739557,126964672,-20273630,2920687,-385408,46869,-5237,527,-46,3],[-306658,130017,-34895,7513,-1405,237,-37,5,-1]],(2 : ℤ) ^ 35 * pk2 260 85 [[57928877012295202855,-5761024019640148762,658819816225334895,-74913536837995964,7573835857115966,-682110070795999,56113691064166,-4002418707868,203122664764,4670728461,-1943513853,469668174,-71621438,9384900,-1142373,131188,-14293,1486,-148,14,-1],[1274692754644599,-265336822107268,43246502347440,-6278814840149,826725909656,-100484966888,11451480509,-1232714123,125403382,-11929486,1070838,-86111,5679,-198,-24,7,-1],[15318513432,-5004294443,1090566388,-196611651,31462628,-4610558,630924,-81706,10101,-1198,137,-15,2],[69643,-35804,10464,-2336,448,-77,12,-2]],(2 : ℤ) ^ 35 * pk2 260 85 [[121134681596727105030,-14948452996757281980,1735190080285264943,-189494654122632785,19552171867145132,-1894869713140255,174938163004457,-15457404861792,1296632620454,-98412306486,7603076751,-401697035,5485056,2974222,-636333,95977,-12575,1520,-174,19,-2],[1268795549358995,-269172517043356,44051990441287,-6277347625126,825267226972,-102072883866,12053513629,-1374968417,152622450,-16558731,1758933,-183610,18794,-1880,184,-17,2],[-479086512,-29433898,19092240,-2571095,365147,-78809,19487,-4479,920,-172,29,-5,1],[-169993,70419,-18656,3998,-745,125,-19,3]],414356401314,291961019575,471957937349⟩,⟨⟨-403,243,1024⟩,⟨65,-1024,303⟩,⟨1024,160,384⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_5 : Sf := ⟨⟨(2 : ℤ) ^ 39 * pk2 260 85 [[7289355644939307677,-980307965472437298,108435353544428492,-10549225695265195,1010061827598612,-99255491720013,10276449299978,-1138926070442,132977671121,-15967982921,1859744157,-213975232,24322953,-2697975,295568,-31864,3374,-350,36,-4],[-62584148982511,20324023962317,-4149054024555,698632924794,-100885872437,12978662809,-1524473325,166414897,-17109301,1664628,-158252,14470,-1267,103,-7],[-2234175973,725109042,-152666499,25568481,-3688884,480383,-58565,6951,-837,106,-14,2],[17335,-9902,3329,-857,183,-34,6,-1]],(2 : ℤ) ^ 39 * pk2 260 85 [[6332437959882289465,-937863728273808508,118459774713733006,-13991105829571947,1515426247096769,-149358241081843,13604158166056,-1148627627083,88409576499,-5636211875,328709016,-871511,-3211890,664461,-101780,13870,-1773,218,-26,3],[116668229896546,-27709161067908,4649540293403,-657045046325,83724982738,-9944828851,1132297789,-127055957,14378542,-1664615,197158,-23686,2853,-340,40,-5,1],[-283258797,152566370,-48485577,11801384,-2337742,397142,-59843,8164,-1021,117,-12,1],[-32113,14716,-4156,919,-173,29,-4,1]],(2 : ℤ) ^ 39 * pk2 260 85 [[8228589954443466214,-1116833470521021174,131052309943464135,-13955065610823572,1419301635569934,-139649619865846,13567518987080,-1328325136359,132446059085,-13397356883,1394833338,-140851441,14303304,-1430436,142295,-13967,1343,-125,11,-1],[19058834819856,-301438816144,-450576350941,135073777450,-24593777550,3521894157,-427144610,44912258,-4054069,286729,-12154,-1014,377,-71,11,-2],[-1434491013,493366514,-110019096,19702065,-3054510,428027,-55853,6966,-851,104,-13,2],[443,-1466,761,-247,61,-13,2]],6284466945262,5789666094826,7379611981567⟩,⟨⟨-434,250,1024⟩,⟨138,-1024,342⟩,⟨1024,244,388⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_6 : Sf := ⟨⟨(2 : ℤ) ^ 43 * pk2 260 85 [[245057741751961808,-19615559883255586,1164124179450373,-4986177751099,-2820902206031,-682122078054,239332776735,-40623767400,5084774625,-544050838,47799389,-4774318,574884,-78096,10690,-1365,161,-18,2],[-6419300388664,1435131882769,-204249978690,22551554665,-2037652867,176255982,-19874330,3132345,-524545,79344,-10509,1236,-137,15,-2],[46053855,-25681026,6659370,-1248545,185479,-22902,2483,-259,30,-4,1],[1401,-309,14,10,-4,1]],(2 : ℤ) ^ 43 * pk2 260 85 [[468917214473788465,-74199130799032009,8786556472931165,-916338149149837,88183555013619,-8038974384469,741688737991,-75668303631,8674355146,-1034671792,122405811,-13139028,1326645,-127784,12297,-1230,128,-13,1],[1987486051658,-74744675365,-47688838111,14751473769,-2581628091,329206209,-32820773,2563000,-149416,5575,-350,72,-12,1],[-110188861,34731823,-6646334,956275,-109494,10380,-906,98,-16,3],[674,-469,158,-38,7,-1]],(2 : ℤ) ^ 43 * pk2 260 85 [[429325189814507076,-53349415757774111,5737028812945844,-554219143198179,54571023410521,-5827162297312,652467835336,-72874140414,7820904328,-799245917,76826028,-7323335,739435,-79999,9159,-1053,118,-13,1],[-1960229272133,584387382121,-96768020176,12294370423,-1257772421,114957263,-11664746,1576431,-250979,38470,-5302,644,-72,8,-1],[-1543842,-6247264,2258491,-501826,82995,-10957,1216,-121,12,-1],[1099,-336,55,-5]],52414954266474,58153502812564,48854209055633⟩,⟨⟨-303,-1024,223⟩,⟨546,-306,-1024⟩,⟨1024,-140,611⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_7 : Sf := ⟨⟨(2 : ℤ) ^ 45 * pk2 260 85 [[23555545747814459,70370359912041,-45522322934844,7578047336998,275275651451,-174171255245,20842327255,-1267886161,19610935,-890079,379483,-236484,32803,-3189,235,-17,2],[-633494399540,54645049359,-2103397383,-179868204,15741909,5212244,-1341818,169828,-14088,938,-72,15,-3],[11858540,-2352593,247848,-16023,526,-119,43,-8,1],[-143,53,-9,1]],(2 : ℤ) ^ 45 * pk2 260 85 [[94070822469211048,-13225066563913116,1309379415279992,-109361138337181,9585808827674,-1036616761496,126886498736,-15403276338,1738481766,-182850622,18184162,-1846400,203358,-23238,2649,-289,30,-3],[-505792404245,156926310371,-25976574799,3309530112,-340989285,32549783,-3545318,466774,-64197,8115,-933,98,-10,1],[-3690143,-449396,260584,-56873,8137,-868,80,-8,1],[163,-35,3]],(2 : ℤ) ^ 45 * pk2 260 85 [[82374371781186609,-9972525290622011,1139207824516751,-118639905617782,12842656436727,-1391039178342,141322049710,-13489982572,1241252625,-115755408,11055405,-1134047,113590,-10983,1023,-94,9,-1],[-199970395166,13428183867,357723986,-250449046,30727321,290907,-572322,99312,-11067,1037,-98,14,-2],[6548545,-1515447,192594,-18269,1352,-148,29,-5,1],[-44,24,-5,1]],335881806236210,287155255109982,245957343322262⟩,⟨⟨-246,1024,-124⟩,⟨1024,302,-391⟩,⟨-403,143,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_8 : Sf := ⟨⟨(2 : ℤ) ^ 46 * pk2 260 85 [[4566091750614723,249385947066327,9831770766642,-235485784317,170460539213,-19355914018,1170279128,-54724588,5073842,-1196765,85730,-22203,677,-101,7,-1],[-59933750190,-2765658827,49512588,-24077533,-1534193,399550,-28770,1270,-83,38,-5,1],[1117301,-25311,3325,-164,82,-18,2],[-14,1]],(2 : ℤ) ^ 46 * pk2 260 85 [[26357686507447123,-3359019598268725,330487220219147,-26784094705534,2737522378227,-331854949826,38583147415,-4150840550,426632415,-44605722,4601084,-509892,55731,-6011,640,-67,7,-1],[-195577332759,32467908770,-4060360975,436677264,-47007778,5881880,-752481,92995,-10844,1233,-138,16,-2],[1464418,-348154,51748,-6738,771,-97,13,-2],[-6,3,-1]],(2 : ℤ) ^ 46 * pk2 260 85 [[32360034025674724,-4477131511960487,557527857212096,-58398151569371,6233728015104,-634165181536,61671767417,-5917531092,565675153,-54069928,5167970,-496763,45492,-4287,401,-38,4],[38932987288,-16444149500,1685945278,-180187187,15008035,-1050986,79878,-6279,481,-14,0,1],[1161272,-76423,7358,-475,55,-11,1],[-11,1]],853277690428271,666208254876469,908153147122794⟩,⟨⟨-142,1024,215⟩,⟨-349,155,-1024⟩,⟨-1024,-194,319⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_9 : Sf := ⟨⟨(2 : ℤ) ^ 50 * pk2 260 85 [[243089227883676,7063981298054,1435405682281,-116337270853,14928127023,-1116653454,83770236,-5978001,-3405,84416,-14777,2085,-318,34,-4],[1001952124,-275442948,16602705,-4560804,439535,-50660,4854,-450,34,-1],[20740,-1873,459,-55,9,-1]],(2 : ℤ) ^ 50 * pk2 260 85 [[599773093606283,-92816689227769,11993781462726,-1032098115707,105828991266,-12058777880,1452925734,-161749550,16911258,-1764444,184282,-20294,2182,-239,26,-3],[-3373456948,424286932,-68899453,6355531,-775307,96200,-12814,1660,-205,25,-3],[33384,-4536,831,-97,14,-2]],(2 : ℤ) ^ 50 * pk2 260 85 [[1494284235549101,-254615468319355,33449296181520,-3252695904747,339467169875,-35455471411,3546925031,-346945291,34664760,-3531633,361334,-36690,3680,-375,37,-4],[2930328038,-680276601,51665447,-3585397,-108670,30892,-4171,471,-33,-1,1],[7717,3949,-591,124,-19,3]],8218771995220150,9816568592545524,11188911029880465⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_10 : Sf := ⟨⟨(2 : ℤ) ^ 56 * pk2 260 85 [[10673404626303,-368743146187,80951355244,-8145363657,772974249,-67483038,5698208,-41019,-6906,3933,-283,-15,7,-1],[105452058,-7025792,161482,-145641,2875,1482,-108,13,-1],[538,106,-26,2]],(2 : ℤ) ^ 56 * pk2 260 85 [[3108747520334,-706334361005,131813559832,-15466361570,1638507828,-161680017,17152855,-1835547,174605,-14583,1081,-75,4],[12783759,-4757222,691272,-110375,12561,-1518,150,-11],[297,-63,10,-1]],(2 : ℤ) ^ 56 * pk2 260 85 [[12334707484826,-1546823501314,286919735995,-31392058272,2646706033,-190186788,17858168,-2415890,381987,-48879,5625,-620,70,-8,1],[32515930,9322749,-2597896,241260,-34432,4490,-419,48,-6,1],[566,-3,0,-2]],1450767080770325565,811422045824859102,565678335892232547⟩,⟨⟨-355,-1024,597⟩,⟨72,-681,-1024⟩,⟨1024,-308,279⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_11 : Sf := ⟨⟨pk2 260 85 [[1267650600227948337564747680094,-1212951920081145152,5705082443507381574,-3037838828097987939,612148127660605665,3981902687782841376,-1209666459680722404,-11393535166520517390,5688559661807438059,5122448802880772826,3376130361592389906,607908859097946757,300509476974447565,-57841560881489909,-11457819101827704,5963289569175079,16918525478199,-69888685645707,5009383763763,369329488565,-89931872086,5277745766,107124689,-88723745,7434538,176664,-92267,11824,-737,-88,3,-3],[11170190474843719184,5987032867527794697,-7441295071661839042,4276112967356212884,-3265805347336000336,-3707778405205383429,-3319454087337150109,-1641433715881090338,-43054167951619608,76012459023351611,-1415431577490695,80182933350033,-23951333616840,-2076615737759,973212380694,-182051650355,-5965145299,2582729906,36947309,-35227254,2832745,-155064,343,-2221,606,-25,-16,-3,5,2,6,0,6],[-21171550561330006273,3219138069446275609,2077246564018311373,-71804358703403442,51573195330271321,-9344991639330642,-1076281116360363,244688803314678,-2697913153893,-2409051808573,28479968763,18788421933,-625068187,283608110,-49205877,1517842,-105969,-298,2041,116,30,-25,2,3,5,5,2,1,3,-28,7,-28,7],[5879576507138,-402056792588188,17982212389522,11070557836016,-1397446448601,-45491958194,37814751357,-3366186210,-257441927,23732686,2835796,-61931,-33781,8984,-1260,-54,23,-6,1,3,-26,6,-28,7,-24,7,2,-30,1,-24,-32,4,1]],pk2 260 85 [[229014332466172323440550280173,-52815913465371198830523505022,10064796654793303154527394788,-1192078176277151624903864891,121425786203330882913822067,-10406578582426096376228660,898594902083570754748010,-80247691640520501917116,7018318730153905815633,-583679154191688979492,49073069347998791341,-4140970854541877474,301539452000272374,-12918432921769984,-426748605419322,1061563430663956,-249303001707630,31147173804773,-1411864627448,-177828635180,37943772097,-2555109956,-108921733,35457057,-2927254,234,21485,-1688,-133,10,-24,-24,-25],[1843469838991897719808598,-497864581936017521658773,52844374370207730593008,-5148912207279990841312,260059074046012508974,-29461625441042220749,2759481535489681167,-308429385157607791,2653055175451557,-1310768081748959,-472836621645933,237721208764451,-48540035046644,7464866990206,-851857070553,59214116131,-1966147128,-94487064,-8361478,5174957,-664650,17665,4246,-810,113,-51,-22,-25,-25,-21,-20,-21,-20],[7134774264240003345,-143028810616376524,80496786301968424,-1823519971982560,6380583634425347,-3799102712332995,679655899066841,-65369798657315,1589868773921,298526409439,-31966253388,-983462171,525627007,-54109370,-76920,788902,-158256,26876,-4136,491,-82,-22,-24,-24,-22,-20,-20,-21,-20,-23,-21,-25,-21],[-96990115480553,-31508094495332,18133503561365,-2942710832327,28644640410,41813271532,-5962012275,340805248,25877759,-9039708,1261570,-152097,22488,-2398,5,18,-31,-21,-23,-23,-24,-21,-25,-21,-24,-21,-20,-24,-20,-25,-24,-20,-20]],pk2 260 85 [[1059232570049633519914392573434,-40402823346814463843953367082,7866751096336081973990459794,-992558848919723904381495876,107147605366368136175604099,-9982568275220891883426242,921133825175536068681801,-86486466863754131297446,8038664631483752823196,-727239738162736759878,70103669236010613697,-6131169788499602028,843487011296826008,-97763431283437352,-668977844522964,4533379644203773,-31680243713699,-39218834731733,2003712983734,492043259202,-99360412799,8924348094,-427910606,-18068512,3199182,24824,-26283,1156,565,-197,0,-17,-15],[1410205863659072150550751,-392539003583666331100851,47567093033094603410729,-5028207287126522985733,355303586595809451886,-40107034316721885754,1749568219029870465,-1477310057997501414,-38803163201110350,56898068900303755,-16696007057257,-97706164448431,13617460512297,-6207579460063,1390596177797,-185885855917,1279390708,1460024134,-18567820,-12220074,289510,149642,-24251,1116,121,-24,-21,-17,-13,-15,-13,-16,-13],[-6237986432342268506,385262912881681598,1724163812515868105,-64636307525880776,30012957265881070,-5799063856297471,-916189962150502,199696999658796,-5547039899187,-1302994410677,33260606539,7493701113,305038483,50506388,-12587095,-669639,136156,-21786,860,332,-18,-25,-13,-13,-13,-13,-14,-18,-14,-37,-13,-36,-12],[-44083340701298,-275488553171703,11728025894422,8074551891007,-1247950782600,9182765720,22865378282,-1902079691,-233153020,23367590,1837218,-143663,-14671,3415,-463,-21,-3,-16,-11,-13,-35,-12,-36,-12,-32,-12,-15,-36,-15,-36,-38,-17,-15]],7834219037437048375,5524672679288531093,3610562587478446768⟩,⟨⟨-367,-1024,508⟩,⟨50,-585,-1024⟩,⟨1024,-338,232⟩⟩⟩
set_option maxRecDepth 100000 in
def stA_11 : St := fsA_11.out
set_option maxRecDepth 100000 in
def dtA_0 : List SF := [
⟨pk2 260 85 [[4530017690,-168538210,10262104,-733434,27128,1572]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,7017449,1702208,5322244,39⟩,
⟨pk2 260 85 [[4128986921,-126749766,6941071,-458852,8210,-1235]],⟨⟨-1024,-484,378⟩,⟨-317,1024,-31⟩,⟨-861,199,-1024⟩⟩,19146574,9907598,22790182,25⟩,
⟨pk2 260 85 [[3919715210,-93332585,4351312,-255101,-4262,219]],⟨⟨-1024,-485,378⟩,⟨-318,1024,-31⟩,⟨-862,199,-1024⟩⟩,41744999,22574609,44495297,25⟩,
⟨pk2 260 85 [[3778119334,-61838807,2075033,-89720,-13743,2770]],⟨⟨-1024,-481,378⟩,⟨-314,1024,-31⟩,⟨-860,199,-1024⟩⟩,91266019,60632055,102041062,31⟩]
set_option maxRecDepth 100000 in
def dtA_1 : List SF := [
⟨pk2 260 85 [[3465406344,-29443169,66790,49575,-21348,552]],⟨⟨-1024,-485,378⟩,⟨-318,1024,-31⟩,⟨-862,199,-1024⟩⟩,222661490,131461918,223999557,28⟩,
⟨pk2 260 85 [[3191372673,-1304902,-1449229,138142,-29650,2316]],⟨⟨-1024,-483,378⟩,⟨-316,1024,-31⟩,⟨-861,199,-1024⟩⟩,410341233,238388114,427976109,27⟩,
⟨pk2 260 85 [[3028385691,24194690,-2653796,203791,-23834,1722]],⟨⟨-225,-1024,-379⟩,⟨1024,-267,33⟩,⟨-116,-370,1024⟩⟩,444072673,895438511,1159643622,27⟩,
⟨pk2 260 85 [[2845170076,47688531,-3503406,232273,-26792,4118]],⟨⟨-243,-1024,-379⟩,⟨1024,-288,34⟩,⟨-124,-369,1024⟩⟩,861634655,1577002678,1908893731,29⟩]
set_option maxRecDepth 100000 in
def dtA_2 : List SF := [
⟨pk2 260 85 [[2603088283,66915562,-3929453,254027,-22528,-7620]],⟨⟨-264,-1024,-379⟩,⟨1024,-312,36⟩,⟨-133,-368,1024⟩⟩,1634410651,3060039738,3253937023,28⟩,
⟨pk2 260 85 [[2483416636,86505180,-4232151,221504,-17447,9990]],⟨⟨-388,264,1024⟩,⟨40,-1024,315⟩,⟨1024,140,376⟩⟩,5812765521,3018868747,5631356031,30⟩,
⟨pk2 260 85 [[2278555299,100428081,-4111953,213210,-19932,-4816]],⟨⟨-388,265,1024⟩,⟨39,-1024,316⟩,⟨1024,140,375⟩⟩,9818737122,5408800149,10038030490,29⟩,
⟨pk2 260 85 [[2169336290,115681537,-3942837,174333,-7108,-1805]],⟨⟨-390,258,1024⟩,⟨43,-1024,310⟩,⟨1024,142,377⟩⟩,17542288874,10314299352,18499058394,32⟩]
set_option maxRecDepth 100000 in
def dtA_3 : List SF := [
⟨pk2 260 85 [[2027074982,126757921,-3501705,129138,-12843,4800]],⟨⟨-394,252,1024⟩,⟨49,-1024,306⟩,⟨1024,145,379⟩⟩,31361973581,19318181868,34366702208,32⟩,
⟨pk2 260 85 [[1927012111,137805256,-2999316,95193,5396,-3585]],⟨⟨-396,249,1024⟩,⟨52,-1024,304⟩,⟨1024,148,380⟩⟩,58906233211,38530865221,65990351334,34⟩,
⟨pk2 260 85 [[1843136384,147704146,-2363001,62205,-16923,-10098]],⟨⟨-397,248,1024⟩,⟨53,-1024,303⟩,⟨1024,149,381⟩⟩,109782672908,75769972069,124327589333,35⟩,
⟨pk2 260 85 [[1776661553,156643145,-1705487,6408,6180,4445]],⟨⟨-403,243,1024⟩,⟨65,-1024,303⟩,⟨1024,160,384⟩⟩,230999128217,162657944809,263149324676,37⟩]
set_option maxRecDepth 100000 in
def dtA_4 : List SF := [
⟨pk2 260 85 [[1691980686,161094216,-977617,-10245,-434,-11920]],⟨⟨-406,241,1024⟩,⟨71,-1024,304⟩,⟨1024,166,385⟩⟩,478660493018,351145694680,555561138468,38⟩,
⟨pk2 260 85 [[1640176534,165495123,-307255,-74181,-3837,15184]],⟨⟨-414,239,1024⟩,⟨86,-1024,309⟩,⟨1024,182,388⟩⟩,960432946091,763448896359,1129442701270,39⟩,
⟨pk2 260 85 [[1615107075,169477945,292638,-75653,-5245,-3125]],⟨⟨-423,241,1024⟩,⟨107,-1024,320⟩,⟨1024,207,389⟩⟩,1902503591201,1642874275151,2250733493467,38⟩,
⟨pk2 260 85 [[1563974915,167409691,772915,-95551,-6885,-1244]],⟨⟨-434,250,1024⟩,⟨138,-1024,342⟩,⟨1024,244,388⟩⟩,3614960936970,3329828872081,4246243968279,35⟩]
set_option maxRecDepth 100000 in
def dtA_5 : List SF := [
⟨pk2 260 85 [[1541237131,165202077,1120183,-123051,-10103,8884]],⟨⟨-445,275,1024⟩,⟨183,-1024,386⟩,⟨1024,303,376⟩⟩,6581296809206,6423705593333,7671223507157,32⟩,
⟨pk2 260 85 [[1537530811,162355176,1334152,-107269,-9823,-10436]],⟨⟨-449,304,1024⟩,⟨214,-1024,426⟩,⟨1024,347,360⟩⟩,11304963633637,11880363988495,13180595110336,29⟩,
⟨pk2 260 85 [[1568822749,161068072,1447091,-143111,-20767,6962]],⟨⟨-305,-1024,217⟩,⟨544,-303,-1024⟩,⟨1024,-144,609⟩⟩,24356116579169,26885757781232,21262219716584,26⟩,
⟨pk2 260 85 [[1625658160,160724243,1421078,-153439,-15075,8169]],⟨⟨-303,-1024,223⟩,⟨546,-306,-1024⟩,⟨1024,-140,611⟩⟩,36965829608342,41033788067821,34448650140224,22⟩]
set_option maxRecDepth 100000 in
def dtA_6 : List SF := [
⟨pk2 260 85 [[1733010852,164062088,1303373,-138594,-34589,-5802]],⟨⟨-308,-1024,213⟩,⟨542,-301,-1024⟩,⟨1024,-149,606⟩⟩,53142440739712,59421533672318,55204108301590,20⟩,
⟨pk2 260 85 [[1887766350,170850926,997775,-155914,-32092,2654]],⟨⟨-330,-1024,170⟩,⟨526,-277,-1024⟩,⟨1024,-187,581⟩⟩,75588544161613,87105109871106,90803491976911,19⟩,
⟨pk2 260 85 [[2088722816,181195159,482343,-162317,-35177,-1132]],⟨⟨-221,1024,-130⟩,⟨1024,300,-377⟩,⟨-429,188,-1024⟩⟩,172612015370597,170814644312853,138833915321279,18⟩,
⟨pk2 260 85 [[2362167868,197727792,-279839,-207884,-49461,13150]],⟨⟨-246,1024,-124⟩,⟨1024,302,-391⟩,⟨-403,143,-1024⟩⟩,273285739423350,233553625158743,199937818521819,13⟩]
set_option maxRecDepth 100000 in
def dtA_7 : List SF := [
⟨pk2 260 85 [[2725889850,222377271,-1404714,-213828,-62010,-10191]],⟨⟨-246,1024,-124⟩,⟨1024,302,-391⟩,⟨-403,143,-1024⟩⟩,372595183484019,291489684471884,249123804161366,10⟩,
⟨pk2 260 85 [[3130590394,252215916,-2903507,-327846,-64877,7852]],⟨⟨-141,1024,216⟩,⟨-351,155,-1024⟩,⟨-1024,-194,321⟩⟩,443331469730950,342730679037166,475256601508533,10⟩,
⟨pk2 260 85 [[3727578426,300955964,-4924522,-480995,-84651,-169]],⟨⟨-147,1024,214⟩,⟨-340,154,-1024⟩,⟨-1024,-198,309⟩⟩,540088499638018,414478886090879,572212548005334,12⟩,
⟨pk2 260 85 [[4463338070,366702997,-7503092,-787414,-99596,9606]],⟨⟨-142,1024,215⟩,⟨-349,155,-1024⟩,⟨-1024,-194,319⟩⟩,673025687771905,525330924101057,716275348964116,15⟩]
set_option maxRecDepth 100000 in
def dtA_8 : List SF := [
⟨pk2 260 85 [[5333905540,452277830,-10542193,-1253691,-113538,6768]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,1006801982749171,1320840138493315,1601039502437620,18⟩,
⟨pk2 260 85 [[6605004081,584824952,-14487331,-2074982,-164301,9947]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,1386009144094868,1821091915120983,2155100510252014,24⟩,
⟨pk2 260 85 [[8200135138,763837775,-19366168,-3394441,-216961,11825]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,2233532969770068,2837414280726223,3297412510686652,31⟩,
⟨pk2 260 85 [[10279664170,1006888139,-26522569,-5562976,-308729,25249]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,4105810841192757,4904085749923894,5590499414834509,44⟩]
set_option maxRecDepth 100000 in
def dtA_9 : List SF := [
⟨pk2 260 85 [[13258382254,1345116111,-41794304,-9308178,-385477,60450]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,10369390013036481,11067018880370783,11779582589701864,62⟩,
⟨pk2 260 85 [[16192459783,1620578080,-75037543,-13814621,-127511,125828]],⟨⟨-329,-1024,685⟩,⟨113,-765,-1024⟩,⟨1024,-245,333⟩⟩,115372076127658341,39816201532686634,38812841495618316,62⟩,
⟨pk2 260 85 [[17176002810,1531611046,-121069868,-13579163,775094,150914]],⟨⟨-335,-1024,672⟩,⟨105,-754,-1024⟩,⟨1024,-258,325⟩⟩,312669194628612252,140246433061426148,107047254178747106,50⟩,
⟨pk2 260 85 [[17176002374,1179051978,-152833393,-6121338,1452361,21791]],⟨⟨-355,-1024,597⟩,⟨72,-681,-1024⟩,⟨1024,-308,279⟩⟩,702733510272663438,392909215146219416,273827605800364336,46⟩]
set_option maxRecDepth 100000 in
def dtA_10 : List SF := [
⟨pk2 260 85 [[17176002649,737345224,-147306438,3335106,983233,-101298]],⟨⟨-361,-1024,560⟩,⟨61,-642,-1024⟩,⟨1024,-323,259⟩⟩,1462681823326485649,938271791155851415,613167800546084919,52⟩,
⟨pk2 260 85 [[13777823582,236497475,-81460236,6271813,-76770,-50914,7134,-1816,-75,6],[-630588,-10667,8630,489,-49,-7]],⟨⟨-367,-1024,508⟩,⟨50,-585,-1024⟩,⟨1024,-338,232⟩⟩,3347085336837516003,2360356638907935742,1542573808127373011,54⟩]
set_option maxRecDepth 100000 in
def cfgB : Cfg := ⟨260,85,8,236,100,34,20,32,3,20,1⟩
set_option maxRecDepth 100000 in
def bxB : Bx := ⟨189482073469324882671160000512,2376844875335696407437770752,12676506002282295051943936⟩
set_option maxRecDepth 100000 in
def ggB : Crv := ⟨235783011642450668678386796200,22,[1064413219701393630970400210944,44125843284766979311284518912,206020380544337655015407616,16581854707725036500811776,-9846556335053631077220352,4228701833381452936380416,-1793606732471270304120832,755934691444863912640512,-243508863973606079594496,95261918809258339598336,-108042822640683924324352,50459786191577150390272]⟩
set_option maxRecDepth 100000 in
def stB_0 : St := ⟨pk2 260 85 [[1267650600228229401496703205376]],pk2 260 85 [[189482073469324882671160000512,2376844875335696407437770752]],pk2 260 85 [[1029074080164045143194599714702,1809304704711691792229114515,145678658027865874040478,8152665900218957719063,-228074030618867409370,6043604390668206934,-157006556393041253,3699630422891856,-70345450638357,952804658555,-7903070439,29689910],[12676506002282295051943936]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsB_0 : Sf := ⟨stB_0, idF⟩
set_option maxRecDepth 100000 in
def fsB_1 : Sf := ⟨⟨(2 : ℤ) ^ 21 * pk2 260 85 [[866895869704187767013726,-3202258535290454441453,29540186309268244867,-201473150859180575,84885485547801502,-44911289043868189,524465864457658,-5041422327294,55201106775,-8863844186,2358024635,-46554560,589958,-7905,700,-124,3],[3648857245086955815,-28184849581368090,296261810705124,-2134530691709,1042560450059,-547278961072,5065542280,-67155626,853398,-113102,29968,-752,11],[6804374138721,-87596785389,1197309948,-12338339,3470441,-1805615,27002,-433,6,-1],[7896306,-176934,3327,-48,7,-4]],(2 : ℤ) ^ 21 * pk2 260 85 [[117183644388787759819132,1145866576216689442886,-726591727041991585,17847719633344118,10333776120769180,-5488051628156091,-4842621777305,112476456678,-828104419,-1562151159,422050445,-1777542,3614,-168,142,-26],[199840038122209976,-143383920476827,213078744879,135953349236,109780741450,-58195661403,-1832230,-707846,2674,-24712,6626,-27],[434739371851,-3258405470,31780755,114627,367353,-196962,1371,-16],[764188,-11765,164,-1,1]],(2 : ℤ) ^ 21 * pk2 260 85 [[677010502821403351535199,-1521396711110799765626,21053746649616808480,-137212785811733478,62904631801073456,-33334214075288603,381332547450949,-3497028709006,38584312579,-7111414799,1890006541,-32729074,419336,-5637,551,-98,3],[4047171252727065122,-7794540121845206,161712524269141,-1930900573845,224900915201,-120617755396,5144192311,-57016304,643537,-176491,46411,-474,7],[30912739879,-55469844948,944350466,-10571979,2232727,-1172830,26431,-360,5,-1],[8045103,-194692,3159,-37,8,-4]],15772075,39934846,30396796⟩,⟨⟨-110,-1024,-373⟩,⟨1024,-132,21⟩,⟨-61,-371,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_2 : Sf := ⟨⟨(2 : ℤ) ^ 25 * pk2 260 85 [[80430063593825063074298,-638930873663425381813,7259593951259381596,-77580408855348895,-21897766395374175,-960443993657687,22010538245474,-345169549186,10970862890,475322953,2878623,-345324,7186,-364,-2],[580586759317631254,-8102069708701254,121432458858942,-1638217433986,-322104303920,-13287499128,364443465,-7481167,257482,8688,12,-7],[2280130132665,-55672112318,1113213744,-18937611,-2107645,-71951,3215,-85,3],[8058770,-304071,7736,-160,-10]],(2 : ℤ) ^ 25 * pk2 260 85 [[11350777273427120946633,53353265034351863791,30409288849507213,1066700773656700,-4116127915135096,-221120044599208,1805359112316,-18549491194,1793354586,169330977,2946928,-68121,522,-102,-3],[69515940778051423,-449262612509643,5615170232375,-43837796939,-70309679500,-3487371092,43347977,-724603,48914,3861,56,-2],[382551497298,-6221169599,100289461,-1305204,-577105,-23816,577,-12,1],[1849739,-49873,1041,-18,-4]],(2 : ℤ) ^ 25 * pk2 260 85 [[62382833420742744883023,-415936262901984727596,5166888824928847327,-54344863510960279,-17180769339747239,-769142867358076,16379716687384,-251330520016,8550700510,414013003,3525446,-271141,5290,-301,-3],[454948855089419710,-5612478785666877,88429487065283,-1189236135638,-237430280156,-9392490819,289401175,-5641768,212156,9073,77,-6],[1556080418329,-43706886920,841272844,-13927564,-1857434,-67930,2562,-65,3],[7365528,-240054,5888,-120,-9]],198260922,427019170,325452711⟩,⟨⟨-148,-1024,-374⟩,⟨1024,-176,22⟩,⟨-76,-370,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_3 : Sf := ⟨⟨(2 : ℤ) ^ 28 * pk2 260 85 [[15171375463824206775727,-190525572197280323728,2583482003679725018,-32514510019799815,1391041053175521,537602278871688,-16658348686260,346530044690,-6137739205,159868083,13281368,-808837,25047,-596,14],[163482767103664046,-3643107873520310,70015868860586,-1179931241498,38324302674,10373633573,-433223015,11692550,-257625,6594,272,-25,1],[1105576982893,-41331224225,1078026873,-23291364,651508,97833,-5980,208,-6],[6469972,-356609,12114,-325,9,1]],(2 : ℤ) ^ 28 * pk2 260 85 [[2575790114815447689409,-5225197393433071210,122624873896463620,-914069237263348,282543176121355,152909973324772,-2957230908034,48469647846,-682126854,38541248,7441627,-276236,6641,-128,4],[34935739347175328,-529615654829005,8747946104758,-120431166660,9134985551,4094021142,-118743945,2672828,-49480,1937,260,-13],[376464497549,-10604244279,235505890,-4361086,189644,60870,-2594,75,-2],[3530506,-147885,4231,-98,3,1]],(2 : ℤ) ^ 28 * pk2 260 85 [[11910289459397145293721,-135233787720841426613,1877824231551830671,-23319794296918094,1105367549478549,446508843460420,-13025304812160,265145911192,-4618964400,129764931,12701346,-690152,20526,-476,12],[130763683612812235,-2789860660261234,53193087570390,-883929329054,30932168215,9065801718,-357953688,9396057,-202803,5512,312,-23,1],[935434585292,-33901345634,861621569,-18285124,544122,97061,-5341,179,-5],[6220905,-315201,10363,-271,8,1]],4277820490,2090501553,5242303846⟩,⟨⟨1024,371,379⟩,⟨200,-1024,-25⟩,⟨807,-216,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_4 : Sf := ⟨⟨(2 : ℤ) ^ 31 * pk2 260 85 [[2790752836515215352674,-48013707734877472216,760046558525131213,-12456454569846740,117928328747410,1011459783091398,-41398934552812,1076361574066,-23626835652,453680187,157084893,-14205589,598767,-18120,488,-103,4],[38653617530917614,-1196321016994442,28110790462876,-593115152530,10274959739,18006790629,-1085696245,38426054,-1060702,26575,-5180,57,6],[274058313993,-14571035811,486404613,-13010726,314487,-51525,-3004,285,-12,0,-1],[-263010,-30792,2453,-97,4,-8,1]],(2 : ℤ) ^ 31 * pk2 260 85 [[661696986653371720554,-6430841867273861528,98062247561167491,-1932130399719624,-10907487645640,526639137981973,-16341378343179,365139746407,-7818884057,108374318,309921322,-16321335,528612,-14194,310,135,-11],[16077547314358577,-408424290144105,8682101941206,-186745385283,2029802289,20876614610,-934717779,28025612,-727143,14763,15089,-1024,41,-1],[278384279222,-11599481513,335408955,-8599787,164348,459165,-28199,1076,-33,1],[3852543,-227824,8491,-260,6,7,-1]],(2 : ℤ) ^ 31 * pk2 260 85 [[2270143961484648577157,-36438868236227425668,578150805153610728,-9619482445038109,77752501408179,948126844177952,-36303557978363,916752059763,-20041631651,365680184,250930974,-17238720,653909,-18977,478,-10,-2],[34372839285797215,-1020751143730041,23570667445844,-498983468349,8092674804,22061970450,-1177495405,39343744,-1065093,25107,3286,-420,22,-1],[317455519577,-15379174692,489339434,-12922950,292457,173425,-14741,678,-23,1],[1570714,-123466,5494,-183,6,-2]],38560700474,20818555664,44679415899⟩,⟨⟨-1024,-359,383⟩,⟨-187,1024,-29⟩,⟨-800,221,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_5 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 260 85 [[226195545607064080761,-4721112463724687765,82953233590882701,-1306163581628747,8293877878669,-15318566232809,825918557210,-25430764024,652100673,-25736797,-7007237,431967,-15847,445,-4,3],[2300314408531425,-82572006493092,2149015971119,-50132157853,1836619476,1052403675,-58095307,2043458,-54729,105,-743,60,-3],[-40975386825,2082136884,-70143611,1778965,9584,64959,-4844,217,-8],[-1761237,123327,-5300,176,-4,1]],(2 : ℤ) ^ 35 * pk2 260 85 [[88937941857915321370,-1547645843922875188,26785958411184463,-356588977175652,-18650083621253,-32195122556402,1367423302302,-37996412166,852006668,-7590210,6236915,-433132,17507,-543,14,-1],[3038272566509671,-106215360092822,2724542500808,-56811756304,97425156,-1336143181,78857957,-2890725,83629,-1861,185,-15,1],[57920886567,-3089347104,106750700,-2946276,58096,-18439,1436,-67,2],[481608,-36779,1660,-59,2]],(2 : ℤ) ^ 35 * pk2 260 85 [[199916168642200550015,-3990093978758179909,70096513112623795,-1073183569693645,-2881253660319,-25620898429448,1197023219275,-34869861670,836835808,-21010273,-1876986,97367,-2916,60,3,2],[3008752831562503,-105730353771369,2726534022739,-60404953744,1295396267,97022374,-3713133,89245,161,-740,-412,34,-2],[-1112444002,15543545,289991,-106205,31656,35008,-2605,116,-4],[-958079,66286,-2827,92,-2,1]],334357586546,183600169064,376692636203⟩,⟨⟨-1024,-350,398⟩,⟨-170,1024,-51⟩,⟨-787,234,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_6 : Sf := ⟨⟨(2 : ℤ) ^ 39 * pk2 260 85 [[13017861473848933764,-268468185748547348,4517755742425764,-71486060169985,1168205635313,17354093991,-1450549063,50212445,-1294466,27542,-720,22,-1],[-166203452816004,8423024052204,-261541581559,6315235171,-126523177,5155776,-206499,6624,-178,4],[-9055096198,480203782,-16087982,431024,-10201,188,-1],[78194,-7986,441,-17,1]],(2 : ℤ) ^ 39 * pk2 260 85 [[10670716519322851545,-246883312464665750,4704043008540635,-77976158153174,1111409113019,-56013816538,2119616048,-58420873,1347916,-28020,489,-6],[308302924155191,-11647121713331,304495088453,-6685434010,133176658,-2240162,18573,647,-40,1],[-422142923,65102834,-3685992,135184,-3727,177,-9],[-186659,14065,-635,22,-1]],(2 : ℤ) ^ 39 * pk2 260 85 [[14186838980404945138,-301202694139646133,5335822845997190,-86057746157827,1326412787102,-16120904813,62468440,5180649,-209113,4793,-231,11],[41525414177943,-25550942536,-26893952506,964649430,-19879624,2182285,-117673,4276,-124,3],[-5693407832,319462083,-11256483,314441,-7627,177,-3],[-12793,-400,71,-4]],6866472092464,3440103758468,7727678911789⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_7 : Sf := ⟨⟨(2 : ℤ) ^ 44 * pk2 260 85 [[196736632388480928,-2285366784847491,19773373964810,-231189306592,265863690149,1519473543,-210807046,6024990,16473,4053,-258,5],[-8398646540386,279986832690,-5897596949,102724125,-8875529,277824,1944,-356,20],[118830986,-8822463,328241,-8736,-62,-7,1],[2919,-68,-2]],(2 : ℤ) ^ 44 * pk2 260 85 [[431857963698402925,-10080380272205153,176591107466466,-2726120188260,45269735652,-2124257228,26324883,1220729,-239137,-3515,195,-1],[2003681745771,15672840748,-2198053995,70674423,10809393,-86949,-9442,448,-5],[-211611643,10212785,-291281,6346,-326,15],[2453,-247,12]],(2 : ℤ) ^ 44 * pk2 260 85 [[366954686719000702,-7015702429280581,114058216125094,-1784326676511,161066087503,122249804,-98554567,3243763,-42481,803,-90,3],[-3017274498225,126220184452,-3028897633,57417050,-1790762,137777,-1373,-94,11],[13847277,-2548324,119204,-3537,-140],[2588,-116,2]],93464465140455,76840191824339,75361054234313⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_8 : Sf := ⟨⟨(2 : ℤ) ^ 46 * pk2 260 85 [[13528638927478797,14208068056403,-300667903125,-26956402253,20725688714,9709543250,-181162361,1854391,-22418,22455,4625,-199,4],[-531529449844,5832341257,-38525173,1717019,-1126713,-499127,17566,-333,5,-1],[14910157,-389642,5958,-120,34,14,-1],[-301,14]],(2 : ℤ) ^ 46 * pk2 260 85 [[83736770763123697,-1619387840098142,23471493656351,-370691988759,48398176539,19219545861,-793237436,19649887,-388394,13350,768,-144,7],[-748842883379,30643788805,-702628281,12942036,-219382,41226,10018,-524,15,1],[-544826,-291391,12450,-291,-20,-12],[238,-5]],(2 : ℤ) ^ 46 * pk2 260 85 [[69000443443150833,-1328215660146257,23238350993378,-398749699495,24129692142,8391985618,-201069545,3247561,-52940,13649,2586,-129,3],[-178266249092,1701491219,-1412813,652419,-605588,-263228,11222,-255,5,-1],[8700503,-274585,5170,-101,15,5],[-124,7]],551543189847188,541458116824760,532569282501903⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_9 : Sf := ⟨⟨(2 : ℤ) ^ 48 * pk2 260 85 [[1017380623788110,4161140823493,86205363214,-1755889522,221830723,146392768,-782785,4271,-246,108,36,-1],[-14569433540,-86714581,87319,20289,-9569,-6724,111,-2],[360813,-2516,64,-2],[-6]],(2 : ℤ) ^ 48 * pk2 260 85 [[11100347711888519,-198140923397778,2933870427464,-47463268620,2841046565,1457858815,-44512506,947631,-18674,775,129,-7],[-98700908449,2494011996,-49074898,959990,-43823,-17189,807,-22],[945005,-33097,788,-17,1],[-7]],(2 : ℤ) ^ 48 * pk2 260 85 [[14198874688884711,-309033071504426,5595216190649,-91564296958,1972032459,383843933,-7696962,159660,-3465,162,30,-1],[28603761874,-970992957,14651035,-184470,-4047,-4469,83,-1],[420320,-4999,77,-2],[-5]],2361247562174439,2294777465772025,4626383011449232⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_10 : Sf := ⟨⟨(2 : ℤ) ^ 51 * pk2 260 85 [[124160214263538,-557414706061,26204936550,-406150457,8610773,-4140572,136049,-3613,83,-2],[1259983065,-36679665,790082,-16987,378,-122,4],[18353,-519,15]],(2 : ℤ) ^ 51 * pk2 260 85 [[529059185650347,-12171331013920,208794404403,-3315217509,42524994,18425861,-583086,12876,-254,4,1],[-2780141059,65351968,-1361610,25900,-386,-187,8],[30624,-887,23,-1]],(2 : ℤ) ^ 51 * pk2 260 85 [[1419685768917748,-35196844633310,628019478424,-9969680793,144146496,15068130,-508606,13285,-311,7],[2751023044,-52100299,119917,11722,-507,207,-10],[-11878,1003,-32,1]],17264157673825917,16829940058154254,39606867822581357⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_11 : Sf := ⟨⟨(2 : ℤ) ^ 57 * pk2 260 85 [[6550827578582,-71515757393,1457752516,-20931659,258842,-413,-16],[67714293,-674581,5855,93,-6],[-122,26,-1]],(2 : ℤ) ^ 57 * pk2 260 85 [[3850314621339,-131958616359,2870773322,-48970599,783439,-12282,172,-2],[20732776,-852337,20407,-397,6],[337,-10]],(2 : ℤ) ^ 57 * pk2 260 85 [[11083191425592,-270690846593,5173859535,-71488543,998104,-20261,515,-11],[-21338405,2328969,-58362,1123,-20],[327,-6]],2684470680906606599,1246074408427508722,1896591581716487979⟩,⟨⟨-327,433,1024⟩,⟨162,-1024,505⟩,⟨1024,300,247⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_12 : Sf := ⟨⟨pk2 260 85 [[1267650600230418240080454737642,-4101507876777773393,4265231907526421151,3370016905127682615,4258665068375787428,-2516459322044965820,-2339406739234154626,-3041922171065600464,40300434400674369,-671618017702004,9200451920910,-47564052218,-3275999367,184378798,2495702,-99306,2757,-68,0,2,-1,3,3,2,2,1,0,3,3,0,2,1,-1],[4177339569811002668,-2620271524735657285,-459997102952243359,2011482699705750111,382883426700160311,-79493664296696839,-57992664783244,-961002941534,456785392217,-1122552874,-104680144,3770364,275505,-2566,5,-6,0,2,1,1,2,2,3,-2,0,1,2,0,0,2,2,0,1],[-10792284967192770179,-966655657599949765,-3761609260627378,-3806690112319466,-35767043896849,2000837320608,19676785469,-161893688,-7777853,-34107,26118,-239,-8,0,-1,2,4,2,1,3,0,2,-2,0,3,2,0,2,2,3,3,1,-1],[1122719359042925,-14851866103610,-1515554040900,67591379787,1549279011,-25385997,-152210,-10248,639,-1,-2,3,1,2,4,2,1,0,1,3,2,0,1,3,3,1,0,-1,0,1,0,1,2]],pk2 260 85 [[573490868419046923860343602107,-19721388517285338621568971131,413116125406570228963830678,-6306025908025893061728126,84497654407811376917276,-1033497892368235000113,6093563393558339801,-414254591313867290,16232306858360745,-571941948475693,14342968122491,-294846202998,4490988334,40461005,-3256161,94764,-1853,2,-24,-23,-23,-21,-21,-22,-23,-21,-22,-21,-20,-20,-22,-21,-22],[4280531647741244078782536,-115262273456060470197246,1590003930170548896960,-17737383048177931461,201130346908620748,-16425966221393345,552687900281548,-9729552294535,268115613005,-7626275474,126381648,2480438,-83056,1695,-62,-22,-22,-23,-23,-22,-20,-22,-20,-21,-22,-22,-21,-21,-21,-21,-20,-23,-20],[9473798734578572081,-139218474154632284,-30948030405431246,-1151873142367203,47238925815993,-266450536405,-4918777737,111987559,-1243487,240383,-2686,-113,-23,-24,-23,-23,-21,-22,-23,-22,-23,-22,-23,-23,-21,-21,-20,-22,-21,-20,-19,-20,-20],[364854272572557,-33903965225716,1025457576094,6466903787,-431239081,4777156,-26279,423,192,-32,-23,-23,-20,-22,-20,-22,-21,-22,-21,-21,-22,-23,-21,-21,-20,-20,-23,-20,-23,-20,-21,-22,-22]],pk2 260 85 [[1330318871150980164863553226744,-15925420987843866680951455509,355015195347399793660485423,-5916307447507971420671936,89711561158143411525070,-1522707608064748612440,46685675970692099084,-3581846605263268354,56203908758749733,-1017445796649785,16462106473029,-263139168015,5778635470,-86969630,6006916,-156404,3573,-99,-13,-15,-18,-16,-14,-14,-16,-17,-17,-14,-13,-15,-15,-17,-15],[3456605785531582350213351,-102371547648016837238685,1681177687459984116605,-25676391571622294306,805828273317730370,-71915524955780511,636433797614073,-20725070453509,683701941836,-8755992845,82782924,-493719,320158,-6743,87,-19,-16,-14,-16,-15,-14,-14,-14,-18,-17,-16,-14,-15,-15,-14,-16,-15,-14],[11110388203274188385,-1173940404434164451,-9932966838167206,-2305834793350118,-36143339587015,1484405925345,21565808352,-463546868,331715,147655,12131,-187,-17,-15,-18,-16,-13,-14,-16,-14,-16,-14,-18,-17,-15,-14,-15,-15,-15,-13,-12,-15,-17],[686620034672858,-7253894574745,-1127652938058,63575008737,735001941,-16260031,-206359,-1791,339,-9,-14,-15,-15,-15,-13,-14,-14,-17,-16,-14,-15,-17,-17,-14,-13,-15,-16,-18,-15,-16,-15,-16,-15]],12095459634106109526,6022343914788760986,9114041319232503352⟩,⟨⟨-372,468,1024⟩,⟨111,-1024,554⟩,⟨1024,280,312⟩⟩⟩
set_option maxRecDepth 100000 in
def stB_12 : St := fsB_12.out
set_option maxRecDepth 100000 in
def dtB_0 : List SF := [
⟨pk2 260 85 [[4067298983,-22466934,177149,-2728,2101,1470]],⟨⟨-87,-1024,-373⟩,⟨1024,-106,22⟩,⟨-54,-371,1024⟩⟩,1072445,1902001,1299630,39⟩,
⟨pk2 260 85 [[3714133803,-17512523,126531,555,-2277,-685]],⟨⟨-96,-1024,-373⟩,⟨1024,-116,21⟩,⟨-56,-371,1024⟩⟩,2956570,5712390,4047919,28⟩,
⟨pk2 260 85 [[3470980694,-13434110,80642,1223,435,-2103]],⟨⟨-103,-1024,-373⟩,⟨1024,-124,21⟩,⟨-58,-371,1024⟩⟩,5868561,12720037,9332072,26⟩,
⟨pk2 260 85 [[3276050150,-9757443,40536,1567,2982,-385]],⟨⟨-110,-1024,-373⟩,⟨1024,-132,21⟩,⟨-61,-371,1024⟩⟩,10621408,26914454,20481703,25⟩]
set_option maxRecDepth 100000 in
def dtB_1 : List SF := [
⟨pk2 260 85 [[3120956665,-6327226,14761,-9818,-2271,6621]],⟨⟨-116,-1024,-374⟩,⟨1024,-139,21⟩,⟨-63,-371,1024⟩⟩,20061780,57873489,45830833,26⟩,
⟨pk2 260 85 [[2905441287,-2983587,-17556,8037,1346,-4421]],⟨⟨-127,-1024,-374⟩,⟨1024,-152,21⟩,⟨-67,-371,1024⟩⟩,41249386,110347839,89809992,25⟩,
⟨pk2 260 85 [[2643281900,17710,-35081,2736,-1919,-2984]],⟨⟨-137,-1024,-374⟩,⟨1024,-163,21⟩,⟨-71,-370,1024⟩⟩,76213399,176664723,145786465,24⟩,
⟨pk2 260 85 [[2429378798,2571397,-44487,-976,-6997,2075]],⟨⟨-148,-1024,-374⟩,⟨1024,-176,22⟩,⟨-76,-370,1024⟩⟩,135601649,292297278,222728349,24⟩]
set_option maxRecDepth 100000 in
def dtB_2 : List SF := [
⟨pk2 260 85 [[2266283418,4848552,-69086,12441,6323,-10120]],⟨⟨-148,-1024,-374⟩,⟨1024,-176,22⟩,⟨-76,-370,1024⟩⟩,241464815,503676395,370974905,27⟩,
⟨pk2 260 85 [[2155646980,7052040,-69376,-913,-2003,281]],⟨⟨1024,376,378⟩,⟨207,-1024,-24⟩,⟨811,-214,-1024⟩⟩,919188989,466486342,1201487520,29⟩,
⟨pk2 260 85 [[1964367149,8716961,-76633,-12932,3058,13334]],⟨⟨1024,369,379⟩,⟨199,-1024,-25⟩,⟨807,-216,-1024⟩⟩,1774622499,819229934,2165974181,27⟩,
⟨pk2 260 85 [[1785388543,10008738,-72066,3565,333,-2443]],⟨⟨1024,371,379⟩,⟨200,-1024,-25⟩,⟨807,-216,-1024⟩⟩,2838392623,1386028607,3477729203,26⟩]
set_option maxRecDepth 100000 in
def dtB_3 : List SF := [
⟨pk2 260 85 [[1690927749,11491016,-68732,4487,-1931,-4246]],⟨⟨-1024,-369,380⟩,⟨-198,1024,-25⟩,⟨-807,217,-1024⟩⟩,5094436547,2570795345,5885852125,28⟩,
⟨pk2 260 85 [[1529346608,12234731,-62465,-14326,415,11301]],⟨⟨-1024,-362,382⟩,⟨-190,1024,-28⟩,⟨-802,220,-1024⟩⟩,8822799465,4475460550,10170989542,28⟩,
⟨pk2 260 85 [[1420514979,13053947,-57481,4389,465,-3196]],⟨⟨-1024,-359,383⟩,⟨-187,1024,-29⟩,⟨-800,221,-1024⟩⟩,14463530616,7598454663,16758773362,28⟩,
⟨pk2 260 85 [[1306252505,13542015,-47131,-1408,-540,787]],⟨⟨-1024,-359,383⟩,⟨-187,1024,-29⟩,⟨-800,221,-1024⟩⟩,24403295092,13166022217,28270157333,29⟩]
set_option maxRecDepth 100000 in
def dtB_4 : List SF := [
⟨pk2 260 85 [[1225210191,14113318,-38332,-4317,386,3682]],⟨⟨-1024,-354,386⟩,⟨-179,1024,-34⟩,⟨-796,225,-1024⟩⟩,43518819047,22410818154,48784536352,29⟩,
⟨pk2 260 85 [[1125462451,14209364,-29030,-604,-1,-13]],⟨⟨-1024,-352,388⟩,⟨-177,1024,-36⟩,⟨-794,226,-1024⟩⟩,73328451531,39044525088,82190315178,28⟩,
⟨pk2 260 85 [[1066248014,14563299,-23019,9589,1648,-6790]],⟨⟨-1024,-350,398⟩,⟨-170,1024,-51⟩,⟨-787,234,-1024⟩⟩,123219489146,66491390050,138139246812,28⟩,
⟨pk2 260 85 [[1010752262,14765273,-9294,5077,-2868,-4127]],⟨⟨-1024,-350,398⟩,⟨-170,1024,-51⟩,⟨-787,234,-1024⟩⟩,214838299914,117844851420,241975255647,28⟩]
set_option maxRecDepth 100000 in
def dtB_5 : List SF := [
⟨pk2 260 85 [[959856611,14808272,-490,2334,-1579,-2415]],⟨⟨1024,352,405⟩,⟨169,-1024,-63⟩,⟨783,-240,-1024⟩⟩,354069006547,210220457925,400540663732,28⟩,
⟨pk2 260 85 [[928806911,14934946,-1784,-5845,4322,5524]],⟨⟨1024,353,407⟩,⟨169,-1024,-67⟩,⟨782,-241,-1024⟩⟩,607561945654,364907038897,691939961339,30⟩,
⟨pk2 260 85 [[916810049,15147114,11228,2632,-2018,-3076]],⟨⟨1024,353,407⟩,⟨169,-1024,-67⟩,⟨782,-241,-1024⟩⟩,1183784403062,748157382025,1354483670582,33⟩,
⟨pk2 260 85 [[918812755,15358950,12986,-2374,553,1900]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,3953433147950,1979718894203,4450746154796,35⟩]
set_option maxRecDepth 100000 in
def dtB_6 : List SF := [
⟨pk2 260 85 [[921868579,15331096,18122,2463,-1359,-2114]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,8095084633857,4636694745339,8407880341989,33⟩,
⟨pk2 260 85 [[949688634,15458385,16797,-11451,2366,10433]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,16382725526992,10502145863583,15622462325238,31⟩,
⟨pk2 260 85 [[1000071465,15696405,23745,7530,-4980,-8396]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,32941546525168,23945228198157,28767217802559,28⟩,
⟨pk2 260 85 [[1073938412,16082089,17560,1376,-1471,-139]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,63954591277704,52552901780649,51551547122110,24⟩]
set_option maxRecDepth 100000 in
def dtB_7 : List SF := [
⟨pk2 260 85 [[1163998218,16563078,6617,6068,6563,-5015]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,112717390070873,105356284913369,85634240525737,19⟩,
⟨pk2 260 85 [[1291730327,17518474,1060,2591,2528,-901]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,183090205413763,194268238509992,131390450511321,16⟩,
⟨pk2 260 85 [[1464676375,19109571,-9114,-300,3783,1127]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,285223375580684,281633396702874,192078442343746,17⟩,
⟨pk2 260 85 [[1685976198,21454896,-4036,-814,-15140,1160]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,428199929404285,420343817552828,413477098691736,16⟩]
set_option maxRecDepth 100000 in
def dtB_8 : List SF := [
⟨pk2 260 85 [[1952610525,24629417,-46251,1716,13053,-1566]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,578243721705292,578086650290934,739190089908341,14⟩,
⟨pk2 260 85 [[2273726831,28889929,-44732,-633,-4338,1543]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,820193540310036,773125460730042,1057008319273433,18⟩,
⟨pk2 260 85 [[2759331612,35850897,-67592,-5910,2637,5746]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,1223966130960342,1225605248322119,2209272011308589,17⟩,
⟨pk2 260 85 [[3277587967,44099799,-67393,4420,-7006,-4357]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,1805181630614727,1754033813576140,3538012417742659,17⟩]
set_option maxRecDepth 100000 in
def dtB_9 : List SF := [
⟨pk2 260 85 [[4040003613,56860904,-76762,-2541,1049,2773]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,2551919492614386,2630682109545661,6358301670818315,17⟩,
⟨pk2 260 85 [[4843140277,71760719,-58705,1446,3632,-1293]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,3770058241912272,3803947325543921,9981835530244446,18⟩,
⟨pk2 260 85 [[6066621491,94925745,-2924,-1884,-3488,622]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,5632673477895583,5152203103794973,13636131637657421,27⟩,
⟨pk2 260 85 [[7531224954,124389659,82922,-534,2725,-668]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,9188611951540594,8956787593962276,21087599097525397,40⟩]
set_option maxRecDepth 100000 in
def dtB_10 : List SF := [
⟨pk2 260 85 [[9620269223,166674913,221522,-6798,-831,2295]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,25039711485543436,20677779924814678,40117365293272821,58⟩,
⟨pk2 260 85 [[10262656555,182594101,262134,-7599,-426,725]],⟨⟨-269,425,1024⟩,⟨224,-1024,479⟩,⟨1024,335,164⟩⟩,184390984268067797,86676695397581540,82937977436433082,65⟩,
⟨pk2 260 85 [[10442585549,183182503,92712,-9517,807,-1346]],⟨⟨-273,422,1024⟩,⟨220,-1024,477⟩,⟨1024,332,170⟩⟩,517029851033010458,244246577331842397,288817795396969902,57⟩,
⟨pk2 260 85 [[10956012964,178087077,-326770,-14769,-668,-578]],⟨⟨-327,433,1024⟩,⟨162,-1024,505⟩,⟨1024,300,247⟩⟩,1384979977924217412,642663366409104985,978388779593765817,42⟩]
set_option maxRecDepth 100000 in
def dtB_11 : List SF := [
⟨pk2 260 85 [[11886026111,161500040,-957702,-14957,110,48]],⟨⟨-344,451,1024⟩,⟨143,-1024,528⟩,⟨1024,294,270⟩⟩,2738913812133917735,1289832583300924337,2071901644203836786,41⟩,
⟨pk2 260 85 [[13548349017,119997467,-1587993,-1873,99,-44,-3],[-522773,-5187,32,1]],⟨⟨-372,468,1024⟩,⟨111,-1024,554⟩,⟨1024,280,312⟩⟩,5417659740211188957,2697459307528675549,4082256997212185449,51⟩]
set_option maxRecDepth 100000 in
def cfgD : Cfg := ⟨260,85,8,236,100,34,20,32,3,20,1⟩
set_option maxRecDepth 100000 in
def bxD : Bx := ⟨573865426723094399779858284544,18254168643316018172070461440,12676506002282295051943936⟩
set_option maxRecDepth 100000 in
def ggD : Crv := ⟨573611896603273804177258200433,44,[1330416604669912065886325309440,23265237510579291397403181056,45700480534471528956297216,-227816305979364932059136,13603150015525747163136,902572872144614850560,116559096642810118144,14746577687126906880,1731869508723454208]⟩
set_option maxRecDepth 100000 in
def stD_0 : St := ⟨pk2 260 85 [[1267650600228229401496703205376]],pk2 260 85 [[573865426723094399779858284544,18254168643316018172070461440]],pk2 260 85 [[1330621342298713465488474764912,14741364075726452413993503822,18343998467239627256948953,-57824941182834866372570,2198723006215001173621,92794205857874814626,7600157083304076616,609499530259398731,44981767322614157],[12676506002282295051943936]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsD_0 : Sf := ⟨stD_0, idF⟩
set_option maxRecDepth 100000 in
def fsD_1 : Sf := ⟨⟨(2 : ℤ) ^ 21 * pk2 260 85 [[692762267680827973040060,-14462051056670323681667,481381032197102941289,-7013592903559894988,789455087992707574,-8689773634322990,-5612299925690466,278781385454251,-9187505132165,276258609096,-23021392307,825192129,25351642,-3462656,102561,-4645,475,-25],[3598651521406361595,-125860750004009605,3383948977183184,-196003772179910,6723053627884,321008723354,-43245145890,4133218493,-73530226,6097099,-525597,12752,145,-61,1],[7025342074696,-396470503718,17970838999,-965193485,37570730,-809850,-112931,20809,-684,37,-4],[5401896,-709001,63964,-3158,147,-12]],(2 : ℤ) ^ 21 * pk2 260 85 [[332498800697314076641658,4779002591714754560876,-12234353841060739068,1050226305954819808,278761050793708075,26506029809131673,-3048977318610525,49226685463840,452970301677,123922961959,-4485667635,-624854730,40980162,-1166552,20624,-3376,132,6,-1],[1007860119169374035,-28949855237194339,-666318174598667,-70658643133212,2535916025076,708522920500,-25693352735,863268459,-26388090,2317268,-56944,-11025,820,-17,1],[3048552407537,-178633884379,1049698492,-330994407,23018254,2876423,-200533,7311,-415,25,-1],[7128508,-671576,20289,-1423,117,6,-1]],(2 : ℤ) ^ 21 * pk2 260 85 [[683769707209183012320042,-5755527088449821644685,362813973274954456655,-3658206288048236341,725877998486613118,4064661417119800,-5469819026886227,205931177947147,-7268857070978,217441601231,-16673549769,315126700,38402468,-2525056,100154,-4805,373,-15],[3613841026752268584,-64363951111406611,3716244766416774,-42109070050374,9919022773849,-2807684195,-60818294138,2141656126,-164938441,3156404,-174309,5756,854,-15,2],[1474590104054,-424445783511,14271565049,-793718661,54983772,2516585,-255366,14193,-1013,26,-2],[15982535,-1256541,39346,-3810,168,5]],33299149,21490669,56030181⟩,⟨⟨1024,589,396⟩,⟨418,-1024,-94⟩,⟨866,-203,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsD_2 : Sf := ⟨⟨(2 : ℤ) ^ 25 * pk2 260 85 [[43962451088159617299276,-1704313301839010619735,81561035282067844184,-2068007925445381780,109916990815107966,-6623680986960791,6545099499650,19163552295462,-2002697831014,65381923519,-3406842725,450490627,-37765198,2015881,-86636,4645,-257,5,1],[232561117351182584,-10731817191391180,785701412170637,-29019944457811,859141491539,-145214573463,10710026994,-443671415,19093768,-1203337,52686,4583,-860,71,-5],[-283028603982,43596141093,67602755,51947179,-9504913,-909977,161483,-13864,980,-62,4],[-5990652,820915,-54060,3795,-259,8]],(2 : ℤ) ^ 25 * pk2 260 85 [[26034189571106462818923,-433001214326878655943,22201374287908220221,-74342146207907620,67350369455001781,259386982487985,-649062874594552,44657553141061,-1954368510682,83092227504,-5330428516,248848366,1651143,-1044822,69612,-3771,266,-20,1],[203913932543802929,-11870668198783578,445996716173309,-26610408737296,1298151038002,6441226775,-7380725807,859877156,-46954304,2586080,-165766,9298,-319,-3,1],[976693262809,-90481792061,5512091286,-342852447,16863307,-678987,4923,4623,-409,24,-2],[2258821,-280485,28966,-2193,104,-8,1]],(2 : ℤ) ^ 25 * pk2 260 85 [[45762197717018486365193,-1280922771007545227903,67417630250304112408,-1483343286093993483,112019760275665893,-3974755528845270,-332468433042483,33981253171499,-2260063173916,85559872139,-4896993541,397216422,-23780265,884350,-26552,1376,-47,-5,1],[263449527552933221,-13030350349786486,762299535772198,-30349135539233,1443054620606,-81189814383,3209969717,80337951,-12118955,243192,-43255,6703,-683,47,-3],[245352554316,-22239774908,2153291279,-153286564,1133289,-731526,107874,-6708,478,-30,2],[-1965475,423429,-22498,1532,-130,1,1]],323393410,247390032,497008742⟩,⟨⟨1024,616,404⟩,⟨445,-1024,-122⟩,⟨868,-202,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsD_3 : Sf := ⟨⟨(2 : ℤ) ^ 28 * pk2 260 85 [[4680176949472933238069,-174408996195831715957,9215513565565418454,-279895264242581068,7041170026978286,-985130138955078,160382327451817,-13010006237026,632476297799,-41422105873,2313815488,-68051951,-1979253,476769,-39990,2303,-129,10,-1],[-56500376526812,1614449559624864,-52121335602974,5791483595474,-452139147377,-11977659032,3342579924,-312688532,22465314,-1306236,61440,-3726,306,-23,2],[-301584939649,31330055694,-1703516081,134006513,-6113026,108429,-21415,2050,-173,20,-1],[-171959,-106131,9915,-693,97,-3,-1]],(2 : ℤ) ^ 28 * pk2 260 85 [[3653229896723758601962,-166770830993974999339,9545059050585521931,-216169119425669624,17545397549047859,-757416696146903,-48946793241548,7445558832624,-588905650974,25375860022,-1214389182,116481413,-10474725,702620,-41412,2573,-159,7],[32162657663276489,-2166495089319619,138469205444731,-6836452667797,231415467494,-18668035557,1710146055,-102027504,7050740,-565713,35857,-440,-166,23,-2],[19356015420,5888792246,-211238452,23273372,-3772922,-30552,34108,-3983,365,-27,2],[-1391123,231331,-17637,1431,-99,4]],(2 : ℤ) ^ 28 * pk2 260 85 [[5462559040115340398913,-196200787619423372022,10943619518911173520,-285829559679358969,14700236212056851,-949964517443694,63211478694142,-4090686646683,116631249663,-13803451209,829257427,11527109,-5482952,558174,-40581,2397,-136,9,-1],[18992010109683732,-199557337783827,33635177172969,209094628473,-159068212279,-14351568047,2691507712,-218463303,16035460,-1011491,48037,-2318,124,-7],[-158460691064,20285219097,-1079359438,85939524,-5190988,36453,-954,-7,17,4],[-547403,11569,837,49,30,-1]],2431121587,2330988307,3944263219⟩,⟨⟨-1024,-865,387⟩,⟨-692,1024,-232⟩,⟨-898,197,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsD_4 : Sf := ⟨⟨(2 : ℤ) ^ 31 * pk2 260 85 [[421708359917252959473,-2072011240223451491,33286907661004511,-9076791719745266,-1298580756622999,-67130706790879,30898617104564,-1901035565113,54074377653,-3613968787,51186063,-1795649,1880270,-169564,10022,-702,30],[-3237747212043599,329735610079008,-2258390107707,623666621182,-19774053648,-4613343614,-216637016,41321270,-1857142,184156,-10654,-467,38],[-8302106626,-3284995584,192868467,-3823562,1287049,37823,-11607,7,5],[373006,-24426,-1977,10,-5,2]],(2 : ℤ) ^ 31 * pk2 260 85 [[407282218689561290457,-22003192847561960363,1321974041441535221,-32633728912623079,1429618399589811,-123720235252966,14570986771974,-1270301568329,53897385535,-4417625967,256627652,-502626,-798855,68245,-4065,89,2,1],[1495073587235638,68377103130315,-1318926869116,306427599982,-46075937337,-2308723628,485648844,-30486486,1886178,-86498,-725,-79,45,-4],[-26815556641,2892120871,-71613564,7880278,-158139,-39027,-4146,568,-35,4],[21044,-29605,2193,-94,15]],(2 : ℤ) ^ 31 * pk2 260 85 [[568244796093542010706,-15022309066040613492,856043671037739522,-25207319910167671,355649383357706,-118431762497917,23528786050857,-1421021236671,33309484083,-3241249228,85917232,3687306,656739,-75205,4298,-382,18],[-491671855083747,168746458554647,2314892653269,311299929162,-24910668974,-4498090632,62310879,18151350,-519718,84503,-7493,-324,39,-1],[-11938282074,-1283014931,116775233,214921,769531,6771,-9090,183,-5,1],[251518,-26126,-636,-16,2,1]],19222343681,20637987173,31143528545⟩,⟨⟨-1024,-1024,322⟩,⟨-929,913,-324⟩,⟨-913,220,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsD_5 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 260 85 [[38418949017400829619,1581338327591090191,-33880299457668924,-5229195114258282,-238428062733470,-1765500732910,2727139852714,108931979324,-6287942907,-665538942,-25233119,-512491,313478,15593,-310,-84,-5],[-394488520909072,-9666797509156,2010941044393,168361007798,5007941159,-471484544,-130109782,-3531253,422933,47245,1735,-120,-27,-1],[3540936938,-209037664,-45747459,-1987099,118619,28299,2536,-70,-22,-1],[-14595,5581,518,-14,-6]],(2 : ℤ) ^ 34 * pk2 260 85 [[33003707113017446019,-748417355511549469,38869021925525603,-1633572951877321,-10183518623824,-12134113339512,3019707141436,-132303073248,-2331715260,-410973359,7866646,850644,274700,-10355,-550,-50,1],[-149343629082966,21605191016741,902933773142,35755245311,-4114650974,-723320119,-38240153,4446135,281494,8542,-1263,-186,-4,1],[-356194233,-301738956,-1781359,1223981,168289,10576,-902,-166,-4,1],[18766,1870,-263,-33,-1]],(2 : ℤ) ^ 34 * pk2 260 85 [[53467205044716681240,-42874081581921767,55183881547151133,-6369675848173520,-65372469764251,-12373538986975,3431597733514,11179932963,-6500948652,-649095924,-12617266,631274,290553,8031,-596,-75,-3],[-226092676742344,-3534266045236,2236225449803,113974500528,1272297362,-757436871,-95022795,-643198,445309,34543,564,-168,-19],[2399854120,-260477276,-31393374,-731321,151442,23142,1273,-118,-17,-1],[-2242,4487,239,-23,-4]],275762062561,249204011099,329295964921⟩,⟨⟨-1024,-1024,293⟩,⟨-843,864,-279⟩,⟨-977,328,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsD_6 : Sf := ⟨⟨(2 : ℤ) ^ 38 * pk2 260 85 [[2594207995591041803,118678451147824984,238790428005882,-516230769568442,-25975933610222,567290713858,90505465283,10756583828,582689223,9020677,-4264290,-558879,-23811,2087,373,18,-1],[-17707173410040,-2797077417102,-31235788931,12480866723,1656872975,84207468,-4317668,-1116053,-94126,-646,663,72,2],[199001967,29578474,1372827,-260160,-47249,-3168,116,47,4],[-1265,-355,-23,4,1]],(2 : ℤ) ^ 38 * pk2 260 85 [[1047721702574358699,60913352416683074,-66502094648918,-342968301218934,-13323034900659,11272586882,156728998055,9559560169,-239639187,-85843692,-4280839,62725,32610,2482,34,-13,-1],[-13195916238258,-908608263776,88745438343,15881447226,648608592,-54557453,-10969012,-631086,24400,6948,450,-6,-4],[161460866,8851976,-2207153,-359550,-11824,2252,367,19,-1],[-1597,-66,39,6]],(2 : ℤ) ^ 38 * pk2 260 85 [[2706961417779187583,97043181393135432,1260803870215430,-583065285730423,-20029920057310,57184224666,181978406152,9359212542,265523646,-46556678,-4276498,-335270,3202,2454,252,5,-1],[-17330895490112,-2236200865374,36154774296,16876690757,1315771722,20453986,-8437503,-1014713,-44978,2991,634,42],[224290682,23559929,-362490,-331772,-35557,-921,246,38,2],[-1724,-243,4,5,1]],4801925064183,2378614783819,3263726601295⟩,⟨⟨1024,935,357⟩,⟨655,-1024,-133⟩,⟨1003,-286,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsD_7 : Sf := ⟨⟨(2 : ℤ) ^ 41 * pk2 260 85 [[506218548491011266,5359060407991838,-23188591600230,-24405512942510,-751930712528,74741061326,-36990019023,1101769355,306291500,21218773,-477111,-182499,-7279,23,38,4],[-2037932365471,-459254281864,-8183685251,-2076797472,191422508,37782297,1637423,-65268,-28995,-1729,-8,10,1],[1078465,1629192,1032722,77646,-2810,-1381,-112,-1,1],[550,13,-17,-3]],(2 : ℤ) ^ 41 * pk2 260 85 [[112793786419900571,10418241923749342,116024218637637,-59081900374310,-3505439738751,47465134914,21194759226,1522683735,42024817,-4314933,-820055,-73453,-1307,491,61,2],[-1959011028532,-289175320748,35784106,2493045327,231558198,4303232,-1217234,-171351,-11298,149,115,12],[28428225,4917985,147024,-48222,-7273,-484,17,8,1],[-263,-66,-6]],(2 : ℤ) ^ 41 * pk2 260 85 [[430662928352306011,9690938769478203,37565093614484,-51506214120355,-2314667980957,76827480777,-11665303312,1624625634,219064588,9782596,-797472,-153852,-4209,302,52,3],[-2476189904150,-457451537427,-3487500294,98060601,249317276,25994884,244619,-135669,-23948,-889,58,11,1],[17041127,3702044,740954,22874,-5600,-1115,-59,4,1],[214,-25,-14,-1]],33425912022673,30078574612551,12906131410170⟩,⟨⟨-374,-1024,409⟩,⟨65,-481,-1024⟩,⟨1024,-343,214⟩⟩⟩
set_option maxRecDepth 100000 in
def fsD_8 : Sf := ⟨⟨pk2 260 85 [[1267650600221894384226578344212,-2650418468451729522,-10298660370713004620,-805801175713532771,7438748703789076835,-6369874648098575984,8675862338064474156,-7199912530953676635,-1293705909465012435,9298594913334283415,7911247867483270281,-521253890629715255,-84613114262335641,-3094382677821960,235341118512059,41092316553097,1199312430848,-85994974680,-14966218230,-987747036,40891765,1259791,-290255,34666,9405,680,-49,-14,-6,-2,0,-3,-5],[-2697095834830546489,-2138842921447959364,-9296037519556403479,6145418360937970787,71464940695202256,2566810300169500086,-4490609605916802419,1129128805449248288,-134344011125727228,-19424887707765088,-524434623428068,91401516341911,12173698190436,276484500400,-40849471518,-6590707744,-459148235,22854794,2508044,43884,20081,3191,154,-39,-11,-2,0,-3,-4,-6,-2,-1],[-3875708308433483344,9886273098751836345,4249629106358078456,280079219836670363,-28755225747290879,-7060386932373709,-768827762410940,-9410046141785,9136448756496,699741154179,6202256378,-6621224567,-760695257,-43665993,3932101,492445,28104,3406,307,-10,-10,-7,-2,0,-3,-4,-6,-6,-7,0,0,-6,-6],[1224559790677578,-215299489819185,-60589317711019,-2061164033025,1131035588963,127164384080,6265574297,-1578131431,-370776864,-30016541,-862253,102756,26304,3286,279,4,-8,-6,-4,-3,-1,-6,-6,0,-6,-2,0,-4,-6,-5,0,-1,-4]],pk2 260 85 [[262124241792217220091770500077,23633200487889038661284169534,210132332143692061358306355,-136308897913151063669922117,-7561544269108002159070919,135506144869903555468031,53830707085906206282180,4156756837363975410228,82835458057957809335,-22791373788324367101,-2408484685757107749,-145438438281152304,-5446814937424324,459503360764474,155228958537833,15670751464062,783248132595,-49847317304,-13499857729,-946649070,37327855,12187442,826100,-16538,-6881,-478,-12,-10,-11,-11,-10,-11,-11],[-4279843379920270903913353,-556330491586236774146905,15173091577951641948531,6887357582844082289480,527625037366545423714,-5221793817846415340,-5810104966211240855,-540393972836397011,-25469419574704596,320808490831990,258933610442914,42689680682770,2438094795805,51385887036,-29026390674,-4260262702,-196739061,27843736,5222839,282353,-16733,-3758,-239,-7,-10,-12,-9,-11,-11,-12,-11,-10,-10],[58249474354604021485,8170078923800419693,-49143805287159708,-144042761128521053,-21624681591156480,-1351768581867656,98803532256610,31620662063678,3921654554658,79398145749,-15134916508,-4068947163,-373882740,1484055,5539344,685880,21668,-4420,-676,-46,-9,-11,-11,-10,-11,-11,-13,-12,-12,-10,-10,-12,-10],[-435655044170590,-112030599829385,-7030980961679,2119220824203,470956873158,42198437045,-2844292412,-1394899623,-206005831,-10472395,1531412,364287,29076,-578,-427,-57,-14,-10,-14,-11,-12,-12,-12,-10,-12,-11,-10,-11,-11,-11,-10,-10,-12]],pk2 260 85 [[1054924467050520084703072715601,13720438911613537813040041306,118149884226430250847269472,-79477853874672762118114394,-4248444123072320025682279,73013651214153763703364,30800695486312220241949,2405635270270233689326,49978772284649225412,-7054107405030083936,3737017675357438931,-450481351916615183,-56805700796962064,-1317983723084033,250126681443769,33105809846899,928291434643,-93831748289,-16228335491,-1002022379,58341039,6794662,120468,11581,3297,249,-44,-14,-13,-6,-9,-12,-16],[-2484680252042087290282422,-321588198060511741403850,9145838080085473416593,3937437992844016001384,304121216487669337187,-991157402460169329,-6276036206121899722,436873493606334613,-106121051007801234,-12193840707090407,-103414473300541,84183267479108,9089040988993,134261818795,-44221595745,-6182953778,-350756047,34115236,3938067,114652,4310,714,3,-34,-15,-7,-9,-11,-12,-15,-9,-9,-11],[31161297380431590515,11130277636288484484,2722240775295973654,87187644948306780,-32083778335990675,-5234082165987993,-417697436087886,15141147447352,8002064524339,438517802469,-10509081369,-6541464239,-636604259,-23758410,5670288,610805,22910,142,-36,-26,-15,-15,-7,-7,-11,-13,-15,-15,-15,-7,-10,-14,-15],[549756755270573,-203547452253227,-40210571925546,1598128874410,1033188174793,96389216081,900752818,-1914294645,-344743107,-22073439,467860,254361,29449,1667,-19,-22,-13,-14,-13,-11,-10,-14,-15,-7,-15,-8,-9,-12,-14,-11,-8,-10,-12]],51523344673603,20771895097926,45737831653243⟩,⟨⟨-377,422,1024⟩,⟨36,-1024,489⟩,⟨1024,192,360⟩⟩⟩
set_option maxRecDepth 100000 in
def stD_8 : St := fsD_8.out
set_option maxRecDepth 100000 in
def dtD_0 : List SF := [
⟨pk2 260 85 [[5431325614,-123246436,-2215369,-265120,2599,2783]],⟨⟨-1024,-598,392⟩,⟨-428,1024,-91⟩,⟨-853,204,-1024⟩⟩,2111593,1114814,4213121,35⟩,
⟨pk2 260 85 [[5748347999,-108471647,-3339794,-275822,6409,2727]],⟨⟨-1024,-592,394⟩,⟨-421,1024,-91⟩,⟨-862,203,-1024⟩⟩,5192425,2875192,10052767,26⟩,
⟨pk2 260 85 [[5943468755,-85265134,-4567608,-285471,-1034,926]],⟨⟨1024,590,395⟩,⟨419,-1024,-92⟩,⟨864,-203,-1024⟩⟩,11494098,7118116,20115447,29⟩,
⟨pk2 260 85 [[5675172404,-53481839,-5430035,-290106,-2634,3142]],⟨⟨1024,589,396⟩,⟨418,-1024,-94⟩,⟨866,-203,-1024⟩⟩,21744727,14023810,36593248,27⟩]
set_option maxRecDepth 100000 in
def dtD_1 : List SF := [
⟨pk2 260 85 [[5559640509,-24400418,-6290766,-307283,-2262,1545]],⟨⟨1024,589,396⟩,⟨418,-1024,-94⟩,⟨866,-203,-1024⟩⟩,40056133,27302457,64645274,28⟩,
⟨pk2 260 85 [[5404086354,3370625,-6958892,-333997,-4923,2172]],⟨⟨1024,591,399⟩,⟨419,-1024,-101⟩,⟨867,-203,-1024⟩⟩,72160958,50502911,113844655,27⟩,
⟨pk2 260 85 [[5245256675,28307339,-7454380,-365509,-5681,2849]],⟨⟨1024,612,403⟩,⟨441,-1024,-120⟩,⟨868,-202,-1024⟩⟩,124671838,93120820,194018984,27⟩,
⟨pk2 260 85 [[5222803567,51097913,-7998914,-405426,-7072,922]],⟨⟨1024,616,404⟩,⟨445,-1024,-122⟩,⟨868,-202,-1024⟩⟩,211020429,161328387,324330018,27⟩]
set_option maxRecDepth 100000 in
def dtD_2 : List SF := [
⟨pk2 260 85 [[5149770770,70097890,-8341789,-445734,-8083,2919]],⟨⟨-1024,-621,404⟩,⟨-450,1024,-125⟩,⟨-868,202,-1024⟩⟩,355946088,275243256,540756220,26⟩,
⟨pk2 260 85 [[5219205220,87189807,-8811351,-490738,-8422,2440]],⟨⟨-1024,-631,405⟩,⟨-460,1024,-131⟩,⟨-869,201,-1024⟩⟩,589017566,472382493,884667915,26⟩,
⟨pk2 260 85 [[5244299888,99127594,-9121009,-524876,-8204,3460]],⟨⟨-1024,-631,405⟩,⟨-460,1024,-131⟩,⟨-869,201,-1024⟩⟩,951966970,767332196,1421801380,25⟩,
⟨pk2 260 85 [[5390892066,108082620,-9568271,-554144,-7391,1230]],⟨⟨-1024,-865,387⟩,⟨-692,1024,-232⟩,⟨-898,197,-1024⟩⟩,1663349553,1594132063,2698385174,24⟩]
set_option maxRecDepth 100000 in
def dtD_3 : List SF := [
⟨pk2 260 85 [[5645457233,113087348,-10139918,-581641,-4854,3236]],⟨⟨-1024,-953,372⟩,⟨-772,1024,-262⟩,⟨-908,203,-1024⟩⟩,2777401253,2749053788,4558988162,23⟩,
⟨pk2 260 85 [[5891759889,110453488,-10613073,-581745,-1608,4096]],⟨⟨-1024,-1024,351⟩,⟨-852,1002,-292⟩,⟨-914,213,-1024⟩⟩,4439179856,4580045111,7543476761,22⟩,
⟨pk2 260 85 [[6287562234,101494834,-11232972,-564526,1341,4520]],⟨⟨-1024,-1024,349⟩,⟨-859,994,-295⟩,⟨-914,213,-1024⟩⟩,7452879767,7357329538,12087228136,21⟩,
⟨pk2 260 85 [[6851149998,83347890,-11950139,-514940,3897,4368]],⟨⟨-1024,-1024,322⟩,⟨-929,913,-324⟩,⟨-913,220,-1024⟩⟩,13787866108,14797054893,22334322807,21⟩]
set_option maxRecDepth 100000 in
def dtD_4 : List SF := [
⟨pk2 260 85 [[7415918418,50808009,-12349664,-410004,14359,6505]],⟨⟨-1024,-1024,313⟩,⟨-944,894,-332⟩,⟨-911,224,-1024⟩⟩,23993599504,25163295442,35794404236,19⟩,
⟨pk2 260 85 [[8178587043,2432323,-12535248,-241941,17854,4771]],⟨⟨-1024,-1024,322⟩,⟨-928,913,-324⟩,⟨-913,220,-1024⟩⟩,39710239224,41160571386,59806021902,20⟩,
⟨pk2 260 85 [[9022836832,-66343052,-11997095,11693,19260,2318]],⟨⟨-1024,-1024,327⟩,⟨-918,926,-319⟩,⟨-914,217,-1024⟩⟩,74653579864,76037290129,107957886609,23⟩,
⟨pk2 260 85 [[10289896541,-164304300,-10619472,350043,14953,5437]],⟨⟨-1024,-1024,293⟩,⟨-843,864,-279⟩,⟨-977,328,-1024⟩⟩,197940390559,178807037395,236253899430,21⟩]
set_option maxRecDepth 100000 in
def dtD_5 : List SF := [
⟨pk2 260 85 [[11524373459,-290648254,-7166425,763095,-1175,4322]],⟨⟨1024,1024,326⟩,⟨760,-951,-213⟩,⟨1000,-326,-1024⟩⟩,423323490214,317633166108,438066616373,21⟩,
⟨pk2 260 85 [[13247142871,-457896568,-1343084,1213340,-30070,5469]],⟨⟨-1024,-962,353⟩,⟨-671,1024,-144⟩,⟨-1004,296,-1024⟩⟩,1018868331295,635988756597,837700534245,23⟩,
⟨pk2 260 85 [[15351410950,-662833107,7374240,1616887,-65668,4915]],⟨⟨1024,935,357⟩,⟨655,-1024,-133⟩,⟨1003,-286,-1024⟩⟩,2180854741760,1133619773052,1558602703564,23⟩,
⟨pk2 260 85 [[15388427622,-756642373,14533367,1639681,-81258,4762]],⟨⟨1024,935,357⟩,⟨655,-1024,-133⟩,⟨1003,-286,-1024⟩⟩,3340237005040,1652996935830,2267521083879,23⟩]
set_option maxRecDepth 100000 in
def dtD_6 : List SF := [
⟨pk2 260 85 [[13366762647,-683408546,14806902,1370744,-65769,3125]],⟨⟨1024,927,358⟩,⟨650,-1024,-130⟩,⟨1002,-283,-1024⟩⟩,4839655306280,2416070521787,3295588458434,23⟩,
⟨pk2 260 85 [[11497851726,-569553731,11316089,1118353,-42739,1076]],⟨⟨-372,-1024,423⟩,⟨73,-498,-1024⟩,⟨1024,-337,227⟩⟩,10837187917960,9428867880670,3964863497544,23⟩,
⟨pk2 260 85 [[10011175856,-454546152,6827405,882622,-19451,45]],⟨⟨-373,-1024,415⟩,⟨68,-488,-1024⟩,⟨1024,-341,219⟩⟩,15639751900096,13673135530566,5904550208662,24⟩,
⟨pk2 260 85 [[8773949409,-346103909,2603260,624073,616,3443]],⟨⟨-374,-1024,409⟩,⟨65,-481,-1024⟩,⟨1024,-343,214⟩⟩,22883292207718,20587741688617,8821052519219,24⟩]
set_option maxRecDepth 100000 in
def dtD_7 : List SF := [
⟨pk2 260 85 [[8037437158,-257004393,-876311,363553,2055,-2727,5879,111,-29,-5],[187616,57810,3824,580,-9,-7,-1]],⟨⟨-377,422,1024⟩,⟨36,-1024,489⟩,⟨1024,192,360⟩⟩,34212043062864,13792756935510,30370401534209,26⟩]
set_option maxRecDepth 100000 in
def cfgE : Cfg := ⟨260,85,8,236,100,34,20,32,3,20,1⟩
set_option maxRecDepth 100000 in
def bxE : Bx := ⟨262403674247667761223512883200,22183885503901780805823758336,12676506002282295051943936⟩
set_option maxRecDepth 100000 in
def ggE : Crv := ⟨261769848947129371409069211910,42,[1054718720660262755883894702080,17522633792710895122597806080,-6249349699995211887804416,-584560999863951221063680,282039546896925404954624,-58092813838902691364864,10824317792975123906560,-2139687393650613420032,396564175944381825024]⟩
set_option maxRecDepth 100000 in
def stE_0 : St := ⟨pk2 260 85 [[1267650600228229401496703205376]],pk2 260 85 [[262403674247667761223512883200,22183885503901780805823758336]],pk2 260 85 [[1055086693208833777157776634891,12878942359371414148737136683,-3395549725170846015386210,-222802862564943686401225,80551809405993341647024,-12172829510508181101934,1657754120436714338826,-240228324196590759451,33776309213461699763],[12676506002282295051943936]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsE_0 : Sf := ⟨stE_0, idF⟩
set_option maxRecDepth 100000 in
def fsE_1 : Sf := ⟨⟨(2 : ℤ) ^ 22 * pk2 260 85 [[419589747522949724228496,-12708248510031258372359,826833821962408450384,-65641744357462858994,4591590037939621787,-274865758103901762,17931540986537366,-1257753805242366,86951185977545,-5633643068717,378462898128,-25613950631,1706394638,-113911999,7678012,-515956,34560,-2315,155,-10,1],[1869265754979367066,-105148719729696311,8349282565482138,-737576322227512,54521769657472,-3900889370088,301961064055,-22694547581,1658452936,-119077936,8627531,-623077,44590,-3182,227,-16,1],[3647924028866,-335446479503,34596202101,-3622432889,331674915,-28745517,2473413,-204926,16467,-1300,102,-8,1],[4402731,-721367,100504,-12653,1406,-142,14,-1]],(2 : ℤ) ^ 22 * pk2 260 85 [[80873911255378988835150,5066940199538221424728,-17340059001771981345,-125669430933335138,-137921311910208750,16965151867981219,-811831513795114,50765123092996,-3955052316872,283799130263,-18082085635,1280002825,-93542744,6369582,-427878,29769,-2047,139,-10,1],[156497312206844459,-1193650019438371,148120541321170,-16526849134854,-578715616456,93898460338,-4509252489,510118609,-46048933,3568537,-276993,22019,-1700,128,-10,1],[368762395046,-19828269783,1787169325,-175318966,9259658,-416162,25082,-406,-80,12,-1],[702160,-76060,8499,-939,80,-6]],(2 : ℤ) ^ 22 * pk2 260 85 [[339975601967844540311303,-5896521211798791477684,582094855657256999567,-46517089442802840360,3198137310420113856,-188315338780470974,12360421809053283,-869540422024959,60361954859220,-3725524040778,256125075648,-17543254079,1185298689,-78760931,5234778,-350121,23462,-1577,106,-7],[2005101441319590372,-34769073659565934,4662323744854587,-474740351801098,43023254249314,-3109874413001,213066328016,-15357966605,1113587053,-82634721,6031192,-433620,30928,-2197,156,-11,1],[189812216890,-233063691928,27851866159,-2936178668,267959955,-21757003,1756288,-142078,11394,-909,71,-6],[4975298,-798179,94490,-10690,1067,-101,10,-1]],57267395,32866756,56784119⟩,⟨⟨-1024,-490,378⟩,⟨-322,1024,-31⟩,⟨-867,198,-1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_2 : Sf := ⟨⟨(2 : ℤ) ^ 25 * pk2 260 85 [[73910962707395377114440,-4705412464612371548178,382376239124764146830,-34227116262170910186,2846422265721203247,-196333421769141740,13066198416137485,-896077801151921,56013656643235,-2946416667414,128859392634,-3279773191,-259461297,56724540,-6587988,633749,-55767,4582,-354,26,-2],[538283949994779318,-56414448870327904,6192874492345871,-674982795587884,67586078032825,-6047277225969,521817365282,-43546033707,3450267347,-258023221,18422163,-1245514,76900,-4110,162,0,-1],[2017547712977,-369145422796,54323613404,-7198066777,866854201,-94761255,9725184,-952002,88921,-7937,680,-56,4],[6387332,-1865145,351920,-55803,7892,-1012,121,-13,1]],(2 : ℤ) ^ 25 * pk2 260 85 [[15326213078809088733647,353025897681481872596,8314173226771217953,-1248636204690827961,36378623869569305,7875860124910863,-639617048768800,51209564124607,-5881893614295,535970594956,-38714074250,2855954400,-214331266,14102821,-806126,42500,-1725,-2,10,-1],[100728308003435709,-5393394066609445,546013893907472,-58369258678993,4394267726860,-215833395089,14113227844,-465451637,-41425653,9291096,-1105549,116912,-11295,988,-81,6],[572995238434,-70150421265,8737820860,-1059080862,109509005,-9660532,836643,-66062,4537,-260,10],[2805402,-558289,87692,-12437,1558,-173,18,-2]],(2 : ℤ) ^ 25 * pk2 260 85 [[59833047735049193716835,-3054170501059844404502,274951818433147159941,-24712577319823944138,2024091743014636346,-135113243707878263,8943479331186181,-609735711551332,37028751689316,-1852057529709,75099121531,-1136544678,-271279505,45857439,-4989549,464785,-40025,3228,-245,18,-1],[435871641835913715,-40321354845706800,4615184559027677,-503002306276368,49998699631365,-4379437516057,370841966936,-30783207346,2414382210,-178822084,12573424,-828560,49406,-2482,80,3,-1],[1474902901192,-303532970638,42695093744,-5557084804,656749543,-70583495,7203886,-699876,64707,-5713,484,-39,3],[6674758,-1575707,284847,-44550,6216,-787,93,-10,1]],341096221,647238209,822749877⟩,⟨⟨-229,-1024,-379⟩,⟨1024,-272,33⟩,⟨-118,-370,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_3 : Sf := ⟨⟨(2 : ℤ) ^ 29 * pk2 260 85 [[6389464188647793230065,-626300608371343477936,61274270688472887299,-6092094607693443283,574893439174741516,-48707034018521647,3832321194215325,-285912593922039,19332083356294,-1065176679976,32494304907,2582067809,-692552448,98862620,-11560404,1212441,-118075,10832,-940,77,-6],[61563538898508724,-10176160152504265,1418297128954070,-181343706146320,21528932167812,-2362616322741,243508604434,-23895730327,2232185841,-197316210,16381933,-1257196,85607,-4590,88,24,-5,1],[297148984816,-86791308420,16761787532,-2709143711,394465358,-52808056,6589453,-777449,87401,-9394,967,-95,9,-1],[592928,-382393,108760,-22902,4135,-672,100,-14,2]],(2 : ℤ) ^ 29 * pk2 260 85 [[1646788960624582045340,-46518179781241134731,5735688035695854579,-621738223269668982,47856425724730306,-2160552914676528,52413901009014,7223378995167,-1975960347088,291460844822,-33756255112,3504101786,-338673529,30434053,-2533303,193973,-13240,731,-20,-2,1],[22061943904114668,-2626187782210879,329270314166102,-40370368541075,4349997913516,-411927907091,36485879717,-2928565800,198055798,-9186796,-128442,108646,-18959,2503,-288,30,-3],[220497172990,-46671377117,7740695298,-1148973249,153026049,-18472642,2073757,-217943,21382,-1944,161,-12,1],[1801981,-565116,119920,-21360,3368,-481,64,-8,1]],(2 : ℤ) ^ 29 * pk2 260 85 [[5296159836856377720724,-454400617341929033092,45778388950067896295,-4564637233205289175,425613154348347139,-35225265658687766,2722880990988200,-198381640667660,12776422865953,-626315794168,8546278291,3309492522,-631912104,82575056,-9218925,936329,-88780,7938,-670,53,-4],[53290884739490329,-8294212116347979,1143565040383832,-145323591939821,17049765905093,-1841116856817,187147485473,-18087472525,1657047917,-142900138,11480229,-838602,52159,-2162,-61,30,-5,1],[305034044559,-82201002378,15193623839,-2408928866,344174832,-45180833,5536998,-641481,70742,-7448,750,-72,7,-1],[1287713,-518853,129407,-25512,4387,-683,98,-13,2]],5860810885,3266268148,5619964739⟩,⟨⟨-391,257,1024⟩,⟨45,-1024,310⟩,⟨1024,143,378⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_4 : Sf := ⟨⟨(2 : ℤ) ^ 32 * pk2 260 85 [[1016911201269642691038,-131184236588623631713,14770131153558045270,-1586626608983807680,162910087853804147,-15521325500818684,1367438031635997,-112130686839405,8367942006993,-520971271693,18748656452,1463813513,-467790965,76810808,-10389698,1271520,-145746,15892,-1659,166,-16,1],[9050556668793453,-1970382491889069,322879612253455,-45781925485252,6033356465325,-753001676968,89478786012,-10244420914,1139227072,-123255287,12945580,-1314410,127999,-11779,995,-72,4],[-26083570131,4154106849,-474854876,54011559,-3528316,-656315,311591,-78114,15657,-2753,440,-65,9,-1],[-1513769,582222,-145653,29801,-5333,858,-126,17,-2]],(2 : ℤ) ^ 32 * pk2 260 85 [[383697946517055514597,-32873192524910656866,3617271327977054625,-406051363061787204,39527924813546486,-3045342448984659,178033319288279,-3074232973535,-1370463961342,312085012834,-47319066570,6048198165,-696265428,73868234,-7263156,658310,-53844,3742,-176,-4,3,-1],[7968061720397098,-1523518857337829,237202190866734,-33510376150843,4286978540550,-495433064326,52378108688,-5047880668,430568587,-29790137,1108807,120576,-38219,6559,-921,115,-13,1],[100752426967,-30766524877,6423063677,-1125907541,175785111,-25011204,3293922,-405747,46969,-5106,518,-48,4],[750108,-337978,92160,-19803,3687,-620,96,-14,2]],(2 : ℤ) ^ 32 * pk2 260 85 [[897764406897727521412,-105831496845426722871,11984806298722800346,-1294491570987806131,131787133618741239,-12225198615171985,1037376534472366,-79973352115702,5260321268133,-227606749315,-7667188853,3680569974,-632818309,86100107,-10443160,1176320,-125298,12724,-1234,114,-10,1],[10042252460915038,-2066312170814093,332337802624574,-47030775332306,6131551157341,-746563270105,85750160251,-9388252958,985149240,-99067386,9505287,-861693,72219,-5308,288,1,-3,1],[29619952744,-11278396443,2592677116,-472308990,76780629,-11679883,1688754,-234894,31695,-4164,533,-66,8,-1],[-668917,241374,-57567,11434,-1993,310,-44,6,-1]],52786035404,33916626916,55264526155⟩,⟨⟨-397,249,1024⟩,⟨54,-1024,304⟩,⟨1024,150,381⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_5 : Sf := ⟨⟨(2 : ℤ) ^ 36 * pk2 260 85 [[63764467635334489908,-9014312792152914656,1047476500711338195,-109988089028456406,11204358235549046,-1123714385656814,112345377937918,-11440815601958,1198228244382,-128108624909,13786172092,-1472382910,154276317,-15709931,1542029,-144629,12798,-1044,74,-4],[-116396843808219,56089064481518,-13430282421470,2585233096788,-405662153903,54497352606,-6441716081,671933321,-60285447,4208867,-121598,-28966,8013,-1400,207,-28,4],[-18180115946,6316164443,-1447535133,270344814,-44153344,6543233,-900737,117245,-14638,1774,-211,25,-3],[-95442,37386,-8543,1374,-161,12]],(2 : ℤ) ^ 36 * pk2 260 85 [[42911002905854050568,-5911270480622898037,730988004683098311,-86700129840239733,9386213141307538,-911414482183537,80269716343448,-6292244713642,404839057391,-14504080965,-1304647911,404851574,-66626458,9073123,-1124231,131604,-14832,1626,-174,18,-2],[926262400865926,-222270580507745,38519063907232,-5733393350373,771881707831,-96204494989,11306149881,-1272652373,138895715,-14834763,1561307,-162565,16748,-1700,169,-16,1],[4585675316,-1500630628,301272252,-45780516,5890481,-683760,76754,-9251,1307,-212,36,-6,1],[-158034,72597,-21142,4924,-986,176,-29,4,-1]],(2 : ℤ) ^ 36 * pk2 260 85 [[65509316940945342688,-8957238354435592817,1065934532759956260,-116600000993203159,12112630333581137,-1199189135019475,114781170732337,-10800818122773,1010979627680,-94458886034,8806345949,-814594491,73915480,-6457340,526630,-37649,1929,24,-27,5,-1],[383430998634198,-68433141860423,9155583374180,-960799827287,89540001608,-8400359276,948608292,-139975136,23565101,-3934221,617854,-90659,12516,-1641,206,-25,3],[-9330413040,3346696859,-790250750,152272050,-25539533,3862539,-538802,70469,-8751,1042,-120,13,-1],[-116189,49525,-12944,2618,-450,69,-10,1]],656435700526,511394709712,715293612307⟩,⟨⟨-422,242,1024⟩,⟨106,-1024,320⟩,⟨1024,206,389⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_6 : Sf := ⟨⟨(2 : ℤ) ^ 40 * pk2 260 85 [[2574874242022525184,-274033078091939332,23317879358130238,-1382515491968380,82536443508897,-10833453573031,2050754865435,-344114294383,48769068939,-6039715434,678418288,-71904846,7518769,-807959,91005,-10644,1260,-148,17,-2],[-54553832625957,14483721350109,-2464251010942,338719559131,-39658863255,4194469376,-429737657,46603977,-5658239,746346,-99682,12831,-1564,181,-20,2],[-153587366,-54165310,30330476,-8307297,1633821,-258465,34821,-4145,452,-47,5,-1],[21439,-8573,2013,-347,46,-5]],(2 : ℤ) ^ 40 * pk2 260 85 [[3651817853369362773,-589608696578010624,73097298384510684,-8170891650654213,838265062924413,-79021497366348,7085996183028,-638939795764,61015062780,-6253628273,669127752,-71497520,7355142,-711782,63887,-5255,388,-24,1],[35397676948478,-6301636364506,659246188609,-29680170248,-3492479769,1011660989,-136910862,11488626,-241187,-125648,30882,-4965,671,-83,10,-1],[-877313675,327914666,-76018899,13811571,-2109512,282651,-34434,3973,-456,55,-7,1],[-5739,1005,131,-114,35,-8,1]],(2 : ℤ) ^ 40 * pk2 260 85 [[3708830902593467702,-484778997602758677,53591984870146007,-5288943509747435,514006507235796,-51490637190304,5395580313074,-586320197142,64220158631,-6896202889,716452848,-72130267,7138293,-709322,72176,-7583,817,-89,10,-1],[-11924380046272,4863231590236,-984247586767,153336012375,-19507897650,2157985211,-220271005,22503863,-2509890,312260,-40954,5292,-649,75,-8,1],[-342319346,61257930,-3303830,-1140348,403006,-78704,11624,-1407,144,-13,1],[11946,-5182,1330,-257,40,-5,1]],8178430005948,9696459478304,7384811224767⟩,⟨⟨-373,-1024,75⟩,⟨483,-211,-1024⟩,⟨1024,-273,510⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_7 : Sf := ⟨⟨(2 : ℤ) ^ 44 * pk2 260 85 [[63078011174167241,-1214833595765016,-80406342644205,25392909071680,-415524690165,-455310508050,76172062133,-6772707568,323968395,-4737300,1359086,-584659,112231,-14351,1407,-120,11,-1],[-1814030146074,226500012409,-15981459379,222712364,52420603,9362419,-4174713,725234,-82952,6996,-523,58,-10,2],[31533463,-8344272,1183427,-116381,7663,-547,122,-30,5,-1],[-263,153,-36,6,-1]],(2 : ℤ) ^ 44 * pk2 260 85 [[205337402425733714,-30487589512004899,3167954378643734,-278349507485387,24077458931383,-2416474694728,287039026573,-36274339123,4386662786,-484846741,49441498,-4890282,502109,-55397,6378,-726,79,-8,1],[-731546180732,313041250875,-61289403655,8874687484,-998687906,93632839,-8724671,1011326,-144238,20475,-2577,284,-29,3],[-20272855,2293071,152356,-101858,20336,-2562,228,-15,1],[526,-165,28,-3]],(2 : ℤ) ^ 44 * pk2 260 85 [[175860349128195480,-21221599736133426,2349200061323179,-238365070537418,25585000392393,-2865595769286,305456765972,-30180934604,2786718205,-251759755,23881767,-2456523,263372,-27645,2749,-262,25,-3],[-645036306051,93271802130,-7531537428,171422851,33713855,1965745,-1896291,397232,-53951,5613,-518,54,-7,1],[14460736,-4488611,724069,-86190,7657,-630,85,-16,3],[-16,52,-16,3]],91358911190775,97172187638311,89004244456341⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_8 : Sf := ⟨⟨(2 : ℤ) ^ 47 * pk2 260 85 [[2618609023708527,137653997927821,3506243705808,29308789503,99939316735,-11958100860,687468233,-21972087,1771461,-605387,94386,-9305,685,-53,6,-1],[-42229163822,-1133755401,43462813,-15138486,-1274249,340919,-28188,1364,-54,21,-5,1],[788906,-30313,1956,-20,44,-12,2],[-11,1]],(2 : ℤ) ^ 47 * pk2 260 85 [[14769231707386914,-1905482041188643,183767183185425,-14676421718753,1475095849669,-177774552201,20691626000,-2224059810,226538854,-23097862,2425398,-260488,28005,-2973,312,-33,3],[-111485092359,19899893195,-2507735134,269675176,-28082725,3432725,-439643,54753,-6369,710,-79,9,-1],[759810,-215706,33579,-4446,495,-60,8,-1],[-1,2]],(2 : ℤ) ^ 47 * pk2 260 85 [[16648418120191913,-2258284022742762,280088818166537,-29409823306793,3159357733131,-322011934666,31305528210,-2995061718,285492745,-27351760,2615644,-247898,23259,-2175,204,-19,2],[10956591950,-7844679283,846976064,-93699101,7662024,-478313,33049,-2557,205,-4,-2],[731581,-58734,5238,-376,44,-9,1],[-7,1]],693329577788850,710267817106471,952029867654747⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_9 : Sf := ⟨⟨(2 : ℤ) ^ 50 * pk2 260 85 [[229823114841158,8803029981868,1367747045101,-87570523567,12869511285,-929036058,77261873,-5341975,32076,53315,-9908,1499,-208,26,-3],[499055586,-246439135,10406242,-3872191,317573,-38125,3611,-346,25,-1],[20752,-1213,400,-42,8,-1]],(2 : ℤ) ^ 50 * pk2 260 85 [[689184637978561,-102747113377809,12867435451744,-1076576674892,111656011926,-13032595135,1580863334,-175675230,18337352,-1917182,205221,-22397,2443,-265,29,-3],[-4234265126,529109252,-83584965,7826944,-963162,121429,-15985,2046,-248,30,-4],[40070,-5247,947,-109,15,-2]],(2 : ℤ) ^ 50 * pk2 260 85 [[1552688442024775,-260048849491469,33933743633242,-3329132439361,352263236678,-36574613693,3632438534,-354642317,35249426,-3548842,355550,-35569,3568,-357,35,-3],[3202654039,-813452022,65486612,-5678775,177616,-3330,-869,157,-5,-2,1],[15187,2809,-366,95,-14,2]],6199647725197815,6037948949113459,9235164437253185⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_10 : Sf := ⟨⟨(2 : ℤ) ^ 55 * pk2 260 85 [[18418589251921,-640745669598,148619742257,-14842727267,1628870582,-162409967,11118807,315341,-114700,20905,-2226,167,-15,2],[179977271,-19466911,1618372,-384491,22578,-301,108,-6,1],[961,66,-21,2,-1]],(2 : ℤ) ^ 55 * pk2 260 85 [[6623164562210,-1467440150891,266794310782,-29698069294,3078847793,-309210794,35030075,-3946090,384502,-33169,2535,-176,10,-1],[12169907,-6701966,907185,-168723,20004,-2693,274,-19],[535,-117,22,-3]],(2 : ℤ) ^ 55 * pk2 260 85 [[25654550911989,-3875792177333,693706173298,-72205031292,5800980842,-440543586,51517799,-8118243,1203840,-146082,16494,-1946,238,-29,3],[28355750,19919028,-5186558,539219,-77132,10191,-1125,127,-13,1],[674,48,-11]],972904608183432070,640800134880158373,376940135644736140⟩,⟨⟨-369,-1024,478⟩,⟨44,-550,-1024⟩,⟨1024,-346,216⟩⟩⟩
set_option maxRecDepth 100000 in
def fsE_11 : Sf := ⟨⟨pk2 260 85 [[1267650600240499025674325687805,-6148618153664495721,-10935695173594687395,-4332604757955380624,-10270156664509991357,-3122479410182964663,7683741513194748637,4869389401901035120,-8842394566628769304,8583812326343581477,9433176271425680551,-546727326628165368,249547929592983044,88131643807616206,15990198631760135,10171716190974151,-225556842438886,-117125151251119,9006329945338,866872633110,-177229116627,6892484829,351299781,-123759844,6287528,1618259,-205239,11385,1322,154,7,7,12],[3422630001178088493,-10805562967050819126,-12067075189416720767,-1146544410928364629,2975382043654571504,-5518531343795639184,-3496275368085350478,-1868613960757239198,-121952203685623641,88262233302545587,-3738454420409341,182374642481016,-8427570023635,-7281452579399,646676886360,-190551640103,5324967243,3733049621,26003224,-70170143,3953453,-150433,6882,-4046,1540,-94,-19,8,7,19,14,22,15],[-20964957071241577994,3784700889222250876,2214980808014134292,-65552110580786,-24112753544645292,-19562475826428645,112241461971432,303795125947913,-16875966494941,-2139788691173,202466730308,5354463392,-952690521,392801772,-51194358,1474198,-161158,13145,1030,-1023,10,-5,13,10,18,17,20,16,19,18,19,22,20],[-82480636270632,-300850265774343,11629921209842,7219101078105,-187962836770,203444626659,-6636788725,-6642740732,174346366,56214707,-584747,-34773,17406,6225,-3021,120,45,6,8,19,15,24,16,17,11,14,20,23,23,24,23,16,14]],pk2 260 85 [[224736823959571616643257176252,-52247108756038423582173045257,10100055818677336938466906509,-1196010161493863236727845406,122435872734978556783031356,-10418955237472702773972976,902938368879477335672078,-80968117527509223595657,7104047112113115743095,-595992640252702076725,49867522515663017576,-4365307456829390993,405740248658986031,-41438896393849331,1530994005950954,1266840831420588,-316362342675085,45398473709441,-2036968399103,-290939199505,59377186297,-3824471434,-215438440,52181045,-3093403,-81887,5908,4658,-979,57,-36,-34,-40],[1800855626194941389713566,-499340763974861465674621,52977178934793141806602,-5242927801371518931144,249789824392276019726,-30391641610159319416,2863687713985042757,-359734165292425313,32341397604568918,-3186438274694254,-863701845082360,386898843480100,-74002721592116,9994872317617,-1131490508242,83591298811,-4074442546,111447478,-35841806,7267665,-745962,-239,4100,-683,136,-91,-26,-37,-32,-32,-30,-32,-31],[7229935704069589216,-145244338640399928,79122393352389580,-4447242983543807,-11565245213565901,-1279646231673270,482536665266425,-81417349387817,5099967194774,198541590966,-67351013541,3562648659,534641370,-99750354,5516044,422634,-109591,21915,-4620,500,-99,-26,-40,-34,-32,-30,-30,-31,-30,-30,-30,-30,-30],[-59000670910197,-22538088199361,13264740719145,-2647323814327,237389647083,5246536410,-2924842019,701273735,-69108332,-592811,963229,-96391,17669,-3064,130,12,-53,-37,-33,-34,-31,-32,-30,-30,-30,-31,-32,-32,-32,-32,-32,-32,-32]],pk2 260 85 [[1055961491915845836544067986553,-39941216062974429385860248805,7880648578059728211445094831,-995341211359577339026392953,107886341227435871913341005,-10006240459057767053079929,925342447107545892808258,-87122747772317961914304,8109822159316962698247,-737295496901721429523,74742886627567312708,-6755514832379201338,757327318638981281,1289898811764632,13967262222920493,8172058132893774,-317188013354644,-55766194046402,3008496932458,1046958112872,-187093550529,12710011935,-529258061,-28833508,3228274,681871,-40907,-9008,3277,-215,12,-20,-17],[1376690403654107258865204,-392730627728114385126510,47668351105609756278414,-5096097502692719632335,353075281003232435748,-41380761213148983716,1533132668107712445,-1608795634635310766,-86831964435054791,60366768738346022,-1748237171306931,-51924253211179,28386454771510,-10617934160271,1150835255980,-194319777167,8415956258,2589250409,-83806899,-28946370,-243074,293241,-36401,1778,617,-79,-31,-16,-18,-12,-15,-5,-12],[-6171295615469893464,772139975801499230,1824130250112359245,-17415952087073646,-20920812554590762,-13353378033452008,2746672689582,229927812505054,-14844112909580,-1252207515844,149390883802,-1661366837,493540598,103017605,-14915523,-894545,63880,-3166,-1280,-295,-52,-15,-15,-17,-9,-9,-8,-8,-7,-3,-4,-2],[-69348397764952,-209635058419607,6983767725931,5506954287470,-223057794690,172904165975,-8251063451,-4299681428,83530412,40131468,302905,-118202,33921,-316,-1587,43,5,-16,-14,-11,-13,-8,-7,-10,-9,-8,-5,0,-3,-1,-1,-4,-8]],7001133031422922289,5006277632649135325,2826313047114335233⟩,⟨⟨-369,-1024,476⟩,⟨44,-548,-1024⟩,⟨1024,-346,215⟩⟩⟩
set_option maxRecDepth 100000 in
def stE_11 : St := fsE_11.out
set_option maxRecDepth 100000 in
def dtE_0 : List SF := [
⟨pk2 260 85 [[4384950599,-158329157,9888685,-708933,23327,-914]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,2886233,710372,2214936,38⟩,
⟨pk2 260 85 [[3999242812,-119845181,6839126,-456509,11977,-717]],⟨⟨-1024,-489,378⟩,⟨-321,1024,-31⟩,⟨-866,198,-1024⟩⟩,7467095,3984496,9194687,24⟩,
⟨pk2 260 85 [[3799107324,-89101134,4465556,-277182,-4575,7279]],⟨⟨-1024,-490,378⟩,⟨-322,1024,-31⟩,⟨-867,198,-1024⟩⟩,15548061,8648398,17358432,24⟩,
⟨pk2 260 85 [[3661446973,-60092673,2368826,-100305,-16189,-3787]],⟨⟨-1024,-490,378⟩,⟨-322,1024,-31⟩,⟨-867,198,-1024⟩⟩,37379210,21433054,37041714,27⟩]
set_option maxRecDepth 100000 in
def dtE_1 : List SF := [
⟨pk2 260 85 [[3350648461,-30089286,482292,14336,-18393,6915]],⟨⟨-1024,-490,378⟩,⟨-322,1024,-31⟩,⟨-867,198,-1024⟩⟩,70136752,42144616,72588664,26⟩,
⟨pk2 260 85 [[3091202557,-4228170,-952152,113420,-22069,682]],⟨⟨-1024,-488,378⟩,⟨-320,1024,-31⟩,⟨-866,199,-1024⟩⟩,123057347,73136789,130878986,25⟩,
⟨pk2 260 85 [[2937931717,19175041,-2083101,168241,-30931,8639]],⟨⟨-229,-1024,-379⟩,⟨1024,-272,33⟩,⟨-118,-370,1024⟩⟩,130113703,259715263,341374248,26⟩,
⟨pk2 260 85 [[2752825385,40561242,-2916468,223498,-20517,-4217]],⟨⟨-229,-1024,-379⟩,⟨1024,-272,33⟩,⟨-118,-370,1024⟩⟩,226078088,429308206,545915705,26⟩]
set_option maxRecDepth 100000 in
def dtE_2 : List SF := [
⟨pk2 260 85 [[2522287432,58193601,-3366289,232542,-26297,-5901]],⟨⟨-253,-1024,-379⟩,⟨1024,-299,35⟩,⟨-129,-369,1024⟩⟩,397299431,702263629,860031430,26⟩,
⟨pk2 260 85 [[2405115028,75877297,-3707301,240485,-18497,-10262]],⟨⟨-386,270,1024⟩,⟨38,-1024,321⟩,⟨1024,140,375⟩⟩,1420085040,707689385,1279943203,28⟩,
⟨pk2 260 85 [[2207677841,88584496,-3689295,183660,-8757,17881]],⟨⟨-388,264,1024⟩,⟨41,-1024,315⟩,⟨1024,141,376⟩⟩,2305428316,1194142901,2110167806,27⟩,
⟨pk2 260 85 [[2104031789,102483693,-3602029,184502,-16404,-2143]],⟨⟨-391,257,1024⟩,⟨45,-1024,310⟩,⟨1024,143,378⟩⟩,3705682318,2062343677,3552675724,29⟩]
set_option maxRecDepth 100000 in
def dtE_3 : List SF := [
⟨pk2 260 85 [[1969333118,112842483,-3308757,157384,-6928,-1770]],⟨⟨-394,252,1024⟩,⟨50,-1024,306⟩,⟨1024,147,379⟩⟩,6275214904,3602810055,6140725914,30⟩,
⟨pk2 260 85 [[1865998161,122708693,-2917506,120123,-7920,-759]],⟨⟨-394,252,1024⟩,⟨49,-1024,306⟩,⟨1024,146,379⟩⟩,10499047259,6230136672,10584721596,30⟩,
⟨pk2 260 85 [[1790124713,132542950,-2441981,94919,-16880,-7532]],⟨⟨-396,250,1024⟩,⟨52,-1024,305⟩,⟨1024,149,380⟩⟩,18433405973,11250335732,18988794498,31⟩,
⟨pk2 260 85 [[1717851658,140889384,-1904353,37943,-122,9946]],⟨⟨-397,249,1024⟩,⟨54,-1024,304⟩,⟨1024,150,381⟩⟩,31841917274,20437263533,33332987638,32⟩]
set_option maxRecDepth 100000 in
def dtE_4 : List SF := [
⟨pk2 260 85 [[1639516728,146587364,-1294214,15441,-869,-1872]],⟨⟨-401,245,1024⟩,⟨62,-1024,304⟩,⟨1024,157,383⟩⟩,58543172171,38076938966,62064997421,33⟩,
⟨pk2 260 85 [[1585952867,152209441,-683204,-9000,-2687,2762]],⟨⟨-405,242,1024⟩,⟨69,-1024,304⟩,⟨1024,165,385⟩⟩,108071263157,76142377301,117117203473,34⟩,
⟨pk2 260 85 [[1557619127,158077849,-92951,-18099,-3928,-18980]],⟨⟨-416,241,1024⟩,⟨91,-1024,312⟩,⟨1024,188,388⟩⟩,198732891138,150588888271,217096842149,35⟩,
⟨pk2 260 85 [[1515084543,160043538,444150,-71530,-1225,8918]],⟨⟨-422,242,1024⟩,⟨106,-1024,320⟩,⟨1024,206,389⟩⟩,377498134613,293870361677,411338574964,35⟩]
set_option maxRecDepth 100000 in
def dtE_5 : List SF := [
⟨pk2 260 85 [[1484885828,160574420,899209,-76515,-6420,-751]],⟨⟨-430,247,1024⟩,⟨126,-1024,334⟩,⟨1024,229,389⟩⟩,719258395858,596037597045,785712705941,34⟩,
⟨pk2 260 85 [[1479091487,161106841,1260092,-91326,-10833,-1954]],⟨⟨-435,253,1024⟩,⟨142,-1024,347⟩,⟨1024,249,387⟩⟩,1331180146171,1210364621655,1463437149152,32⟩,
⟨pk2 260 85 [[1506918221,162782973,1531646,-105549,-10900,-4047]],⟨⟨-381,-1024,55⟩,⟨472,-195,-1024⟩,⟨1024,-291,493⟩⟩,2903205420526,3523917463645,2728366023824,30⟩,
⟨pk2 260 85 [[1587754494,167651641,1743624,-136517,-18700,8607]],⟨⟨-373,-1024,75⟩,⟨483,-211,-1024⟩,⟨1024,-273,510⟩⟩,5333242025192,6324326300275,4815171637153,27⟩]
set_option maxRecDepth 100000 in
def dtE_6 : List SF := [
⟨pk2 260 85 [[1697336861,172957299,1824421,-141147,-14563,-5375]],⟨⟨-369,-1024,84⟩,⟨487,-219,-1024⟩,⟨1024,-265,518⟩⟩,9174431540647,10992351052869,8615660842157,26⟩,
⟨pk2 260 85 [[1827413690,178050527,1751247,-160743,-29294,2419]],⟨⟨-374,-1024,73⟩,⟨482,-210,-1024⟩,⟨1024,-275,509⟩⟩,15402368846184,18735709878428,15668267319058,25⟩,
⟨pk2 260 85 [[2033463524,188570782,1480117,-191068,-36416,13191]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,42438831088912,42459899614700,43415179985566,23⟩,
⟨pk2 260 85 [[2297575847,202929864,913877,-206292,-47464,10176]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,67577853322791,71885185432115,65831989354455,19⟩]
set_option maxRecDepth 100000 in
def dtE_7 : List SF := [
⟨pk2 260 85 [[2672539742,226304007,-50351,-203978,-62911,-14984]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,113209589324833,130191860374477,101086383378393,18⟩,
⟨pk2 260 85 [[3081468859,253348343,-1524338,-304346,-62175,10230]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,192734309717614,204073036507764,183237312742905,18⟩,
⟨pk2 260 85 [[3642593321,295692839,-3548289,-438285,-87366,6546]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,321656946143559,339340158223841,380121250215090,19⟩,
⟨pk2 260 85 [[4322517250,352961609,-6173230,-673132,-105433,-3968]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,512980340652064,525432795585943,704931580847000,19⟩]
set_option maxRecDepth 100000 in
def dtE_8 : List SF := [
⟨pk2 260 85 [[5108845051,427242349,-9274716,-1110298,-122350,12200]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,806260827328537,811394222507656,1285380133185922,19⟩,
⟨pk2 260 85 [[6288608884,546941130,-13295333,-1846582,-153477,10861]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,1279626113597431,1220082404698252,2198010975708491,22⟩,
⟨pk2 260 85 [[7626168595,697227652,-17729664,-2996135,-216145,17775]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,2038808181218131,2001961767577126,3340813158914978,27⟩,
⟨pk2 260 85 [[9409271966,907223330,-23655240,-4828860,-302542,12991]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,3567883219229994,3474560513733069,5316489176838175,35⟩]
set_option maxRecDepth 100000 in
def dtE_9 : List SF := [
⟨pk2 260 85 [[12012207964,1212329375,-34718681,-8034984,-414918,44410]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,7224635085457788,6667663021638392,9845396259815030,53⟩,
⟨pk2 260 85 [[14797100504,1515387520,-57913233,-12508200,-369274,99449]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,19975728709207037,16725180038466636,23003992303848624,68⟩,
⟨pk2 260 85 [[16424909036,1585555668,-98230877,-15090532,257550,165037]],⟨⟨-351,-1024,5⟩,⟨109,-43,-1024⟩,⟨1024,-347,111⟩⟩,136634093081158278,75092739167445647,58391404317778568,56⟩,
⟨pk2 260 85 [[16443129266,1331138755,-136940574,-10955827,1202385,108828]],⟨⟨-369,-1024,478⟩,⟨44,-550,-1024⟩,⟨1024,-346,216⟩⟩,517998104791143630,341102490205898923,200568710418199769,40⟩]
set_option maxRecDepth 100000 in
def dtE_10 : List SF := [
⟨pk2 260 85 [[16443129532,961114092,-152919718,-2125798,1407700,-45221]],⟨⟨-369,-1024,478⟩,⟨44,-550,-1024⟩,⟨1024,-346,216⟩⟩,973721589262613989,659506557535196546,377230574241440063,44⟩,
⟨pk2 260 85 [[13790048661,481570929,-112721177,4471835,564208,-91963]],⟨⟨-368,-1024,490⟩,⟨45,-564,-1024⟩,⟨1024,-343,222⟩⟩,1951595088776042995,1379932035890344843,765929086032375383,41⟩,
⟨pk2 260 85 [[10724462782,151676709,-59950719,5047484,-139771,-32984,9351,-1980,-102,8,1],[-634580,-10190,9013,522,-53,-8]],⟨⟨-369,-1024,476⟩,⟨44,-548,-1024⟩,⟨1024,-346,215⟩⟩,3728991116289811793,2666477659264649764,1505370087561572833,40⟩]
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
def runD_0 : runF fd cfgD dtD_0 fsD_0 fsD_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_1 : runF fd cfgD dtD_1 fsD_1 fsD_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_2 : runF fd cfgD dtD_2 fsD_2 fsD_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_3 : runF fd cfgD dtD_3 fsD_3 fsD_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_4 : runF fd cfgD dtD_4 fsD_4 fsD_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_5 : runF fd cfgD dtD_5 fsD_5 fsD_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_6 : runF fd cfgD dtD_6 fsD_6 fsD_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_7 : runF fd cfgD dtD_7 fsD_7 fsD_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_0 : runF fd cfgE dtE_0 fsE_0 fsE_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_1 : runF fd cfgE dtE_1 fsE_1 fsE_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_2 : runF fd cfgE dtE_2 fsE_2 fsE_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_3 : runF fd cfgE dtE_3 fsE_3 fsE_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_4 : runF fd cfgE dtE_4 fsE_4 fsE_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_5 : runF fd cfgE dtE_5 fsE_5 fsE_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_6 : runF fd cfgE dtE_6 fsE_6 fsE_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_7 : runF fd cfgE dtE_7 fsE_7 fsE_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_8 : runF fd cfgE dtE_8 fsE_8 fsE_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_9 : runF fd cfgE dtE_9 fsE_9 fsE_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_10 : runF fd cfgE dtE_10 fsE_10 fsE_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def kA : cfgOk cfgA = true := by decide +kernel
set_option maxRecDepth 100000 in
def iA : iniOk fd cfgA bxA stA_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goA : Goes fd cfgA stA_0 stA_11 :=
  GoesF.goes (((((((((((goesF_of kA (by simp [dtA_0]) runA_0).trans
    (goesF_of kA (by simp [dtA_1]) runA_1)).trans
    (goesF_of kA (by simp [dtA_2]) runA_2)).trans
    (goesF_of kA (by simp [dtA_3]) runA_3)).trans
    (goesF_of kA (by simp [dtA_4]) runA_4)).trans
    (goesF_of kA (by simp [dtA_5]) runA_5)).trans
    (goesF_of kA (by simp [dtA_6]) runA_6)).trans
    (goesF_of kA (by simp [dtA_7]) runA_7)).trans
    (goesF_of kA (by simp [dtA_8]) runA_8)).trans
    (goesF_of kA (by simp [dtA_9]) runA_9)).trans
    (goesF_of kA (by simp [dtA_10]) runA_10))
set_option maxRecDepth 100000 in
theorem okA : RunOk fd cfgA bxA stA_0 stA_11 := ⟨kA, iA, by decide +kernel, goA⟩
set_option maxRecDepth 100000 in
def kB : cfgOk cfgB = true := by decide +kernel
set_option maxRecDepth 100000 in
def iB : iniOk fd cfgB bxB stB_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goB : Goes fd cfgB stB_0 stB_12 :=
  GoesF.goes ((((((((((((goesF_of kB (by simp [dtB_0]) runB_0).trans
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
    (goesF_of kB (by simp [dtB_11]) runB_11))
set_option maxRecDepth 100000 in
theorem okB : RunOk fd cfgB bxB stB_0 stB_12 := ⟨kB, iB, by decide +kernel, goB⟩
set_option maxRecDepth 100000 in
def kD : cfgOk cfgD = true := by decide +kernel
set_option maxRecDepth 100000 in
def iD : iniOk fd cfgD bxD stD_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goD : Goes fd cfgD stD_0 stD_8 :=
  GoesF.goes ((((((((goesF_of kD (by simp [dtD_0]) runD_0).trans
    (goesF_of kD (by simp [dtD_1]) runD_1)).trans
    (goesF_of kD (by simp [dtD_2]) runD_2)).trans
    (goesF_of kD (by simp [dtD_3]) runD_3)).trans
    (goesF_of kD (by simp [dtD_4]) runD_4)).trans
    (goesF_of kD (by simp [dtD_5]) runD_5)).trans
    (goesF_of kD (by simp [dtD_6]) runD_6)).trans
    (goesF_of kD (by simp [dtD_7]) runD_7))
set_option maxRecDepth 100000 in
theorem okD : RunOk fd cfgD bxD stD_0 stD_8 := ⟨kD, iD, by decide +kernel, goD⟩
set_option maxRecDepth 100000 in
def kE : cfgOk cfgE = true := by decide +kernel
set_option maxRecDepth 100000 in
def iE : iniOk fd cfgE bxE stE_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goE : Goes fd cfgE stE_0 stE_11 :=
  GoesF.goes (((((((((((goesF_of kE (by simp [dtE_0]) runE_0).trans
    (goesF_of kE (by simp [dtE_1]) runE_1)).trans
    (goesF_of kE (by simp [dtE_2]) runE_2)).trans
    (goesF_of kE (by simp [dtE_3]) runE_3)).trans
    (goesF_of kE (by simp [dtE_4]) runE_4)).trans
    (goesF_of kE (by simp [dtE_5]) runE_5)).trans
    (goesF_of kE (by simp [dtE_6]) runE_6)).trans
    (goesF_of kE (by simp [dtE_7]) runE_7)).trans
    (goesF_of kE (by simp [dtE_8]) runE_8)).trans
    (goesF_of kE (by simp [dtE_9]) runE_9)).trans
    (goesF_of kE (by simp [dtE_10]) runE_10))
set_option maxRecDepth 100000 in
theorem okE : RunOk fd cfgE bxE stE_0 stE_11 := ⟨kE, iE, by decide +kernel, goE⟩
set_option maxRecDepth 100000 in
def f0 : finOk fd cfgA stA_11 ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m0 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v0 : cov cfgA stA_11 bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar0 : ArOk fd cfgA stA_11 cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f0, m0, v0⟩
set_option maxRecDepth 100000 in
def f1 : finOk fd cfgA stA_11 ggA (2 ^ 40) bxB.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m1 : cmpt cfgB bxB stB_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v1 : cov cfgA stA_11 bxB = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar1 : ArOk fd cfgA stA_11 cfgB bxB stB_0 ggA (2 ^ 40) := ⟨rfl, f1, m1, v1⟩
set_option maxRecDepth 100000 in
def f2 : finOk fd cfgB stB_12 ggD (2 ^ 40) bxD.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m2 : cmpt cfgD bxD stD_0 ggD (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v2 : cov cfgB stB_12 bxD = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar2 : ArOk fd cfgB stB_12 cfgD bxD stD_0 ggD (2 ^ 40) := ⟨rfl, f2, m2, v2⟩
set_option maxRecDepth 100000 in
def f3 : finOk fd cfgD stD_8 ggE (2 ^ 40) bxE.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m3 : cmpt cfgE bxE stE_0 ggE (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v3 : cov cfgD stD_8 bxE = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar3 : ArOk fd cfgD stD_8 cfgE bxE stE_0 ggE (2 ^ 40) := ⟨rfl, f3, m3, v3⟩
set_option maxRecDepth 100000 in
def f4 : finOk fd cfgE stE_11 ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m4 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v4 : cov cfgE stE_11 bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar4 : ArOk fd cfgE stE_11 cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f4, m4, v4⟩
set_option maxRecDepth 100000 in
def f5 : finOk fd cfgE stE_11 ggA (2 ^ 40) bxB.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m5 : cmpt cfgB bxB stB_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v5 : cov cfgE stE_11 bxB = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar5 : ArOk fd cfgE stE_11 cfgB bxB stB_0 ggA (2 ^ 40) := ⟨rfl, f5, m5, v5⟩

set_option maxRecDepth 100000 in
theorem fd_ok : FdOk fd := Fd.ok_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem chaotic : OMA.S_chem_chaos_seven_terms_all_factorable.Chaotic (OMA.S_chem_chaos_seven_terms_all_factorable.field (sysP fd)) := by
  obtain ⟨Φ, C⟩ := exists_CF fd_ok
  obtain ⟨h1, h2, h3⟩ := chaos_data C
  exact ⟨_, Φ, h1, h2, h3, ent4_of C okA okB okD okE ar0 ar1 ar2 ar3 ar4 ar5 rfl (by decide +kernel)⟩
end Chem

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_chem_chaos_seven_terms_all_factorable.main) := fun H =>
  H (Chem.sysP Chem.fd) (Chem.sysP_cds (by decide +kernel)) (fun i d hd => Chem.sysP_deg (F := Chem.fd) i d hd)
    (by
      show ∑ i, (Chem.sysP Chem.fd i).support.card ≤ 7
      simp only [Chem.sysP_card (F := Chem.fd) (by decide)]
      decide +kernel)
    (Chem.sysP_fac (F := Chem.fd) (by decide +kernel)) Chem.chaotic

