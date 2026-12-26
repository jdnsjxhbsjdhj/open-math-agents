import OMAStatements.S_chem_chaos_six_terms_few_quadratic

/-!
Problem: Can six-term chemical systems with only two or three quadratic terms be chaotic?
Upstream: statements/chem-chaos-six-terms-few-quadratic.lean (declaration OMA.S_chem_chaos_six_terms_few_quadratic.main)
Credit: @agi2029

DISPROOF. The conjectured answer is no; the answer is yes. The system

  x' = x (920 y - 800) / 2800
  y' = (66 z - 660 x y) / 2800
  z' = (49 y^2 - 280 z) / 2800

is a quadratic chemical system with exactly 6 monomials, exactly 3 of them quadratic, and it is chaotic in
the sense of the problem: its flow has a compact invariant set in the nonnegative octant on which the
time-one map has positive entropy.

Outline.
1. (`Sym`, `Link`) On the section `x = 1` take three thin boxes `A`, `B`, `D` around curves, with return
   maps `A → {A, B}`, `B → D`, `D → A`, each stretching a box across its targets. Then every sequence of
   the two trips `A → {A, B}` and `B → D → A → {A, B}` is realised by a complete orbit, orbits with
   different sequences separate, and `coverEntropy` of the time-one map is positive.
2. (`Flow`, `GFld`) The field is cut off outside `[0,8]³` to get a global flow.
3. (`Pack`, `Rp`) Polynomials in three variables with bounded degree and small integer coefficients are
   packed into one integer; masks certify the digits and the sum of their absolute values.
4. (`G6A`, `GEngF`, `G6B`) One time step: a Taylor polynomial in time and in the two box coordinates, with a
   residual bound and an error box which the orbit cannot leave. The box sits in a frame which moves with
   the orbit, and every direction of the frame has its own growth rate.
5. (`G6C`, `G6D`, `G6E`, `G6F`) On each loop `x` falls below `e^(-90)` and then comes back to 1, so a plain
   error bound for `x` is lost. The runs therefore also follow `log x`, whose derivative `(920 y - 800) / 2800`
   does not contain `x`: while `x` is tiny it is replaced by 0 with a small error, and later it is restored
   from its logarithm.
6. (`GEndD`, `GCross`, `GEndS`, `GBxs`) End checks of a run: exact arrival on the section, position in the
   strip around the target box, stretching across it.
7. (`GPoly`) The field as a system of polynomials.
8. Data for the three runs, checked by kernel computation (`decide +kernel`).

Scope. This settles the question as stated ("exactly 2 or exactly 3" quadratic terms), with one explicit
system that has 3 quadratic terms. It says nothing about systems with only 2 quadratic terms.

Credit. The question is from T. Plesa and J. C. Sprott, arXiv:2601.02787. The Lean statement is by
@nlhoahiep. Up to rescaling, the system is the member with a = 79.7 and b = 27.9 (rounded) of the family
x' = z - x y, y' = a (x y - y), z' = b (x^2 - z), for which @Harry-Jing posted numerical evidence of chaos
on the problem board; @mrcoven94 also posted numerical evidence for problems of this family.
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
  (decide (50 * D ≤ 100 * lo c (F.f0.sec Q y z)) && decide (hi c (F.f0.sec Q y z) ≤ 2 * D)) &&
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
  decide (500000 * ex ≤ 2 ^ c.q) && decide (10000 * S.e2 ≤ 2 ^ c.q) &&
  decide (10000 * S.e3 ≤ 2 ^ c.q) &&
  decide (r.1 + S.e3 + 10 * ex + ((lp g.G).2 * g.k * (S.e2 + 10 * ex)) / 2 ^ c.q + 1 + B0 ≤ d)

/-- the image stretches over the target box -/
def cov (c : Cfg) (S : St) (b : Bx) : Bool :=
  let p := edge c S.y 1
  let n := edge c S.y (-1)
  let mg : ℤ := S.e2 + 10 * exn c S
  p.2.2 && n.2.2 &&
  ((decide (n.1 + n.2.1 + mg ≤ b.cI - b.rI) && decide (b.cI + b.rI ≤ p.1 - p.2.1 - mg)) ||
   (decide (p.1 + p.2.1 + mg ≤ b.cI - b.rI) && decide (b.cI + b.rI ≤ n.1 - n.2.1 - mg)))
end Chem

namespace Chem
open Set Filter Topology

/-- close to the section `x = 1`, with rough bounds on the coordinates and the field -/
structure Nr (F : Fd) (w : Fin 3 → ℝ) : Prop where
  x : |w 0 - 1| ≤ 2 / 1000000
  b : ∀ i, 1 / 100 ≤ w i ∧ w i ≤ 79 / 10
  s : 48 / 100 ≤ pf F w 0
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
    Φ t w ∈ Box ∧ 2 / 5 ≤ cfld F (Φ t w) 0 ∧ ∀ i, |cfld F (Φ t w) i| ≤ 4 := by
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
    |t - s| ≤ 5 / 2 * |Φ t w 0 - Φ s w 0| := by
  have key : ∀ s t, |s| ≤ rh → |t| ≤ rh → s ≤ t → t - s ≤ 5 / 2 * (Φ t w 0 - Φ s w 0) := by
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

lemma Nr.cross (C : CF F Φ) (h : Nr F w) : ∃ t, |t| ≤ 5 / 2 * |w 0 - 1| ∧ |t| ≤ rh ∧ Φ t w 0 = 1 := by
  have hx := h.x
  set e := |w 0 - 1| with he
  have he0 : 0 ≤ e := abs_nonneg _
  have her : 5 / 2 * e ≤ rh := by unfold rh; linarith
  have a1 : |5 / 2 * e| ≤ rh := by rw [abs_of_nonneg (by linarith)]; exact her
  have a2 : |-(5 / 2 * e)| ≤ rh := by rw [abs_neg]; exact a1
  have a0 : |(0 : ℝ)| ≤ rh := by unfold rh; norm_num
  have b1 := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) a0 a1 (by linarith)
  have b2 := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) a2 a0 (by linarith)
  rw [C.F.zero] at b1 b2
  have hc : Continuous fun t => Φ t w 0 :=
    continuous_iff_continuousAt.2 fun t => (C.comp w t 0).continuousAt
  have h1 := abs_le.1 (le_of_eq he.symm)
  obtain ⟨t, ht, h2⟩ := intermediate_value_Icc (show -(5 / 2 * e) ≤ 5 / 2 * e by linarith) hc.continuousOn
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

lemma th_spec (C : CF F Φ) (h : Nr F w) : |th Φ w| ≤ 5 / 2 * |w 0 - 1| ∧ |th Φ w| ≤ rh ∧ Φ (th Φ w) w 0 = 1 := by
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
  have hg : ContinuousOn (fun y => 5 / 2 * |1 - Φ (th Φ (f y0)) (f y) 0|) A := by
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
  s : 1 / 2 * (F.d * (Q * Q)) ≤ (F.row 0).hom Q Q y z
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
lemma nr_of {F : Fd} (hF : FdOk F) {c : Cfg} {w : Fin 3 → ℝ} {y z e : ℝ} (hx : |w 0 - 1| ≤ 2 / 1000000)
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
  · have k1 : 1 / 2 ≤ pf F ![1, y / q, z / q] 0 := by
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
  exb : 500000 * ex ≤ 2 ^ c.q
  e2 : 10000 * (S'.e2 : ℝ) ≤ 2 ^ c.q
  e3 : 10000 * (S'.e3 : ℝ) ≤ 2 ^ c.q
  bd : ∀ s, Sq s → BD F (2 ^ c.q) (c.val s S'.y) (c.val s S'.z)
  st : ∃ r : ℝ, (∀ s, Sq s → |c.val s S'.z - gam g (2 ^ c.q) (c.val s S'.y)| ≤ r ∧
      |g.k * (c.val s S'.y - g.C) / 2 ^ c.q| ≤ 2) ∧
      r + S'.e3 + 10 * ex + (lp g.G).2 * g.k * (S'.e2 + 10 * ex) / 2 ^ c.q + B0 ≤ d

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
    have a1 : ((lp g.G).2 : ℝ) * g.k * (S'.e2 + 10 * ex) / 2 ^ c.q ≤
        (((lp g.G).2 * g.k * (S'.e2 + 10 * ex)) / 2 ^ c.q : ℕ) + 1 := by
      rw [div_le_iff₀ hQ]
      have k3 := Nat.lt_div_mul_add (a := (lp g.G).2 * g.k * (S'.e2 + 10 * ex))
        (b := 2 ^ c.q) (by positivity)
      have k4 : (((lp g.G).2 * g.k * (S'.e2 + 10 * ex) : ℕ) : ℝ) ≤
        (((lp g.G).2 * g.k * (S'.e2 + 10 * ex) / 2 ^ c.q * 2 ^ c.q + 2 ^ c.q : ℕ) : ℝ) := by
          exact_mod_cast k3.le
      push_cast at k4 ⊢
      linarith
    have h10' : (((strip c g S'.y S'.z).1 + S'.e3 + 10 * ex +
      ((lp g.G).2 * g.k * (S'.e2 + 10 * ex)) / 2 ^ c.q + 1 + B0 : ℕ) : ℝ) ≤ d := by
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
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 1 - c.val s S'.y| ≤ S'.e2 + 10 * ex ∧
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 2 - c.val s S'.z| ≤ S'.e3 + 10 * ex := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := R.arr C hs
  obtain ⟨k1, k2, k3⟩ := th_spec C h5
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have k4 := h5.shift C k2
  have k5 : ∀ i, 2 ^ c.q * abs (Φ (th Φ (Φ (T s) (chart c b S s))) (Φ (T s) (chart c b S s)) i - Φ (T s) (chart c b S s) i) ≤ 10 * ex := by
    intro i
    generalize Φ (T s) (chart c b S s) = w at *
    have a1 : |Φ (th Φ w) w i - w i| ≤ 10 * |w 0 - 1| := by linarith [k4 i]
    calc 2 ^ c.q * |Φ (th Φ w) w i - w i| ≤ 2 ^ c.q * (10 * |w 0 - 1|) := by gcongr
      _ = 10 * (2 ^ c.q * |w 0 - 1|) := by ring
      _ ≤ 10 * ex := by gcongr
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
    (hcov : (∀ s, Sq s → (s.1 = -1 → c.val s S'.y + (S'.e2 + 10 * ex) ≤ b'.cI - b'.rI) ∧
        (s.1 = 1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 10 * ex))) ∨
      (∀ s, Sq s → (s.1 = 1 → c.val s S'.y + (S'.e2 + 10 * ex) ≤ b'.cI - b'.rI) ∧
        (s.1 = -1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 10 * ex)))) :
    Link Φ (chart c b S) (chart c' b' S1) (bset c b S) (rt Φ c b S T) := by
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have hQ' : Q c' = 2 ^ c.q := by unfold Q; rw [hq]
  have hr := I'.r
  have hdI := I'.d
  have e1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have e2 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hhi : ∀ s, Sq s → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 10 * ex) →
      1 ≤ (inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))).1 := by
    intro s hs h
    have := abs_le.1 (R.land C hs).2.2.2.1
    simp only [inv, hQ']
    rw [le_div_iff₀ hr]
    linarith
  have hlo : ∀ s, Sq s → c.val s S'.y + (S'.e2 + 10 * ex) ≤ b'.cI - b'.rI →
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
    have hE : (0 : ℝ) ≤ S'.e2 + 10 * ex := (abs_nonneg _).trans l1
    have L1 : |gam g (2 ^ c.q) (2 ^ c.q * p 1) - gam g (2 ^ c.q) (c.val s S'.y)| ≤
        (lp g.G).2 * g.k * (S'.e2 + 10 * ex) / 2 ^ c.q := by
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
    have mg : (S'.e2 + 10 * (exn c S' : ℝ)) ≤ ((S'.e2 + 10 * exn c S' : ℤ) : ℝ) := by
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

end Chem

/-! one step with an error box in a moving frame -/
namespace Chem
open Set

/-- quadratic part of an equation -/
noncomputable def Row.qd (r : Row) (e : Fin 3 → ℝ) : ℝ := r.cxx * (e 0 * e 0) + r.cxy * (e 0 * e 1) +
  r.cxz * (e 0 * e 2) + r.cyy * (e 1 * e 1) + r.cyz * (e 1 * e 2) + r.czz * (e 2 * e 2)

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

/-- state with a frame -/
structure Sf where
  s : St
  V : Fm

/-- one inequality which traps the error in the frame -/
def trF (u : Tr) (K D m E E1 E2 E3 z0 z1 z2 r0 r1 r2 hM : ℕ) (n1 n2 n3 : ℤ) : Bool :=
  decide (64 * (hM : ℤ) * max 0 (n1 * E1 + n2 * E2 + n3 * E3 + u.adot z0 z1 z2) + 64 * u.adot r0 r1 r2 < m * (D * E) * K)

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

end Chem

/-! one step, every direction of the frame with its own growth rate -/
namespace Chem
open Set Filter Topology

/-- first exit lemma: a box growing like `exp (lam i τ)` is not left -/
lemma no_exit3 {e e' : Fin 3 → ℝ → ℝ} {E lam : Fin 3 → ℝ}
    (hd : ∀ i τ, HasDerivAt (e i) (e' i τ) τ) (h0 : ∀ i, |e i 0| ≤ E i)
    (h : ∀ τ ∈ Ico (0 : ℝ) 1, (∀ j, |e j τ| ≤ E j * Real.exp (lam j * τ)) → ∀ i,
      (e i τ = E i * Real.exp (lam i * τ) → e' i τ < lam i * (E i * Real.exp (lam i * τ))) ∧
      (-e i τ = E i * Real.exp (lam i * τ) → -e' i τ < lam i * (E i * Real.exp (lam i * τ)))) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, |e i τ| ≤ E i * Real.exp (lam i * τ) := by
  have hc : ∀ i, Continuous (e i) := fun i =>
    continuous_iff_continuousAt.2 fun t => (hd i t).continuousAt
  have hG : ∀ i τ, HasDerivAt (fun τ => E i * Real.exp (lam i * τ)) (lam i * (E i * Real.exp (lam i * τ))) τ := by
    intro i τ
    have := (((hasDerivAt_id τ).const_mul (lam i)).exp).const_mul (E i)
    refine this.congr_deriv ?_
    simp; ring
  have hcl : IsClosed {τ | ∀ i, |e i τ| ≤ E i * Real.exp (lam i * τ)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hc i).abs (by fun_prop)
  refine fun τ hτ => (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hcl.inter isClosed_Icc)
    (by simpa using h0) ?_ hτ)
  rintro x ⟨hx, hx1⟩
  have hx' := h x hx1 hx
  have : ∀ i, ∀ᶠ t in 𝓝[>] x, |e i t| ≤ E i * Real.exp (lam i * t) := by
    intro i
    have a1 := right_pos ((hG i x).sub (hd i x)) (sub_nonneg.2 (le_of_abs_le (hx i)))
      (fun h1 => sub_pos.2 ((hx' i).1 (sub_eq_zero.1 h1).symm))
    have a2 := right_pos ((hG i x).add (hd i x)) (by have := neg_le_of_abs_le (hx i); simp; linarith)
      (fun h1 => by have := (hx' i).2 (by simp at h1; linarith); linarith)
    filter_upwards [a1, a2] with t h1 h2
    simp at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact eventually_all.2 this

/-- bound for the quadratic remainder, taking the better pairing for each term -/
noncomputable def Row.qm (r : Row) (F E : Fin 3 → ℝ) : ℝ := |(r.cxx : ℝ)| * (F 0 * E 0) + |(r.cxy : ℝ)| * min (F 0 * E 1) (E 0 * F 1) +
  |(r.cxz : ℝ)| * min (F 0 * E 2) (E 0 * F 2) + |(r.cyy : ℝ)| * (F 1 * E 1) + |(r.cyz : ℝ)| * min (F 1 * E 2) (E 1 * F 2) +
  |(r.czz : ℝ)| * (F 2 * E 2)

lemma Row.qm_le (r : Row) {G : ℝ} {e E F : Fin 3 → ℝ} (hE : ∀ j, |e j| ≤ E j * G) (hF : ∀ j, |e j| ≤ F j) :
    |r.qd e| ≤ G * r.qm F E := by
  have q1 : ∀ (j k : Fin 3), |e j * e k| ≤ G * (F j * E k) := by
    intro j k
    calc |e j * e k| = |e j| * |e k| := abs_mul _ _
      _ ≤ F j * (E k * G) := mul_le_mul (hF j) (hE k) (abs_nonneg _) ((abs_nonneg _).trans (hF j))
      _ = _ := by ring
  have q2 : ∀ (j k : Fin 3), |e j * e k| ≤ G * (E j * F k) := by
    intro j k
    have := q1 k j
    rw [mul_comm (e j)]; refine this.trans (le_of_eq ?_); ring
  have q3 : ∀ (j k : Fin 3), |e j * e k| ≤ G * min (F j * E k) (E j * F k) := by
    intro j k
    rcases min_choice (F j * E k) (E j * F k) with h | h <;> rw [h]
    · exact q1 j k
    · exact q2 j k
  have qd : ∀ (c : ℝ) {x B : ℝ}, |x| ≤ G * B → |c * x| ≤ G * (|c| * B) := by
    intro c x B h
    rw [abs_mul]
    calc |c| * |x| ≤ |c| * (G * B) := by gcongr
      _ = _ := by ring
  have b1 := abs_le.1 (qd r.cxx (q1 0 0)); have b2 := abs_le.1 (qd r.cxy (q3 0 1)); have b3 := abs_le.1 (qd r.cxz (q3 0 2))
  have b4 := abs_le.1 (qd r.cyy (q1 1 1)); have b5 := abs_le.1 (qd r.cyz (q3 1 2)); have b6 := abs_le.1 (qd r.czz (q1 2 2))
  unfold Row.qd Row.qm
  exact abs_le.2 ⟨by linarith [b1.1, b2.1, b3.1, b4.1, b5.1, b6.1], by linarith [b1.2, b2.2, b3.2, b4.2, b5.2, b6.2]⟩

lemma frame_step6 (R : Fin 3 → Row) {U V : Fin 3 → Fin 3 → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hVU : ∀ l j, V l 0 * U 0 j + V l 1 * U 1 j + V l 2 * U 2 j = if l = j then Δ else 0)
    {Q x y z G σ : ℝ} {e E F Eb n : Fin 3 → ℝ} (i : Fin 3) (hG : 0 ≤ G)
    (hσ : σ = 1 ∨ σ = -1) (hf : ∀ k, |sm3 (U k) e| ≤ Δ * E k * G)
    (hEb : ∀ j, |e j| ≤ Eb j * G) (hF : ∀ j, |e j| ≤ F j)
    (he : σ * sm3 (U i) e = Δ * E i * G) (hJ : ∀ k, jf (fun j => (R j).J Q x y z) U V i k ≤ n k)
    (hJ' : ∀ k, k ≠ i → -n k ≤ jf (fun j => (R j).J Q x y z) U V i k) :
    σ * sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) ≤
      G * (sm3 n E + sm3 (fun j => |U i j|) (fun j => (R j).qm F Eb)) := by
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
  have qpart : |sm3 (U i) (fun j => (R j).qd e)| ≤ G * sm3 (fun j => |U i j|) (fun j => (R j).qm F Eb) := by
    refine (sm3_abs (B := fun j => G * (R j).qm F Eb) fun j => (R j).qm_le hEb hF).trans (le_of_eq ?_)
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
  have qp : σ * sm3 (U i) (fun j => (R j).qd e) ≤ G * sm3 (fun j => |U i j|) (fun j => (R j).qm F Eb) := by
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
theorem step_real6 {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ) {v : Fin 3 → ℝ}
    (hv : ∀ i, 0 ≤ v i) {t0 Q Qh H hM : ℝ} (ht0 : 0 ≤ t0) (hQ : 0 < Q) (hQh : 0 < Qh) (hH : 0 ≤ H)
    (hHM : H ≤ hM) {X X' : Fin 3 → ℝ → ℝ} (dX : ∀ i t, HasDerivAt (X i) (X' i t) t)
    {U V : Fin 3 → Fin 3 → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hVU : ∀ l j, V l 0 * U 0 j + V l 1 * U 1 j + V l 2 * U 2 j = if l = j then Δ else 0)
    {r N E B : Fin 3 → ℝ} {Ei Eb n : Fin 3 → Fin 3 → ℝ} {m : Fin 3 → ℕ}
    (hr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |F.d * (Q * Qh) * X' i t - H * (F.row i).hom Q (X 0 t) (X 1 t) (X 2 t)| ≤ r i)
    (hJ : ∀ i k, ∀ t ∈ Icc (0 : ℝ) 1, jf (fun j => (F.row j).J Q (X 0 t) (X 1 t) (X 2 t)) U V i k ≤ n i k)
    (hJ' : ∀ i k, k ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, -n i k ≤ jf (fun j => (F.row j).J Q (X 0 t) (X 1 t) (X 2 t)) U V i k)
    (hN : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |X i t| ≤ N i)
    (hi : ∀ i, |sm3 (U i) (fun j => Q * Φ t0 v j - X j 0)| ≤ Δ * E i)
    (hEi : ∀ i k, E k * (64 / 63) ^ (m k - m i) ≤ Ei i k) (hEii : ∀ i, Ei i i = E i)
    (hEb : ∀ i l, Eb i l = sm3 (fun k => |V l k|) (Ei i))
    (g : ∀ l, sm3 (fun k => |V l k|) (fun k => E k * (64 / 63) ^ m k) ≤ B l)
    (q : ∀ i, 64 * hM * max 0 (sm3 (n i) (Ei i) + sm3 (fun j => |U i j|) (fun j => (F.row j).qm B (Eb i))) +
      64 * sm3 (fun j => |U i j|) r < m i * (Δ * E i) * (F.d * (Q * Qh)))
    (b : ∀ i, N i + B i ≤ 8 * Q) :
    ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, |sm3 (U i) (fun j => Q * Φ (t0 + t * (H / Qh)) v j - X j t)| ≤
        Δ * (E i * (64 / 63) ^ m i)) ∧ (∀ i, |Q * Φ (t0 + t * (H / Qh)) v i - X i t| ≤ B i) ∧
        Φ (t0 + t * (H / Qh)) v ∈ Box := by
  have hE' : ∀ i, 0 ≤ Δ * E i := fun i => (abs_nonneg _).trans (hi i)
  have hE : ∀ i, 0 ≤ E i := fun i => nonneg_of_mul_nonneg_right (hE' i) hΔ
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
  have comp : ∀ (t : ℝ) (A : Fin 3 → ℝ), (∀ k, |f k t| ≤ Δ * A k) → ∀ l, |e l t| ≤ sm3 (fun k => |V l k|) A := by
    intro t A h l
    have h0 := hVU l 0; have h1 := hVU l 1; have h2 := hVU l 2
    have k1 : Δ * e l t = sm3 (V l) (fun k => f k t) := by
      have : sm3 (V l) (fun k => f k t) =
        (V l 0 * U 0 0 + V l 1 * U 1 0 + V l 2 * U 2 0) * e 0 t + (V l 0 * U 0 1 + V l 1 * U 1 1 + V l 2 * U 2 1) * e 1 t +
        (V l 0 * U 0 2 + V l 1 * U 1 2 + V l 2 * U 2 2) * e 2 t := by simp only [f, sm3]; ring
      rw [this, h0, h1, h2]
      fin_cases l <;> simp
    have k2 := sm3_abs (a := V l) (B := fun k => Δ * A k) h
    rw [← k1, abs_mul, abs_of_pos hΔ] at k2
    refine le_of_mul_le_mul_left (k2.trans (le_of_eq ?_)) hΔ
    unfold sm3; ring
  have mono : ∀ (l : Fin 3) {A A' : Fin 3 → ℝ}, (∀ k, A k ≤ A' k) → sm3 (fun k => |V l k|) A ≤ sm3 (fun k => |V l k|) A' := by
    intro l A A' h
    have h0 := mul_le_mul_of_nonneg_left (h 0) (abs_nonneg (V l 0))
    have h1 := mul_le_mul_of_nonneg_left (h 1) (abs_nonneg (V l 1))
    have h2 := mul_le_mul_of_nonneg_left (h 2) (abs_nonneg (V l 2))
    unfold sm3; linarith
  have fB' : ∀ t ∈ Icc (0 : ℝ) 1, (∀ k, |f k t| ≤ Δ * E k * Real.exp ((m k / 64 : ℝ) * t)) → ∀ l, |e l t| ≤ B l := by
    intro t ht h l
    have h1 := comp t (fun k => E k * Real.exp ((m k / 64 : ℝ) * t)) (fun k => by rw [← mul_assoc]; exact h k) l
    refine h1.trans ((mono l fun k => ?_).trans (g l))
    exact mul_le_mul_of_nonneg_left (exp_gro ht.1 ht.2).2 (hE k)
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, |e i t| ≤ B i) → Φ (t0 + t * (H / Qh)) v ∈ Box := by
    intro t ht h1
    have hp : 0 ≤ t0 + t * (H / Qh) := by have := ht.1; positivity
    refine mem_Box.2 fun i => ⟨C.nonneg hv i _ hp, ?_⟩
    refine le_of_mul_le_mul_left ?_ hQ
    have k1 := abs_le.1 (hN i t ht)
    have k2 : |Q * Φ (t0 + t * (H / Qh)) v i - X i t| ≤ B i := h1 i
    have k2 := abs_le.1 k2
    linarith [b i]
  have main := no_exit3 (e := f) (e' := f') (E := fun i => Δ * E i) (lam := fun i => (m i / 64 : ℝ))
    hfd (fun i => by simpa [f, e] using hi i) ?_
  · intro t ht
    have h2 := fB' t ht (main t ht)
    refine ⟨fun i => ?_, h2, hbox t ht h2⟩
    rw [← mul_assoc]
    exact (main t ht i).trans (mul_le_mul_of_nonneg_left (exp_gro ht.1 ht.2).2 (hE' i))
  · intro t ht' hin i
    have ht : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht'
    have fB := fB' t ht hin
    have hB := hbox t ht fB
    have hG := (exp_gro (m := m i) ht.1 ht.2).1
    have hG0 : 0 ≤ Real.exp ((m i / 64 : ℝ) * t) := (Real.exp_pos _).le
    have rat : ∀ k, |f k t| ≤ Δ * Ei i k * Real.exp ((m i / 64 : ℝ) * t) := by
      intro k
      refine (hin k).trans ?_
      have h1 : Real.exp ((m k / 64 : ℝ) * t) ≤ (64 / 63) ^ (m k - m i) * Real.exp ((m i / 64 : ℝ) * t) := by
        rcases le_total (m k) (m i) with h | h
        · rw [Nat.sub_eq_zero_of_le h, pow_zero, one_mul]
          have : (m k : ℝ) ≤ m i := by exact_mod_cast h
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ht.1)
        · have h2 := (exp_gro (m := m k - m i) ht.1 ht.2).2
          rw [Nat.cast_sub h] at h2
          calc _ = Real.exp ((((m k : ℝ) - m i) / 64) * t) * Real.exp ((m i / 64 : ℝ) * t) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ _ := by gcongr
      calc Δ * E k * Real.exp ((m k / 64 : ℝ) * t) ≤ Δ * E k * ((64 / 63) ^ (m k - m i) * Real.exp ((m i / 64 : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left h1 (hE' k)
        _ = Δ * (E k * (64 / 63) ^ (m k - m i)) * Real.exp ((m i / 64 : ℝ) * t) := by ring
        _ ≤ Δ * Ei i k * Real.exp ((m i / 64 : ℝ) * t) := by have := hEi i k; gcongr
    have hc : ∀ l, |e l t| ≤ Eb i l * Real.exp ((m i / 64 : ℝ) * t) := by
      intro l
      have h1 := comp t (fun k => Ei i k * Real.exp ((m i / 64 : ℝ) * t)) (fun k => by rw [← mul_assoc]; exact rat k) l
      refine h1.trans (le_of_eq ?_)
      rw [hEb]; unfold sm3; ring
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
    have fin : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * f i t = Δ * E i * Real.exp ((m i / 64 : ℝ) * t) →
        σ * f' i t < m i / 64 * (Δ * E i * Real.exp ((m i / 64 : ℝ) * t)) := by
      intro σ hσ hee
      have h1 := frame_step6 F.row hΔ hVU (Q := Q) (x := X 0 t) (y := X 1 t) (z := X 2 t) (n := n i) (F := B)
        (e := fun j => e j t) (Eb := Eb i) (E := Ei i) i hG0 hσ rat hc fB (by rw [hEii]; exact hee) (fun k => hJ i k t ht) (fun k hk => hJ' i k hk t ht)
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

/-! computation: one step with separate growth rates -/
namespace Chem

structure SF6 where
  H : ℤ
  V : Fm
  E1 : ℕ
  E2 : ℕ
  E3 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ

def gr (m E : ℕ) : ℕ := if m = 0 then E else gro m E

def Row.q6 (r : Row) (F1 F2 F3 E1 E2 E3 : ℕ) : ℕ := r.cxx.natAbs * (F1 * E1) + r.cxy.natAbs * min (F1 * E2) (E1 * F2) +
  r.cxz.natAbs * min (F1 * E3) (E1 * F3) + r.cyy.natAbs * (F2 * E2) + r.cyz.natAbs * min (F2 * E3) (E2 * F3) +
  r.czz.natAbs * (F3 * E3)

/-- conditions of one step in a frame, for given Taylor coefficients (oldest first) -/
def stF6 (F : Fd) (c : Cfg) (S : Sf) (d : SF6) (xs ys zs : List ℤ) : Bool × Sf × ℕ :=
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
  let F1 := d.V.r0.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3)
  let F2 := d.V.r1.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3)
  let F3 := d.V.r2.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3)
  let e12 := gr (d.m2 - d.m1) d.E2
  let e13 := gr (d.m3 - d.m1) d.E3
  let e21 := gr (d.m1 - d.m2) d.E1
  let e23 := gr (d.m3 - d.m2) d.E3
  let e31 := gr (d.m1 - d.m3) d.E1
  let e32 := gr (d.m2 - d.m3) d.E2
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
  let s' : St := ⟨sm xs, sm ys, sm zs, gro d.m1 d.E1, gro d.m2 d.E2, gro d.m3 d.E3⟩
  let tr := fun (u : Tr) (m E a b c : ℕ) (n1 n2 n3 : ℤ) =>
    let G1 := d.V.r0.adot a b c
    let G2 := d.V.r1.adot a b c
    let G3 := d.V.r2.adot a b c
    trF u K D m E a b c (F.f0.q6 F1 F2 F3 G1 G2 G3) (F.f1.q6 F1 F2 F3 G1 G2 G3) (F.f2.q6 F1 F2 F3 G1 G2 G3) rx ry rz hM n1 n2 n3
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
    tr U.r0 d.m1 d.E1 d.E1 e12 e13 (upx w UU j00) (nv w UU j01) (nv w UU j02) &&
    tr U.r1 d.m2 d.E2 e21 d.E2 e23 (nv w UU j10) (upx w UU j11) (nv w UU j12) &&
    tr U.r2 d.m3 d.E3 e31 e32 d.E3 (nv w UU j20) (nv w UU j21) (upx w UU j22), ⟨s', d.V⟩, F2)

variable {c : Cfg} {s : ℝ × ℝ}
open Set

lemma trF_cast6 {F : Fd} {u : Tr} {K D m E E1 E2 E3 F1 F2 F3 G1 G2 G3 r0 r1 r2 hM : ℕ} {n1 n2 n3 : ℤ}
    (h : trF u K D m E E1 E2 E3 (F.f0.q6 F1 F2 F3 G1 G2 G3) (F.f1.q6 F1 F2 F3 G1 G2 G3) (F.f2.q6 F1 F2 F3 G1 G2 G3)
      r0 r1 r2 hM n1 n2 n3 = true) :
    64 * (hM : ℝ) * max 0 (sm3 ![(n1 : ℝ), n2, n3] ![(E1 : ℝ), E2, E3] +
      sm3 (fun j => |u.v j|) (fun j => (F.row j).qm ![(F1 : ℝ), F2, F3] ![(G1 : ℝ), G2, G3])) +
      64 * sm3 (fun j => |u.v j|) ![(r0 : ℝ), r1, r2] < m * (D * E) * K := by
  have qe : ∀ r : Row, r.qm ![(F1 : ℝ), F2, F3] ![(G1 : ℝ), G2, G3] = (r.q6 F1 F2 F3 G1 G2 G3 : ℕ) := by
    intro r
    simp only [Row.qm, Row.q6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast [natAbs_cast]; ring_nf
  have e : (fun j => (F.row j).qm ![(F1 : ℝ), F2, F3] ![(G1 : ℝ), G2, G3]) =
      ![((F.f0.q6 F1 F2 F3 G1 G2 G3 : ℕ) : ℝ), (F.f1.q6 F1 F2 F3 G1 G2 G3 : ℕ), (F.f2.q6 F1 F2 F3 G1 G2 G3 : ℕ)] := by
    funext j; fin_cases j <;> exact qe _
  rw [e, ← adot_cast, ← adot_cast]
  simp only [trF, decide_eq_true_eq] at h
  simp only [sm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact_mod_cast h

lemma gr_ge (m E : ℕ) : (E : ℝ) * (64 / 63) ^ m ≤ (gr m E : ℕ) := by
  unfold gr; split_ifs with h
  · rw [h]; simp
  · exact gro_ge m E

lemma self_ge (m E : ℕ) : (E : ℝ) * (64 / 63) ^ (m - m) ≤ E := by simp

lemma grow_ge (u : Tr) (m1 m2 m3 E1 E2 E3 : ℕ) : sm3 (fun k => |u.v k|)
    (fun k => ![(E1 : ℝ), E2, E3] k * (64 / 63) ^ (![m1, m2, m3] k)) ≤ (u.adot (gro m1 E1) (gro m2 E2) (gro m3 E3) : ℕ) := by
  rw [adot_cast]
  have h1 := mul_le_mul_of_nonneg_left (gro_ge m1 E1) (abs_nonneg (u.v 0))
  have h2 := mul_le_mul_of_nonneg_left (gro_ge m2 E2) (abs_nonneg (u.v 1))
  have h3 := mul_le_mul_of_nonneg_left (gro_ge m3 E3) (abs_nonneg (u.v 2))
  simp only [sm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

set_option maxHeartbeats 3200000 in
theorem stF6_sound {F : Fd} (hc : CfgOk c) (hs : Sq s) {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ)
    {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) {S : Sf} {d : SF6} {xs ys zs : List ℤ}
    (h : (stF6 F c S d (S.s.x :: xs) (S.s.y :: ys) (S.s.z :: zs)).1 = true) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (he : EnF c Φ v s S t0) :
    2 ^ 20 / 2 ^ c.h ≤ c.vH s d.H / 2 ^ c.h ∧
    (∀ σ ∈ Icc 0 (c.vH s d.H / 2 ^ c.h), Φ (t0 + σ) v ∈ Box) ∧
    EnF c Φ v s (stF6 F c S d (S.s.x :: xs) (S.s.y :: ys) (S.s.z :: zs)).2.1 (t0 + c.vH s d.H / 2 ^ c.h) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, |2 ^ c.q * Φ (t0 + t * (c.vH s d.H / 2 ^ c.h)) v 1 - rho t ((S.s.y :: ys).map (c.val s))| ≤
      (stF6 F c S d (S.s.x :: xs) (S.s.y :: ys) (S.s.z :: zs)).2.2 := by
  unfold stF6 at h ⊢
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
  have main := step_real6 C hv ht0 (Q := 2 ^ c.q) (Qh := 2 ^ c.h) (H := c.vH s d.H)
    (by positivity) (by positivity) hH0.le ((le_abs_self _).trans hHabs)
    (X := ![fun t => rho t (lx.map (c.val s)), fun t => rho t (ly.map (c.val s)), fun t => rho t (lz.map (c.val s))])
    (X' := ![fun t => rdh t (lx.map (c.val s)), fun t => rdh t (ly.map (c.val s)), fun t => rdh t (lz.map (c.val s))])
    (fun i t => by fin_cases i <;> exact rho_der _ t)
    (U := d.V.adj.mt) (V := d.V.mt) hD0 (by
      intro l j
      have := adj_inv d.V l j
      rw [hD]; exact this)
    (E := ![(d.E1 : ℝ), d.E2, d.E3])
    (Ei := ![![(d.E1 : ℝ), gr (d.m2 - d.m1) d.E2, gr (d.m3 - d.m1) d.E3], ![(gr (d.m1 - d.m2) d.E1 : ℝ), d.E2, gr (d.m3 - d.m2) d.E3],
      ![(gr (d.m1 - d.m3) d.E1 : ℝ), gr (d.m2 - d.m3) d.E2, d.E3]])
    (Eb := ![![(d.V.r0.adot d.E1 (gr (d.m2 - d.m1) d.E2) (gr (d.m3 - d.m1) d.E3) : ℕ), (d.V.r1.adot d.E1 (gr (d.m2 - d.m1) d.E2) (gr (d.m3 - d.m1) d.E3) : ℕ),
        (d.V.r2.adot d.E1 (gr (d.m2 - d.m1) d.E2) (gr (d.m3 - d.m1) d.E3) : ℕ)],
      ![(d.V.r0.adot (gr (d.m1 - d.m2) d.E1) d.E2 (gr (d.m3 - d.m2) d.E3) : ℕ), (d.V.r1.adot (gr (d.m1 - d.m2) d.E1) d.E2 (gr (d.m3 - d.m2) d.E3) : ℕ),
        (d.V.r2.adot (gr (d.m1 - d.m2) d.E1) d.E2 (gr (d.m3 - d.m2) d.E3) : ℕ)],
      ![(d.V.r0.adot (gr (d.m1 - d.m3) d.E1) (gr (d.m2 - d.m3) d.E2) d.E3 : ℕ), (d.V.r1.adot (gr (d.m1 - d.m3) d.E1) (gr (d.m2 - d.m3) d.E2) d.E3 : ℕ),
        (d.V.r2.adot (gr (d.m1 - d.m3) d.E1) (gr (d.m2 - d.m3) d.E2) d.E3 : ℕ)]])
    (B := ![(d.V.r0.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3) : ℝ), d.V.r1.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3),
      d.V.r2.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3)]) (m := ![d.m1, d.m2, d.m3])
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
    (by intro i k; fin_cases i <;> fin_cases k <;> first | exact gr_ge _ _ | exact self_ge _ _)
    (by intro i; fin_cases i <;> rfl)
    (by intro i l; fin_cases i <;> fin_cases l <;> exact adot_cast _ _ _ _)
    (by intro l; fin_cases l <;> exact grow_ge _ _ _ _ _ _ _)
    (by intro i; rw [← hKr]; fin_cases i
        · exact trF_cast6 (F := F) (u := d.V.adj.r0) q1
        · exact trF_cast6 (F := F) (u := d.V.adj.r1) q2
        · exact trF_cast6 (F := F) (u := d.V.adj.r2) q3)
    (by intro i; fin_cases i
        · show (nv c.w c.UU X : ℝ) + (d.V.r0.adot _ _ _ : ℕ) ≤ 8 * 2 ^ c.q
          exact_mod_cast b1
        · show (nv c.w c.UU Y : ℝ) + (d.V.r1.adot _ _ _ : ℕ) ≤ 8 * 2 ^ c.q
          exact_mod_cast b2
        · show (nv c.w c.UU Z : ℝ) + (d.V.r2.adot _ _ _ : ℕ) ≤ 8 * 2 ^ c.q
          exact_mod_cast b3)
  have hT : 0 < c.vH s d.H / 2 ^ c.h := by positivity
  have sv : ∀ l : List ℤ, (∀ x ∈ l, nok c.w c.m c.V x = true) → allNv c.w c.V l ≤ M →
      nok c.w c.m c.V (sm l) = true → c.val s (sm l) = rho 1 (l.map (c.val s)) := by
    intro l hl h1 h2
    have h3 := Rp.sm (P := c.pt hc s hs 0 h01) (fun x hx => (Cfg.rpV hc hs h01 (hl x hx)).1)
    exact (vl_eq0 (Cfg.szV hc hs h01) h2 h3 (by unfold allNv at h1; show 8 * _ ≤ (2 : ℤ) ^ c.w; linarith)).symm
  refine ⟨by gcongr, fun σ hσ => ?_, ?_, fun t ht => ?_⟩
  · have := (main (σ / (c.vH s d.H / 2 ^ c.h)) ⟨div_nonneg hσ.1 hT.le, (div_le_one hT).2 hσ.2⟩).2.2
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  · obtain ⟨m0, -⟩ := main 1 h11
    simp only [one_mul] at m0
    refine EnF.of_frame (S := ⟨⟨sm lx, sm ly, sm lz, gro d.m1 d.E1, gro d.m2 d.E2, gro d.m3 d.E3⟩, d.V⟩) hdet ?_ ?_ ?_
    · refine (le_of_eq ?_).trans ((m0 0).trans (mul_le_mul_of_nonneg_left (gro_ge d.m1 d.E1) hD0.le))
      show |sm3 d.V.adj.r0.v _| = |sm3 d.V.adj.r0.v _|
      congr 2; funext j; fin_cases j
      · show _ - c.val s (sm lx) = _; rw [sv lx ax (by linarith) nx]; rfl
      · show _ - c.val s (sm ly) = _; rw [sv ly ay (by linarith) ny]; rfl
      · show _ - c.val s (sm lz) = _; rw [sv lz az (by linarith) nz]; rfl
    · refine (le_of_eq ?_).trans ((m0 1).trans (mul_le_mul_of_nonneg_left (gro_ge d.m2 d.E2) hD0.le))
      show |sm3 d.V.adj.r1.v _| = |sm3 d.V.adj.r1.v _|
      congr 2; funext j; fin_cases j
      · show _ - c.val s (sm lx) = _; rw [sv lx ax (by linarith) nx]; rfl
      · show _ - c.val s (sm ly) = _; rw [sv ly ay (by linarith) ny]; rfl
      · show _ - c.val s (sm lz) = _; rw [sv lz az (by linarith) nz]; rfl
    · refine (le_of_eq ?_).trans ((m0 2).trans (mul_le_mul_of_nonneg_left (gro_ge d.m3 d.E3) hD0.le))
      show |sm3 d.V.adj.r2.v _| = |sm3 d.V.adj.r2.v _|
      congr 2; funext j; fin_cases j
      · show _ - c.val s (sm lx) = _; rw [sv lx ax (by linarith) nx]; rfl
      · show _ - c.val s (sm ly) = _; rw [sv ly ay (by linarith) ny]; rfl
      · show _ - c.val s (sm lz) = _; rw [sv lz az (by linarith) nz]; rfl
  · have h2 := (main t ht).2.1 1
    exact h2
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

def GoesF (F : Fd) (c : Cfg) (S S' : Sf) : Prop := ∃ T, GoodF F c S S' T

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

/-! the logarithm of the first component along a step -/
namespace Chem
open Set

/-- the first equation is `x' = x (cx + cxy y) / d` -/
def Fd.pure (F : Fd) : Bool := F.f0.c0 == 0 && F.f0.cy == 0 && F.f0.cz == 0 && F.f0.cxx == 0 && F.f0.cxz == 0 &&
  F.f0.cyy == 0 && F.f0.cyz == 0 && F.f0.czz == 0

/-- integral of a polynomial given by its coefficients -/
noncomputable def ri (t : ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | n, x :: l => t ^ (n + 1) / (n + 1) * x + ri t (n + 1) l

lemma ri_der : ∀ (l : List ℝ) (n : ℕ) (t : ℝ), HasDerivAt (fun t => ri t n l) (t ^ n * rho t l) t
  | [], n, t => by simpa [ri, rho] using hasDerivAt_const t (0 : ℝ)
  | x :: l, n, t => by
    have h1 := (((hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)).mul_const x).add (ri_der l (n + 1) t)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    refine (HasDerivAt.congr_deriv (f := fun t => ri t n (x :: l)) h1 ?_)
    simp only [rho, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

lemma ri_zero : ∀ (l : List ℝ) (n : ℕ), ri 0 n l = 0
  | [], _ => rfl
  | x :: l, n => by simp [ri, ri_zero l]

lemma CF.der0 {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ) (hF : F.pure = true) {v : Fin 3 → ℝ} {t : ℝ}
    (hb : Φ t v ∈ Box) : HasDerivAt (fun t => Φ t v 0) (Φ t v 0 * ((F.f0.cx + F.f0.cxy * Φ t v 1) / F.d)) t := by
  have h := C.comp v t 0
  rw [cfld_eq hb] at h
  simp only [Fd.pure, Bool.and_eq_true, beq_iff_eq] at hF
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hF
  refine h.congr_deriv ?_
  simp only [pf, Fd.row, Matrix.cons_val_zero, Row.ev, h1, h2, h3, h4, h5, h6, h7, h8]
  push_cast; ring

/-- comparison: a growth rate close to a polynomial -/
lemma log_cmp {g r A a : ℝ → ℝ} {ε P : ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g t * r t) t)
    (hA : ∀ t, HasDerivAt A (a t) t) (hr : ∀ t ∈ Icc (0 : ℝ) 1, |r t - a t| ≤ ε) (g0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t)
    (h0 : g 0 = Real.exp P) (hA0 : A 0 = 0) : ∃ P', g 1 = Real.exp P' ∧ |P' - P - A 1| ≤ ε := by
  have hh : ∀ (σ : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => g t * Real.exp (-P - A t - σ * t))
      (g t * Real.exp (-P - A t - σ * t) * (r t - a t - σ)) t := by
    intro σ t ht
    have h1 : HasDerivAt (fun t => -P - A t - σ * t) (-(a t) - σ) t := by
      exact (((hA t).const_sub (-P)).sub ((hasDerivAt_id t).const_mul σ)).congr_deriv (by simp)
    exact ((hg t ht).mul h1.exp).congr_deriv (by ring)
  have cont : ∀ σ : ℝ, ContinuousOn (fun t => g t * Real.exp (-P - A t - σ * t)) (Icc 0 1) :=
    fun σ t ht => (hh σ t ht).continuousAt.continuousWithinAt
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have up : g 1 ≤ Real.exp (P + A 1 + ε) := by
    have h1 := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) (cont ε)
      (fun t ht => (hh ε t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hh ε t (interior_subset ht)).deriv]
        have := (abs_le.1 (hr t (interior_subset ht))).2
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (g0 t (interior_subset ht)) (Real.exp_pos _).le) (by linarith)) i0 i1 zero_le_one
    simp only [h0, hA0, ← Real.exp_add, mul_zero, mul_one] at h1
    rw [show P + (-P - 0 - 0) = 0 by ring, Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (P + A 1 + ε)).le
    rwa [mul_assoc, ← Real.exp_add, show -P - A 1 - ε + (P + A 1 + ε) = 0 by ring, Real.exp_zero, mul_one, one_mul] at h2
  have lo : Real.exp (P + A 1 - ε) ≤ g 1 := by
    have h1 := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) (cont (-ε))
      (fun t ht => (hh (-ε) t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hh (-ε) t (interior_subset ht)).deriv]
        have := (abs_le.1 (hr t (interior_subset ht))).1
        exact mul_nonneg (mul_nonneg (g0 t (interior_subset ht)) (Real.exp_pos _).le) (by linarith)) i0 i1 zero_le_one
    simp only [h0, hA0, ← Real.exp_add, mul_zero, mul_one] at h1
    rw [show P + (-P - 0 - 0) = 0 by ring, Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (P + A 1 - ε)).le
    rwa [mul_assoc, ← Real.exp_add, show -P - A 1 - -ε + (P + A 1 - ε) = 0 by ring, Real.exp_zero, mul_one, one_mul] at h2
  have pos : 0 < g 1 := (Real.exp_pos _).trans_le lo
  refine ⟨Real.log (g 1), (Real.exp_log pos).symm, abs_le.2 ⟨?_, ?_⟩⟩
  · have := (Real.le_log_iff_exp_le pos).2 lo; linarith
  · have := (Real.log_le_iff_le_exp pos).2 up; linarith

/-- change of the logarithm over a step -/
lemma step_log {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ) (hF : F.pure = true) (hd : 0 < F.d) {v : Fin 3 → ℝ}
    (hv : ∀ i, 0 ≤ v i) {t0 Q Qh H hM B P Λ : ℝ} (ht0 : 0 ≤ t0) (hQ : 0 < Q) (hQh : 0 < Qh) (hH : 0 < H) (hHM : H ≤ hM)
    (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) {l : List ℝ}
    (hb : ∀ σ ∈ Icc 0 (H / Qh), Φ (t0 + σ) v ∈ Box)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, |Q * Φ (t0 + t * (H / Qh)) v 1 - rho t l| ≤ B) (h0 : Φ t0 v 0 = Real.exp P) :
    ∃ P', Φ (t0 + H / Qh) v 0 = Real.exp P' ∧
      |F.d * (Q * Qh) * Λ * P' - (F.d * (Q * Qh) * Λ * P + H * (F.f0.cx * (Λ * Q) + F.f0.cxy * (Λ * ri 1 0 l)))| ≤
        hM * (Λ * (|(F.f0.cxy : ℝ)| * B)) := by
  have hdr : (0 : ℝ) < F.d := by exact_mod_cast hd
  have hK : 0 < F.d * (Q * Qh) := by positivity
  have hτ : 0 < H / Qh := by positivity
  obtain ⟨P', h1, h2⟩ := log_cmp (g := fun t => Φ (t0 + t * (H / Qh)) v 0)
    (r := fun t => (F.f0.cx + F.f0.cxy * Φ (t0 + t * (H / Qh)) v 1) / F.d * (H / Qh))
    (A := fun t => H / (F.d * (Q * Qh)) * (F.f0.cx * (Q * t) + F.f0.cxy * ri t 0 l))
    (a := fun t => H / (F.d * (Q * Qh)) * (F.f0.cx * Q + F.f0.cxy * rho t l))
    (ε := H / (F.d * (Q * Qh)) * (|(F.f0.cxy : ℝ)| * B)) (P := P)
    (by
      intro t ht
      have hm : t0 + t * (H / Qh) ∈ (univ : Set ℝ) := trivial
      have e := C.der0 hF (hb (t * (H / Qh)) ⟨mul_nonneg ht.1 hτ.le, by nlinarith [ht.2]⟩)
      have e2 : HasDerivAt (fun t => t0 + t * (H / Qh)) (H / Qh) t := by
        simpa using ((hasDerivAt_id t).mul_const (H / Qh)).const_add t0
      have e3 := HasDerivAt.comp t e e2
      exact e3.congr_deriv (by ring))
    (by
      intro t
      have e1 := ((((hasDerivAt_id t).const_mul Q).const_mul (F.f0.cx : ℝ)).add ((ri_der l 0 t).const_mul (F.f0.cxy : ℝ))).const_mul
        (H / (F.d * (Q * Qh)))
      exact e1.congr_deriv (by simp))
    (by
      intro t ht
      have e : (F.f0.cx + F.f0.cxy * Φ (t0 + t * (H / Qh)) v 1) / F.d * (H / Qh) -
          H / (F.d * (Q * Qh)) * (F.f0.cx * Q + F.f0.cxy * rho t l) =
          H / (F.d * (Q * Qh)) * (F.f0.cxy * (Q * Φ (t0 + t * (H / Qh)) v 1 - rho t l)) := by
        field_simp; ring
      rw [e, abs_mul, abs_of_pos (div_pos hH hK), abs_mul]
      gcongr
      exact hy t ht)
    (fun t ht => C.nonneg hv 0 _ (add_nonneg ht0 (mul_nonneg ht.1 hτ.le)))
    (by simpa using h0) (by simp [ri_zero])
  refine ⟨P', by simpa using h1, ?_⟩
  have e : F.d * (Q * Qh) * Λ * P' - (F.d * (Q * Qh) * Λ * P + H * (F.f0.cx * (Λ * Q) + F.f0.cxy * (Λ * ri 1 0 l))) =
      F.d * (Q * Qh) * Λ * (P' - P - H / (F.d * (Q * Qh)) * (F.f0.cx * (Q * 1) + F.f0.cxy * ri 1 0 l)) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ F.d * (Q * Qh) * Λ * (H / (F.d * (Q * Qh)) * (|(F.f0.cxy : ℝ)| * B)) := by gcongr
    _ = H * (Λ * (|(F.f0.cxy : ℝ)| * B)) := by field_simp
    _ ≤ _ := by gcongr
end Chem

/-! computation: runs which also follow the logarithm of the first component -/
namespace Chem

/-- least common multiple of `1, .., n` -/
def lcu : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcu n) (n + 1)

/-- `L` times the integral over a step -/
def ig (L : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | n, x :: l => ((L / (n + 1) : ℕ) : ℤ) * x + ig L (n + 1) l

/-- state with a frame, and `U ≈ D0 log x` with `l1 U ≤ M` and error `e` -/
structure SU where
  s : Sf
  U : ℤ
  M : ℤ
  e : ℕ

def Cfg.VV (c : Cfg) : ℕ := allow c.w c.a (c.D + c.DH) (c.J + c.JH + 1)
def Fd.D0 (F : Fd) (c : Cfg) : ℕ := F.d * (2 ^ c.q * 2 ^ c.h) * lcu (c.N + 1)

/-- what is done after a step: nothing, round `U`, forget `x ≤ e^(-n)`, restore `x` near `e^(-n)` -/
inductive Ev
  | no
  | u (r : ℕ)
  | z (n : ℕ)
  | t (n sh r : ℕ)

/-- `2^150 / e` -/
def cE : ℕ := 525055083605898956341513190315239211749778945

/-- rounding of all digits to multiples of `2^k` -/
def rnn (w U V k : ℕ) (c : ℤ) : ℤ := rnd w U V k (c + (U * 2 ^ (k - 1) : ℕ))

def evU (F : Fd) (c : Cfg) : Ev → SU → Bool × SU
  | .no, S => (true, S)
  | .u r, S =>
    let V := c.VV
    let R := rnn c.w V V r S.U
    let n := nv c.w V R
    (nok c.w c.m V R && nok c.w c.m V (S.U - 2 ^ r * R) && decide (8 * (S.M + 2 ^ r * n) ≤ 2 ^ c.w),
      ⟨S.s, 2 ^ r * R, 2 ^ r * n, S.e + nv c.w V (S.U - 2 ^ r * R)⟩)
  | .z n, S =>
    let V := c.VV
    let g := cen c.w S.U
    (nok c.w c.m V (S.U - g) && decide (8 * S.M ≤ 2 ^ c.w) && nok c.w c.m c.V 0 &&
      decide (g + nv c.w V (S.U - g) + S.e ≤ -((n * F.D0 c : ℕ) : ℤ)),
      ⟨⟨⟨0, S.s.s.y, S.s.s.z, (cE + 1) ^ n * 2 ^ c.q / 2 ^ (150 * n) + 1, S.s.out.e2, S.s.out.e3⟩, idF⟩, S.U, S.M, S.e⟩)
  | .t n sh r, S =>
    let V := c.VV
    let D := F.D0 c
    let R := rnn c.w V V r S.U
    let nR := nv c.w V R
    let e := S.e + nv c.w V (S.U - 2 ^ r * R)
    let A := cE ^ n * 2 ^ (c.q - sh) / 2 ^ (150 * n)
    let Dr := D / 2 ^ r
    let R0 := A * (R + ((n + 1) * Dr : ℕ))
    let N := rnn c.w V c.V 170 (R0 * (2 ^ 170 / Dr : ℕ))
    let nN := nv c.w c.V N
    let r1 := nv c.w V (N * Dr - R0) * 2 ^ r
    let W := nv c.w V (R + (n * Dr : ℕ)) * 2 ^ r + e
    (nok c.w c.m V R && nok c.w c.m V (S.U - 2 ^ r * R) && decide (8 * (S.M + 2 ^ r * nR) ≤ 2 ^ c.w) &&
      decide (sh ≤ c.q) && decide ((cE + 1) ^ n * 2 ^ (c.q - sh) ≤ (A + 1) * 2 ^ (150 * n)) && decide (Dr * 2 ^ r = D) &&
      nok c.w c.m c.V N && nok c.w c.m V (N * Dr - R0) && nok c.w c.m V (R + (n * Dr : ℕ)) && nok c.w c.m c.V (2 ^ sh * N) &&
      decide (W ≤ D) && decide (8 * (nN * Dr + A * (nR + (n + 1) * Dr)) ≤ 2 ^ c.w) && decide (8 * (nR + n * Dr) ≤ 2 ^ c.w) &&
      decide (8 * (2 ^ sh * nN) ≤ 2 ^ c.w),
      ⟨⟨⟨2 ^ sh * N, S.s.s.y, S.s.s.z, ((r1 * D + A * e * D + (A + 1) * W ^ 2 + 2 * D ^ 2) / D ^ 2 + 1) * 2 ^ sh,
        S.s.out.e2, S.s.out.e3⟩, idF⟩, 2 ^ r * R, 2 ^ r * nR, e⟩)

/-- one step for the given coefficients -/
def stU (F : Fd) (c : Cfg) (S : SU) (d : SF6) (xs ys zs : List ℤ) : Bool × SU :=
  let L := lcu (c.N + 1)
  let r := stF6 F c S.s d xs ys zs
  let h := nv c.w c.VH d.H
  (r.1 && decide (ys.length ≤ c.N + 1), ⟨r.2.1, S.U + d.H * (F.f0.cx * (L * 2 ^ c.q) + F.f0.cxy * ig L 0 ys),
    S.M + h * (|F.f0.cx| * (L * 2 ^ c.q) + |F.f0.cxy| * (L * allNv c.w c.V ys)), S.e + h * (L * (F.f0.cxy.natAbs * r.2.2))⟩)

def stepU (F : Fd) (c : Cfg) (S : SU) (d : SF6) : Bool × SU :=
  let g := gen F c.w c.q c.h (ones c.w (c.a * c.b)) c.V d.H c.N 0 [S.s.s.x] [S.s.s.y] [S.s.s.z]
  stU F c S d (S.s.s.x :: g.1.reverse.tail) (S.s.s.y :: g.2.1.reverse.tail) (S.s.s.z :: g.2.2.reverse.tail)

def step6 (F : Fd) (c : Cfg) (s : Sf) (d : SF6) : Bool × Sf :=
  let g := gen F c.w c.q c.h (ones c.w (c.a * c.b)) c.V d.H c.N 0 [s.s.x] [s.s.y] [s.s.z]
  let r := stF6 F c s d (s.s.x :: g.1.reverse.tail) (s.s.y :: g.2.1.reverse.tail) (s.s.z :: g.2.2.reverse.tail)
  (r.1, r.2.1)

def SU.rnd (c : Cfg) (S S' : SU) : Bool :=
  let V := c.VV
  S.s.rnd c S'.s && nok c.w c.m V S'.U && nok c.w c.m V (S.U - S'.U) && decide (8 * (S.M + nv c.w V S'.U) ≤ 2 ^ c.w) &&
    decide (S.e + nv c.w V (S.U - S'.U) ≤ S'.e) && decide (nv c.w V S'.U ≤ S'.M)

/-- runs which follow the logarithm -/
def runU (F : Fd) (c : Cfg) : List (SF6 × Ev) → SU → SU → Bool
  | [], S, S' => S.rnd c S'
  | d :: l, S, S' =>
    let r := stepU F c S d.1
    let t := evU F c d.2 r.2
    r.1 && t.1 && runU F c l t.2 S'

/-- runs which don't -/
def run6 (F : Fd) (c : Cfg) : List SF6 → Sf → Sf → Bool
  | [], s, s' => s.rnd c s'
  | d :: l, s, s' =>
    let r := step6 F c s d
    r.1 && run6 F c l r.2 s'

/-- start on the section `x = 1` -/
def startOk (c : Cfg) (S : St) : Bool := S.x == 2 ^ c.q && S.e1 == 0 && nok c.w c.m c.V (2 ^ c.q) && decide (8 * 2 ^ c.q ≤ 2 ^ c.w)
end Chem

/-! soundness of the runs which follow the logarithm of the first component -/
namespace Chem
open Set
variable {c : Cfg} {s : ℝ × ℝ} {F : Fd}

lemma cE_spec : (cE : ℝ) ≤ 2 ^ 150 * Real.exp (-1) ∧ 2 ^ 150 * Real.exp (-1) ≤ cE + 1 := by
  have h := Real.exp_bound (x := -1) (by norm_num) (n := 42) (by norm_num)
  have h1 : ((cE : ℚ) + 1 / 4) / 2 ^ 150 ≤ ∑ m ∈ Finset.range 42, (-1 : ℚ) ^ m / m.factorial := by decide +kernel
  have h2 : ∑ m ∈ Finset.range 42, (-1 : ℚ) ^ m / m.factorial ≤ ((cE : ℚ) + 3 / 4) / 2 ^ 150 := by decide +kernel
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1' h2'
  have h3 : |(-1 : ℝ)| ^ 42 * ((Nat.succ 42 : ℕ) / ((Nat.factorial 42 : ℕ) * (42 : ℕ))) ≤ 1 / 4 / 2 ^ 150 := by
    norm_num [Nat.factorial]
  have h4 := abs_le.1 (h.trans h3)
  have p : (0 : ℝ) < 2 ^ 150 := by positivity
  rw [div_le_iff₀ p] at h1'
  rw [le_div_iff₀ p] at h2'
  have h5 : (1 : ℝ) / 4 / 2 ^ 150 * 2 ^ 150 = 1 / 4 := by field_simp
  constructor <;> nlinarith [h4.1, h4.2]

lemma expn_ub (n k : ℕ) : 2 ^ k * Real.exp (-n) ≤ ((cE + 1) ^ n * 2 ^ k / 2 ^ (150 * n) + 1 : ℕ) := by
  have h1 := pow_le_pow_left₀ (by positivity) cE_spec.2 n
  rw [mul_pow, ← Real.exp_nat_mul, mul_neg_one, ← pow_mul] at h1
  have h2 := Nat.lt_div_mul_add (a := (cE + 1) ^ n * 2 ^ k) (b := 2 ^ (150 * n)) (by positivity)
  have h3 : ((cE : ℝ) + 1) ^ n * 2 ^ k ≤ ((((cE + 1) ^ n * 2 ^ k / 2 ^ (150 * n) : ℕ) : ℝ) + 1) * 2 ^ (150 * n) := by
    have : (((cE + 1) ^ n * 2 ^ k : ℕ) : ℝ) ≤ (((cE + 1) ^ n * 2 ^ k / 2 ^ (150 * n) * 2 ^ (150 * n) + 2 ^ (150 * n) : ℕ) : ℝ) := by
      exact_mod_cast h2.le
    push_cast at this ⊢; linarith
  have p : (0 : ℝ) < 2 ^ (150 * n) := by positivity
  push_cast at h3 ⊢
  refine le_of_mul_le_mul_right (le_trans ?_ h3) p
  have : (2 : ℝ) ^ k * (2 ^ (150 * n) * Real.exp (-n)) ≤ 2 ^ k * ((cE : ℝ) + 1) ^ n := by gcongr
  linarith

lemma expn_bd {n k A : ℕ} (hA : A = cE ^ n * 2 ^ k / 2 ^ (150 * n)) (h : (cE + 1) ^ n * 2 ^ k ≤ (A + 1) * 2 ^ (150 * n)) :
    (A : ℝ) ≤ 2 ^ k * Real.exp (-n) ∧ 2 ^ k * Real.exp (-n) ≤ A + 1 := by
  have p : (0 : ℝ) < 2 ^ (150 * n) := by positivity
  have h1 := pow_le_pow_left₀ (by positivity) cE_spec.2 n
  have h0 := pow_le_pow_left₀ (by positivity) cE_spec.1 n
  rw [mul_pow, ← Real.exp_nat_mul, mul_neg_one, ← pow_mul] at h1 h0
  have h2 : (((cE + 1) ^ n * 2 ^ k : ℕ) : ℝ) ≤ (((A + 1) * 2 ^ (150 * n) : ℕ) : ℝ) := by exact_mod_cast h
  have h3 : ((A * 2 ^ (150 * n) : ℕ) : ℝ) ≤ ((cE ^ n * 2 ^ k : ℕ) : ℝ) := by
    rw [hA]; exact_mod_cast Nat.div_mul_le_self _ _
  push_cast at h2 h3
  constructor
  · refine le_of_mul_le_mul_right (h3.trans ?_) p
    have : (2 : ℝ) ^ k * (cE : ℝ) ^ n ≤ 2 ^ k * (2 ^ (150 * n) * Real.exp (-n)) := by gcongr
    linarith
  · refine le_of_mul_le_mul_right (le_trans ?_ h2) p
    have : (2 : ℝ) ^ k * (2 ^ (150 * n) * Real.exp (-n)) ≤ 2 ^ k * ((cE : ℝ) + 1) ^ n := by gcongr
    linarith

/-- the exponential near an integer point -/
lemma rest_real {E A D P u n e W r1 N : ℝ} (hA : 0 ≤ A) (h1 : A ≤ E) (h2 : E ≤ A + 1) (hD : 0 < D) (hP : |D * P - u| ≤ e)
    (hW : |u + n * D| + e ≤ W) (hWD : W ≤ D) (hN : |N * D - A * (u + (n + 1) * D)| ≤ r1) :
    |E * Real.exp (P + n) - N| * D ^ 2 ≤ r1 * D + A * e * D + (A + 1) * W ^ 2 + 2 * D ^ 2 := by
  have w1 : |D * (P + n)| ≤ W := by
    have : D * (P + n) = (D * P - u) + (u + n * D) := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith)
  have w2 : |P + n| * D ≤ W := by rwa [abs_mul, abs_of_pos hD, mul_comm] at w1
  have w3 : |P + n| ≤ 1 := by
    by_contra h; push Not at h; nlinarith
  have hθ := Real.abs_exp_sub_one_sub_id_le w3
  have hE : 0 ≤ E := hA.trans h1
  have hWn : 0 ≤ |P + n| * D := by positivity
  have t1 : |E * (Real.exp (P + n) - 1 - (P + n))| * D ^ 2 ≤ (A + 1) * W ^ 2 := by
    rw [abs_mul, abs_of_nonneg hE, mul_assoc]
    refine mul_le_mul h2 ?_ (by positivity) (by linarith)
    calc _ ≤ (P + n) ^ 2 * D ^ 2 := by gcongr
      _ = (|P + n| * D) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ _ := by gcongr
  have t2 : |(E - A) * (1 + (P + n))| ≤ 2 := by
    rw [abs_mul]
    have a1 : |E - A| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |1 + (P + n)| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    calc _ ≤ 1 * 2 := mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have t3 : |A * (D * P - u)| ≤ A * e := by rw [abs_mul, abs_of_nonneg hA]; gcongr
  have key : (E * Real.exp (P + n) - N) * D = E * (Real.exp (P + n) - 1 - (P + n)) * D + (E - A) * (1 + (P + n)) * D +
      A * (D * P - u) - (N * D - A * (u + (n + 1) * D)) := by ring
  have t4 : |E * Real.exp (P + n) - N| * D ≤ |E * (Real.exp (P + n) - 1 - (P + n))| * D + 2 * D + A * e + r1 := by
    calc _ = |(E * Real.exp (P + n) - N) * D| := by rw [abs_mul, abs_of_pos hD]
      _ ≤ |E * (Real.exp (P + n) - 1 - (P + n)) * D| + |(E - A) * (1 + (P + n)) * D| + |A * (D * P - u)| +
          |N * D - A * (u + (n + 1) * D)| := by
        rw [key]
        refine (abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ _ := by
        rw [abs_mul _ D, abs_mul _ D, abs_of_pos hD]
        have := mul_le_mul_of_nonneg_right t2 hD.le
        linarith
  have t5 := mul_le_mul_of_nonneg_right t4 hD.le
  nlinarith

lemma lcu_dvd : ∀ (n k : ℕ), k < n → (k + 1) ∣ lcu n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, h => by
    rw [lcu]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact (lcu_dvd n k h).trans (Nat.dvd_lcm_left _ _)
    · subst h; exact Nat.dvd_lcm_right _ _

lemma lcu_pos (n : ℕ) : 0 < lcu n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos n)

lemma Rp.ig {P : Pt} {D J L : ℕ} : ∀ (l : List ℤ) (n : ℕ) {f : ℤ → ℝ} {m : ℤ → ℤ} (_ : ∀ x ∈ l, Rp P D J (m x) x (f x))
    (_ : ∀ k < l.length, (n + k + 1) ∣ L), Rp P D J (L * (l.map m).sum) (ig L n l) (L * ri 1 n (l.map f))
  | [], n, f, m, _, _ => by
    simpa [Chem.ig, ri] using (Rp.const P 0).mono (Nat.zero_le D) (Nat.zero_le J) (by simp)
  | x :: l, n, f, m, h, hL => by
    have ih := Rp.ig l (n + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun k hk => by
      have := hL (k + 1) (by simpa using hk)
      rwa [show n + (k + 1) + 1 = n + 1 + k + 1 by ring] at this)
    have hx := h x List.mem_cons_self
    have h0 := hL 0 (by simp)
    rw [add_zero] at h0
    have h1 := (hx.smul ((L / (n + 1) : ℕ) : ℤ)).mono (D' := D) (J' := J) (M' := L * m x) le_rfl le_rfl (by
      rw [abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ hx.nonneg
      exact_mod_cast Nat.div_le_self _ _)
    have h2 := h1.add ih
    have e : (((L / (n + 1) : ℕ) : ℤ) : ℝ) * f x + L * ri 1 (n + 1) (l.map f) = L * ri 1 n ((x :: l).map f) := by
      obtain ⟨k, rfl⟩ := h0
      rw [Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [List.map_cons, ri, one_pow]
      push_cast
      field_simp
    rw [e] at h2
    refine h2.mono le_rfl le_rfl (le_of_eq ?_)
    simp only [List.map_cons, List.sum_cons]; ring

lemma z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

section
variable (hc : CfgOk c) (hs : Sq s)
include hc

lemma Cfg.szVV : Sz (c.pt hc s hs 0 z01) c.m (c.a * (c.J + c.JH + 1)) (fun i => if i % c.a ≤ c.D + c.DH then 1 else 0) c.VV := by
  have := hc.D; have h2 := hc.J; have h3 := hc.w
  have h4 : 0 < c.w := by omega
  have h5 : c.D + c.DH < c.a := by omega
  refine ⟨msk_allow h4 h5 _, hc.m, le_trans ?_ hc.L⟩
  have h6 : c.a * (c.J + c.JH + 1) ≤ c.a * c.b := Nat.mul_le_mul_left _ (by omega)
  have h7 : c.a * c.b * 1 ≤ c.a * c.b * (2 * c.N + 1) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma vv_rp {r : ℤ} (h : nok c.w c.m c.VV r = true) :
    ∃ x, Rp (c.pt hc s hs 0 z01) (c.D + c.DH) (c.J + c.JH) (nv c.w c.VV r) r x :=
  ⟨_, (Rp.of_nok' (J := c.J + c.JH) (Cfg.szVV hc hs) h le_rfl).mono le_rfl le_rfl (min_le_left _ _)⟩

lemma vv_abs {r M : ℤ} {D J : ℕ} {x : ℝ} (h : nok c.w c.m c.VV r = true) (hr : Rp (c.pt hc s hs 0 z01) D J M r x)
    (hM : 8 * M ≤ 2 ^ c.w) : |x| ≤ nv c.w c.VV r := by
  have h4 := hr.abs_le (Cfg.szVV hc hs) h hM
  exact h4

lemma v_eq {r M : ℤ} {D J : ℕ} {x : ℝ} (h : nok c.w c.m c.V r = true) (hr : Rp (c.pt hc s hs 0 z01) D J M r x)
    (hM : 8 * M ≤ 2 ^ c.w) : c.val s r = x := by
  have h1 : x = _ := vl_eq0 (Cfg.szV hc hs z01) h hr hM
  have h2 := vl_eq0 (Cfg.szV hc hs z01) h (Cfg.rpV hc hs z01 h).2.2 (Cfg.rpV hc hs z01 h).2.1
  rw [h1, h2]
end

/-- the state encloses the orbit and the logarithm of the first component at time `t0` -/
def EnU (F : Fd) (hc : CfgOk c) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) (hs : Sq s) (S : SU) (t0 : ℝ) : Prop :=
  EnF c Φ v s S.s t0 ∧ ∃ P u : ℝ, Φ t0 v 0 = Real.exp P ∧ Rp (c.pt hc s hs 0 z01) (c.D + c.DH) (c.J + c.JH) S.M S.U u ∧
    |(F.D0 c : ℝ) * P - u| ≤ S.e

variable {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {t0 : ℝ}

lemma D0_pos (C : CF F Φ) (c : Cfg) : 0 < F.D0 c := by
  have h1 := lcu_pos (c.N + 1)
  have h2 : 0 < F.d := by exact_mod_cast C.o.d
  unfold Fd.D0; positivity

lemma EnU.round {hc : CfgOk c} {hs : Sq s} {S : SU} {U' : ℤ} (he : EnU F hc Φ v hs S t0) {M' : ℤ} (hM : (nv c.w c.VV U' : ℤ) ≤ M')
    (h1 : nok c.w c.m c.VV U' = true) (h2 : nok c.w c.m c.VV (S.U - U') = true)
    (h3 : 8 * (S.M + nv c.w c.VV U') ≤ 2 ^ c.w) : EnU F hc Φ v hs ⟨S.s, U', M', S.e + nv c.w c.VV (S.U - U')⟩ t0 := by
  obtain ⟨h0, P, u, a, b, d⟩ := he
  obtain ⟨u', b'⟩ := vv_rp hc hs h1
  have h4 := vv_abs hc hs h2 (b.sub b') h3
  refine ⟨h0, P, u', a, b'.mono le_rfl le_rfl hM, ?_⟩
  push_cast
  calc _ = |((F.D0 c : ℝ) * P - u) + (u - u')| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add d h4)

lemma EnU.round' {hc : CfgOk c} {hs : Sq s} {S : SU} {R : ℤ} {r : ℕ} (he : EnU F hc Φ v hs S t0)
    (h1 : nok c.w c.m c.VV R = true) (h2 : nok c.w c.m c.VV (S.U - 2 ^ r * R) = true)
    (h3 : 8 * (S.M + 2 ^ r * nv c.w c.VV R) ≤ 2 ^ c.w) :
    ∃ P x : ℝ, Φ t0 v 0 = Real.exp P ∧ Rp (c.pt hc s hs 0 z01) (c.D + c.DH) (c.J + c.JH) (nv c.w c.VV R) R x ∧
      |(F.D0 c : ℝ) * P - 2 ^ r * x| ≤ (S.e + nv c.w c.VV (S.U - 2 ^ r * R) : ℕ) := by
  obtain ⟨h0, P, u, a, b, d⟩ := he
  obtain ⟨x, b'⟩ := vv_rp hc hs h1
  have b2 := b'.smul (2 ^ r)
  rw [abs_of_nonneg (by positivity)] at b2
  have h4 := vv_abs hc hs h2 (b.sub b2) h3
  refine ⟨P, x, a, b', ?_⟩
  push_cast at h4 ⊢
  calc _ = |((F.D0 c : ℝ) * P - u) + (u - 2 ^ r * x)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add d h4)

set_option maxHeartbeats 1600000 in
lemma evU_sound {hc : CfgOk c} {hs : Sq s} (C : CF F Φ) {S : SU} {e : Ev} (h : (evU F c e S).1 = true)
    (he : EnU F hc Φ v hs S t0) : EnU F hc Φ v hs (evU F c e S).2 t0 := by
  have hD := D0_pos C c
  have hDr : (0 : ℝ) < F.D0 c := by exact_mod_cast hD
  have hq : (0 : ℝ) < 2 ^ c.q := by positivity
  have ho := he.1.out
  cases e with
  | no => exact he
  | u r =>
    simp only [evU, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨P, x, a, b, d⟩ := he.round' h1 h2 h3
    have b2 := b.smul (2 ^ r)
    rw [abs_of_nonneg (by positivity)] at b2
    refine ⟨he.1, P, 2 ^ r * x, a, by push_cast at b2; exact b2, d⟩
  | z n =>
    simp only [evU, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨-, P, u, a, b, d⟩ := he
    have v0 : c.val s 0 = 0 := v_eq hc hs h3 (by simpa using Rp.const (c.pt hc s hs 0 z01) 0) (by simp)
    have b1 := b.cen_le (Cfg.szVV hc hs) h1 h2
    have b2 : u - cen c.w S.U ≤ nv c.w c.VV (S.U - cen c.w S.U) := (abs_le.1 b1).2
    have h5 : (cen c.w S.U : ℝ) + nv c.w c.VV (S.U - cen c.w S.U) + S.e ≤ -(n * F.D0 c) := by exact_mod_cast h4
    have hP : P ≤ -n := by
      have := (abs_le.1 d).2
      have h6 : (F.D0 c : ℝ) * P ≤ F.D0 c * (-n) := by linarith
      exact le_of_mul_le_mul_left h6 hDr
    refine ⟨EnF.of_enc ⟨?_, ho.y, ho.z⟩, P, u, a, b, d⟩
    show |2 ^ c.q * Φ t0 v 0 - c.val s 0| ≤ _
    rw [v0, sub_zero, a, abs_of_pos (by positivity)]
    refine le_trans ?_ (expn_ub n c.q)
    gcongr
  | t n sh r =>
    simp only [evU] at h ⊢
    generalize hR : rnn c.w c.VV c.VV r S.U = R at *
    generalize hA : cE ^ n * 2 ^ (c.q - sh) / 2 ^ (150 * n) = A at *
    generalize hDr' : F.D0 c / 2 ^ r = Dr at *
    generalize hN : rnn c.w c.VV c.V 170 (↑A * (R + ↑((n + 1) * Dr)) * ((2 ^ 170 / Dr : ℕ) : ℤ)) = N at *
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩ := h
    obtain ⟨P, x, a, b, d⟩ := he.round' a1 a2 a3
    generalize S.e + nv c.w c.VV (S.U - 2 ^ r * R) = e at *
    have b2 := b.smul (2 ^ r)
    rw [abs_of_nonneg (by positivity)] at b2
    have hD2 : (Dr : ℝ) * 2 ^ r = F.D0 c := by exact_mod_cast a6
    have rN := (Cfg.rpV hc hs z01 a7).1
    have k : ∀ m : ℕ, Rp (c.pt hc s hs 0 z01) (c.D + c.DH) (c.J + c.JH) (nv c.w c.VV R + m) (R + (m : ℤ)) (x + m) := fun m => by
      have := b.add ((Rp.const (c.pt hc s hs 0 z01) m).mono (Nat.zero_le (c.D + c.DH)) (Nat.zero_le (c.J + c.JH)) le_rfl)
      rw [Nat.abs_cast] at this; exact_mod_cast this
    have rR := vv_abs hc hs a8 (((rN.mono (Nat.le_add_right _ c.DH) (Nat.le_add_right _ c.JH) le_rfl).smul Dr).sub
      ((k ((n + 1) * Dr)).smul A) |> fun h => by rw [mul_comm N]; exact h) (by
        rw [Nat.abs_cast, Nat.abs_cast]; push_cast at a12 ⊢; linarith)
    have rW := vv_abs hc hs a9 (k (n * Dr)) (by push_cast at a13 ⊢; linarith)
    have vN : c.val s (2 ^ sh * N) = 2 ^ sh * c.val s N := by
      have := rN.smul (2 ^ sh)
      rw [abs_of_nonneg (by positivity)] at this
      have h := v_eq hc hs a10 this (by exact_mod_cast a14)
      push_cast at h; exact h
    obtain ⟨E1, E2⟩ := expn_bd (k := c.q - sh) hA.symm a5
    push_cast at rR rW
    have key := rest_real (E := 2 ^ (c.q - sh) * Real.exp (-n)) (A := A) (D := F.D0 c) (P := P) (u := 2 ^ r * x) (n := n) (e := e)
      (W := (nv c.w c.VV (R + (n * Dr : ℕ)) * 2 ^ r + e : ℕ)) (r1 := (nv c.w c.VV (N * Dr - A * (R + ((n + 1) * Dr : ℕ))) * 2 ^ r : ℕ)) (N := c.val s N)
      (by positivity) E1 E2 hDr d (by
        have : (2 : ℝ) ^ r * x + n * F.D0 c = (x + n * Dr) * 2 ^ r := by rw [← hD2]; ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)]
        push_cast
        gcongr) (by exact_mod_cast a11) (by
        have : c.val s N * F.D0 c - A * (2 ^ r * x + (n + 1) * F.D0 c) = (Dr * c.val s N - A * (x + (n + 1) * Dr)) * 2 ^ r := by
          rw [← hD2]; ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)]
        push_cast
        gcongr)
    have e3 : (2 : ℝ) ^ c.q * Φ t0 v 0 = 2 ^ sh * (2 ^ (c.q - sh) * Real.exp (-n) * Real.exp (P + n)) := by
      rw [a, mul_assoc, ← Real.exp_add, show -(n : ℝ) + (P + n) = P by ring, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' a4]
    refine ⟨EnF.of_enc ⟨?_, ho.y, ho.z⟩, P, 2 ^ r * x, a, by push_cast at b2; exact b2, d⟩
    show |2 ^ c.q * Φ t0 v 0 - c.val s (2 ^ sh * N)| ≤ (((_ : ℕ) * 2 ^ sh : ℕ) : ℝ)
    rw [vN, e3, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ sh), mul_comm, Nat.cast_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_of_mul_le_mul_right (key.trans ?_) (by positivity : (0 : ℝ) < (F.D0 c : ℝ) ^ 2)
    have dv : ∀ a : ℕ, (a : ℝ) ≤ (((a / F.D0 c ^ 2 : ℕ) : ℝ) + 1) * (F.D0 c : ℝ) ^ 2 := fun a => by
      have := (Nat.lt_div_mul_add (a := a) (b := F.D0 c ^ 2) (by positivity)).le
      have h2 : (a : ℝ) ≤ ((a / F.D0 c ^ 2 * F.D0 c ^ 2 + F.D0 c ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2 ⊢; linarith
    refine le_trans (le_of_eq ?_) (dv _)
    push_cast; ring
end Chem

namespace Chem
open Set
variable {c : Cfg} {s : ℝ × ℝ} {F : Fd}
variable {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {t0 : ℝ}

lemma stU_sound {hc : CfgOk c} {hs : Sq s} (C : CF F Φ) (hF : F.pure = true) (hv : ∀ i, 0 ≤ v i) {S : SU} {d : SF6}
    {xs ys zs : List ℤ} (h : (stU F c S d (S.s.s.x :: xs) (S.s.s.y :: ys) (S.s.s.z :: zs)).1 = true) (ht0 : 0 ≤ t0)
    (he : EnU F hc Φ v hs S t0) :
    2 ^ 20 / 2 ^ c.h ≤ c.vH s d.H / 2 ^ c.h ∧
    (∀ σ ∈ Icc 0 (c.vH s d.H / 2 ^ c.h), Φ (t0 + σ) v ∈ Box) ∧
    EnU F hc Φ v hs (stU F c S d (S.s.s.x :: xs) (S.s.s.y :: ys) (S.s.s.z :: zs)).2 (t0 + c.vH s d.H / 2 ^ c.h) := by
  simp only [stU, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := stF6_sound hc hs C hv h1 ht0 he.1
  obtain ⟨-, P, u, a, b, e⟩ := he
  have hy : ∀ x ∈ S.s.s.y :: ys, nok c.w c.m c.V x = true := by
    simp only [stF6, Bool.and_eq_true, allOk, List.all_eq_true] at h1
    tauto
  have hH : nok c.w c.m c.VH d.H = true := by
    simp only [stF6, Bool.and_eq_true] at h1
    tauto
  generalize (stF6 F c S.s d (S.s.s.x :: xs) (S.s.s.y :: ys) (S.s.s.z :: zs)).2.2 = B at *
  generalize S.s.s.y :: ys = ly at *
  have p20 : (0 : ℝ) < 2 ^ 20 / 2 ^ c.h := by positivity
  have hHp : 0 < c.vH s d.H := by
    have := p20.trans_le g1
    exact (div_pos_iff_of_pos_right (by positivity)).1 this
  have rH := (Cfg.rpH hc hs z01 hH).1
  have hHa : c.vH s d.H ≤ nv c.w c.VH d.H := by
    obtain ⟨-, k1, k2⟩ := Cfg.rpH hc hs z01 hH
    have h3 := k2.abs_le (Cfg.szH hc hs z01) hH k1
    exact (le_abs_self _).trans h3
  have hd : 0 < F.d := by exact_mod_cast C.o.d
  obtain ⟨P', a', e'⟩ := step_log C hF hd hv ht0 (Q := 2 ^ c.q) (Qh := 2 ^ c.h) (H := c.vH s d.H) (hM := nv c.w c.VH d.H)
    (B := B) (Λ := lcu (c.N + 1)) (l := ly.map (c.val s)) (by positivity) (by positivity) hHp hHa (by positivity) (by positivity) g2 g4 a
  refine ⟨g1, g2, g3, P', u + c.vH s d.H * (F.f0.cx * (lcu (c.N + 1) * 2 ^ c.q) + F.f0.cxy * (lcu (c.N + 1) * ri 1 0 (ly.map (c.val s)))), a', ?_, ?_⟩
  · have r1 := Rp.ig (P := c.pt hc s hs 0 z01) (D := c.D) (J := c.J) (L := lcu (c.N + 1)) ly 0 (f := c.val s) (m := fun x => (nv c.w c.V x : ℤ))
      (fun x hx => (Cfg.rpV hc hs z01 (hy x hx)).1) (fun k hk => by
        rw [zero_add]; exact lcu_dvd _ _ (hk.trans_le h2))
    have r2 := ((Rp.const (c.pt hc s hs 0 z01) (F.f0.cx * (lcu (c.N + 1) * 2 ^ c.q))).mono (Nat.zero_le c.D) (Nat.zero_le c.J)
      (M' := |F.f0.cx| * (lcu (c.N + 1) * 2 ^ c.q)) (by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ lcu (c.N + 1) * 2 ^ c.q)])).add (r1.smul F.f0.cxy)
    have hDa := hc.D; have hJb := hc.J
    have r3 := rH.mul r2 (by show c.DH + c.D < c.a; omega) (by show c.JH + c.J < c.b; omega)
    rw [add_comm c.DH, add_comm c.JH] at r3
    have r4 := b.add r3
    push_cast at r4
    exact r4
  · have eD : (F.D0 c : ℝ) = F.d * (2 ^ c.q * 2 ^ c.h) * lcu (c.N + 1) := by unfold Fd.D0; push_cast; ring
    rw [eD] at e ⊢
    push_cast [natAbs_cast]
    calc _ = |(F.d * ((2 : ℝ) ^ c.q * 2 ^ c.h) * lcu (c.N + 1) * P - u) + (F.d * ((2 : ℝ) ^ c.q * 2 ^ c.h) * lcu (c.N + 1) * P' -
        (F.d * ((2 : ℝ) ^ c.q * 2 ^ c.h) * lcu (c.N + 1) * P + c.vH s d.H * (F.f0.cx * (lcu (c.N + 1) * 2 ^ c.q) + F.f0.cxy * (lcu (c.N + 1) * ri 1 0 (ly.map (c.val s))))))| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add e e')

lemma SU.rnd_sound {hc : CfgOk c} {hs : Sq s} {S S' : SU} (he : EnU F hc Φ v hs S t0) (h : S.rnd c S' = true) : EnU F hc Φ v hs S' t0 := by
  simp only [SU.rnd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h7 : ((S.e + nv c.w c.VV (S.U - S'.U) : ℕ) : ℝ) ≤ S'.e := by exact_mod_cast h5
  obtain ⟨-, P, u, a, b, e⟩ := he.round h6 h2 h3 h4
  exact ⟨he.1.rnd hc hs h1, P, u, a, b, e.trans h7⟩

/-- as `GoodF`, for states with the logarithm -/
def GoodU (F : Fd) (c : Cfg) (hc : CfgOk c) (S S' : SU) (T : ℝ × ℝ → ℝ) : Prop :=
  Continuous T ∧ ∀ Φ, CF F Φ → ∀ s, ∀ hs : Sq s, ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∀ t0, 0 ≤ t0 →
    EnU F hc Φ v hs S t0 → 2 ^ 20 / 2 ^ c.h ≤ T s ∧ (∀ σ ∈ Icc 0 (T s), Φ (t0 + σ) v ∈ Box) ∧
      EnU F hc Φ v hs S' (t0 + T s)

lemma GoodU.comp {hc : CfgOk c} {S S' S'' : SU} {T T' : ℝ × ℝ → ℝ} (h : GoodU F c hc S S' T) (h' : GoodU F c hc S' S'' T') :
    GoodU F c hc S S'' (fun s => T s + T' s) := by
  refine ⟨h.1.add h'.1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 Φ C s hs v hv t0 ht0 he
  have hp : (0 : ℝ) < 2 ^ 20 / 2 ^ c.h := by positivity
  obtain ⟨b1, b2, b3⟩ := h'.2 Φ C s hs v hv (t0 + T s) (by linarith) a3
  refine ⟨by linarith, fun σ hσ => ?_, by rw [← add_assoc]; exact b3⟩
  by_cases h1 : σ ≤ T s
  · exact a2 σ ⟨hσ.1, h1⟩
  · have := b2 (σ - T s) ⟨by linarith, by linarith [hσ.2]⟩
    rwa [show t0 + T s + (σ - T s) = t0 + σ by ring] at this

lemma GoodU.post {hc : CfgOk c} {S S' S'' : SU} {T : ℝ × ℝ → ℝ} (h : GoodU F c hc S S' T)
    (h' : ∀ Φ, CF F Φ → ∀ s, ∀ hs : Sq s, ∀ v t0, EnU F hc Φ v hs S' t0 → EnU F hc Φ v hs S'' t0) : GoodU F c hc S S'' T :=
  ⟨h.1, fun Φ C s hs v hv t0 ht0 he => by
    obtain ⟨a1, a2, a3⟩ := h.2 Φ C s hs v hv t0 ht0 he
    exact ⟨a1, a2, h' Φ C s hs v _ a3⟩⟩

lemma stepU_good {hc : CfgOk c} (hF : F.pure = true) {S : SU} {d : SF6 × Ev} (h : (stepU F c S d.1).1 = true)
    (h' : (evU F c d.2 (stepU F c S d.1).2).1 = true) :
    GoodU F c hc S (evU F c d.2 (stepU F c S d.1).2).2 (fun s => c.vH s d.1.H / 2 ^ c.h) :=
  GoodU.post (S' := (stepU F c S d.1).2)
    ⟨(c.vH_cont d.1.H).div_const _, fun _ C _ _ _ hv _ ht0 he => stU_sound C hF hv h ht0 he⟩
    (fun _ C _ _ _ _ he => evU_sound C h' he)

lemma runU_good (hc : CfgOk c) (hF : F.pure = true) : ∀ (l : List (SF6 × Ev)) (d : SF6 × Ev) (S S' : SU),
    runU F c (d :: l) S S' = true → ∃ T, GoodU F c hc S S' T
  | [], d, S, S', h => by
    simp only [runU, Bool.and_eq_true] at h
    exact ⟨_, (stepU_good hF h.1.1 h.1.2).post fun _ _ _ _ _ _ he => SU.rnd_sound he h.2⟩
  | e :: l, d, S, S', h => by
    rw [runU] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨T, hT⟩ := runU_good hc hF l e _ S' h.2
    exact ⟨_, (stepU_good hF h.1.1 h.1.2).comp hT⟩

def GoesU (F : Fd) (c : Cfg) (S S' : SU) : Prop := ∃ hc : CfgOk c, ∃ T, GoodU F c hc S S' T

lemma goesU_of (hc : cfgOk c = true) (hF : F.pure = true) {l : List (SF6 × Ev)} {S S' : SU} (hl : l ≠ [])
    (h : runU F c l S S' = true) : GoesU F c S S' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l => exact ⟨cfgOk_spec hc, runU_good (cfgOk_spec hc) hF l d S S' h⟩

lemma GoesU.trans {S S' S'' : SU} (h : GoesU F c S S') (h' : GoesU F c S' S'') : GoesU F c S S'' := by
  obtain ⟨hc, T, h⟩ := h
  obtain ⟨_, T', h'⟩ := h'
  exact ⟨hc, _, h.comp h'⟩

lemma step6_good (hc : CfgOk c) {S : Sf} {d : SF6} (h : (step6 F c S d).1 = true) :
    GoodF F c S (step6 F c S d).2 (fun s => c.vH s d.H / 2 ^ c.h) :=
  ⟨(c.vH_cont d.H).div_const _, fun _ C _ hs _ hv _ ht0 he => by
    obtain ⟨a, b, e, -⟩ := stF6_sound hc hs C hv h ht0 he
    exact ⟨a, b, e⟩⟩

lemma run6_good (hc : CfgOk c) : ∀ (l : List SF6) (d : SF6) (S S' : Sf),
    run6 F c (d :: l) S S' = true → ∃ T, GoodF F c S S' T
  | [], d, S, S', h => by
    simp only [run6, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := step6_good hc h.1
    refine ⟨_, h1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h2 Φ C s hs v hv t0 ht0 he
    exact ⟨a1, a2, a3.rnd hc hs h.2⟩
  | e :: l, d, S, S', h => by
    rw [run6] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨T, hT⟩ := run6_good hc l e _ S' h.2
    exact ⟨_, (step6_good hc h.1).comp hT⟩

lemma goes6_of (hc : cfgOk c = true) {l : List SF6} {S S' : Sf} (hl : l ≠ []) (h : run6 F c l S S' = true) : GoesF F c S S' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l => exact run6_good (cfgOk_spec hc) l d S S' h

lemma EnU.start (hc : CfgOk c) (hs : Sq s) {S : St} (h : startOk c S = true) (he : Enc c Φ v s S t0) :
    EnU F hc Φ v hs ⟨⟨S, idF⟩, 0, 0, 0⟩ t0 := by
  simp only [startOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨EnF.of_enc he, 0, 0, ?_, ?_, by simp⟩
  · have h5 := v_eq hc hs h3 (Rp.const (c.pt hc s hs 0 z01) (2 ^ c.q)) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h4)
    have h6 := he.x
    rw [h1, h2, h5] at h6
    push_cast at h6
    have h7 := abs_eq_zero.1 (le_antisymm h6 (abs_nonneg _))
    have p : (0 : ℝ) < 2 ^ c.q := by positivity
    rw [Real.exp_zero]
    nlinarith [mul_left_cancel₀ p.ne' (show (2 : ℝ) ^ c.q * Φ t0 v 0 = 2 ^ c.q * 1 by linarith)]
  · simpa using (Rp.const (c.pt hc s hs 0 z01) 0).mono (Nat.zero_le (c.D + c.DH)) (Nat.zero_le (c.J + c.JH)) (M' := 0) (by simp)

/-- from the section through the runs with and without the logarithm -/
lemma GoesU.goes {S : St} {S1 : SU} {S' : Sf} (h0 : startOk c S = true) (h : GoesU F c ⟨⟨S, idF⟩, 0, 0, 0⟩ S1)
    (h' : GoesF F c S1.s S') : Goes F c S S'.out := by
  obtain ⟨hc, T, h1, h2⟩ := h
  have g : GoodF F c ⟨S, idF⟩ S1.s T := ⟨h1, fun Φ C s hs v hv t0 ht0 he => by
    obtain ⟨a1, a2, a3⟩ := h2 Φ C s hs v hv t0 ht0 (EnU.start hc hs h0 (by simpa [Sf.out, idF, Tr.adot] using he.out))
    exact ⟨a1, a2, a3.1⟩⟩
  exact GoesF.goes (GoesF.trans ⟨T, g⟩ h')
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

lemma em_sum (m : Fin 10) : ∑ j, em m j = ∑ j, en m j := rfl

lemma en_two (m : Fin 10) : ∑ j, en m j ≤ 2 := by revert m; decide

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
def fd : Fd := ⟨2800,⟨0,-800,0,0,0,920,0,0,0,0⟩,⟨0,0,0,66,0,-660,0,0,0,0⟩,⟨0,0,0,-280,0,0,0,49,0,0⟩⟩
set_option maxRecDepth 100000 in
def cfgA : Cfg := ⟨290,65,7,266,112,34,28,24,2,16,2⟩
set_option maxRecDepth 100000 in
def bxA : Bx := ⟨20255150045143531442396481122729984,1708265666456522690375740920168448,51922968585348280532762361856⟩
set_option maxRecDepth 100000 in
def ggA : Crv := ⟨18692268690725379462709786785192346,1,[0x2b27340ed8b104000000000000000,0x115ab93b2e793a000000000000000,0x1ac620b2fc3ac100000000000000,-0xe38ae079732288000000000000,0x1a816dbe013a85000000000000,-0x5748f2c0ec0a3c00000000000,0x1602e2738db26500000000000,-0x5e2000941dcbbc0000000000,0x19891088579e9b0000000000,-0x6eba13cb9c7dd4000000000,0x1cd904e1bf65e2000000000,-0x7a74ddfec1104c00000000,0x2c4bce7697867600000000,-0xc41d27a17f25f80000000]⟩
set_option maxRecDepth 100000 in
def stA_0 : St := ⟨2^112*pk2 290 65 [[1]],2^73*pk2 290 65 [[0x1f353f7ced9,180869662769]],pk2 290 65 [[0x3086e669f0cb94eb2238b656f825e,0x60948c3bd536ae69ac2d5bf3a704,0x2d11282e62b4d3c6593d2b065b8,-0x71e86b9f138e2abc205a04c06,0x3b9407f2f35add60c81f3dfd,-0x37ecad7d45c8f3a268156e6,0x42b2cd893fa492601ee84c,-0x56011f6517ee16255a46b,0x70c8bfcec224e903bf30,-0x93beaaf071c721e6e81,0xdb7760f4831bf0612b,-0xfb9001f9278077328,-0x62ea2e25dd72f876,-0x6cce7848d78b6140],[0xa7c5ac471b47880000000000]],0,0,16777216⟩
set_option maxRecDepth 100000 in
def sA_0 : SU := ⟨⟨stA_0,idF⟩,0,0,0⟩
set_option maxRecDepth 100000 in
def sA_1 : SU := ⟨⟨⟨2^34*pk2 290 65 [[0xcd3591e519d20a9e170e,0x108b20bfc9defe28d0a9,0x3ded738334fd11284,0x7bce5b02f04437908,-0x9e8b51465b53eecb,0xe3bad2d9639369f,-0x18e92f3950d0688,0x276cbf8e65c413,-0xf23654cbddcfa,0xfcdf4d1ecb54,0x58095829d8df,-0x3424dd2c70a,269747518255,-23853662707,1979083411,-183521648,-246639,6924306,-1022299,51823,-3287,-48,23,-4,1],[0x1110e2e33b8986c,-0xcd227e6e23707,0x1a7c43574f2f4,-0x26b7480d6109,0x382af884f55,-360803076804,32885216694,-3281831880,-536898264,204594892,-14642016,1226841,-89883,4392,94,-75,15,-2],[2239372135,-387533354,60209434,-8426334,1102312,-139167,17161,-2098,220,-16,1]],2^33*pk2 290 65 [[0xd4519cb04a926ef637b2,0x155709beabff43b3e972,-0x63d86ef385233a84e9,-0x2dffe4fea87fb7be4,0xfae6a0896138bda,0x25529413133d810,-0x3ebc030523377f,0x147fe2d2c342a8,0x1adffffaf4f0a4,-0x3f285737a3b67,-0x65c4721ef7b4,0x241b7c1d659,-212419592407,23573777228,-2448691059,303742414,-20164201,-4582802,875511,-52856,4046,6,-14,3,-1],[0x17a44cbf9105828,-0x18df8c8484a0ee,0x19357015b4b9f,-0x22ca3d8717c3,0x313e01c6649,-308477427325,30323552210,-3036830413,568178482,-82362354,3522126,-506653,55759,-4748,384,-27,-1,1],[-3609706938,656230184,-106503512,15586311,-2138945,283775,-36836,4741,-547,51,-5]],2^31*pk2 290 65 [[0x58ba2f2b271b2622804df,0xc0f383891dd307e84b7e,0x564e74e9dd2e2cb22ee,-0x75f9d87f3a4c2c121,-0x6ab07a9e16aa7bfe,0x14489a306809237c,-0x2a31a636fb15490,0x5de055d4e1e6cd,0xa8eef51188380,-0x31ce37febb0a9,-0x17fb8d6e0a81,-552903426896,-22927231692,-2430456295,-122717168,37663562,-14852627,3696585,-162322,-30519,1400,-85,11,-1],[0x118e85a4a01ce51ed,0x36c0afc167deb73,-0x591d6547b6722c,0x901dcc50df839,-0xef50cc44bae3,0x19da5a9fd793,-0x2dce93d0b30,365350061165,-20687713283,-1942709183,175682770,-15571000,1327939,-105811,7152,-252,-29,6,-1],[1074945191,-206923270,29768352,-3939725,492977,-59696,7103,-838,95,-9,1]],59548203937,34766290784,12195916737⟩,⟨⟨-884,-1024,-203⟩,⟨1024,-813,-331⟩,⟨156,-465,1024⟩⟩⟩,2^122*pk2 290 65 [[0x1afebff19dd25a978ccd,0x1de292d55a1d91e78f9,-0x12d64b7aae238f1f53,0x1dfd186fd8b7e06cd,-0x333dce8c95404873,0x5769801d4bbb427,-0x9dbd89ddb2a5d7,0x11e4d225276130,-0x34c4fe4de3e2b,0x669e31fbce51,906923326270,-299391436977,25817452493,-2816175610,345991585,-44921216,3521392,451534,-94553,3357,-208,8,1],[0x1ed433c2afd852,-0x3eed1261744df,0x806e2d4b62d3,-0xfd02e327a28,0x1e72df461fb,-251174392122,30209628586,-3677597635,380880306,-27947558,2248605,-199474,18215,-1718,167,-17,2],[-91280692,23661272,-4850044,860469,-140010,21559,-3195,462,-63,8,-1]],726755658207746600798196690441838585462560707175957953249280,0x85aecede4ee874ef75a66625f0f17b1a0⟩
set_option maxRecDepth 100000 in
def dtA_0 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[6307151563,-202361293,21535455,-1754287,146033,-13920,1382,-137,18]],⟨⟨-1024,-938,-136⟩,⟨915,-1024,-228⟩,⟨67,-352,1024⟩⟩,761484288,702886912,260196864,76,24,34⟩,.no),
(⟨pk2 290 65 [[6150722774,-314497994,28340839,-2633040,241576,-23727,2470,-274,17]],⟨⟨-1024,-970,-147⟩,⟨940,-1024,-248⟩,⟨81,-387,1024⟩⟩,3659325440,2105886720,922556416,48,18,22⟩,.no),
(⟨pk2 290 65 [[6221222164,-432806468,41164467,-4107669,415721,-43545,4521,-543,136]],⟨⟨-1022,-1024,-175⟩,⟨1024,-970,-294⟩,⟨119,-453,1024⟩⟩,320361*2^15,5894127616,2852155392,40,22,19⟩,.no),
(⟨pk2 290 65 [[6065323793,-522760986,56638340,-6192171,687926,-77750,9009,-1158,74]],⟨⟨-946,-1024,-192⟩,⟨1024,-883,-317⟩,⟨140,-465,1024⟩⟩,717643*2^15,12168478720,5563850752,27,22,15⟩,.no),
(⟨pk2 290 65 [[6204051782,-635501218,79691655,-9719934,1189669,-145429,17870,-2119,77]],⟨⟨-884,-1024,-203⟩,⟨1024,-813,-331⟩,⟨156,-465,1024⟩⟩,160155*2^18,2781*2^23,9702391808,22,25,14⟩,.no)]
set_option maxRecDepth 100000 in
def sA_2 : SU := ⟨⟨⟨2^44*pk2 290 65 [[0x33712aa8d9a92742ec,0x7a878a7874f95f56c,-0x2295eba194a7e993,-0x33d796a2a285eb4,0x1e21e3e5eee8932,-0x446a8d9d404729,-0x28cf54d2e3ae7,0x2d3ee0a713f32,-0x634348b63fbb,-0xd85161f0cf4,0x33fde614863,-73183785214,-76096235299,10652987420,513540295,-370047445,31727735,7800415,-1714636,-120377,41811,-1633,-852,138,9],[0x94e5647cfa08,-0x4e117fdb8f0,-145587950407,145303762161,-21674961713,111846334,592065423,-105091199,-4143109,4809306,-138142,-61938,8203,341,-212,10,5],[5220096,-1118687,177217,-23896,2488,-132,-14,3]],2^43*pk2 290 65 [[0xcdd4ff181aa389c6e,0x1b2130c29b0aba74a,0x40e011b78049d37,-0x755fbdea8330e3b,0x7a0fcec8c9593f,0x14112650fc93bc,-0x6c5b38b10aa01,0x8706dae1c3f6,0x354807b8d70a,-0xfa6a3abd1cd,-0x35efc409164,264256818162,47412968057,-9896552295,45773232,289244825,-35578057,-6400199,1792761,139391,-41785,1143,930,-136,-12],[0x4838aff7c566,-0x7fe002a782d,0xe94f5b52f5,-113818113886,7381046543,702173417,-209322004,-1552011,8743704,-1290490,-70993,33328,289,-852,75,20,-5],[-11216644,2854904,-541616,83830,-9774,638,28,-9]],2^42*pk2 290 65 [[0x93c8f8772a18ee6a38,0x1820733c814e1bb1d8,0x9758808b6073adef,-0x90b09f2a6622fc8,0x1e0818662eb41ea,-0x2ebb63de5511e0,-0x61fb04882c2bc,0x2c28b8ad99bd7,-0x338a7c65eb67,-0x1608c15c5379,-488085599425,63387880191,-13858375786,658909201,233909790,-42848561,-1132098,1008163,-14705,-14692,1518,223,-51,-1,2],[0x1cf0bf1df4b4ec,0x127ee91790c83,-0x20854728c147,0x1788969a766,331057152264,-86536019241,4396733943,2088179973,-442416712,-25402868,3027348,-103875,-34176,6171,-34,-123,12,1],[457223,-131013,25252,-4296,607,-59,2]],0x15ba93b9ad9d,0x1bd5d59a07f3,0x454bd201fba2⟩,⟨⟨-319,-224,1024⟩,⟨-315,-1024,-308⟩,⟨1024,-385,224⟩⟩⟩,2^122*pk2 290 65 [[0x1b0ee24963a3efb42146,0x372f8a7989d1d384a4b,-0x514cd5f46cc5429865,0x761e0643383f387b3,-0x74b193d249fd1bc,-0x237b06e26c00dd67,0x53aae4cde0fa192,0x53a397652bc464,-0x399f04bf2d5d64,0x47c4ce1d8dc85,0x65071a2b5e4d,-0x1965fabeb48f,-66913643933,581335356746,-61615841515,-9870949636,2921067218,80053117,-104576176,278448,2051213,-181014,-31760,7946,119,-235,17,5,-1],[0x430f968f4d161b,-0xc2e490e2ad7d1,0x1ee088c62e2f2,-0x3e46384daa3f,0x512aa3eb8de,9746694335,-68362631916,1846197067,2340991450,-300237803,44693781,-5331157,198755,57286,-8181,-737,304,-14,-5,1],[-1026388789,372924693,-92879698,17532214,-2483413,231374,-6061,-1433,18,46,-16,3]],774705056319151691921329792242725673544193492331018550509568,0x11927659397748ec61cc44915155e7116160⟩
set_option maxRecDepth 100000 in
def dtA_1 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[6445774744,-776374635,112740156,-15316853,2030258,-257627,30224,-2930,223]],⟨⟨-716,-1024,-224⟩,⟨1024,-631,-354⟩,⟨197,-442,1024⟩⟩,149749*2^19,842455*2^16,71321*2^18,26,33,15⟩,.no),
(⟨pk2 290 65 [[6833397216,-961329946,157960758,-22740092,2925794,-296502,10870,6209,-2061]],⟨⟨-199,-1024,-259⟩,⟨1024,-105,-375⟩,⟨324,-297,1024⟩⟩,787043*2^18,789459*2^18,2887*2^24,25,51,17⟩,.no),
(⟨pk2 290 65 [[6895253441,-1089399864,185193037,-22910522,1302967,377538,-171885,43927,-7160]],⟨⟨-151,1024,-273⟩,⟨-1024,-227,-373⟩,⟨-413,190,1024⟩⟩,307243*2^22,953671*2^21,618489*2^20,12,44,19⟩,.no),
(⟨pk2 290 65 [[6618407079,-1057755325,149503013,-3862059,-4537961,1524346,-257970,458,11088]],⟨⟨-302,-225,1024⟩,⟨-352,-1024,-305⟩,⟨1024,-418,197⟩⟩,410665*2^24,653667*2^24,544357*2^25,20,14,36⟩,.no),
(⟨pk2 290 65 [[6621896032,-908908429,62967955,20874483,-7017496,671347,178502,-71454,7003]],⟨⟨-319,-224,1024⟩,⟨-315,-1024,-308⟩,⟨1024,-385,224⟩⟩,17187*2^30,399663*2^26,763013*2^26,16,8,25⟩,.no)]
set_option maxRecDepth 100000 in
def sA_3 : SU := ⟨⟨⟨2^47*pk2 290 65 [[0x334e458579bc2e9e8,0x93521e92c0dfb299,0x4c76a01686133db,-0xb1e5eeca5ff04a,-0x61c8d38b24f5b,0x18947ce5b566b,0x519435b814f,-0x42b0e68b411,87964856936,73791192470,2567453122,-398199307,-10635512,3302957,31740,-32402,-5,337,5,-3],[0x12ad4cae3aab,466072700125,-76958889944,2391831032,654971196,-55338796,-4043665,700066,20295,-6667,-310,72,0,-1],[1143111,-205627,24078,-1688,82,-10,2]],2^45*pk2 290 65 [[0x11e4e9c5bbed70bf0,-0x74d5bf492acf92c,0x114f49612f87c4c,-0x28028beb1199a7,0x1ea3ef9e8e861,0x1683adcbba9d,0x16bd9a552b3,-189711552531,-76516325917,12111621653,607819265,-65804862,-17272656,278542,171984,5598,-1598,-120,19,2],[0x1ae9a45f1cc4,-0x280a31c70d9,233328636780,-9907971820,122751452,-57434997,15276292,-1731083,93799,-7675,297,-17,3],[-6456418,1428073,-207904,20753,-1586,122,-13,1]],2^46*pk2 290 65 [[0x6b142afe48c639f51,0x127cf1a95cddeeeed,0xc5f7665497c794f,-0x8b7f5627925107,-0x4ca613b7b5142,0x10692ec9652cd,0x1019ad01fc2,-0x299c28bd7a9,108217734118,47741836168,2089201227,-108759094,-4206799,691747,10949,-5897,-42,53,3],[0x14f405ed82eda,0x108d33547f1d,-858012540600,-60623588097,6620084360,227084401,-49177177,-2975663,859186,45252,-2383,-156,16,1],[78494,-18435,2730,-256,16,-1]],0x1a538558b0fe2,0x11b7fcf6d5197,0x998e70e241ca⟩,⟨⟨-1024,-549,208⟩,⟨319,-109,1024⟩,⟨-515,1024,221⟩⟩⟩,2^122*pk2 290 65 [[0xaefef584ffcf1ed907a,0x4287165752c21f682dc,-0x3cfc304308b2e7cfe7,0x35b70e074cddd021,0x33b9f40f971f00c9,-0x3736422e75c197,-0x7c36db9501c7af,0x333649c464e7d,0x18383e8abd183,0x8be2cb746ca,-973719193460,76733570561,204148165,-310018329,-11829797,-1257732,747926,-42124,-3226,-176,34,31,-36,-5,33,-25,2,1],[0x86f285c0101acc,-0x1527cd1d631e9b,0x2815ba123c954,-0x324d9fb98206,0x2d0d281ff54,-189866035633,22189385861,-2217426560,55258356,2638191,-1059074,103416,-8651,1097,-137,28,-14,10,-19,4],[-4479074856,1307491295,-238274151,30417696,-2894582,215138,-13720,786,40,-44,12,-2,1]],385039393948468052179730034190460239841909266586990513487872,0x150169cf50b4d818fb82ebb5947545997f930⟩
set_option maxRecDepth 100000 in
def dtA_2 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[7240648274,-697457096,-20209338,26890573,-2550500,-714804,203185,6269,-9204]],⟨⟨-333,-224,1024⟩,⟨-272,-1024,-309⟩,⟨1024,-345,251⟩⟩,492055*2^26,635477*2^26,680643*2^27,15,8,22⟩,.no),
(⟨pk2 290 65 [[8852547806,-478922023,-60018887,17899945,705697,-516353,747,15964,-829]],⟨⟨-338,-225,1024⟩,⟨-255,-1024,-309⟩,⟨1024,-329,261⟩⟩,655773*2^26,93363*2^29,485247*2^28,16,11,21⟩,.no),
(⟨pk2 290 65 [[11034255980,-281117062,-63829365,10566830,744812,-186370,-11785,3220,397]],⟨⟨-361,-236,1024⟩,⟨-152,-1024,-308⟩,⟨1024,-235,316⟩⟩,524923*2^27,1009885*2^26,84913*2^31,22,12,21⟩,.no),
(⟨pk2 290 65 [[12992414680,-142416780,-63597914,7689162,463017,-121385,-1643,1503,-75]],⟨⟨-1024,-524,205⟩,⟨316,-131,1024⟩,⟨-483,1024,236⟩⟩,942607*2^28,473873*2^28,1315*2^36,19,27,18⟩,.no),
(⟨pk2 290 65 [[15473393802,-35686124,-72554682,6289278,525349,-103471,-2370,1475,-56]],⟨⟨-1024,-549,208⟩,⟨319,-109,1024⟩,⟨-515,1024,221⟩⟩,39831*2^33,755809*2^28,928185*2^27,19,27,19⟩,.no)]
set_option maxRecDepth 100000 in
def sA_4 : SU := ⟨⟨⟨2^50*pk2 290 65 [[0x11483fea7295102d,0x2405df2acf58456,0x190d9db40779f1,-0x86be035e5c4,-0x13403047a5de,-940470209371,92901270321,6143090438,335268353,205846137,8207753,-84610,2282,-3590,127,8],[0x1310786e22b,66147504768,238982026,-229099430,8234801,-377427,65186,-2317,-24,135,-11,1],[343456,-19605,94,-49,18,-2]],2^49*pk2 290 65 [[0x154b2ae3e8d427ce,0x999cf5b5ea8f9d,0x163ae18b88c0fb,-0x2f6ca04e82cf4,0x34304d047588,-948534220739,-175871949008,19877888328,-1996918851,126842042,-19086218,1696446,-115341,5859,-226,-1,2],[0x31e3c1fce3b,-195852200861,2737645450,148367368,39036643,-8817293,935231,-84212,7357,-740,59,-3],[-1456570,133490,-8944,1023,-148,16,-1]],2^50*pk2 290 65 [[0x32ea24cbc0b5fe73,0x7c065d20464acb6,0x535a069a136228,-0x64c19b58a804,-0xfa532ee0705,-0x21f4cabaae9,116733793710,11177280803,419372601,269704639,18903239,-44182,-8237,-2689,-91,11],[0x9f8eeb8ea83,318298217827,-7289246461,-113072764,-15745221,-4370764,910562,-63449,5843,328,-7],[28000,-3655,127,12,-1]],0xcea72b2c4f44d,0xa884e15a60378,0x97325343fd191⟩,⟨⟨-1024,-1024,-269⟩,⟨77,-632,1024⟩,⟨-977,1023,363⟩⟩⟩,2^122*pk2 290 65 [[-0x1e552fc96af7d91c0005,0x304affd23601903d30a,-0x10be776841ffe04a23,-0xc6321da269d1bb7,-0xc17e8150909fd2a,0xd0bfd9cfd7d86f,0x122b0318947e4a,-0x1c4ad757b0e70,0x312aae75f421,0xcf36778eca9,-0x131c23bb71a,79513844832,-2401657408,-179681531,35521332,-3833581,361321,-31085,2635,-264,89,51,-39,-5,33,-25,2,1],[0x198ed7a0c529354,-0x20a0335a6423d8,0x2025f7f84fb32,-0x253df2bc8729,0x4506e125961,-484196069636,35730774168,-2232813775,104639679,-9784290,387825,63924,-15240,2048,-116,22,-14,10,-19,4],[-30369459695,4007441079,-406471376,43751392,-4953322,467289,-32458,1104,174,-57,11,-2,1]],839044890925796708972613317946302451552164708100271161475072,0x203adc19ce47bd091be4ce197cdb55f70aeb00⟩
set_option maxRecDepth 100000 in
def dtA_3 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[17886837538,99484208,-81981078,4533833,685562,-76555,-5841,1155,34]],⟨⟨-1024,492,2⟩,⟨-16,-30,-1024⟩,⟨-492,-1024,31⟩⟩,7631*2^36,19945*2^34,336853*2^30,33,28,8⟩,.no),
(⟨pk2 290 65 [[21852892439,310947246,-94341530,2208323,844182,-40147,-8692,630,84]],⟨⟨-1024,510,-7⟩,⟨-11,-38,-1024⟩,⟨-510,-1024,35⟩⟩,412577*2^31,253337*2^31,48853*2^33,24,25,11⟩,.no),
(⟨pk2 290 65 [[24220031638,570239260,-91924639,-928343,785788,4809,-7842,0,67]],⟨⟨-488,-1024,-47⟩,⟨80,20,-1024⟩,⟨1024,-489,58⟩⟩,49587*2^34,9663*2^37,529845*2^30,21,21,14⟩,.no),
(⟨pk2 290 65 [[30405797733,1014594720,-89722476,-4371344,631602,40673,-5114,-353,72]],⟨⟨-1024,-1024,-269⟩,⟨77,-632,1024⟩,⟨-977,1023,363⟩⟩,402655*2^32,308147*2^32,607415*2^31,25,26,25⟩,.no),
(⟨pk2 290 65 [[33772416582,1457357168,-60856186,-6490891,256440,48045,-886,-373,-49]],⟨⟨-1024,-1024,-269⟩,⟨77,-632,1024⟩,⟨-977,1023,363⟩⟩,597013*2^32,928325*2^31,225177*2^33,22,25,20⟩,.no)]
set_option maxRecDepth 100000 in
def sA_5 : SU := ⟨⟨⟨2^51*pk2 290 65 [[0xf301a7c7eb448,0x2bb3ded2dcb,-61966273700,-35672940863,-1698859637,13432102,848570,-272648,-964008,243335,-30855,6327,-580,25],[10863200396,60448357,-1066569,-2209581,95545,3320,3166,-460,33,-1],[16193,-205,-59,-4]],2^53*pk2 290 65 [[0x243b9f82d7161df,0x2ddd524f77b684,0x216627f8812f3,-0x42b39b6ab816,0x2e38306e270,-66483393978,-6918950003,1179010341,-120003176,11066686,-956620,72166,-5722,359,-21,1],[397592697364,-13760314394,-826819430,6726923,4180795,-598157,61445,-6007,593,-51,4],[-190875,-2224,-622,128,-11,1]],2^52*pk2 290 65 [[0x1526747a82ab95a,0xf441f8b0aac11,-0x25ffccffa2964,-0x4a0833ca8f7,0x3aea18f2a91,-158337751037,835112189,65875847,-24099820,3144764,-239655,48029,-2594,-239,18,1],[187796795766,-25849362730,398524422,151853256,-7620631,-194441,81815,-8211,233,1,1],[-217591,27287,-411,-59,-9,2]],0x790d7e0a2f1dd0,0x6a257ca27dc1e2,0x2076817fb13766⟩,⟨⟨-11,-5,-1024⟩,⟨-1024,-243,-335⟩,⟨-96,1024,32⟩⟩⟩,2^122*pk2 290 65 [[-0x91bddc44987365b0da33,0x42aae00123577dcaf,-0x16623e69c2fa9047,-0xca795941516207b,-0x983c29e76e559a,0x148021bec79c7,0xf7e0ed39ae9,-0x6ae1a259a4b,-0x1670799fa7c6,0x5ae1686dbde,-794490052167,162373534926,-14939002340,638283162,-7224096,-2804425,487030,-31108,3123,-342,94,50,-39,-5,33,-25,2,1],[0x3dbbe821ce3fe9a,0x4cd6b00a45937,-0x160662f9d5c9,-0x314a0091991d,0x25e79a97c1f,81823892144,80481654195,-11806544715,916485683,-48600083,1534430,-14098,-20773,2443,-171,33,-15,10,-19,4],[61198270085,-8983268454,-1450518036,36289008,-3070472,-270775,-22518,-116,665,-132,21,-3,1],[-127936,-3035,-912,111,-11,2]],3659764272914272713241886443025048203079775075153991149027328,0x4dd4504bc005aeca540ecb4054d4295204953f0⟩
set_option maxRecDepth 100000 in
def dtA_4 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[40880189535,2135372425,-18948065,-7082252,-84872,33760,684,148,53]],⟨⟨-684,-1024,-257⟩,⟨119,-437,1024⟩,⟨-1024,633,291⟩⟩,290721*2^34,264129*2^34,722517*2^32,19,26,19⟩,.no),
(⟨pk2 290 65 [[51505432942,3133582150,48981757,-4963810,-291669,12047,4033,375,-1492]],⟨⟨-525,-1024,-258⟩,⟨138,-383,1024⟩,⟨-1024,474,270⟩⟩,940429*2^33,946541*2^33,512127*2^33,17,25,19⟩,.no),
(⟨pk2 290 65 [[58907043968,4117949170,131034036,338567,-220132,3480,-5024,-181,1805]],⟨⟨-317,-1024,-258⟩,⟨170,-322,1024⟩,⟨-1024,263,250⟩⟩,787019*2^34,858737*2^34,727209*2^33,10,19,16⟩,.no),
(⟨pk2 290 65 [[62596742462,5276469448,228115691,7332229,31203,4977,627,-292,-370,13,-1],[254943,5353,748,-67,6,-1]],⟨⟨-258,-1024,-252⟩,⟨182,-301,1024⟩,⟨-1024,204,245⟩⟩,125407*2^37,616283*2^35,14999*2^39,8,14,16⟩,.t 4 30 108),
(⟨pk2 290 65 [[89616752308,2923922077,256134710,-3530156,555519,-30311,476,14,-27]],⟨⟨-24,-12,-1024⟩,⟨-1024,-251,-314⟩,⟨-94,1024,28⟩⟩,827485*2^35,838767*2^35,149895*2^34,6,1,63⟩,.no),
(⟨pk2 290 65 [[109611740124,4026855979,342020637,-3279330,630912,-39716,372,24,17]],⟨⟨-11,-5,-1024⟩,⟨-1024,-243,-335⟩,⟨-96,1024,32⟩⟩,914161*2^35,854589*2^35,878611*2^33,5,1,12⟩,.no)]
set_option maxRecDepth 100000 in
def sA_6 : SU := ⟨⟨⟨2^45*pk2 290 65 [[0x4260680eb4f,-4141921108,-1135936260,-239597415,-46925316,-8852086,-1693521,-376897,-72474,7622,237,16,1],[22480103,634528,76602,1693,557,-22,12,-3],[65,6,1]],2^54*pk2 290 65 [[0x1487d9db6da84ae,0x1bf2371ab26cbf,0x16df97fa7c4ce,-0x1a96b7879420,0x21367b9d7e0,-22506893950,15461157,836092924,-15041049,10294504,-239090,47359,-3370,250,-9,1],[243799271313,-3941095062,28987289,18753883,3397344,-279427,47653,-3072,470,-20,3],[-42009,4124,-41,52,-4,1]],2^53*pk2 290 65 [[0x2448ca0bb19e08,0x5f69dcecf9553,0x8e7376b103ac,0x127d02a3498,97923457000,4885418463,3344388992,-8042852,15494929,3044968,34922,15516,-284,131,-12,1],[52207260306,3545309794,165015513,-19424750,2533785,33994,5556,-99,138,1,1],[58672,-2052,-64,31,3]],0x1002462e063e48a,0xa2653cc40f8f36,0x8446d5b947bc⟩,⟨⟨0,0,-1024⟩,⟨-1024,-235,-421⟩,⟨-110,1024,56⟩⟩⟩,2^122*pk2 290 65 [[-0x190a4091f79e1dfbefbf9,-0x562c4c984f8693f16,-0x17ac212d21980f2df,-0x5019ed1c6f745558,-0xfbd89fb3c825f91,-0x2fb1bd150ab1be9,-0x928caf474d1bf9,-0x20a6e223b932dc,-0x64d7d1b4cbe32,0x9ec344b424e4,0x3e913630edb,173234407983,-17133579683,3237268347,-138824138,19588917,247783,107533,397,99,67,52,-39,-5,33,-25,2,1],[0x77bb39c6b76f5ed,0x37d0021fd255b7,0x70e3bb3f4b0aa,0x43e3c520a8e1,0x1275e86e6614,830896274896,536699905846,-18468162125,7335198687,-238371870,15868929,846921,75728,3814,313,46,-11,10,-19,4],[223227155817,77285065755,2203413913,-147155804,41101210,-468254,305519,375,3637,-277,59,-3,1],[831250,-73263,-7446,612,-45,5],[-1]],10060165796984241620576034382027191493051039367246114650587136,0x1eda82a8a6cec2c4a9f5dab5a1deb0f0642a25d8⟩
set_option maxRecDepth 100000 in
def dtA_5 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[131207681290,5181540430,432591365,-2882420,776691,-44920,824,58,-24]],⟨⟨-3,-2,-1024⟩,⟨-1024,-238,-360⟩,⟨-100,1024,39⟩⟩,249373*2^37,875475*2^35,276297*2^35,5,1,4⟩,.no),
(⟨pk2 290 65 [[163529027713,6781166139,567551427,-1148984,1168974,-42354,1874,49,-40]],⟨⟨-1,0,-1024⟩,⟨-1024,-236,-381⟩,⟨-103,1024,44⟩⟩,542251*2^36,894405*2^35,149099*2^36,5,1,2⟩,.no),
(⟨pk2 290 65 [[192452942193,8322296757,714877757,3960040,1855377,-19429,4002,97,-23]],⟨⟨0,0,-1024⟩,⟨-1024,-236,-396⟩,⟨-106,1024,48⟩⟩,588175*2^36,913573*2^35,308929*2^35,5,1,1⟩,.no),
(⟨pk2 290 65 [[223117919650,10091085510,907799310,14196271,3047892,41189,9373,371,8,20,-2],[1181708,63762,5952,-17,29,-1],[1]],⟨⟨0,0,-1024⟩,⟨-1024,-236,-409⟩,⟨-108,1024,52⟩⟩,319279*2^37,935017*2^35,313953*2^35,6,2,1⟩,.t 14 15 108),
(⟨pk2 290 65 [[311542181673,15033441932,1474811953,50145128,8097200,543620,85112,13346,2347]],⟨⟨0,0,-1024⟩,⟨-1024,-235,-421⟩,⟨-110,1024,56⟩⟩,982981*2^36,321577*2^37,105093*2^30,4,2,16⟩,.no)]
set_option maxRecDepth 100000 in
def sA_7 : SU := ⟨⟨⟨pk2 290 65 [],2^55*pk2 290 65 [[0xcea36a480fb3f0,0x161c2783f1fa6c,0x204d1c3fbe11a,0x1caee4ae454e,0x7ff5654c060,0x11be98f6650,218275994556,40533912221,7666889005,1157941294,152557044,20056136,3077969,482413,76841,12189,1920,291,43,6,1],[191679903152,5112608250,1303447255,191927665,35456003,5526081,1085730,198872,39615,5524,815,125,21,3,1],[90231,5239,1982,354,52,12,2]],2^54*pk2 290 65 [[0x1c4a2313be5bb0,0x5f6f045f099b0,0xd99d9057855e,0x15ca5dcfb014,0x38a96b0c14c,642070148663,115144047965,20906074173,4011992560,690774455,107188374,15854491,2462582,397053,65133,10680,1746,280,44,7,1],[51709444351,6675220939,953420617,122921350,25723001,4235692,799302,151404,29789,5017,802,128,21,4,1],[105899,7548,1971,352,67,12,2]],0x26d3a66e5cfcf46,0x191708fb7827686,0x18fc492492493⟩,⟨⟨0,0,1024⟩,⟨1024,-234,589⟩,⟨132,1024,-129⟩⟩⟩,2^122*pk2 290 65 [[-0x3fbeadee11dc6faf86ae9,0x2801b938dc1a1070233c,-0x1ab969961f266d73d28,-0x3572ce5385bfcaa13e,0xd4c9e9fa1d5cfb6ea,-0x148cef8fd8d4da8bb,0xd1c5d503cafd1f6,0x63ba475ce890ee,-0xafc591c85e9bcd,0xde8a9f8f86cad7,0x1609e3ed49662b,0x2816b0a7a8672,0x6cb93bac6bfd,0xfa6ea60cb93,0x26eda1ac109,410070386348,60658175679,8372827568,1124556824,156846657,23070359,3424098,508500,75090,11033,332,211,25,2,1],[0x5bd1cadfb37beac0,0xe3b51f35c6cc64,0xf3ec782d6719f4,0x1f3a5e9be8f51c,0x419554bff588c,0xe7fded87684b,0x2706387bed88,0x737d4d29214,0x17f6e17e87a,133172432638,22354562797,3402930259,539392784,83749205,13608313,2131669,329509,47268,6982,1066,164,25,4,1],[0x108917cb04c,173844880060,33737259015,6356911120,864094152,229569151,36930089,7360026,1533455,213049,40253,6531,1063,185,30,5,1],[831250,-73263,-7446,612,-45,5],[-1]],26661660093472243534309823662639186575882963725092705701724160,0xba9549bb2daafb446595fb81b78c77e770514350⟩
set_option maxRecDepth 100000 in
def dtA_6 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[378844519447,19799257631,2124866897,108498845,15608164,1303563,177933,25130,3985]],⟨⟨0,0,1024⟩,⟨1024,-235,437⟩,⟨112,1024,-61⟩⟩,524743*2^37,667419*2^36,916283*2^28,5,3,7⟩,.no),
(⟨pk2 290 65 [[459755029290,26610848357,3195381944,232862953,33459607,3540732,481818,67798,10022]],⟨⟨0,0,1024⟩,⟨1024,-235,459⟩,⟨115,1024,-69⟩⟩,35477*2^41,703159*2^36,37973*2^33,6,4,3⟩,.no),
(⟨pk2 290 65 [[565838303191,37406142797,5179338687,528019420,83051147,11277737,1728151,279392,44494]],⟨⟨0,0,1024⟩,⟨1024,-235,488⟩,⟨119,1024,-80⟩⟩,623659*2^37,94239*2^39,713737*2^29,8,7,2⟩,.no),
(⟨pk2 290 65 [[674655231600,53073802025,8808327705,1251225858,233011453,41188958,7744913,1607820,314478]],⟨⟨0,0,1024⟩,⟨1024,-235,529⟩,⟨125,1024,-98⟩⟩,706693*2^37,850291*2^36,761915*2^29,10,10,1⟩,.z 37),
(⟨pk2 290 65 [[658659282556,-129676096710,1799046786,381243080,-174049645,7432094,-1517585,-293293,-19794]],⟨⟨0,0,1024⟩,⟨1024,-234,589⟩,⟨132,1024,-129⟩⟩,262675*2^39,700701*2^37,201483*2^31,12,10,1⟩,.no)]
set_option maxRecDepth 100000 in
def sA_8 : SU := ⟨⟨⟨pk2 290 65 [],2^57*pk2 290 65 [[0x4a9ab64b7e5510,0x4e58dbb31f08f,0x3e9ffac23e24,-0xec8e68ae50,0x152b46f23ff,120915897501,23279747897,4771890918,847170753,124516215,10496147,763994,154454,22714,3317,491,75,10,1],[98670673307,-5482469365,226581952,61439316,849784,706161,154359,19500,5070,471,25,6,1],[180286,-37945,4038,114,-56,10]],2^56*pk2 290 65 [[0xe9005269f3957,0x1df711925a516,0x26c4fe0e1aca,0x1178526ec68,567444945411,79275771270,13372600579,2471526054,477460059,75198532,8447629,817458,119835,19386,2952,438,68,10,1],[37738189103,235808476,65267758,20355384,4626610,402939,107577,19525,3702,500,44,6,1],[152450,-20124,1530,174,-14,3]],0x7457b22ce98811d,0x4a3704f892f1d5d,0x65c6492492493⟩,⟨⟨0,0,-272⟩,⟨-1024,-232,-533⟩,⟨-184,1024,1024⟩⟩⟩,2^122*pk2 290 65 [[-0x630cc5bb8797600986182,0xd4f80e44b8723c4eb4ee,-0xad7a1cf020971f49ef8,-0x11ede42cbbcb2bfc838,0x4bb542bb5b15e98cdf,-0x7c81f33b015ab737e,0x4ac39281faba781a,0xc34e2e58f2e7637,-0x2d24cda40c3cf9e,0x6bdd33ca4d2b3f,0x4c81ed8327c8d,0x214c67ccd890,0x1dc98219a19b,0x266cf80f7b0,460888681495,72293125141,9320522852,1202787985,118890657,-11575230,9164875,-11511470,1004458,60932,-3648,4235,99,38,10,2],[0x1127a92eaede01259,-0x25c5b2a04e8fd9b5,0x2a7448ec25b9314,0x37a56f0eeaba22,-0xa8fb46c64fa5d,0x1b05d24ccd211,0x7b05a40ffba,738904193666,0x1351306b07d,-12347635533,1388197498,1115521791,114998660,-14582673,40590547,-14560694,868972,74430,-13322,3028,104,7,14,2],[0xed58a82fd26,-0x46189f510c6,734632250041,-21693496628,-8934130349,2247174682,-195495946,-24449105,5023958,-258298,22740,11835,413,214,108,-23,8],[831250,-73263,-7446,612,-45,5],[-1]],45447784630617209953819230648188046040196138305178658444148736,0x31208cb535b1aeb236613cc248c0e6d5041be29b0⟩
set_option maxRecDepth 100000 in
def dtA_7 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[658659281620,-129712023516,1799845496,381820688,-174003030,7443657,-1516179,-293024,-19742]],⟨⟨0,0,1024⟩,⟨1024,-234,663⟩,⟨140,1024,-176⟩⟩,317603*2^39,416223*2^38,818733*2^29,12,11,1⟩,.no),
(⟨pk2 290 65 [[658659282289,-129756720798,1801888648,382644799,-173956076,7456033,-1514790,-292765,-19692]],⟨⟨0,0,1024⟩,⟨1024,-233,761⟩,⟨149,1024,-258⟩⟩,766529*2^38,125509*2^40,415869*2^30,13,12,1⟩,.no),
(⟨pk2 290 65 [[658659281479,-129811996576,1805970979,383770806,-173923516,7468397,-1513515,-292537,-19646]],⟨⟨0,0,1024⟩,⟨1024,-233,901⟩,⟨159,1024,-422⟩⟩,938969*2^38,616251*2^38,844949*2^29,14,12,1⟩,.no),
(⟨pk2 290 65 [[658659288391,-129879175094,1813285387,385217389,-173934052,7480031,-1512429,-292373,-19609]],⟨⟨0,0,923⟩,⟨1024,-232,1024⟩,⟨171,1024,-772⟩⟩,292193*2^40,189911*2^40,476149*2^30,15,13,1⟩,.no),
(⟨pk2 290 65 [[658659288985,-129957428706,1825461522,386883409,-174035656,7491669,-1511565,-292332,-19584]],⟨⟨0,0,-272⟩,⟨-1024,-232,-533⟩,⟨-184,1024,1024⟩⟩,738447*2^39,957377*2^38,410355*2^32,16,15,1⟩,.no)]
set_option maxRecDepth 100000 in
def sA_9 : SU := ⟨⟨⟨pk2 290 65 [],2^59*pk2 290 65 [[0x1ebae91aac1385,-0x8a8160a40801,-0x381e597615d,-0xfdfca242ca,-295844536903,-29546009787,-14304172661,-3079165765,-774648887,74101378,-249919,384478,137059,6859,3800,380,19,-12],[65303442692,-14256006693,1389579274,-26937672,-19990522,3413944,-465632,-10028,-1217,1842,-313,31,2,-1],[296659,-142180,31119,-3582,6,81,-18,2]],2^59*pk2 290 65 [[0x4d1a9821d4e6c,-0x2a1cafef0150,-799924942019,-312463319983,-84346895154,-7392454108,-4146395540,-851818750,-216109211,27518333,-75870,179554,51005,2860,1537,132,4,-6],[19855275291,-4654049264,483729980,-15440861,-6250314,1163222,-184380,-1564,-1023,953,-159,17,1],[158715,-74409,16224,-1911,17,40,-9,1]],7451,0x24efa647cdc29966,0x1dc0020af1241cb9⟩,⟨⟨1024,0,0⟩,⟨0,1024,-226⟩,⟨0,292,1024⟩⟩⟩,2^122*pk2 290 65 [[-0x6d990d6a78c3c49314796,0x10ff3890f4455be4fcc90,-0xfb912331434c19f2ad3,-0x15e9bad1b0089dff43d,0x667f20901c5f19c725,-0xb1cb1dee14a7be042,0x6e0b4e2afb9214f8,0x108366cd9bfbde7b,-0x41630504d84969f,0xcb06eb0fd79b62,-0x2294d23a3ea89,0x9a57e6298776,0x5bda0258a915,0x2a6b4c5a346,0x2318f54eae3,268494560083,15285938882,-5244386278,-68497129,-108629378,1471860,-12348451,765764,68743,-1661,5065,194,58,12,2],[0x2931d82fef12be8a3,-0xa4d1fa580c0ba961,0x109d785515b3ad68,-0x38adcb8a76bb92,-0x40a896fbc60841,0xad73dea2eb909,-0x13cfde21745ab,-0x907f9155cb1,859762260187,707519663859,-140058407930,14550948943,710146251,-343502144,107566098,-18792339,653957,83194,-7027,1575,267,27,9,3],[0x5f7df858be3c,-0x31b64f3178c2,0xb97093c7654,-0x1630e4bb47e,5717188102,35089205392,-7652267866,754220150,-19177978,-2153359,-419023,229103,-24043,-1460,1358,-244,28],[831250,-73263,-7446,612,-45,5],[-1]],51298187920704150809370939311049319695808857412052275569885184,0xb48279db287233b54e61750f0d29f34d3077d8300⟩
set_option maxRecDepth 100000 in
def dtA_8 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[658659301091,-130039281644,1844158994,388369962,-174289419,7508388,-1511105,-292522,-19576]],⟨⟨0,375,0⟩,⟨-1024,291,-231⟩,⟨-200,1024,1024⟩⟩,951107*2^39,75593*2^34,157461*2^41,17,1,15⟩,.no),
(⟨pk2 290 65 [[658659324911,-130098410884,1868811916,388687706,-174712410,7541611,-1512302,-293098,-19572]],⟨⟨0,662,0⟩,⟨-1024,1024,-230⟩,⟨-218,943,1024⟩⟩,620199*2^40,43501*2^34,6435*2^46,18,1,16⟩,.no),
(⟨pk2 290 65 [[643238255850,-127013114759,1843205601,377241078,-170969182,7410504,-1482958,-287051,-19138]],⟨⟨0,-405,0⟩,⟨1024,-1024,-229⟩,⟨240,-544,1024⟩⟩,821439*2^40,288939*2^32,550647*2^40,20,1,17⟩,.no),
(⟨pk2 290 65 [[522755834515,-102998752948,1474802200,303291990,-138618716,5980932,-1210736,-233498,-15673]],⟨⟨1024,0,0⟩,⟨0,1024,-227⟩,⟨0,266,1024⟩⟩,464371*2^30,561683*2^41,753025*2^40,23,17,13⟩,.z 63),
(⟨pk2 290 65 [[483600539407,-81828456677,-3468804654,-681167541,-182140214,-22459208,-8618659,-1957937,-501038]],⟨⟨1024,0,0⟩,⟨0,1024,-226⟩,⟨0,292,1024⟩⟩,2216,923589*2^41,421615*2^42,77,17,9⟩,.no)]
set_option maxRecDepth 100000 in
def sA_10 : SU := ⟨⟨⟨pk2 290 65 [],2^61*pk2 290 65 [[0xbb9f5500b121b,-0x14135f7dc1a3a,0xcbb5ff9f4e5,-0x1856c492bdd,-516420889401,24141555024,-25427382043,-3276894817,-757142465,370762041,-25607743,4875155,292176,-21870,25737,-2572,-433,-195,20,-5],[36893617715,-14358443710,2625700424,-291745460,2486881,5567981,-1608208,182406,-16537,9627,-2759,527,-53,0,2],[292644,-213713,73374,-15626,2006,-52,-49,14,-2]],2^60*pk2 290 65 [[0x571ee6fd19284,-0x11dc78214ac0a,0x18da9d38a009,-0x25427cb545c,-306095127288,61161746019,-25661246892,-529247057,-431880880,391999989,-51365571,8014229,-178557,-53026,34565,-6797,-225,-225,45,-9,1],[32824029780,-15881858861,3635113395,-528456782,33316720,5123305,-2401086,408133,-46838,15510,-4783,1045,-142,7,2,-1],[422659,-337622,128938,-31209,4901,-352,-65,29,-6,1]],317104152548,0x76d0b5d9b1ea505e,0x59311ca174e34d63⟩,⟨⟨501,0,0⟩,⟨-1024,1024,-219⟩,⟨-187,442,1024⟩⟩⟩,2^122*pk2 290 65 [[-0x5fae791d8451ad5296c7f,0xba7f2d3e51c18745d570,-0x9cc11ac0bfcf5b2f435,-0x1599e0cfce7d9807b75,0x4ffbf7797f8a07ebac,-0x5c674f33c8bd43231,-0x6441be59b93f6b3a,0x74484636911ef3f,-0x1fdd35cb5812499,0x9fcc26981c58998,-0x24a715de43db3a,0x194cdfbf83ceb3,0x409d5fa731337,0x3066cfb15cb6,0x2958d993f883,821206157557,-583369106139,-323998609873,8199234572,-5267937099,-155880513,-4443373,-5715397,4965181,587228,64762,1130,1018,-152,-25,-9,-2],[0x4963236aa3a70f035,-0x19245bb3bbe375634,0x39ac3921d40be17f,-0x43311895a02aa22,-0x674e274221eccc,0x25065aeed248c1,-0x79bab52668739,0x62d6d48f2ab9,-0x85325c47eb0,0xb4600d373a9,-0x2b4fc959a9c,477915691998,-27064387239,-3754545367,1831753882,-338888130,17546724,-3620447,1129828,-285275,43694,-1722,-441,269,-37,2],[0x132c2c9473e2e,-0xd5481b4506ac,0x43624dbccfaf,-0xca1a0bbc2b4,0x13f4ee85a1d,58730842679,-54873466104,11729151047,-1395151275,177985593,-49229727,13178786,-2382208,210349,22112,-13857,2747,-346,40,-7,2],[831250,-73263,-7446,612,-45,5],[-1]],43410185870407216718671582980660417119173557683197650044715008,0x1d2094b7acc0910ed82fe2e85a05930f4baea3e4d8⟩
set_option maxRecDepth 100000 in
def dtA_9 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[422336936022,-70591393392,-3206752508,-590864363,-159944391,-20121504,-7503388,-1736386,-440350]],⟨⟨1024,0,0⟩,⟨0,1024,-225⟩,⟨0,321,1024⟩⟩,7456,602897*2^42,1014551*2^41,141,16,10⟩,.no),
(⟨pk2 290 65 [[363508800338,-59407111320,-3108138392,-486887606,-139833956,-18071591,-6362088,-1542476,-380351]],⟨⟨1024,0,0⟩,⟨0,1024,-223⟩,⟨0,350,1024⟩⟩,68691,773483*2^42,620053*2^42,187,16,11⟩,.no),
(⟨pk2 290 65 [[316096016273,-49750331244,-3275118975,-371971459,-125909981,-16809108,-5310738,-1421562,-329302]],⟨⟨-334,0,0⟩,⟨1024,-1024,-222⟩,⟨214,-380,1024⟩⟩,4003416,991659*2^42,386201*2^43,222,15,11⟩,.no),
(⟨pk2 290 65 [[277366330252,-41130478131,-3704864791,-241031399,-115559112,-16750980,-4215092,-1364131,-287183]],⟨⟨442,0,0⟩,⟨-1024,1024,-220⟩,⟨-195,418,1024⟩⟩,99795712,625357*2^43,121627*2^45,250,14,12⟩,.no),
(⟨pk2 290 65 [[245120208953,-33194316585,-4354847223,-108870814,-101249845,-19099053,-2967649,-1318985,-265643]],⟨⟨501,0,0⟩,⟨-1024,1024,-219⟩,⟨-187,442,1024⟩⟩,137755*2^15,778179*2^43,19131*2^48,270,14,11⟩,.no)]
set_option maxRecDepth 100000 in
def sA_11 : SU := ⟨⟨⟨pk2 290 65 [],2^62*pk2 290 65 [[0x8526f9d4661c4,-0x1950f2895c768,0x239969ec199f,-0x2295d1f93a9,-962556698939,144217947255,-17389312944,-7006439787,-445926059,912341016,-192520421,31158916,-1037945,-583053,157610,-11303,-3699,-83,263,-89,16,-1],[35946231167,-19559961692,5134175725,-834591119,52949133,12236872,-4461293,518048,1189,17000,-13052,4255,-796,62,12,-5,1],[422401,-400996,182366,-52436,9831,-908,-112,60,-11,1]],2^63*pk2 290 65 [[0x15388c16c384a,-0x7a39735cf266,0x14b1ed4cde5b,-0x23fcf694c72,-127305018921,85305769995,-15384353650,-678567060,198180422,262630291,-101135708,22512576,-2585779,-105844,105506,-19060,-88,209,86,-55,15,-2],[10846579933,-7668658204,2625127680,-570773942,71501033,485741,-2528882,551465,-47963,8247,-6537,2809,-710,101,-1,-3,1],[198748,-216065,113937,-38546,8910,-1275,25,41,-12,2]],0x193d7eddd6128,0x1a2e303d352208bfd,0x1f37947d988666438⟩,⟨⟨782,0,0⟩,⟨-1024,1024,-212⟩,⟨-154,612,1024⟩⟩⟩,2^122*pk2 290 65 [[-0x4901b0092e4c5e4b0cb38,0x29f6853396d4bf101fbe,0xb9e274a7903ae0dc78,-0x946231e8739919826c,-0x14e0e77257b32c5237,0x541bffabfa0e766ab,0x1ccb017e71f55b16f,-0xb54509a82ede6a6d,-0x116a6230ee947f25,0x28100b1fda1816ec,-0x390ef3fb10dd324,0x819c46e6975502,0xfb18fbc646c3a,-0x34a2d18967d77,0x9ba02a5fdb3f,0xf329b48d1b3,-0x66e5c12d2fa,-0x188c7964838,464594818369,-107030572835,9967531758,983227718,-414676613,69272336,8031382,-1063719,-195953,106921,-22006,984,260,-100,6],[0x708922a2e71db585d,-0x2f8e33a4567cfee2e,0x8d52ba515b48ae26,-0xe97267138725f29,-0x8ede9cb4cdbf0d,0x7539cf54da1d92,-0x15f4bf464ea374,0x55de3c498c1b,0x3278cee7c88c,0x2cfdf379c986,-0x14a5d6ef5041,0x4cc9802bb98,-635186186936,-10844457642,22551154335,-3988574776,14227467,53203437,5806426,-7776086,2223594,-316172,-2477,10480,-2029,-74,48,2,-2,1],[0x2c7c4788f76a0,-0x257476ccbe292,0xea23cc8ac783,-0x37dd9e03ba20,0x7e3231929ac,-202563680277,-241138921720,63257196470,-6965004277,234598004,-211403938,145442291,-43900455,7439709,-312358,-193093,56681,-6311,-53,25,54,-24,5],[831250,-73263,-7446,612,-45,5],[-1]],30419550365847208468758080266440335845480121995980523874287616,0x420d6f1ffeba2542cab2cf17c4e374c25dbecb8130⟩
set_option maxRecDepth 100000 in
def dtA_10 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[217368875806,-25713971542,-5116746715,-15772014,-70781370,-24776396,-1890821,-1127934,-283667]],⟨⟨569,0,0⟩,⟨-1024,1024,-218⟩,⟨-178,474,1024⟩⟩,66569*2^22,970219*2^43,768609*2^43,283,13,11⟩,.no),
(⟨pk2 290 65 [[194866604546,-18850485425,-5892325694,-17716831,-15338235,-31794775,-2270963,-632238,-312041]],⟨⟨628,0,0⟩,⟨-1024,1024,-216⟩,⟨-170,505,1024⟩⟩,649975*2^25,594055*2^44,960339*2^43,293,12,11⟩,.z 54),
(⟨pk2 290 65 [[196099975651,-27258768591,-555349204,-294344400,-221428079,-7398812,2310411,-1910781,-474506]],⟨⟨1024,0,0⟩,⟨0,1024,-214⟩,⟨0,546,1024⟩⟩,17912768,465179*2^45,77825*2^48,353,14,9⟩,.no),
(⟨pk2 290 65 [[177583846199,-17886161725,-2970362781,-67924355,-136600926,-33681209,3023016,-548537,-675022]],⟨⟨734,0,0⟩,⟨-1024,1024,-213⟩,⟨-158,574,1024⟩⟩,6487662592,579097*2^45,369567*2^46,361,13,9⟩,.no),
(⟨pk2 290 65 [[155675645379,-9137874516,-4387879397,-219886738,-6533319,-38069801,-4291868,622690,-329170]],⟨⟨782,0,0⟩,⟨-1024,1024,-212⟩,⟨-154,612,1024⟩⟩,213759*2^23,177089*2^47,442157*2^46,350,12,9⟩,.no)]
set_option maxRecDepth 100000 in
def sA_12 : SU := ⟨⟨⟨2^27*pk2 290 65 [[2563072023,-1339793,-373396,-144649,-50982,-153472,-12803,177796,-120,-77403,2797,-1566,-353,-59,-13,-5,-7,2,1],[-213138,-8113,-8096,-2011,-541,-150,-45,-30,-4,6],[10,1,1]],2^65*pk2 290 65 [[0x14e81f196aaa1,-0x3fc4a0890a86,0x5faa19b2433,-190874238005,-110422456504,21131312886,-2701706163,450922014,-9442482,-179655842,20095616,-6761283,-623594,-130618,-71726,-12726,-4655,3334,-614,85,3,-1,1],[-2693172440,682679437,-141886737,4199921,-652362,-782070,-58714,-43556,-9239,-419,-1234,-14,-34,42,-6,1],[13701,-5810,1064,-213,-82,59,-8,2]],2^65*pk2 290 65 [[0x8278283a322e,-0x2eae2509c8e2,0x819c2845dd0,-837659273121,-39418959563,27797404636,-5343313142,804012900,-68172884,-130515135,36327559,-8863387,492951,-41617,-51019,233,-2701,2913,-842,156,-10,-1,1],[-1971487626,814282764,-205038908,24854187,-1521325,-673787,94891,-38895,-1273,1279,-1189,218,-39,36,-9,2],[16070,-8607,2430,-453,-14,55,-14,3]],945531244,0x7281cbfb364806035,0x9b6736dfda577a2da⟩,⟨⟨932,0,0⟩,⟨-1024,1024,-205⟩,⟨-140,771,1024⟩⟩⟩,2^122*pk2 290 65 [[-0x35f1c25bdb675fa01d1c2,-0x319b58c0023e6c056,-0xdd696f1c7a82c2cf,-0x55cebfb1e45137e4,-0x1e436f4a1c7486e9,-0x5af25c411b2a16eb,-0x7a38617665a574f,0x694f2afe1e697162,-0x5c5c97d52ebcf,-0x2dd770ee6d9f14dc,0x1a2e7aa10ff8ddc,-0xeea2772e4e68f3,-0x34ae1fde701760,-0x91b7d4b9cae92,-0x3983bdeb905f1,-0xdd87e74687fa,-0x448855a55f3e,0x3963f9881171,-0x4c79734e787,616467271033,150185435791,6246630561,9790645868,2007719659,783556016,218747772,7738262,9092517,828014,140098,32459,-5035,-2146,-1284,138,-49],[-0x7e43e0a83f6102d9,-0x4df5c0105b6cf2e,-0x4d13e89de11cb8d,-0x133aee4a7fb561a,-0x531f784057f689,-0x18d87f0db2d4d1,-0x71aabfb8e52f9,-0x25920079e189b,-0x9aab37cb61ef,-0xd7797e43e5d,-0xd5a9fd49f2d,-0x105479fc089,-215801670782,861096787477,-30961873416,18755843701,4854416178,147616776,349165397,55375948,15636965,5280916,457539,234380,27653,3534,1002,-334,-72,-27,0,-1],[0x26600d8fa31a,-0x4dbbc4053da,-0x13e2a83f6de,-996886906745,-0x153f392486a,988908414625,-18289217330,18207645069,6420177156,384644593,1060779756,-59460347,89029622,-5497912,2729465,494101,-24592,36145,1735,-1471,804,-416,41,-13,-4],[-6235127411,8963135966,-5458118951,2154826643,-533458281,85935497,-4176988,-2042765,738635,-107569,-25573,20547,-8112,2128,-359,14,9,-4,1],[11832,-21353,15452,-6654,1937,-248,-33,29,-8,1]],21671898766476228767860651780799238672139400264415154058297344,0xa1ca26b27850022df12ab9e7e70734e04387048d90⟩
set_option maxRecDepth 100000 in
def dtA_11 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[125750084396,-2254257562,-4394680064,-532742386,61896746,-11089680,-10214514,-579862,202804]],⟨⟨824,0,0⟩,⟨-1024,1024,-210⟩,⟨-150,649,1024⟩⟩,784923*2^29,855911*2^45,265161*2^47,303,10,7⟩,.no),
(⟨pk2 290 65 [[89617782987,1415528951,-3315941364,-663530136,43300606,12597070,-7786909,98155,728898,-864487,-217530,-57154,-15210,-4071,-1102,-301,-83],[-48772505,5035134,-928700,-115067,-20399,-9433,-2170,-638,-185,-52,-15,-4,-1],[73,-37,-1,-2,-1]],⟨⟨863,0,0⟩,⟨-1024,1024,-208⟩,⟨-146,688,1024⟩⟩,345823*2^37,659007*2^46,426227*2^47,232,13,5⟩,.t 45 0 108),
(⟨pk2 290 65 [[67980447141,22257478113,5336859748,1192811159,303954128,78199825,20688509,6719296,1869217]],⟨⟨1024,0,0⟩,⟨0,1024,-207⟩,⟨0,728,1024⟩⟩,129,288363*2^48,480051*2^48,275,8,4⟩,.no),
(⟨pk2 290 65 [[65286675446,20508851713,4603188698,938026346,221367087,52822747,12947702,3780605,972029]],⟨⟨1024,0,0⟩,⟨0,1024,-207⟩,⟨0,728,1024⟩⟩,9906,327089*2^48,1022577*2^47,245,8,4⟩,.no),
(⟨pk2 290 65 [[63345409332,19131344089,4028179480,747522629,163609065,36217578,8235302,2178608,519636]],⟨⟨915,0,0⟩,⟨-1024,1024,-206⟩,⟨-142,749,1024⟩⟩,525466,740289*2^47,551531*2^48,242,8,4⟩,.no),
(⟨pk2 290 65 [[60009376697,17461865893,3457334663,583563634,118653267,24385924,5152939,1244071,276652]],⟨⟨932,0,0⟩,⟨-1024,1024,-205⟩,⟨-140,771,1024⟩⟩,23318528,837563*2^47,595635*2^48,235,7,4⟩,.no)]
set_option maxRecDepth 100000 in
def sA_13 : SU := ⟨⟨⟨2^39*pk2 290 65 [[12264455823,-3906655,-190691,-228723,-38890,-20326,-1689,17083,-1085,-7597,615,-93,-10,1],[-705395,27792,-11344,-1458,-153,-52,-8,-2,0,1],[24,-2,1]],2^66*pk2 290 65 [[0xc2a1bde8e4c8,-0x21ffe1b137aa,0x357d0b1edc9,-75497945703,-57201137703,12073306156,-1326438679,41875068,14073347,-5223894,675012,-72606,-2900,1277,-317,63,-9,1],[-1355270766,387684992,-66887507,4479211,375910,-209765,28546,-2627,-208,107,-13],[7036,-2967,630,-35,-5,1]],2^67*pk2 290 65 [[0x2b50970e4b98,-0xe1d04c54ec0,0x26717e4f361,-232215377379,-13211822089,8390737243,-1525969508,143646836,1456650,-3930414,836515,-108936,5141,1106,-373,71,-10,1],[-562578715,241848681,-56847444,7420700,-239474,-152113,39727,-5430,237,86,-24,3],[4387,-2418,691,-102,5,1]],0x2aa58fba81a,0x1147e7057b8caa5813,0x1aec5179e2d9ea42d3⟩,⟨⟨1002,0,0⟩,⟨-1024,1024,-201⟩,⟨-135,879,1024⟩⟩⟩,2^122*pk2 290 65 [[-0x27a2047b5a8f979a64b99,-0x1e3a93f89f8bc0df4,-0x17af74ba4ac0971c,-0x1c530caa22487480,-0x4d2ed0b683f3ee3,-0x284b3e2c9e7151c,-0x35d227f77c6130,0x21d63ec7651274d,-0x223dc6986162ee,-0xf0cbd57fc9b7ea,0x13700e3b172210,-0x2ee2e5b5cf7b7,-0x554834376a2d,0x8fb3e1c75a3,-0x2c3287a75df,0x14177ecfeab,-150629802880,9315184457,2148895505,-151022289,-851657037,-1127224387,1532324017,148667392,-136350753,-70812489,-10963822,-3788359,-751502,-175093,-38061,-682,1173,181,-49,13,2],[-0x5754bb4d704ff0d3,0x369b986c316bf5f,-0x16798d371b042d6,-0x2eba862fc09e76,-0x4ef1cdce42c77,-0x1afb24be146b2,-0x40c675204c70,-0xbfb2bed043b,-0x1b235082dbd,0x1121e919644,128721526608,-20108200317,3415389850,410094776,-549236126,-1479390630,-859640081,66336066,-91032259,-16974993,-9278521,-1838110,-388856,-77270,-24628,-6156,-479,-464,-61,-14,-12,-2,-1],[0x1da5c5e1eb43,-0x498699300da,423218708533,0x14a95d7b8d7,-63688746789,-52035180007,18189843797,-2393688898,-23589554,-879855596,368696965,-224644367,34833610,-9394414,-645963,26483,-153073,-1950,-4457,-3613,390,-475,7,-17,-6],[-6257065591,8754597213,-5532828811,2106238766,-560137128,93293240,-6017382,-1928645,729704,-114685,-26675,19841,-8327,2039,-371,10,8,-4,1],[15029,-21242,15820,-6516,1995,-305,-22,27,-8,1]],15922140788114660991592352741491357984180467759510299888058368,0x1440149e1d4cb12f14cf0d7dff2773f6869aee56398⟩
set_option maxRecDepth 100000 in
def dtA_12 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[54853558852,15424724092,2883226074,443112823,84001098,16077728,3170051,705075,147430]],⟨⟨947,0,0⟩,⟨-1024,1024,-204⟩,⟨-139,792,1024⟩⟩,930566144,467909*2^48,322657*2^49,220,7,3⟩,.no),
(⟨pk2 290 65 [[39037679849,10677555572,1903601770,269168637,47994540,10305527,2170794,-1746343,-541411,830318,215783,56798,15114,4061,1100,301,83],[3312905,1014710,310985,90074,26374,7551,2173,625,180,52,15,4,1],[17,8,4,2,1]],⟨⟨961,0,0⟩,⟨-1024,1024,-203⟩,⟨-138,813,1024⟩⟩,894545*2^15,1042517*2^47,686369*2^48,159,5,2⟩,.t 34 0 108),
(⟨pk2 290 65 [[61807496035,16393837461,2771844793,354982489,58814299,9733892,1650096,301236,53109]],⟨⟨975,0,0⟩,⟨-1024,1024,-202⟩,⟨-137,834,1024⟩⟩,8537488,803381*2^48,23287*2^54,325,8,3⟩,.no),
(⟨pk2 290 65 [[57417607947,14713953642,2341119983,265736913,40631934,6172825,960992,158080,25726]],⟨⟨987,0,0⟩,⟨-1024,1024,-202⟩,⟨-136,854,1024⟩⟩,1408845824,113531*2^51,24653*2^54,253,7,3⟩,.no),
(⟨pk2 290 65 [[52221642904,12969357318,1950442682,195835193,27736633,3880920,556858,82684,12536]],⟨⟨1002,0,0⟩,⟨-1024,1024,-201⟩,⟨-135,879,1024⟩⟩,284551*2^18,505669*2^49,838269*2^49,233,7,3⟩,.no)]
set_option maxRecDepth 100000 in
def sA_14 : SU := ⟨⟨⟨2^12*pk2 290 65 [[0x1e355bbaee5ead78693c,-0x1852f2088e5,0x28b31d2c314,-0x34fe1795955,-465901620333,-709463049129,-7056223937,863660314418,0x2dd436b6ab7,-0x191ae4065d5,0x1bf95729ef2,-0x14543044f97,-756506794710,-0x28a2e7f42a0,0x153d1fb614e,-173427584825,-20334083991,6570434094,-279605742,660251028,-1193581675,-1468542782,1997993441,193523172,-177751790],[259308875558,0x2a26881c6eb,-548794979413,-295765358283,-0x30ad613bc3b,0x3a9925cda6e,484388396670,575675016888,452350767098,-0x2170828d1dc,631853703829,-85963048104,-2807889540,1258056925,-998031157,-1907670490,-1126335283,86197818,-118671517,-22144454,-12097565,-2396767,-507004,-100746,-32111],[-0x3338afdb451,0x23772d5cb0e,0x22f5cacc5bb,719514600991,44054130057,-98936530867,21535777271,-2841766252,-152791637,-1123311258,474568158,-292606541,45392162,-12264576,-841276,34236,-199570,-2544,-5812,-4711,509,-619,9,-22,-8]],2^67*pk2 290 65 [[0x723fcabf6336,-0x126ae21e6c9c,0x1d9cdfb1ac1,-32654320328,-31287897245,6574017001,-698108567,18453386,8144193,-1774491,189303,-6121,-1803,368,-22,-2],[-636128073,200973805,-32755581,2435570,227672,-100043,15511,-1083,-78,8,5,-2],[3035,-1330,326,-30]],2^68*pk2 290 65 [[0x1d2e95e3049f,-0x8b6efacafd6,0x171a1a25368,-130787480201,-9173960311,5061879787,-884099764,78378135,1832337,-1893979,338038,-30702,-192,557,-92,6],[-300996033,134340319,-30879540,4033653,-108329,-83142,21724,-2818,117,24,-4,-1],[2053,-1176,356,-58,5]],0xf4e5998d2cfc000,0x11f567860abdef687db5c,0x1eeb19530d1d888dd52a4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^108*pk2 290 65 [[-0x5cace653a81b7ffb4feb6c72,-0x4a9f6da4b14ead,0x7cdc6f80c0e6ba,-0xa292f09d67da26,-0x14cca4eb43d2a6,-0x1fac3b555a06e0,-0x50a4b4a1181f,0x268e8112c1889d,0x8c98d933e11bdd,-0x4d04d55b86ea98,0x55d206b3e1ba83,-0x3e5dbf8861c9da,-0x21c5e14b7128cc,-0x7caab642690e46,0x41285cbfbf0fe0,-0x7be0cbbdf069a,-0xe864538c3bb1,0x4b1768a8074d,-0x3320e0abcb7,0x78bb9bdbe18,-0xda41d5328e4,-0x10c894943b89,0x16d59e168d70,0x2363303e777,-0x2080e666aa0,-0x10e22b9884b,-179624210740,-62067626704,-12312512262,-2868701204,-623590707,-11173121,19218395,2965516,-802817,212992,32768],[0xb938f69f73455,0x814fe5206be414,-0x188001acf6b454,-0xd3435c0da9bce,-0x9555d4e5256829,0xb3c57f2448d131,0x159fec7ef22eb0,0x19b335c96ca006,0x1431c6970cc8cc,-0x66967d451d8e61,0x1c35423fba226b,-0x3d671e19668c1,-0x20172a909418,0xe60c0ac8956,-0xb67fbd89962,-0x15cd5b0e74ad,-0xcdf5e6a9c05,0xfc31588dcf,-0x15b33d67b30,-278266659336,-152017697442,-30117720510,-6371005990,-1265975132,-403510924,-100860726,-7847904,-7602157,-999433,-229375,-196608,-32768,-16384],[-0x9d23f437c67f45,0x6ccdb0be3fe8e7,0x6b40c12ff35ebf,0x201f1b9a1d163e,0x1f77b1c7dfd67,-0x46ab6f8cf2480,0xf6202c6313bf,-0x207a47e63fd5,-0x1bf077bae7e,-0xcd685735572,0x56c77099d90,-0x358178447a7,570396779908,-154116358471,-10571451165,430208098,-2507788864,-31962202,-73034206,-59197405,6390091,-7782404,114672,-278526,-98304],[-0x58abe1a850ad,0x80386c446038,-0x526116e28c42,0x1f854d4a1bdb,-0x85e308fb9f9,0x1644469680b,-98194196809,-31638668113,11968794579,-1879786558,-436693068,325063853,-136431599,33407083,-6078282,163839,131070,-65535,16384],[272099895,-352856354,262224400,-107718073,32944155,-5021913,-361127,442708,-131057,16387,-1]],9307725573112622923322466230236832056146507774674516519682048,0x2ef3a21402f7ab192980f588b2a795acf010fd9de60⟩
set_option maxRecDepth 100000 in
def dtA_13 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[42642602588,10309219788,1475916394,131710466,17411957,2261842,301563,40625,5836]],⟨⟨1015,0,0⟩,⟨-1024,1024,-200⟩,⟨-134,902,1024⟩⟩,689785*2^22,564883*2^49,893735*2^49,195,6,2⟩,.no),
(⟨pk2 290 65 [[35783479151,8461940767,1162774568,93157496,11609951,1443583,183428,-14100,-3649,15301,2549,432,74,12,2],[1974274,382607,74572,13384,2672,475,89,16,3],[6,1,1]],⟨⟨1024,0,0⟩,⟨-1022,1024,-199⟩,⟨-133,923,1024⟩⟩,460705*2^27,309773*2^50,933897*2^49,167,5,2⟩,.t 24 1 108),
(⟨pk2 290 65 [[61920456989,14233532161,1856742887,127174331,14568105,1618471,182795,18755,2465]],⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-197,0⟩⟩,52223*2^54,279473*2^51,742415*2^20,22,9,366⟩,.no),
(⟨pk2 290 65 [[57470906752,12779953140,1564165207,85802577,8876355,888464,89869,6937,983]],⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-197,0⟩⟩,590781*2^51,322033*2^51,230991*2^30,17,8,294⟩,.no),
(⟨pk2 290 65 [[47533999010,10268480617,1187226798,50924991,4772623,438259,40273,979,291,367,37,5],[1171150,154890,19173,1978,343,31,5,1],[2,1]],⟨⟨0,0,-1024⟩,⟨196,-1024,0⟩,⟨-1024,-196,0⟩⟩,193159*2^53,45759*2^54,740017*2^35,12,7,248⟩,.t 16 12 108)]
set_option maxRecDepth 100000 in
def sA_15 : SU := ⟨⟨⟨2^25*pk2 290 65 [[0x1de16b9c27aefdf4d160,-0x33f919ef89d,-199125730733,0x398de7de5b9,-0x2028d9079c1,-0x2f54b13ad7a,-0x308f21cd695,0x3fc4f6bcc75,-0x2c4b31fa00c,-0x25433253649,-522596253321,0x24a552215be,-0x14b06dbdea8,-0x2ec717388a8,0x17ad2a00308,-171760706127,-29297052456,5668027892,-264603819,656458051,-1181074213,-1452116393,1975876938,191253835,-175803735],[0x163264c0a77,-116007960123,-0x28605c52847,-350899870096,-232564050528,-0x2e46a62cab2,88200721629,521571269428,590323590714,-0x2678e480a9f,685319668095,-97409698876,-7614812316,516616565,-1009673544,-1887784492,-1113830409,85319482,-117346229,-21890672,-11960559,-2369070,-501095,-99566,-31742],[-774689667869,0x1b5d41510c9,0x282df0ab16b,896560873100,64854429421,-108074011287,21623239113,-2780144551,-154188795,-1112944443,470042071,-289534970,44880291,-12130545,-831378,33985,-197337,-2502,-5745,-4658,503,-612,9,-22,-8]],2^69*pk2 290 65 [[0x2028f9a9b13e,-0x4ea52b96cbd,545985906232,-7486618364,-8443539151,1745653876,-182311046,4419586,2183636,-465322,48831,-1468,-482,94,-5,-1],[-169771892,53817789,-8647005,629250,62602,-26467,4039,-275,-21,1,2,-1],[822,-355,87,-7]],2^70*pk2 290 65 [[0x91629224807,-0x28f04ad7408,455737094072,-35781436613,-2906273807,1456500039,-247142073,21078736,652233,-536359,92808,-8131,-103,155,-24,1],[-88374510,38791104,-8744702,1113851,-24504,-23934,6042,-762,29,6,-1],[597,-336,101,-16,1]],0x43c7cac0e1fe0000000,0x38f69b1657f350b155000,0x6117c4b1d77752222e800⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^108*pk2 290 65 [[-0x288ba4c498f2d2b749205c2b,-0xa13228a18d8da9,-0x8fcb7c5260449,0xb281a31f7bb914,-0x63be6ab562d1f7,-0x92cc460b7ad73b,-0x969b8481841dc0,0xc5c859a14042a9,-0x8960d802eeb803,-0x7392187dcd5629,-0x1796209cd4d954,0x71a8707c5542ec,-0x402b0710f6e9fe,-0x911517966ba87d,0x496ee06be7c6c7,-0x7c08a2b6688d1,-0x152803f1b2afb,0x417d2b25abd2,-0x30ea87599ae,0x795b41ba2ee,-0xda57051a36d,-0x10c723f6ed41,0x16d4584b110a,0x235b32c3681,-0x2080036d7c5,-0x10e1d61e462,-179613919091,-62067585390,-12312512164,-2868700543,-623590644,-11173140,19218397,2965516,-802817,212992,32768],[0x44d81be2464071,-0x53c5dfc6f4da1,-0x7d3a85ed76a9a3,-0xfd654b353b5c9,-0xa7f114230646d,-0x8f86ba10db5d26,0x3fb14623daa73,0x178a48dd8bf688,0x1aa4a7d3283d16,-0x7752a0780b052c,0x1eee3fd7a0b974,-0x4657b24fde3ee,-0x57fb7651ea6f,0x5f812d760d9,-0xbaa76257624,-0x15cfc7e0f560,-0xcde8ab031f4,0xfc5cb3898f,-0x15b17a65eb7,-278096102162,-151945299501,-30096335664,-6365837674,-1264877374,-403239873,-100825487,-7845341,-7602143,-999432,-229375,-196608,-32768,-16384],[-0x22f6d6c618661f,0x54df00a955b877,0x7c9e2476957b7a,0x2876f359f5516f,0x2ed5595d624fb,-0x4e0b290fd70a4,0xf9d644a9d71a,-0x201f3f2b5380,-0x1c8112e9540,-0xcdbebd3a551,0x56e50341b8e,-0x358668ea727,570153071904,-154104779406,-10561714617,431739773,-2506946247,-31780215,-72986957,-59173959,6393411,-7780033,115157,-278387,-98255,7,1],[-0x56ca8c5733d2,0x7f8d8320ecd4,-0x5238734a8d92,0x1f84eb092a98,-0x85e2e5f1c9a,0x1642154bfbf,-98106724748,-31643860935,11968643751,-1879741404,-436687851,325066836,-136432351,33407456,-6078210,163847,131078,-65534,16384],[278707069,-355693762,262912705,-107778051,32944265,-5022050,-361076,442705,-131057,16387,-1]],4072129938364148939703756273650656953624176729893540884119552,0x691b37e9fe618b50848231da10fa0d31a1d0257fb58⟩
set_option maxRecDepth 100000 in
def dtA_14 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[41134255401,8664759577,954147004,31064590,2621519,225297,18642,-60,175]],⟨⟨0,0,-1024⟩,⟨195,-1024,0⟩,⟨-1024,-195,0⟩⟩,135729*2^54,377031*2^52,963645*2^31,16,6,285⟩,.no),
(⟨pk2 290 65 [[37961818982,7825710672,824677704,19411265,1475846,126197,10000,-672,112]],⟨⟨0,0,-1024⟩,⟨194,-1024,0⟩,⟨-1024,-194,0⟩⟩,699019*2^52,830263*2^51,167453*2^40,13,6,215⟩,.no),
(⟨pk2 290 65 [[31151201167,6302121181,638771441,9972716,667143,63407,5128,-796,82,8,-2,1],[715991,69586,5100,142,68,-1],[2]],⟨⟨0,0,-1024⟩,⟨193,-1024,0⟩,⟨-1024,-193,0⟩⟩,858423*2^52,228583*2^53,309211*2^44,10,10,176⟩,.t 10 21 108),
(⟨pk2 290 65 [[27483225703,5468986996,536273195,4687556,245016,34803,2998,-777,63]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,173725*2^42,724537*2^52,69107*2^56,198,6,13⟩,.no),
(⟨pk2 290 65 [[23555258136,4623613247,440405569,1270322,7664,19760,2040,-689,59,0,-2],[317042,24917,974,-84,18,-2]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,981779*2^44,398173*2^53,169617*2^55,144,10,10⟩,.t 7 25 108)]
set_option maxRecDepth 100000 in
def sA_16 : SU := ⟨⟨⟨2^34*pk2 290 65 [[0x178b56362ce736b34809,-626485066375,0x2a4ab1656fc,-0x2ae7c80657f,-428637152206,-183311419026,-668086859804,-0x1105200e3ef,0x116ac128665,-0x304f8833f58,0x31aa5c5383b,-0xf78905716f,-477411643698,-0x25a51c75b17,0x130e70b4d34,-152903846685,-27471014426,4340447584,-186020466,466235367,-852093692,-1014238853,1434179307,104785096,-132590025],[-0x149922a3853,0x14ac4087059,96806438269,-0x10dd9428648,0x279f3c45a1a,712567226959,-903993203151,375918691704,495061785552,-0x1e514afa743,574490207110,-88673156852,-8293131020,325611289,-689741565,-1324776344,-757520118,84389117,-82422392,-13596634,-7879211,-1417711,-287763,-55982,-19418],[0x10f462a75c2,0x13da247a21f,0x1e997ec9755,683975432357,34038911675,-85455574005,17223876961,-2118976112,-99883713,-784443687,354719206,-211963546,36102794,-8833201,-449690,62892,-137507,1777,-3554,-3170,462,-432,17,-14,-5]],2^74*pk2 290 65 [[0x10085287e54,-180118982303,17469302050,-224763124,-277905396,56659193,-5864720,133886,71312,-14995,1555,-45,-15,5,-1],[-5658133,1747941,-280602,20068,2066,-857,130,-9,-1,2],[26,-13,1,-1]],2^73*pk2 290 65 [[0x149c17143e3,-391753332939,62129903571,-4740696721,-421385228,199300052,-33200330,2759177,99630,-72625,12322,-1056,-17,21,-3],[-12306271,5318023,-1185292,148417,-2792,-3273,808,-100,3,1],[82,-46,13,-2]],0x1a7ed78330841000000000,0x560127f5ec77c5c440ac1e,0x33e5cb782e1d8b525bf544⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^108*pk2 290 65 [[-0x5cace653a833819ae105887,-0x23e27e5685792a,0xa67833dc6467ff,-0xa8e28953c684a9,-0x188d575aaa5e02,-0xa7ffee5cd69e7,-0x264485fc410bfe,-0x42fe96123847dc,0x448e9f019cbf7e,-0xbe294733d21321,0xc37e7870360b43,-0x3ce5a289a95e78,-0x1b588c5d477535,-0x942dc06da4ee0f,0x4b0298481f731d,-0x8c21ce15ac8a5,-0x192d290ee89b4,0x3fa577cb69d5,-0x2ba4bda6db2,0x6d62fa3eae0,-0xc7ea5ba144a,-0xedf51a52810,0x1507b85394ab,0x18959749a34,-0x1f1b9b884f9,-0x10653f96b8d,-175798220608,-62033874637,-12309462395,-2868201177,-623549545,-11178039,19219015,2965526,-802818,212992,32768],[-0x5114332868b9e7,0x515f728f9e7c73,0x58b869affce35,-0x4262ec38ceaa38,0x9bf5f7549ff417,0x28d0c36b433675,-0x33c7bf4b5b7a7f,0x15884d344c9415,0x1c5b5cab7457a1,-0x77562028ef5fe7,0x20e8107de32a0a,-0x5144356e224c8,-0x799b52067398,0x4c64d45c298,-0xa1d32eac38f,-0x136d09256c2c,-0xb1ba171dc58,0x13cc91e3f52,-0x135671d66ab,-219215004849,-127034476075,-22857386094,-4639522872,-902579601,-313068424,-88835904,-6922155,-7587257,-997898,-229240,-196600,-32768,-16384],[0x42bcb1cdadeb18,0x4e24692c845e49,0x7872546c8d928c,0x272d81978336b1,0x1f32196212e96,-0x4e514f52637fa,0xfc9029c5581c,-0x1f125b6060c9,-0x176f34615e7,-0xb80b2bb74c0,0x53391b26a72,-0x31baee66855,582076000171,-142415409242,-7250230220,1013990054,-2216984760,28656695,-57300742,-51109328,7449960,-6960631,275228,-231670,-81919,2567,203,3],[-0x55aa8ee00116,0x7f1aecbe313c,-0x5223f41a0785,0x1f8227c94ce5,-0x85e9f864091,0x1643bbfab9f,-98144620350,-31636252121,11970821792,-1870368217,-439446862,327049037,-136562652,33485860,-6063692,165373,132702,-65328,16449,43,1,5],[282031025,-357133954,263243012,-107812434,32943360,-5021440,-361174,442720,-131056,16395,-4,2]],581732848516674029859222745736842757180183247203751881080832,0x1a1299a6fc4a2042af4d1094f0f47e474675f216bf38⟩
set_option maxRecDepth 100000 in
def dtA_15 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[32675494107,6319891205,583933249,-1929667,-233209,18614,2435,-964,80,1,-1],[198529,13866,277,-81,10,-1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,305233*2^46,933297*2^52,795393*2^53,261,36,18⟩,.t 5 28 108),
(⟨pk2 290 65 [[16069559715,3076150992,278249707,-2103074,-179815,7780,1149,-465,40]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,647135*2^48,822647*2^53,528039*2^54,115,13,9⟩,.no),
(⟨pk2 290 65 [[15727463539,3002586188,270819241,-2131724,-169388,8162,1146,-467,39,0,-1],[190953,12546,133,-87,10,-1],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,989631*2^50,1009557*2^53,608451*2^54,106,34,13⟩,.t 3 31 108),
(⟨pk2 290 65 [[15790088040,3041673294,281211138,-649544,-51507,12986,1264,-459,38],[95549,6684,158,-34,5]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,398617*2^52,862275*2^54,373347*2^55,126,40,19⟩,.t 2 33 108),
(⟨pk2 290 65 [[16174098276,3242234995,330651120,6347421,593836,57384,4573,-217,55,1],[101849,9066,609,14,10]],⟨⟨-7,43,-1024⟩,⟨185,-1024,-43⟩,⟨-1024,-185,-1⟩⟩,315093*2^56,877739*2^55,418747*2^54,43,67,131⟩,.t 1 34 108)]
set_option maxRecDepth 100000 in
def fA_17 : Sf := ⟨⟨pk2 290 65 [[0x1000000001666759c54a6f2c9d9c7,-0x1d1dcfe41fac689204c8,-0xea511da314602b4ef1a,-0xceffa89088cb6be10f2,-0xb295b9a202e4f57d16,-0x142227bc56257a1e0af6,-0x15ccce54eeb3813e88d5,-0xc25275027098477507b,-0x11d78a76f2e2cc9c5b6a,0xbc2ad5436b5ee879496,0x15705d1ff911350a00bf,0x14533634b8f6a0253d97,-0x344353dd0e40689c04,-0x10f7be3a475f5fb813a9,0x1aa3fd81eec0df95e75,-0xe26bf21540d1a6c00f,-0x5c241d5743b76203cd,0x89660c1bbc8a47d29,0x22b212ce88b7d175,0xfaa7e5150f5367ee,-0x200f3962708d8dc00,-0x2504c7c8de09e32f6,0x36667de8376eda814,0x2c48f4e44c4f3def,-0x53c0fd5a31e99341],[-0x1abfcd0703fdcb676c8b,0x1279c57ed4a7176ebe32,-0x12386251a90c793d07d6,0x7a160f6c0404f0d448e,-0x52243ce342c250f86e,0x41b62624da85a753acd,0x149dafa819c1cdd2782e,0x33f9e955c52564bb833,-0x6716bfc2d37b693a407,-0x1038138fa33004c35adc,0x609e5e7088814bbebbb,-0xd0233bcd49136d5e79,-0x107ead6f5ff2770494,0x1b12c84fce6b4a434,-0x1742d9061aafae3bb,-0x306e70f2dd08604f5,-0x1ad0baea5fb5cb0cf,0x4105b3632152859f,-0x2fde62d0d67c202c,-0x6c93972662991f7,-0x4424e3fa8d15838,-0xa9c9de17b22cab,-0x1f35d672fe9382,-0x58f38b9a78241,-0x248ef7531edee],[-0x97c23c9cf4879743ccd,0xae759c850b5d3ae42bb,0xfd717d7d53c02402c01,0x454c0253e24d7f62634,-0x2be38104b8b2a2bbe0,-0xdb701491578aed093e,0x2ad18192c20d8dbde0,-0x55c78dcc328916d2d,-0x3442c852c1cab986,-0x1ce2ed6f535324db9,0xdf3ad40082877e08,-0x813a0a9fed7b82bb,0x17f2497b51da3847,-0x55078928356a79b,-0x2c3fa71136f222,0x1076b4719ae93e,-0x142335155fb735,0xe5fef86e61b9,-0x6e8b20feaee1,-0x73ac0c1a46b3,0x16a1263e51e7,-0x10757214e564,0x1212136608b,-522107363304,-189591369037]],pk2 290 65 [[0x37b17f595f175528a3008acbed6eb,-0xb0ceaeba7761809be8e488443e9a,0xf43be2a3e9611927e8505b74655,-0x50ca5a376d9a7d013772e2014a,-0x471ba98c6c7339d2edfc6d4171,0xcedcdbcb3b30f32385731c129,-0x1831a1704ab2737d1b3c11a50,0x3a0436713e615449aebc973,0x3995a0ea8c31c2b718cfc6a,-0x10e998aa55c299989dd644c,0x12175dc71cc2a6bbe70bba,-0x1eb8195fbb8721de8253c,-0x745a90d7992aeeaf270c,0x11c701d7e97d2e4dfb1b,-0x321c27345829d00cac6,0x49d5d17a6c98d30fe7,0x381a30d3fef95d5411,-0x16898fe680ca2540d,-0xdecf94227f17ae7,-0x8e6a0065d2342a6f,0x12010bee7ba702571,0x1626596f56cb08565,-0x1e0ea8e63d307aaba,-0x30021545c27eb7b3,0x2b50b6d6a6c9d139],[-0x16bfe529621215b85e0e01745,0x68b10f151dd1a5c4d6af7135,-0x11bf06bc4a7d06b0f4ec11cb,0x1227bb95467ef79f509e341,0x1b9dc9c575240e527d5a5f,-0xe64d77a6e3da941e0775f,0x1c699ed42a7901b24abe2,-0x309c1ca9aa7bd45f96bb,0xdbaa6de279a066d291,0x10c20a54abcbdef41e4b,-0x30fe4c3d0436f977485,0x5c69ca768afaea0ccd,0xae3fa1be5824b0580,0xfa11d01ad3297e7,0xe552543b286aed25,0x1ca7de31ebeccd94f,0x10f6ce52297e30b31,-0x151fcd5f367e54c9,0x1bf880189a95a87d,0x54cea65521a1786,0x2e07cd7b06fa0fa,0x9044a03180f539,0x1da5f3b99b47b3,0x5b8488e93dd61,0x1dd7dc4f9246e],[0x71668cb6149bc18f0130,-0x3a25b6d76ad0f272b0f2,-0x4cd187785ebb16b837c,-0x6bb9400e201012214fb,-0x1390d9f36406f47d55,0x783e1fe6f474dbe73a,-0x13227bc72cd4bd77c8,0x2a1e96b5fd6f9d0e6,0x29445651afd77118,0x110266c255a9effaf,-0x7279cb9d83885506,0x45ee9b27d3f54105,-0xabb90f06e0d9ec7,0x2dca7a47b37f50f,0x339edcd9427b1b,-0x2abf44ef0f8cc,0xbfc5162f5bc46,0x20d6aa46c057,0x56869a0b9739,0x48e74c1c35fc,-0x83ae15406d9,0x9947adeeda9,-168198998681,356047790241,130921634022]],pk2 290 65 [[0x291be41293ccae5a5f8f5dcef398e,-0xbb571841e6a1ede6d43d333f0bbd,0x1d19e6214a606db405461384f067,-0x241a21605e0339d6a1620ff565a,-0x3495b5bc377351e6cac2208793,0x17f20d456f01b984d0dee65975,-0x408707d990a7b0c424f3a8247,0x53a407553780e61d46a6eecd,0x2ee623827bec37b566b1c24,-0x2482ef5c35914edd70e369d,0x5f8af09249e77f1d00fe67,-0x89b25396b34b325f1f1c3,-0x328ab1b69c081fdfa432,0x2932a3f4d9bd0ccbbcfb,-0x6e1b076a2edc9869e23,0x2f73f8335672a5fc90,-0x2da29a1280bb2798d,0xec872d4198d937f4,0x128b3acb41a66708,-0x1039aa5b853129e7,0x121ac2848e69fc27,0x15979dfb76ff042d,-0x1ae81445e41c2c55,-0x441d28936c905ac,0x22861861ed37b95],[-0x181ad86cadbe50e37be7ff4f0,0xa427b68416d4442201eca969,-0x24cadb8b8182b889778fc953,0x48d7482c15a789d0e13ee9b,-0x16b10c52a6f9e22cb05899,-0x1a318b7af20633f41e9439,0x6550d0faad4ce62cdc16e,-0xcd1a92ee7c7184350ee4,0x5caa2f04bc8eb170a9b,0x3b36cfeba9a79faa818,-0x2ce4878b1a3eb3454c,0x503a2784ab17c2dd7,0xc5f0c4b75ac20a70,0xc594300ade22ec8,0x118ab5fb5a183664,0x1ba91b70e17e5056,0x11b89920e66f11a3,-0x117be7376181e6,0x1bc6599619a4fc0,0x6a382db7073e1d,0x33fb2108f54682,0xc2361633c6e75,0x2bd9fa32933fd,0x91a62d4b174c,0x2990ae9a927d],[0xa61ec9849f3e38885368,-0x5e14e5ba6de08110e76f,0x18dce2ab13073096c8ba,-0x4af26ff15000811ada7,-0x46e3d7c0e9df4f066,0x7b9213039c833a3f0,-0xcbca1c48c4bbcee4,0x232bdf415e63878a,0x3d6b218371a3134,0x105b3c273d47bad2,-0x5bac10252006f9c,0x3dbb3c771c6b64f,-0x6f36eccff812ef,0x29e5f16762a5af,0x4efc8521666e7,0x63dd56d7a81b,0xc466db248630,0xe88de0f975e,0x75809b075b8,0x4e4b6c104e3,-129695133206,652098915384,30786612237,26950484935,9672405253]],0x590c6028472e807382c0,0x534d9aa28940c98b7b9a,0x185c1d14d0cdeb0e0ae6⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_16 : List SF6 := [
⟨pk2 290 65 [[9282044628,2088659798,273956930,20890976,2915346,407845,60988,9852,1659]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,868213*2^55,704557*2^57,212575*2^58,90,37,16⟩,
⟨pk2 290 65 [[8645921051,2044437364,300329185,30647495,4781071,737222,118074,18560,3228,837,147,27,5,1],[129834,21156,3767,646,131,23,5,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,447805*2^58,157721*2^60,136747*2^59,75,49,24⟩]
set_option maxRecDepth 100000 in
def eA : St := fA_17.out
set_option maxRecDepth 100000 in
def cfgB : Cfg := ⟨290,65,7,266,112,34,28,24,2,16,2⟩
set_option maxRecDepth 100000 in
def bxB : Bx := ⟨15389967888696926859509487462514688,280384030361334039123002287718400,51922968585348280532762361856⟩
set_option maxRecDepth 100000 in
def ggB : Crv := ⟨18692268690725379462709786785192346,1,[0x2b27340ed8b104000000000000000,0x115ab93b2e793a000000000000000,0x1ac620b2fc3ac100000000000000,-0xe38ae079732288000000000000,0x1a816dbe013a85000000000000,-0x5748f2c0ec0a3c00000000000,0x1602e2738db26500000000000,-0x5e2000941dcbbc0000000000,0x19891088579e9b0000000000,-0x6eba13cb9c7dd4000000000,0x1cd904e1bf65e2000000000,-0x7a74ddfec1104c00000000,0x2c4bce7697867600000000,-0xc41d27a17f25f80000000]⟩
set_option maxRecDepth 100000 in
def stB_0 : St := ⟨2^112*pk2 290 65 [[1]],2^74*pk2 290 65 [[814738116182,14843406975]],pk2 290 65 [[0x20cee1e1a1158bcd52eab99ccd8ea,0xd1708df616cb3672b351c995eb7,0x157e771b50d4efd247ec732d5d,-0xd2e82f66468713ac2eb5a54,0x1fd7e227e9f3a5a62b905a,-0x7bf9975e919e5f2aa276,0x22084b8c002f49cce65,-0x991d39b0a7c13283c,0x2b120060e1dc7442,-0xbeb3f6ae3f46eb,0x314c7ed67965f,-0xa9b10877eb4,108242891961,-491934061],[0xa7c5ac471b47880000000000]],0,0,16777216⟩
set_option maxRecDepth 100000 in
def sB_0 : SU := ⟨⟨stB_0,idF⟩,0,0,0⟩
set_option maxRecDepth 100000 in
def sB_1 : SU := ⟨⟨⟨2^44*pk2 290 65 [[0x280f60e8a78265ff19,0xfd544ea398b9cae0,-0x1cd0b7ceaad10be,0xb6622ab2c7b71,-0x5bd657fcecb,-0x3759546c66b,277195896792,-21141999360,-5536859634,1206383319,32572078,-518813,11368,-108,2,-4,-3],[0x782aaacd7a44,-0x18b0d8c31af,25073350633,354489402,-45996444,2243745,-97146,10324,10537,340,-6],[6988035,-324803,11607,-340,8]],2^44*pk2 290 65 [[0xbfbd9ca60947361d5,0x5f59773d09a70e77,-0x3938864f9036a,-0x4f83376bc13d7,0x39059cf7506e,-0x22968000378,134012298219,-24704113307,-29889213040,-1638810669,-17004680,217693,-7394,231,-13,4,2],[0x34e777266dc9,-917973070560,18111609817,-547089754,18241870,-545343,14677,-1221,-1658,-86,1],[-6411002,339737,-14049,492,-14]],2^43*pk2 290 65 [[0x351f543f37d312bd73,0x1b0a3c5bcfb3218ec,0x20358ace7809e4a,0xd3e116270448,0x1751aa19fe50,-0x253ed21c75a,189573416061,-25325611612,-22414621383,-644807179,-2112791,-24152,-254,49,-3],[0xf6bdcd9154cf3,0x1b9334bf8d6d,-780302516567,17278734143,-192752199,-9652729,1137073,-143655,-101609,-663,17],[558553,-26826,954,-31,1]],0x21dc572f9b2c,0x51012ecf14fb,0x8d9cf9e9f663⟩,⟨⟨-414,-66,1024⟩,⟨-300,-1024,-181⟩,⟨1024,-327,361⟩⟩⟩,2^122*pk2 290 65 [[0x1543a098bbf4753dc9d5,0x9283804060c510551e,-0x2d9e746155db63432,0x14ceec4772247264,-0x80d6b354eac554,0x17293ad73d923,0x18d9546e9dcf,-0x3711c2398ca,-718152246918,195434956269,-112244659,-36491086,1682912,-64193,3595,-742,-456,-24],[0x457fab3649801e,-0x29bf8ab2a7687,0x170043da371e,-786140345299,20406238000,-325316502,-10252571,2594699,1607783,-25120,485,-15],[-714158713,57666267,-3267192,150623,-5797,177,-3]],548567353346181705463376237522332559954680053999918617985024,0x3e9b19ae3b26827e59f84ed2fe66dcaa15f0⟩
set_option maxRecDepth 100000 in
def dtB_0 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[10156196632,-99030135,2039354,-40408,872,-20]],⟨⟨-991,-1024,-332⟩,⟨1024,-912,-433⟩,⟨112,-718,1024⟩⟩,210865*2^21,710213*2^19,1017471*2^18,84,32,22⟩,.no),
(⟨pk2 290 65 [[9971560644,-152273252,3299312,-75856,1816,-45,2]],⟨⟨-861,-1024,-355⟩,⟨1024,-764,-444⟩,⟨145,-686,1024⟩⟩,623215*2^22,21953*2^26,416823*2^21,46,30,13⟩,.no),
(⟨pk2 290 65 [[10519801524,-224096719,5790272,-153747,4123,-103,7,-3,-3]],⟨⟨-651,-1024,-376⟩,⟨1024,-537,-432⟩,⟨193,-603,1024⟩⟩,570039*2^24,191499*2^25,22981*2^27,38,40,17⟩,.no),
(⟨pk2 290 65 [[10747007852,-303588546,9510340,-285148,7921,-205,-13,11,10]],⟨⟨-651,-1024,-376⟩,⟨1024,-537,-432⟩,⟨193,-603,1024⟩⟩,585067*2^25,210055*2^26,316941*2^24,30,36,16⟩,.no),
(⟨pk2 290 65 [[12019810091,-429647139,14677890,-370342,2189,495,-38,-2,-3]],⟨⟨-414,-66,1024⟩,⟨-300,-1024,-181⟩,⟨1024,-327,361⟩⟩,318541*2^26,907877*2^26,944521*2^26,35,24,57⟩,.no)]
set_option maxRecDepth 100000 in
def sB_2 : SU := ⟨⟨⟨2^50*pk2 290 65 [[0x36428a28980e5874,0x2158cafcb95437c,0x6ebf47a88f1d6,-0x2d05ff89b93,-349012210877,-2642362623,-1553119904,-115481100,906084212,36752451,479743,-925,-83,-1],[0x214a12642b0,18440134462,-176428217,-3658679,50594,864,-342,-7,185,-2],[252140,-8103,157,-3]],2^49*pk2 290 65 [[0x13c5873b97605726,-0x2ffd436ff4b50e,0x1288e46454a65,-0x3e02929e3e6,3567452427,975116903,-174540156,-5294745,79174426,895632,17167,160,-16],[0x24a04640787,-44702404996,592997758,-7725851,217926,-5798,510,11,-229],[-828778,34522,-856,16]],2^50*pk2 290 65 [[0x3c3b22880bd52ab4,0x2286db883f3b79e,0x67b71f9c1902a,-0x187a5e77c3a,-136563444535,-948705317,-732903163,-51198433,426356344,15412535,179536,-146,-14],[0x11628de7a090,210527018174,-129059876,-28902863,153295,-3557,-3177,-146,1884,21],[10529,-443,11]],0xc206d56f63f5b,0xf16bf9e6582fc,0x722597f40f2c2⟩,⟨⟨-660,1024,179⟩,⟨-92,-307,1024⟩,⟨1024,632,208⟩⟩⟩,2^122*pk2 290 65 [[-0x3d33a967c576f758c8e,0xe3d3051de893c449dd,-0x16b80a9907a4a56ae,-0x194ab31a7201baa,0x31942a1c8c185,48946302482,-0x281cdd32c363,-0x168e6930b80,0x1722892a78a9,52143892655,-1258442292,16439645,-14173,-3758,742,129,-242,-42,1],[0xe36e7239421a48,-0x6e70fe62f8aae,0x225f363752dd,-535210579536,7318678782,-90509475,17320273,280227,-9714244,172458,-2304,39,-1],[-11671967493,638999359,-19367595,392759,-5435,-34,-3,1,4]],118527657083220002242421293420662259856233341022187525505024,0x130be1108243ca8aeb981787a4fcbaadf575d0⟩
set_option maxRecDepth 100000 in
def dtB_1 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[14025648351,-518803853,9515943,464609,-46339,1396,347,31,-111]],⟨⟨-434,-162,1024⟩,⟨-125,-1024,-239⟩,⟨1024,-194,405⟩⟩,178713*2^29,644663*2^28,448873*2^29,42,21,42⟩,.no),
(⟨pk2 290 65 [[15981307544,-329936716,-11710719,767626,12108,-1812,-328,-47,123]],⟨⟨-434,-162,1024⟩,⟨-125,-1024,-239⟩,⟨1024,-194,405⟩⟩,26243*2^33,290581*2^30,256535*2^31,35,18,34⟩,.no),
(⟨pk2 290 65 [[18535279931,-56231730,-11013095,-65548,11221,340,-11,-8,-1]],⟨⟨-671,1024,123⟩,⟨-215,-298,1024⟩,⟨1024,609,295⟩⟩,253857*2^31,892357*2^30,903973*2^29,33,30,21⟩,.no),
(⟨pk2 290 65 [[22765137941,68579022,-5689062,-46663,1580,0,99,21,-42]],⟨⟨-681,1024,137⟩,⟨-177,-301,1024⟩,⟨1024,628,268⟩⟩,961055*2^30,24123*2^36,380403*2^31,35,29,22⟩,.no),
(⟨pk2 290 65 [[27546987848,133771713,-4399314,-32470,1175,26,-37,-2,10]],⟨⟨-660,1024,179⟩,⟨-92,-307,1024⟩,⟨1024,632,208⟩⟩,456671*2^32,317369*2^33,659197*2^31,35,28,22⟩,.no)]
set_option maxRecDepth 100000 in
def sB_3 : SU := ⟨⟨⟨2^30*pk2 290 65 [[0x12c155b8217d56a4c871,-784070292,-146919450859,-190626153169,528227912362,104462142361,-559637085513,51846840562,-840366757,5540253,62751,4712,2268,8174,587,78,-229,-25,1],[78108945813,243553544116,442860537833,64631919098,19617726557,-375505936,3225019,-22325,10297,-4206,-1544,88],[146175235398,-20751186,130500,-622355,7244,-553,21,1,-3]],2^53*pk2 290 65 [[0x1a57bdfa8eaaf06,0x33e135cd0b2a3,0x217759e0c7cf,-438750827253,757822612,71521321,-2028609,38082,-761,12],[386877580403,-851834115,-6875745,-623311,17567,-463,9],[-110192,204,-58,1]],2^54*pk2 290 65 [[0xb9c106dea2cf4d,0x378b4b6d47d5d,-0x2490dda6b4d,-158162523511,1474591083,-5672784,-140816,10807,45,-2],[159706061155,-2606561488,-21417592,223132,11572,-166,2],[-256149,3080,-25,1]],0x560d65b7c0000000,0x57330ce94fa4ec62f,0x4f236758cbf856835⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^108*pk2 290 65 [[-0x172b3994e9f11dc68730f7c8,-0xe6edb0c16e3,-0xa9077bf36a576,-0xdb5035e199c95,0x25fb871b9e4aba,0x782ebc62efa7f,-0x283db3cedbf69e,0x3ba633cc1bd39,-0xf7825b6a59f,112132617662,1270059685,95376292,45909906,165441074,11884652,1583473,-4632827,-512044,25353,103,-1],[0x59dd0e0530f28,0x11834a982bcacd,0x1fd819960bcf4e,0x4a5bbaff03671,0x1691ea51bc200,-0x6e98917a844,65273157513,-451842038,208417038,-85125871,-31255134,1775854,-3481,-685,-92,-9,29,2],[0xa82c4b40cc262,-419996111805,2641270602,-12596234616,146606124,-11195932,431744,10675,-66975,5318,-107,3],[-1988874048,18489002,-1243111,32877,-599,12,-6,-2,3]],2326931393243403969369883249303393762433571849875342235795456,0x6a4d120283f296fcc49a2afacf2940e0af90be0⟩
set_option maxRecDepth 100000 in
def dtB_2 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[35048820291,223777938,-3727972,-47340,567,13,-38,3,19]],⟨⟨-1024,-630,-240⟩,⟨0,-537,1024⟩,⟨-630,1024,389⟩⟩,613797*2^33,1011159*2^32,536477*2^33,54,29,27⟩,.no),
(⟨pk2 290 65 [[43073294851,343158940,-2176839,-53315,-64,90,-49,-47,24]],⟨⟨-1024,-630,-240⟩,⟨0,-537,1024⟩,⟨-630,1024,389⟩⟩,386425*2^35,443429*2^34,933411*2^33,31,32,23⟩,.no),
(⟨pk2 290 65 [[55305932631,517557415,200335,-41696,-148,81,-723,-69,428]],⟨⟨-1024,-922,-215⟩,⟨56,-504,1024⟩,⟨-894,1024,310⟩⟩,641653*2^35,906029*2^34,417583*2^35,30,38,28⟩,.no),
(⟨pk2 290 65 [[69420170014,731838889,3189668,-5456,-1507,-747,2037,605,-1236]],⟨⟨-1024,71,-212⟩,⟨-215,-283,1024⟩,⟨11,1024,298⟩⟩,466097*2^37,439587*2^37,736879*2^35,24,5,28⟩,.no),
(⟨pk2 290 65 [[84497599034,1096639992,6818085,46541,303,609,-1257,-493,782],[247823,-217,48,-1]],⟨⟨-1024,69,-214⟩,⟨-218,-269,1024⟩,⟨12,1024,283⟩⟩,170615*2^39,483469*2^37,74033*2^39,18,6,16⟩,.t 4 30 108)]
set_option maxRecDepth 100000 in
def sB_4 : SU := ⟨⟨⟨2^56*pk2 290 65 [[533233407,-24029,-1114,-24,-1],[3600,5]],2^56*pk2 290 65 [[0x425bb7a289d566,0xb09692924e37,0x4ca6cf2e415,-59466849105,298589943,7684841,-251272,5403,1045,25,1],[64721788731,-158424865,1547052,-89922,3363,-77,1],[-12540,255,-6]],2^55*pk2 290 65 [[0x5f5288642aced,0x1eeb48b16158,0xfb97998ad8,-864591467,80160107,-1231664,-73,797,76,8],[11328291809,85511958,3179250,-56330,701,-8],[16812,-64]],0x6d92d8ae6b5e22c,0x261bd7bc280e184,0x6483adec4f9b99d⟩,⟨⟨0,0,1024⟩,⟨1024,-237,304⟩,⟨89,1024,-26⟩⟩⟩,2^122*pk2 290 65 [[-0x1b1c30b0060616ac4ddd5,-0x446f5d4b348f1d17,-0x32c72f7ae1adbd3,-0x11a940fb71fc4e,-0x80fa6b0fa542,-0x26dfcdc6da7,0x1b06dd0a32a,201588515824,-0x12ab0a02348,5722754014,152593938,-1712572,11159,9307,629,85,-255,-28,1],[0xa40069b6bca197b,0x3ef6bf5b33f88,0x5b0544d050a5,-907513140671,155295212803,-3384889243,43835117,-61437,1894493,-9235,-1666,98],[-19634639702,10005985125,140261425,-5992504,94654,-1955,77,0,-4],[961386,-1605,-445,7],[-1]],10891101360651869540956376975885393251762779718067364728668160,0xad2f50725713945c8a3aad853d50c619215603f8⟩
set_option maxRecDepth 100000 in
def dtB_3 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[98970613967,261574760,10286216,-63278,756,-15,-10,12,5]],⟨⟨-21,-10,-1024⟩,⟨-1024,-250,-241⟩,⟨-77,1024,15⟩⟩,870217*2^37,345707*2^38,415633*2^35,6,1,63⟩,.no),
(⟨pk2 290 65 [[124546632967,403459964,13759131,-72535,912,14,67,-8,-37]],⟨⟨-8,-4,-1024⟩,⟨-1024,-242,-255⟩,⟨-79,1024,18⟩⟩,120273*2^40,88161*2^40,297931*2^37,5,1,11⟩,.no),
(⟨pk2 290 65 [[157055221054,568454807,18049120,-86909,1276,-5,-32,6,17]],⟨⟨-2,-1,-1024⟩,⟨-1024,-238,-273⟩,⟨-83,1024,21⟩⟩,1048081*2^37,722065*2^37,728841*2^36,4,1,4⟩,.no),
(⟨pk2 290 65 [[200195074682,772550324,23795436,-103698,1822,22,-34,-13,17]],⟨⟨0,0,-1024⟩,⟨-1024,-237,-287⟩,⟨-85,1024,23⟩⟩,561389*2^38,184261*2^39,394003*2^37,4,1,1⟩,.no),
(⟨pk2 290 65 [[248979244370,1006871946,30881160,-112215,2673,2,6,3,-2],[1051057,4278,218,-3],[1]],⟨⟨0,0,-1024⟩,⟨-1024,-237,-296⟩,⟨-87,1024,25⟩⟩,37521*2^42,376691*2^38,402681*2^37,4,1,1⟩,.t 14 15 108),
(⟨pk2 290 65 [[402377521108,1720435026,53719066,-119564,5848,21,-2,0,1]],⟨⟨0,0,1024⟩,⟨1024,-237,304⟩,⟨89,1024,-26⟩⟩,88523*2^42,297385*2^39,639797*2^39,15,3,16⟩,.no)]
set_option maxRecDepth 100000 in
def sB_5 : SU := ⟨⟨⟨pk2 290 65 [],2^58*pk2 290 65 [[0x14545c54a831a4,0x3c21c34df9f9,0x1bf641ee3f6,-12166955631,217647595,3423782,-36349,2210,-7],[24183666037,-4784876,2445646,-21081,1751,-24,1],[13345,-44]],2^57*pk2 290 65 [[0x2345a31c8ba20,0xce2dae6d148,490790363662,1964935802,82544726,370058,18194,522],[5182515159,56774830,2170280,-10911,676],[13431,10,3]],0x1a243f2e0f784de1,0x8cbab8fab16156e,0x1961e18618619⟩,⟨⟨0,0,1024⟩,⟨1024,-236,398⟩,⟨106,1024,-49⟩⟩⟩,2^122*pk2 290 65 [[-0x4be7afec799b12b56c8ee,0x81b4c83e8670a12b72d,0x2147577306f5a27f1d,-0x1a4edef10770c765a,0x4703fb47dba3729,0x1e069542d4d37d,-0x144946cdfc243,0x3f9736daa75,20698361269,-692911559,32870100,-54668,-4734,9385,634,85,-255,-28,1],[0x6a9dbdf9909a84d2,-0x980e4245ffbcfb,0x101dbe3b141a4,0x1b8d5a950354,257034507846,-19550783042,616020255,-3140800,-827774,-9055,-1841,100],[0x11defccfe8e,8311122837,-379108860,12133339,181463,-16611,536,-2,-6],[961386,-1605,-445,7],[-1]],30700682142214968641426295642295711832728778283394092033376256,0x7ae2bddfef6fe079f14a06c76a98238584edd4a68⟩
set_option maxRecDepth 100000 in
def dtB_4 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[495759405802,2288880144,73446506,-23898,10197,54,1,0,-1]],⟨⟨0,0,1024⟩,⟨1024,-236,315⟩,⟨91,1024,-28⟩⟩,1023769*2^39,675477*2^38,139249*2^42,14,6,5⟩,.no),
(⟨pk2 290 65 [[597786026847,3043116041,101372552,223081,18841,155,3]],⟨⟨0,0,1024⟩,⟨1024,-236,330⟩,⟨94,1024,-32⟩⟩,651507*2^40,191591*2^40,613701*2^40,15,9,1⟩,.no),
(⟨pk2 290 65 [[597786293122,3405199969,118649809,621629,30160,361,8]],⟨⟨0,0,1024⟩,⟨1024,-236,349⟩,⟨97,1024,-36⟩⟩,835347*2^40,453189*2^39,311727*2^41,14,9,1⟩,.z 37),
(⟨pk2 290 65 [[665193869879,-11925401939,-210583091,8534634,-92879,-2389,98,-1]],⟨⟨0,0,1024⟩,⟨1024,-236,371⟩,⟨101,1024,-41⟩⟩,687197*2^41,1001249*2^39,201483*2^31,7,4,1⟩,.no),
(⟨pk2 290 65 [[665193869460,-11926486611,-210609604,8535122,-92880,-2389,98,-1]],⟨⟨0,0,1024⟩,⟨1024,-236,398⟩,⟨106,1024,-49⟩⟩,383229*2^42,33783*2^44,818733*2^29,7,4,1⟩,.no)]
set_option maxRecDepth 100000 in
def sB_6 : SU := ⟨⟨⟨pk2 290 65 [],2^59*pk2 290 65 [[0xd7db98b8d0ee7,0x205ebc5a010c,956207744656,-10920826597,94676615,2468533,-46266,1558,43,-1],[21137914445,-96679062,-221748,6907,1134,-30,1],[39251,-798,-5]],2^58*pk2 290 65 [[0x1ed46c0782811,0x91acf31d46f,313780567900,-674761961,30533149,179840,4116,412,11],[5945459130,26054587,1103634,-22513,542,-2],[26852,-283,-1]],0x319b198edbb259dc,0xff556567571ec3b,0x1b76986186187⟩,⟨⟨0,0,1024⟩,⟨1024,-234,638⟩,⟨137,1024,-159⟩⟩⟩,2^122*pk2 290 65 [[-0x7a665b4883734e9144e9e,0x1b1a66f8f4d9f5b832bb,0x6c3ea522e361414269,-0x59fe53eb9a8df2c5b,0xf6636290f79f696,0x67956cb7c6d206,-0x462649a1d6cb5,0xc7d0f0d71ad,124576175888,-4511843927,72722311,93149,-18971,9650,632,85,-255,-28,1],[0x1161c12e12cf3b24a,-0x414654528f03889,-0x923a369d2076a,0xa72d5db2eaae,-0x10c57f8ef38,-79898477608,2912964237,-21234095,-1047688,-12067,-1594,96],[0xeadbd99b932,-486672430459,-2515800007,411159631,-7233688,-128586,8397,-114,-7],[961386,-1605,-445,7],[-1]],49864034978160103870424949226557712984670387831899241945497600,0x16d09ef7b03e5d37a4bcf6206f94ec43243196e5a8⟩
set_option maxRecDepth 100000 in
def dtB_5 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[665193869872,-11927811703,-210640563,8535801,-92880,-2389,98,-1]],⟨⟨0,0,1024⟩,⟨1024,-235,430⟩,⟨111,1024,-59⟩⟩,855965*2^41,584703*2^40,415869*2^30,7,5,1⟩,.no),
(⟨pk2 290 65 [[665193869748,-11929440035,-210676647,8536746,-92880,-2389,98,-1]],⟨⟨0,0,1024⟩,⟨1024,-235,468⟩,⟨117,1024,-72⟩⟩,954495*2^41,40225*2^44,844949*2^29,8,6,1⟩,.no),
(⟨pk2 290 65 [[665193868749,-11931452227,-210718515,8538062,-92879,-2390,98,-1]],⟨⟨0,0,1024⟩,⟨1024,-235,513⟩,⟨123,1024,-91⟩⟩,270317*2^43,719851*2^40,429185*2^30,8,6,1⟩,.no),
(⟨pk2 290 65 [[665193871236,-11933951093,-210766674,8539899,-92878,-2390,98,-1]],⟨⟨0,0,1024⟩,⟨1024,-234,569⟩,⟨130,1024,-117⟩⟩,612501*2^42,403883*2^41,218001*2^31,9,7,1⟩,.no),
(⟨pk2 290 65 [[665193868837,-11937065189,-210821203,8542464,-92878,-2390,98,-1]],⟨⟨0,0,1024⟩,⟨1024,-234,638⟩,⟨137,1024,-159⟩⟩,352363*2^43,460461*2^41,885855*2^29,9,8,1⟩,.no)]
set_option maxRecDepth 100000 in
def sB_7 : SU := ⟨⟨⟨pk2 290 65 [],2^61*pk2 290 65 [[0x4fcf455fca57d,0x68c22da3f17,162920811272,-3715151827,25931871,945953,-25096,709,49,-2],[11394314662,-148093828,-1638530,72922,-127,-37,1],[49187,-1742,-4,1]],2^59*pk2 290 65 [[0x213cc30602615,0x5560f3ad7ce,146897423739,-2391695297,13608782,543072,-10550,509,39,-1],[9286424472,-76011912,-918005,16388,515,-17],[75451,-2167,-10,1]],0x76ae31132a0a53dd,0x83b9041041042,0x2b8afad9741ef06a⟩,⟨⟨0,-231,0⟩,⟨-1024,-69,231⟩,⟨-195,-1024,-1024⟩⟩⟩,2^122*pk2 290 65 [[-0x9b8c67d51b86df4a673bc,0x2a2d7b2cd332dc2c8654,0xa1671f0b245d915918,-0x906d213feedb3c393,0x19ac3627aea378ef,0xa85e82ef16f943,-0x745b90671f620,0x151f8bba9235,310294888941,-12729593215,146317528,2131172,-89103,10176,652,84,-255,-28,1],[0x2633ab239c38e27b4,-0xcff1e84c804fa52,-0x1e0f2d0f95af4d,0x260b125b5de84,-0x68c20838cc4,-251141670861,10752089162,-94607454,-2369596,2302,-961,90],[0x523dc60303f1,-0x3a1fb2efd4c,4260915880,3283758656,-79160396,-567301,73052,-1358,-16,1],[961386,-1605,-445,7],[-1]],63565163113446019127605515500776357037788039255982792880685056,0x381b7914a2db76a1eb13b4e5a1a08862cefd7f4530⟩
set_option maxRecDepth 100000 in
def dtB_6 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[665193871226,-11940949987,-210881254,8546046,-92882,-2391,98,-1]],⟨⟨0,0,1024⟩,⟨1024,-234,728⟩,⟨146,1024,-228⟩⟩,811201*2^42,67123*2^44,449963*2^30,10,8,1⟩,.no),
(⟨pk2 290 65 [[665193870932,-11945777249,-210944075,8551027,-92894,-2392,98,-1]],⟨⟨0,0,1024⟩,⟨1024,-233,853⟩,⟨156,1024,-359⟩⟩,947865*2^42,627453*2^41,228555*2^31,10,9,1⟩,.no),
(⟨pk2 290 65 [[665193875652,-11951695880,-211003294,8557880,-92925,-2394,98,-1]],⟨⟨0,0,998⟩,⟨1024,-232,1024⟩,⟨167,1024,-656⟩⟩,553677*2^43,746689*2^41,952937*2^29,11,11,1⟩,.no),
(⟨pk2 290 65 [[665193876378,-11958712459,-211045972,8567061,-92992,-2397,99,-1]],⟨⟨0,0,-507⟩,⟨-1024,-232,-763⟩,⟨-180,1024,1024⟩⟩,656643*2^43,460621*2^42,476399*2^31,12,12,1⟩,.no),
(⟨pk2 290 65 [[665193886162,-11966363235,-211048220,8578615,-93121,-2402,98,-1]],⟨⟨0,-231,0⟩,⟨-1024,-69,231⟩,⟨-195,-1024,-1024⟩⟩,791085*2^43,265553*2^33,290141*2^43,13,1,13⟩,.no)]
set_option maxRecDepth 100000 in
def sB_8 : SU := ⟨⟨⟨pk2 290 65 [],2^63*pk2 290 65 [[0x25d4f22916a7a,-0x93bbed84213,-223721722730,-5901343979,-1039002981,-44901580,-3656727,-347793,-27731,1901,41,2],[9878151670,-518063804,664906,247010,-31627,-262,-49,-7],[105557,-10260,234,5,-1]],2^63*pk2 290 65 [[0x73423ce4f23d,-0x363e5caa6c8,-56547002122,-1015617527,-337730556,-10513223,-982750,-100533,-7569,916,12,1],[3626965934,-240029802,1691622,116327,-16474,69,-20,-3],[62991,-6776,190,3,-1]],1587,0x2694d2721b295e012,0x1d0b0f0f07a94245e⟩,⟨⟨165,0,0⟩,⟨-1024,1024,-224⟩,⟨-250,334,1024⟩⟩⟩,2^122*pk2 290 65 [[-0x9dc46317cef26724093d7,0x260059b7cf64bd75bb4d,0x9c2af1c9f3ab5efc53,-0x9328961f6ea7cb696,0x2b1417805c9d6bf,0x10a80579d1b94b3,-0x63b7e4a203c54,-0x92ce3e0361c8,-0x44ea6f4001d,0xe56ffd0e43b,459816980337,22516599655,1664803109,71828988,4086337,187124,-1510,-1445,-38,-2],[0x5fd05afb3f6ece9c3,-0x4540dfc08afb842e,-0x3ca0806d60d509,0x8ea60069a6c66,-0xea4ea0a34837,-0x4c89a684c11,-470775358707,-58727711760,-4163271027,539489194,-768694,75084,32816,304,35,1],[0x21a5c13f9758a,-0x311e90ac327a,0xeebecb79eb,33778023654,-3721413897,61260904,-2104271,-436838,-13667,7889,-257,1,1],[961386,-1605,-445,7],[-1]],64351491884831776299382941431238131191162667155932535681187840,0xc3d62c92252277ba40a3d7636e55a90dc6c4ed71c0⟩
set_option maxRecDepth 100000 in
def dtB_7 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[665193902885,-11972817721,-210971323,8590886,-93347,-2406,101,-1,-1]],⟨⟨0,-659,0⟩,⟨1024,-899,-230⟩,⟨213,-1024,1024⟩⟩,242267*2^45,756505*2^30,747795*2^42,14,1,15⟩,.no),
(⟨pk2 290 65 [[665193893668,-11972392446,-210771709,8596608,-93610,-2412,83,0,7]],⟨⟨0,-463,0⟩,⟨1024,-1024,-229⟩,⟨234,-608,1024⟩⟩,300897*2^45,34183*2^35,996713*2^42,16,1,17⟩,.no),
(⟨pk2 290 65 [[665193778365,-11948378497,-210489694,8571188,-93479,-2396,112,-3,-6]],⟨⟨1024,0,0⟩,⟨0,1024,-228⟩,⟨0,260,1024⟩⟩,502441*2^30,770727*2^44,2699*2^51,3,18,19⟩,.z 110),
(⟨pk2 290 65 [[680867831856,-29619659911,-1056626748,-41531480,-4225121,-254936,-19466,-1694,-141]],⟨⟨0,36,0⟩,⟨1024,1024,226⟩,⟨292,312,-1024⟩⟩,605799*2^45,6,987669*2^44,22,126,16⟩,.no),
(⟨pk2 290 65 [[680868039915,-28767966679,-1088754847,-43162339,-4214428,-262570,-19813,-1714,-146]],⟨⟨165,0,0⟩,⟨-1024,1024,-224⟩,⟨-250,334,1024⟩⟩,15,851275*2^45,671487*2^45,296,25,22⟩,.no)]
set_option maxRecDepth 100000 in
def sB_9 : SU := ⟨⟨⟨pk2 290 65 [],2^66*pk2 290 65 [[0x9eb2569e04a0,-0x53d30c76751,-51842074070,5148092754,-151772783,-2088674,90267,-4652,-136,35,-1],[5065569133,-431181668,7951578,479245,-31134,391,26,-2],[119931,-16993,782,6,-2]],2^66*pk2 290 65 [[0x3b1af4fb72ba,-0x3ab76249be3,19734632312,4776736007,-196495810,243553,177517,-6547,-32,30,-1],[3548270738,-400605020,12646568,369393,-41732,1003,27,-3],[127351,-21240,1242,-6,-3]],6,0x7b6092eb2c1a2713d983,0x119a9726bb56da7bd5a60⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^122*pk2 290 65 [[-0x6f80051ca67dce204ac8f,-0x34a34411d82,0x2e8f8bfb368,-0x14d76d16ce3,-0x798a4c50cb6,0x3348fdf1fb3,-0x1d40ee42ee3,0x4697db3f1fd,-402041928947,0x14747bfa96a,799202163,322181614,-2584096813,-31395093,-2143628,-165534,8137,2219,-99,-7],[0xe5973af574bb58ca5,-0xdfd99d624d1b19de,0x14717583d482488,0x3dc7e92ab5794f,-0x27763657d1845,275591901975,605131697928,-29009714871,6333041635,-1430192799,33188654,427373,-166006,845,-189,-21],[0xb9cfc4dd34606,-0x162f84795cf81,0xc2d25e016ea,300637387209,-43876861023,771663044,38854133,-1127470,90385,-54499,3287,-51,-9],[961386,-1605,-445,7],[-1]],44794923074490291220733998612651824121350000217738095968124928,0x35d3d394ad6e2ec61f04ea7294c98b5aafef2c73a30⟩
set_option maxRecDepth 100000 in
def dtB_8 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[569860144716,-22104587737,-1021759102,-39453324,-3401452,-238641,-17123,-1460,-125]],⟨⟨1024,0,0⟩,⟨0,1024,-222⟩,⟨0,389,1024⟩⟩,261,313399*2^47,510389*2^46,412,25,21⟩,.no),
(⟨pk2 290 65 [[476957835196,-14908231358,-1079052638,-41006013,-2411488,-225514,-15848,-1231,-112]],⟨⟨520,0,0⟩,⟨-1024,1024,-219⟩,⟨-184,451,1024⟩⟩,337903,921243*2^46,767939*2^46,499,24,21⟩,.no),
(⟨pk2 290 65 [[402777609296,-7215983520,-1166605724,-58935235,-1504766,-153952,-16627,-1259,-97]],⟨⟨651,0,0⟩,⟨-1024,1024,-216⟩,⟨-168,519,1024⟩⟩,698380288,20815*2^52,290077*2^48,563,23,19⟩,.z 91),
(⟨pk2 290 65 [[328597326418,19379250146,1392317758,89229395,6978010,545218,43530,3637,312]],⟨⟨-760,0,0⟩,⟨1024,-1024,-212⟩,⟨156,-594,1024⟩⟩,6,154659*2^50,859647*2^48,605,22,12⟩,.no),
(⟨pk2 290 65 [[281248067693,18633383406,1433478227,92052956,6663696,506680,41462,3540,300]],⟨⟨1024,0,0⟩,⟨0,1024,-209⟩,⟨0,672,1024⟩⟩,61173,433277*2^49,890655*2^50,641,23,4⟩,.z 76)]
set_option maxRecDepth 100000 in
def sB_10 : SU := ⟨⟨⟨2^12*pk2 290 65 [[358084857649,-19036896,38919,16420,-1121,4,-6,-5,6,-1],[-9212422,79557,-725,-97,3,-7,1],[191,-14]],2^69*pk2 290 65 [[0x20817aef59d1,-910394813281,-6707531161,930698024,-20267942,-207117,20971,-415,3],[-318331224,13044194,-36240,-13879,427,-8,1],[2223,-141,2]],2^69*pk2 290 65 [[0x1287453ec6f3,-955812715633,2659596138,1146316109,-39845415,-1585,39779,-1176,6],[-334212176,20479630,-238562,-23276,1115,-17],[3520,-283,6]],37587,0x165198999e3387a4e23,0xd6bb5fc221ea46ff68⟩,⟨⟨1024,0,0⟩,⟨0,-192,-1024⟩,⟨0,1024,-192⟩⟩⟩,2^122*pk2 290 65 [[-0x3dd8ea9c3e072cc091912,-0x50b8f510c334593d,0x29b2b89750045c,0x11d3ab981eb5c2,-0x13737c2632467,0x13bc0021956,-0x1a100e08259,-0x15193b5e9b0,0x19b00c3e791,-161796747023,-9121293338,1382122891,-2676993793,-32403982,-2171076,-167516,8112,2221,-99,-7],[-0x271047e413587c83,0x55d44ff3f9eb0a,-0xc7eef3f51fb6,-0x1ae318798628,957634667104,-0x1fe7abe740d,202117835988,-37514774884,4466637899,-1722413166,33209351,108157,-177099,304,-216,-22],[0x140ac6dea157,-0x34e6d0cce54,106797391266,-68205589665,5892455950,-3616787149,-182891264,250497,-181358,-57614,2297,-63,-10],[-157578335310,24391495136,-1320522415,5296926,2322950,294356,1302,-529,29],[511313,-88985,5676,-93,-6,-1]],24846252939527938005647301337432537432293044823378212060921856,0xd4eaa9dd9805634261762dd8818852c09e0a0790f40⟩
set_option maxRecDepth 100000 in
def dtB_9 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[242054046645,9265230124,384193834,5915257,263089,18538,1387,71,3]],⟨⟨1024,0,0⟩,⟨0,1024,-205⟩,⟨0,778,1024⟩⟩,6,159883*2^52,334185*2^52,646,21,8⟩,.no),
(⟨pk2 290 65 [[209980981787,8916282982,453711484,13599042,535911,17333,707,39,3]],⟨⟨1024,0,0⟩,⟨0,1024,-202⟩,⟨0,848,1024⟩⟩,157195,442173*2^51,393727*2^52,671,20,7⟩,.no),
(⟨pk2 290 65 [[165627120814,7149259833,392860244,14441455,660648,24616,901,36,2]],⟨⟨1024,0,0⟩,⟨-1012,1024,-198⟩,⟨-131,945,1024⟩⟩,6105161728,299887*2^52,58293*2^55,612,17,6⟩,.no),
(⟨pk2 290 65 [[130020856450,5452456544,302039035,11492067,550937,21890,850,32,1],[-68200192,1240789,6329,-1005,13],[192,-8]],⟨⟨1024,0,0⟩,⟨-973,1011,-195⟩,⟨-123,1024,1024⟩⟩,697621*2^27,815719*2^51,142911*2^54,542,15,5⟩,.t 45 0 108),
(⟨pk2 290 65 [[38193381045,1249950307,50161134,667950,20032,337,10]],⟨⟨1024,0,0⟩,⟨0,-192,-1024⟩,⟨0,1024,-192⟩⟩,1232,302555*2^54,203033*2^54,217,12,5⟩,.no)]
set_option maxRecDepth 100000 in
def sB_11 : SU := ⟨⟨⟨2^34*pk2 290 65 [[84283455582,-6954203,34341,7568,-376,1,6,1,2],[-4434541,51410,125,-42,0,-2],[150,-1]],2^70*pk2 290 65 [[0x13465773c698,-503355491795,-3729186395,517760275,-10954987,-117030,11446,-214,2],[-182805063,7392974,-15568,-7749,232,-6,1],[1309,-66]],2^71*pk2 290 65 [[0x6556f308c1e,-302293583868,565129668,359972055,-11983374,-11032,12044,-339,2],[-109784831,6477096,-68507,-7328,335,-6],[1156,-81,1]],0x4206080e44ba87682b0,0x24a175ee2ee11cf06ce,199345856796⟩,⟨⟨0,0,-1024⟩,⟨186,-1024,0⟩,⟨-1024,-186,0⟩⟩⟩,2^122*pk2 290 65 [[-0x29dc4052c4458c69e93c8,-0x7d483e427523b948,0x9d0e5d16fd2f6e,0x22e9e9c6275692,-0x1bb1e43dd59d3,0x11d30326e32,0x79fcdb35c1e,0x1a9e076a1a0,0x1cf87ea6b1b,-174811267946,-8806075378,1370735298,-2676902854,-32401845,-2171152,-167516,8112,2221,-99,-7],[-0x4fe3c2d20fda4807,0xeb69482d019255,0x9a1a4ed246cc,-0x30a326d6385a,386996450130,-0x29668aea80a,262242142571,-36324218716,4536571116,-1721992784,33234824,108372,-177090,304,-216,-22],[0x26d84bdf67da,0x1c766954277,-161458949382,-76667022620,6226553879,-3626347846,-182327064,260763,-180862,-57607,2297,-63,-10],[-157073497080,24293638260,-1316942587,5222319,2321192,294413,1303,-529,29],[515488,-88625,5644,-93,-6,-1]],16816829099795645122211621411711223671572038526331109007949824,0x1844d8ea084a7ce9a9e75b262480ecebb5bd6fa3a4a0⟩
set_option maxRecDepth 100000 in
def dtB_10 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[36547250215,1172197062,46248807,561632,16503,247,9]],⟨⟨0,0,-1024⟩,⟨191,-1024,0⟩,⟨-1024,-191,0⟩⟩,365947*2^54,881087*2^52,37692,10,5,180⟩,.no),
(⟨pk2 290 65 [[34855858352,1096655893,42579242,470127,13582,178,6]],⟨⟨0,0,1024⟩,⟨-190,-1024,0⟩,⟨1024,-190,0⟩⟩,428669*2^54,955065*2^52,641888,9,4,171⟩,.no),
(⟨pk2 290 65 [[33158749406,1024352799,39174139,391987,11175,126,4]],⟨⟨-1024,0,0⟩,⟨0,-1024,-190⟩,⟨0,-190,1024⟩⟩,9485328,1017175*2^52,987899*2^53,163,4,8⟩,.no),
(⟨pk2 290 65 [[28619084110,869558861,32803766,297792,8414,79,3,1],[1822677,39283,1714,23,1],[7,1]],⟨⟨-1024,0,0⟩,⟨0,-1024,-190⟩,⟨0,-190,1024⟩⟩,123573504,541665*2^53,560279*2^54,143,4,7⟩,.t 34 0 108),
(⟨pk2 290 65 [[35759217443,1065693562,39666282,322798,9010,67,4]],⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-187,0⟩⟩,182169*2^56,1022957*2^53,180229120,13,5,247⟩,.no),
(⟨pk2 290 65 [[34255782552,1001929218,36731258,261312,7297,37,2]],⟨⟨0,0,-1024⟩,⟨186,-1024,0⟩,⟨-1024,-186,0⟩⟩,894913*2^54,69291*2^57,268989*2^15,12,5,198⟩,.no)]
set_option maxRecDepth 100000 in
def sB_12 : SU := ⟨⟨⟨2^12*pk2 290 65 [[0x1e355bbaeb0e619b71a4,-0x5558743d4a7,-0x16f5e7c1cda,898693342692,-0x1275f0f4e55,0x372a3cc7522,0x55b9d634fa7,0x19050da25e7,0x2e013cb0a10,-240259408870,-11267447502,1782078051,-3490137482,-42247941,-2830813,-218414,10577,2896,-129,-9],[-0xef33147273,-0x4a37d55d564,574295627619,-0x42936f4c22f,-0x54d645294fe,-0x3fc7dfdd57e,450537219799,-45243109901,6030839620,-2244932344,43355307,141255,-230891,396,-282,-29],[0x319299c441c,0x3c1009331d3,-296519027140,-110778318089,8192348834,-4741717889,-236073517,356577,-234763,-75109,2995,-82,-13]],2^71*pk2 290 65 [[0xb31a164991d,-276138728424,-2083601039,284224462,-5885789,-65513,6164,-114,2],[-92986925,3841191,-6823,-4009,113,-4,1],[626,-31]],2^73*pk2 290 65 [[0x2146cbc9cdb,-93111687086,99162994,110043845,-3529035,-6025,3560,-97,1],[-31354419,1835171,-18403,-2075,91,-2],[302,-21]],0xffea88fc30bc4000,0x1f02f4cc94614c271ff82e,0x306aab5132132e34df9c00⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^108*pk2 290 65 [[-0x5cace653a8be2752208b8d91,-0x105d41bce041fc6,-0x46709ec8205988,0x281ee2bfcbcef4,-0x38a28cc981461f,0xa93d1e5c98b6cf,0x106fedd94b19feb,0x4cc1d6cb270b7d,0x8d22f957c3ccee,-0xab9d98c8fd84d,-0x80c5ab08c7f9,0x145de7838917,-0x27e33fc91d10,-530886579492,-35571923276,-2744585371,132907074,36388863,-1622016,-114688],[-0x2ddd4f61d3cff4,-0xe3b0eccdf516e1,0x19a3720bfa854a,-0xcc3ef533cf43d0,-0x10444b8d3a9153a,-0xc3abb726b282f6,0x141d0c9d5e358c,-0x20511c316baff,0x44ecb186d840,-0x19a818fa6eb8,544801713302,1775010400,-2901373279,4980620,-3538926,-360448],[0x98150cda19ab0a,0xb8439a6f333d3a,-0xd3cd2cba91729,-0x4f20d02d4ff84,0x5da0b75fa098,-0x36310d9bd3f2,-0x2b2b0d1b2eb,4480743320,-2950030349,-943815144,37635390,-1032211,-163839],[-0x91875e86d9d08,0x1699ff0304d0b,-0x13a167e37ee2,84180879569,38046409933,4823036292,21419020,-8667048,475156],[8507053512,-1455108741,92465589,-1524592,-98277,-16384]],9307725573151389513818572962590108319626801799870545148248064,0x311132922a5edbab62666024773d8715888aa7f3cc58⟩
set_option maxRecDepth 100000 in
def dtB_11 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[32689387540,939132943,33937094,208622,5881,15,2]],⟨⟨0,0,-1024⟩,⟨185,-1024,0⟩,⟨-1024,-185,0⟩⟩,8457*2^61,300645*2^55,760485*2^18,10,5,188⟩,.no),
(⟨pk2 290 65 [[30050110255,848928095,30269193,158943,4575],[1298363,21467,830,2],[4]],⟨⟨0,0,-1024⟩,⟨184,-1024,0⟩,⟨-1024,-184,0⟩⟩,633987*2^55,162967*2^56,917907*2^22,9,4,175⟩,.t 24 1 108),
(⟨pk2 290 65 [[32701140145,906344299,31916192,140141,4128,-13,1]],⟨⟨1024,0,0⟩,⟨0,162,1024⟩,⟨0,-1024,0⟩⟩,283093*2^25,198227*2^57,301919*2^56,257,18,5⟩,.no),
(⟨pk2 290 65 [[31341824938,853924881,29667719,103714,3256,-21]],⟨⟨1024,0,0⟩,⟨0,162,1024⟩,⟨0,-1024,0⟩⟩,506435*2^30,263195*2^57,326657*2^56,208,14,5⟩,.no),
(⟨pk2 290 65 [[29427362904,788833553,27059783,71812,2500,-27,2],[858384,11286,396,-3],[2]],⟨⟨1024,0,0⟩,⟨0,162,1024⟩,⟨0,-1024,0⟩⟩,837551*2^34,656243*2^56,706845*2^55,194,12,5⟩,.t 16 12 108)]
set_option maxRecDepth 100000 in
def sB_13 : SU := ⟨⟨⟨2^25*pk2 290 65 [[0x1de16b9c2aa50f55b271,-0x5682fc35f58,-0x453fc3a296b,0x3ddf407e8cb,-0x21f138584ea,-0x275c897859e,-0x1a0ddf94466,0x1510d90f33a,0x344e172e5cb,-242266777024,-10888605934,1760514064,-3451697126,-41769559,-2798967,-215991,10462,2864,-128,-9],[0x4e965309c9b,0x5055dc16902,-0x283559956e2,0x68016d34e51,0x5c82c710ea5,-0x4c80171c72d,560824138496,-41793349370,6066882095,-2220283620,42905958,139553,-228347,393,-278,-28],[-0x53c0455f0b1,0x48a05d2d97e,-332403495969,-115695641886,8010091232,-4690216178,-232379638,358255,-231568,-74289,2964,-81,-13]],2^72*pk2 290 65 [[0x62ec96663c5,-147122211255,-1128516036,151258252,-3090272,-35330,3236,-59,1],[-49541914,2034132,-3111,-2108,65,-3,1],[327,-16]],2^73*pk2 290 65 [[0x27db542fab5,-107054555789,57410202,125829859,-3937269,-8779,3979,-106,1],[-36049537,2071860,-19710,-2333,104,-3],[337,-23]],0x2f8f899252b64a000000,0x2a83e7e16d4e335b193400,0x5987986262f3be4cd3e000⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^108*pk2 290 65 [[-0x288ba4c4985fe000a1a90771,-0x10c5184ce16f6c6,-0xd6c72d222e7aac,0xbfe5e68bd9e06d,-0x6945de6e509b74,-0x7a14ac2dc447e4,-0x50cece64417420,0x41561317f0678f,0xa239c15c4bb7a2,-0xaef2c74702eac,-0x7dced921046a,0x145755888b46,-0x27e198fdb3a8,-530634758302,-35557699977,-2743915181,132906216,36383457,-1621951,-114670,1],[0xf3bd91756eef0d,0xf9299cb30c1c85,-0x7cb51fcd2eb063,0x1429388f5f0391b,0x11eecd2d621cf64,-0xed44a0292bd366,0x194fd0e9144af1,-0x1e2e266b745d3,0x4618eb3d148d,-0x19a7434b2345,545071414348,1772863392,-2900891080,4993233,-3537891,-360372,2],[-0x103c19fc31240f6,0xe140c1f60540f1,-0xf009f39c0fc9c,-0x538c2322d3297,0x5c8ca32bcecd,-0x3630f3129701,-0x2af5802e2aa,4551228570,-2941807196,-943761112,37651241,-1032063,-163811,1],[-0x9120c6767ba87,0x16962af5bc1a8,-0x13a219670b27,83815664505,38059375530,4822601955,21444654,-8667084,475171,2],[8517627586,-1455623042,92464181,-1524693,-98277,-16384]],4072129938417483160183400405379515620552774873875368319647744,0x49c0bb15d6372b03fa45add60f0a355ca88bb9685b38⟩
set_option maxRecDepth 100000 in
def dtB_12 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[23376517862,616469413,20933226,40980,1621,-25]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,1048255*2^34,1016197*2^55,793267*2^56,210,4,11⟩,.no),
(⟨pk2 290 65 [[22510721726,586400208,19723531,26263,1301,-26,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,447275*2^40,541141*2^56,943317*2^56,168,4,10⟩,.no),
(⟨pk2 290 65 [[17916910224,461711319,15400211,12046,868,-22],[560531,6140,200,-3,1],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,393989*2^44,144083*2^58,552111*2^57,128,4,7⟩,.t 10 21 108),
(⟨pk2 290 65 [[15874121088,404724632,13414330,4701,646,-20,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,273369*2^45,153453*2^58,616463*2^57,130,4,6⟩,.no),
(⟨pk2 290 65 [[14216613640,359579682,11845000,-605,495,-18,-1],[257372,2496,77,-1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,529443*2^47,653729*2^56,677561*2^57,110,4,5⟩,.t 7 25 108)]
set_option maxRecDepth 100000 in
def sB_14 : SU := ⟨⟨⟨2^34*pk2 290 65 [[0x178b56362a5407c0e0ec,0x24d85f1fd08,0x4d3afc7afc9,-0x40c8c931280,0x3a0e0e4c7c1,0x1c4351421ae,324544882437,803371451362,0x2a1b9f16c04,-187521866419,-7889834391,1334524111,-2576559278,-27174622,-1895504,-155452,8199,2134,-99,-7],[540599090915,-0x52b70a6fbd3,0x24ff03e23af,-0x1f9d76e2744,0x4610d7d285b,-0x3e3bf5dc243,529620771561,-29347871552,4634701758,-1662048160,34375209,144491,-170548,594,-197,-21],[-0x2cd3664ddb8,0x3b1d2d73740,-271591017443,-88618446990,6142696421,-3504468070,-167459210,753418,-164749,-54252,2303,-61,-10]],2^75*pk2 290 65 [[864964928875,-19311040877,-153403212,19686563,-398999,-4631,418,-8,-1],[-6502798,263445,-378,-272,7,1],[44,-4]],2^74*pk2 290 65 [[0x16444f9f906,-58652519931,9730145,68618614,-2113410,-5423,2139,-56],[-19750643,1120488,-10296,-1262,55,-1],[183,-13]],0x701d748b0cf05400000000,0xcd8101fb3c759c7d1d3000,0x96a241a7588b9c4ef13400⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^108*pk2 290 65 [[-0x5cace653b25631ca6b2fd1d,0x9107da374a5b61,0x12ffedf98909948,-0xff014cec5f6864,0xe4844346edf17d,0x6f3fc5c537493f,0x1296fab2a7a28c,0x2e044681471b68,0xa5beeb3f651cf4,-0xabdbc5cae6bdc,-0x73b165e5ff62,0x1391a0a7ab95,-0x25c810562903,-438129384265,-30560712743,-2506314873,132194961,34402220,-1595787,-108107,249,6],[0x1ef719b5c58aa0,-0x14595890c3f9cc3,0x919ff641242a97,-0x7c719fdbe5a1a8,0x113cb4a1f09198e,-0xf4f7a36190e4cc,0x1e561e8bf26458,-0x1ae580a531fc4,0x43f60f2fbca2,-0x185f1c122e84,554222584719,2329583440,-2749708431,9582044,-3177379,-333833,703,1,1],[-0xb071a6f6309c67,0xe8af74d2dc398f,-0xf8e7cdede454e,-0x51375f73d53d4,0x5a12df5978f2,-0x33634fa295d5,-0x2749eaad548,12147158488,-2656201199,-874695385,37131139,-979692,-154166,312,11],[-0x90ed44d89c046,0x1693bb6f048ab,-0x13a203519591,84334845303,38024774015,4850752062,23216204,-8639278,476935,465,-12],[8527969201,-1456128401,92463995,-1524666,-98280,-16382]],581732848587526996171163286601422220457296932784583588446208,0x6e531efc58181d9b9fc38a114d00719cd092ecc43700⟩
set_option maxRecDepth 100000 in
def dtB_13 : List (SF6 × Ev) := [
(⟨pk2 290 65 [[19441521457,487044257,15945053,-7384,557,-25],[164007,1488,45,-2],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,779243*2^48,696577*2^56,733435*2^57,178,11,8⟩,.t 5 28 108),
(⟨pk2 290 65 [[10190898998,253561746,8264778,-6238,250,-11,0,-1,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,787861*2^51,414169*2^57,51995*2^61,83,8,4⟩,.no),
(⟨pk2 290 65 [[8822164035,218951664,7128715,-5808,218,-13,1,1,-1],[159114,1393,42,-1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,727891*2^53,939567*2^56,886021*2^57,70,14,4⟩,.t 3 31 108),
(⟨pk2 290 65 [[9418997240,234644039,7670928,-4065,275,-12],[79014,710,21]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,201367*2^56,73209*2^60,117955*2^60,79,25,6⟩,.t 2 33 108),
(⟨pk2 290 65 [[9506784989,241405861,8029965,5371,479,-10],[81291,823,27,-1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,590797*2^56,434125*2^58,259291*2^59,85,42,11⟩,.t 1 34 108)]
set_option maxRecDepth 100000 in
def fB_15 : Sf := ⟨⟨pk2 290 65 [[0xfffffffff3984c13ab42230c68c4,0x2ab616c4b0152d9cf66d,0x1c50cc8ad69c7285eb71,-0x1620c3dc530a1a04d8e8,-0x86fb8d076674c7aea5d,0x158425369fcd04ffdcd3,-0x2a3d7992a4f847b4ab75,0x793903819b686353426,0x1a224e331f36208bd27a,-0x1dc765f77cbd0a60567,-0x133635d96181531d41,0x3484bc594936ec99f,-0x64183778a72af0e01,-0xed02f246d0aab58,-0x11348f3a3bbe54c,-0x17e9670173f07c,0x15bad7ae0532f,0x56d6e176d11a,-0x42703421b97,-312498783465,963437887,16771735,-369878,89190,-107764],[0x289c8aab0fbbf34d0266,0x11a0b19cf6f252291b8,-0x1bc60374d6483c11d81,-0xde17ecba892946de9cc,0x2a1fc82b3472020b6b2f,-0x27333d656ea030bbea84,0x51e73f0f2b253e1469d,-0x4819bafb1029c09b74,0xb46b23c58a67b3139,-0x40b85cb3c98dbddcd,0x1693b806fa2e005d,0x1cb7a8505ce215,-0x1b22e28838f6fb,0x235e43917939,-0x7b885bc21ab,-916729724511,2040741276,-244394306,21886945,-2090061,430557,-126361,-1641,-186,-48],[0x34416675aef6adb13a9a,0x21c1ec2d4829959ea9f2,-0x2be94a7c3d5b8f24820,-0xd7b08ea73afe0b5dfd,0xf351b0839e492a5c3,-0x88184460c58115650,-0x657070f682d06e73,0xb83b3d69aef5f7,-0x190f168808cc7f,-0x8778f2554d87d,0x606d73d7de9e,-0x25ee922cfb5,-463448420353,3713870661,-338004522,21195984,-1346674,-56518,-69101,-546,-65,-42,-27,-28,-28]],pk2 290 65 [[0x5d7408c3715257fd22db98b10a299,-0x24b908580b56e3e6c55359900620,-0x4e62de54c68c005068d4cfe44e,0x96d2d2323998d80b078240012,-0x312659dba709f275d16ad439,-0x9213229438ed0cad5aff2c,0xd3ec851a675b486996a4a,-0x4408ff278ea90f145df4,-0x1548f628f607496202ed,0xed6faa4d4eaf454e00,0xa7c16f91697114a82,-0x1a4b5361ce4aed364,0x33f9dcf7d6f6607da,0xa95ba527ea96da1,0xb0ebe46f29d9a8,0xd5723136618a0,-0xa343d3be0b9e,-0x2d59b48abce5,0x1fac4913b00,164576382383,242152071,10730078,398877,-63377,80486],[-0x32a6b9d1daaf0fc5ad47c9c59,0x2031670f1be057122e0de6bf,-0xd398d2e373c8ac029b3df,-0x886e498115fd666df1f97,0x231989f4053802d45c72,0x1bf106759694651d1a51,-0x29a14d6023e57c9f764,0x23ac767639fa947aca,-0x5d12c02c5f81d6381,0x2165f31eaf62a74ee,-0xa06a56aa2770230,-0x87c1bfeacf0d3,0xe064e3c600b71,-0x48408c78a49,0x4802cf35b78,496709662447,1035744114,186110285,-13567714,1804038,-315750,94279,1298,122,14],[0x13135ceefc89995c22091,-0x30ce6e25d31cdabe96dc,0x1609b2c779f405368d8,0x70ea078b83d375b3fb,-0x779ea69a945a9fee9,0x46a3c41a59240ffc8,0x385231a2c8a5a234,-0x98bdbe0d61c63,0xe25ba4c65f9fd,0x49c9b0e5dc003,-0x2de24ee05b04,0x12e0bd9acf3,249348754858,-1564875004,294189005,-14641306,1013685,42436,51784,452,29,10,-1]],pk2 290 65 [[0x59eef20dbb14dbe3ecdb9064168b8,-0x378f653b615f62065d051b222da2,0x8d96972c68b3f939be7fcc27,0x109760921f020040ebaf08648e,-0x828f642deb15e3440e24f466,-0x57b384a15a413096bc6a34,0x21d1516bda553d3489b9e4,-0xe2aa0ee68e28b8702eb4,-0x1a709f2e37f9dfe809f,0xc22c97ecce74eb1ef,0x8f9c13c2b6cc0660,-0x14de08b708b765d2,0x2b6eb8c00ebee2e4,0xbac4094826caef,0xb78f09d6583ac,0xc4109d5db4e3,-0x759d549c70f,-0x260cee776bc,101919821965,8692196069,59571312,1783490,30057,-3206,4280],[-0x4ca2236cbb2a470c5957b778b,0x453fd05574ac4080c62c2dc4,-0xa261413e9f67f94754faf8,-0x13f706034f22e8fba12fee,0xdbdccc65d57ad4d0e90d,-0x1d8a4d6e397270056f2,-0x2165859aabaa556bb5,0x1d2c616681d5a94bc,-0x4d5ab68de1a9de2a,0x1bb7b4b348ff5b4a,-0x6bc8aa3553f226,0x8e5cbcf6e8a,0xbbb0974da50f,696595457220,294701475708,27496635204,194663642,11707753,-470153,113064,-16217,4991,70,-5,-9],[0x2e8f8cd024e70cf8c2153,-0x37918de10f1babb6c3ef,0x1a91d3da66bac9e4ca,0x6b6d363f9d334f292,-0x5f1ee24bbe20eadb,0x3b339c4036ecd5a1,0x329d0138c3ad345,0x4ff15293d7e3f,0xd4f5256bcbc3,0x413f62e1d16d,-0x21e39dc8b42,66992024441,13513132562,-35642626,19024914,-676333,52721,2325,2792,24,-10,-9,-10,-10,-11]],0x898719cd3644a6e1f30e,0x8eff440fbb707aadcea4,0x36f4af3b70b6968c7d4f⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_14 : List SF6 := [
⟨pk2 290 65 [[9982824391,270486688,9529014,44258,1446,3],[91084,1281,48],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,114807*2^60,841753*2^58,617003*2^58,101,65,24⟩]
set_option maxRecDepth 100000 in
def eB : St := fB_15.out
set_option maxRecDepth 100000 in
def cfgD : Cfg := ⟨290,77,9,266,112,34,34,28,3,20,2⟩
set_option maxRecDepth 100000 in
def bxD : Bx := ⟨30289263724261519150553720921522176,630864068313001588026755147366400,51922968585348280532762361856⟩
set_option maxRecDepth 100000 in
def ggD : Crv := ⟨30271090685258045074332793599353160,5,[0x59abe1b9fbf330000000000000000,0x4d5d97fafac3dc00000000000000,0xe7c2ba5d1c9468000000000000,-0xee2d3fe6b488a80000000000,0x27e76991726336000000000,-0xaea9a7a46938480000000,0x42a0da8f7e7694000000,-0x1ee8b226365ef600000,0xfbb3dcb122c500000]⟩
set_option maxRecDepth 100000 in
def stD_0 : St := ⟨2^112*pk2 290 77 [[1]],2^72*pk2 290 77 [[0x5d560418937,133590662775]],pk2 290 77 [[0x59c18c6da38391cd8d27e78131942,0x2f04d35096282dd17f6dc3b8bb62,0x5583c34c937a900349e5485bef,-0x355c4ab8520c69bf1d067456,0x56d492fc58aea27214daca,-0xe6a7f6be5becc2e2bc36,0x3565917e50629a7b168,-0xf08d76dfd1de19fe5,0x4ab5b9578cdd59fe],[0xa7c5ac471b47880000000000]],0,0,16777216⟩
set_option maxRecDepth 100000 in
def sD_0 : SU := ⟨⟨stD_0,idF⟩,0,0,0⟩
set_option maxRecDepth 100000 in
def sD_1 : SU := ⟨⟨⟨2^13*pk2 290 77 [[0x1d3a3398fae70e1299403198d3,0x964bfe2ac8b473433d6cbce3,0xeca86e44532b4c5d40a53b,0x106f631f8d2b83d1551db,-0xb5354ed044e9e0d5265,0x2f823e2a192fadcb7a,-0xcf55a3042044833d8,-0x70b282a1e37788b91,0x64cd090f7fac5d2d8,0x4c86b9172db4d1c1,0xd8fea871e74f1c,0x6304732cb927,-0x17523f2c044,-32979542450,2719590620,1260872246,-641729362,-1372641,-170527,-32225,-355],[0xe27ac8489f1277b6064,-0x44a518deecaa7dab7,0xdb2e5bc5647029f5,-0x5a0ebec6d461064,0x1aeb6b8be73225,-0x7f5fba7b80b7,-0xdfb04dbd7cd,-0x8e663b745b8,0x8b04417c288,122631239005,420224937,-9456504,-195444,8285,-966,-630,295,8],[0x2e8e67c11f1ff,-0x11afc8467e18,656917543696,-21727986721,625238946,-16775663,104076,-180846,180085,-2512,62,-2],[4381754,-225389,8744,-328,11]],2^13*pk2 290 77 [[0x1cf7d69ca7a13aeaf9a3929a06,0x90a5bfbd3171b02590952ca5,-0xc5c6fc4cd9b53ad93bdb7f,-0x1b2b17c6fc260e072d2a,0x54f19f54f91356d5dc0,-0x1641e5d65e4e67d483,0xb6a41281cd203163d,0x65041700a00fbde8f,-0x5bcc2238b8968c825,-0x3c57fff007273e09,-0xa3a8c62eb33dc2,-0x577663f09201,0x1a595c582b6,10108183617,100667749,628078768,-207204537,-31780229,-243711,22442,264],[0x12ab101277a92056dc1d,-0x436415ff48ad0673a2,0xe4f3eacce0a20e56,-0x519829c2d7a1401,0x1dbbb1d3925f54,-0x942f8e2bde04,0x26d1614f599,-58987649188,234396293240,-78789403547,-672398742,15975879,-43463,-2732,844,613,-291,-7],[-0x233ff0d31b201,0xdb6f77d5975,-515271484909,17191250428,-501128707,13646999,-103913,140129,-139086,2037,-53,2],[-3304396,171129,-6706,254,-9]],2^12*pk2 290 77 [[0x57aa5090cb04d4a8d605656048,0x2f378a2ee11cf3965b252f76f,0x567b262fcb8811007981ca8,-0x32435e92bdbd179359413,0x4a850e44254567ecb3b,-0xbbcdc2006d7c0c541,0x28908ed5c204b7fa0,0x151d7294e8790406e,-0x13c3d95aa7fa8d9af,-0x9a01140747a5734,-0x181255145d6990,-0x2c8af990acbe,383476185202,-174909584,1783999518,1589416595,-651383568,-44508942,-860699,-3828,27],[0x984ba6f2a3a165b0acb28,0x26f10138b725aa8d7ff,-0xdb9ce93dbea02230c,0x5488dae4a29fdd43,-0x1d086d5d2cbca56,0x93172196f09e4,0x41ca909d7db3,0x3badd253ac77,-0x3bae0f3b94f6,-61091499502,1257714634,-35043868,783729,-14627,-159,-319,163,-1],[0x9da19fa49f78,-0x5b400539a44,179975873036,-5323168891,151433262,-4020714,74096,-15904,15470,-635,11],[-1264332,58493,-2426,94,-3]],144894,40051,34062⟩,⟨⟨-1024,-950,-154⟩,⟨913,-1024,-276⟩,⟨92,-419,1024⟩⟩⟩,2^128*pk2 290 77 [[0x1d14b7f92863da1163f6,0x736b36db9b6c844a5c,-0x7305b417500b3adb,0x11cbd6c0eaa7af7,-0xc2e9d42540062,0x5bc1ebff5fa5,-0xb6e1990cc85,-0x5307560af16,0x4f1923a33a9,143931657893,-764264480,-490412,80882,-1999,477,365,-162,-7],[0xadec2a974ca5c,-0x3b31547c8755,0x180b0715488,-45353001014,1159279367,-27640902,111352,-284069,285986,-4029,54,-1],[-6672585,235565,-9232,338,-11]],47458601799894082834153733017273458205553932124135392991510528,0x925d9fd693e66183d5b8703a0a51493d8⟩
set_option maxRecDepth 100000 in
def dtD_0 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[4429541851,-14436150,654743,-16145,277,-1,0,-2]],⟨⟨1024,1024,0⟩,⟨0,-814,0⟩,⟨0,-19,-1024⟩⟩,2777,1481,16585,23,108,1⟩,.no),
(⟨pk2 290 77 [[4271455548,-37147595,732408,-19764,417,-11,1,1]],⟨⟨1024,1024,0⟩,⟨0,-837,0⟩,⟨0,-41,-1024⟩⟩,13402,12125,17520,16,64,4⟩,.no),
(⟨pk2 290 77 [[4098735093,-54180074,1037081,-24874,571,-27,4,6,-1]],⟨⟨1024,1024,0⟩,⟨0,-861,0⟩,⟨0,-60,-1024⟩⟩,25355,35496,19664,12,39,6⟩,.no),
(⟨pk2 290 77 [[4084766280,-66020470,1460623,-34775,839,-4,-6,-6,2]],⟨⟨-1024,-950,-154⟩,⟨913,-1024,-276⟩,⟨92,-419,1024⟩⟩,93140,30541,29463,28,17,9⟩,.no)]
set_option maxRecDepth 100000 in
def sD_2 : SU := ⟨⟨⟨2^19*pk2 290 77 [[0xba2a7d884ac578656d2ae738,0x4ae5927f0d82de94a462ff1,0x32ee027b71c6a77ebad78,0x11d89144abb0d1f0a890,-0xcd5d10699011db518c,-0x14cbe89af441bd478,0xaf51e0971c4b9c3e,0x22dd3557531c31265,0x9660b06ab4dc735,-0x3a22a26e84e94db,0x1a90ee3596a19,0xa0445c73eb3a,0x2dc0b22aac8,-952114186835,-834295162648,60807174110,2658287543,-133537429,-3870766,-11255,5532,2107,-286,1,1],[0xd55c374289b75c41ec,-0x168894d2938bb1b0d,0xdcfa07a48fa7ea1,-0x5863f97379bde7,0x185be9bfb12af,-0x259461fed397,0x7c638e550ee,0xe387477cc2f,-929069245369,-17387857845,792866335,-9985631,470059,-93942,-63631,7276,-51,-9],[0x3912a55d30a7,-0x29f77f7df97,94147805416,-3099180657,96520456,-3017257,161986,97006,-17802,854,-5],[-1423026,81984,-4321,212,-9]],2^18*pk2 290 77 [[0x481069c7dc4d4abed287d7c1,0xfacd4f81fb292609e8f0e1,-0xb7b2d9a0cd9de68a41167,-0x25414b4b5736624bbc7,0x74de2f0eba0d493a23,0x1ac9384aa19894b36c,-0x5b5fb66bbe79729f1,-0xc535e5e5b9866c24f,0x5560b7f31279b1d3,0x8cfde83b1949266,-0x16b07b4fec39f,-0xc9ce64a092a6,-0x4bd35dde14a,0x130c7670666,0x105eb80b942,-83078488726,-3318431006,161721156,5308745,30372,-6051,-2224,284,0,-1],[0x5d2d77cdd998ef79eb,-0x28861821adaba0896,0xa12214cd9ab52fb,-0x20aa61c311064b,0x124356ea9845e,0x1a8064131b4,-0x24fdd205dbe,-0x47e822092d9,342453355292,7819195974,-601509046,1470805,-241326,77088,56914,-5703,-46,9],[-0x630fecb9ad4e,0x4b6808cef9a,-184351891340,6532654491,-219376397,7750117,-471518,-331825,47965,-2136,37,-1],[2160391,-124704,6687,-333,15,-1]],2^17*pk2 290 77 [[0x283a3f388c4fca33aca02f523,0x16b4b44098b004918a39cef9,0x25963b98b6a1b106f2541a,-0x182799dc65338a22ef28,-0x340f3cd1aaa2c525e7,0x1465c18291f865e53b,-0x3fbba91e460b3480b,-0x848bd3ec18fc6c878,0x40064b617cb9c257,0x45666c2f54139ab,0xa1450ed45de2e,0x6545b9779c6,-277750959327,-6957589512,-11613639121,-36478877,200802416,-9408129,-225267,10064,1085,428,-61],[0x44a975d1321a2bcc7d36,0x32cf73bfaefb1aba7c,-0x18e2f027bd40ae5a4,0xa13b344cbdbcb5e,-0x444d86b68c18c0,0x3dc7dce0d097a,-0x8d358d710327,-0xe756a7039730,0xeb78bbb2749,71587408314,-2004062352,51401297,-1795480,169910,85563,-12195,384,1],[0x47d19379b51,-354238593417,12716089527,-382201783,11488695,-268259,-8268,-30522,2388,3,-2],[-511656,41003,-2189,100,-4]],605925,1175935,3172585⟩,⟨⟨-230,-472,1024⟩,⟨-412,-1024,-488⟩,⟨1024,-517,33⟩⟩⟩,2^128*pk2 290 77 [[0x2785eceb21408f2a91d5,0x907a2042dbed1e0784,-0x16ec11b3a3f5f0a0d,0x779dd9c03dca43c,-0x3d2dbfe2ed9afa,0x12d3b789c671c,0xece3b7cf86e,0x42de37e0b39e,-604272772009,-471397806008,12647228103,43368426,4526900,-1934182,-1511571,149885,1559,-296,-1],[0x19b9344032f832,-0xd10c918aee2f,0x67b51a0d2ad,-220206779437,6661616623,-251332614,20707384,23238045,-2220458,52929,-791,13],[-131862309,7493328,-364181,15825,-631,27,-2,-1],[1]],64427329301873089516807646842762405158633114833096322895052800,0x135a0fe658c3358192b72e3177ccfbb920⟩
set_option maxRecDepth 100000 in
def dtD_1 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[4184654959,-74823773,1947445,-49195,1190,-18,35,-3,-10]],⟨⟨-1024,-1024,-174⟩,⟨982,-1007,-312⟩,⟨125,-481,1024⟩⟩,186869,85436,56772,27,21,14⟩,.no),
(⟨pk2 290 77 [[4278993857,-80058232,2483243,-67154,1828,-163,-5,40,3]],⟨⟨-1024,-1024,-179⟩,⟨1005,-977,-321⟩,⟨136,-485,1024⟩⟩,319037,156426,88261,19,19,12⟩,.no),
(⟨pk2 290 77 [[4615947931,-86676461,3317931,-95100,3085,213,-175,-121,48]],⟨⟨-210,-457,1024⟩,⟨-376,-1024,-474⟩,⟨1024,-470,36⟩⟩,240291,647189,897487,15,8,42⟩,.no),
(⟨pk2 290 77 [[4891007368,-87699551,4380048,-125740,3967,-639,232,220,-51]],⟨⟨-230,-472,1024⟩,⟨-412,-1024,-488⟩,⟨1024,-517,33⟩⟩,505709,1064442,2168576,11,6,24⟩,.no)]
set_option maxRecDepth 100000 in
def sD_3 : SU := ⟨⟨⟨2^20*pk2 290 77 [[0x5073cf35c5b5bd52cb0aaa4b,0x23dad56a2afe9f17f41016f,-0x5a7864dc412f468fe8619,-0x9859c8f6dff9381e319,0x32d53a82aa09964e50,-0x11a73ac66c213cfa8,-0x2bc1f02162694eef0,-0x30c2c4ce19537be8,0x1bcde202628e7dcbe,0xdadf580646f2129,0x1f90851773faa7,0x5de429318f2f,-0x1a4d4c762e78,-121188210951,72567140541,3042546823,-11457625711,-609156090,97450761,3365952,-153063,-4223,804,64,-130,-8],[0x912a0cea41fe6d0056,-0xb366e81604c28a35,0x580e249fce15e08,0x104f5a0407f954,-0x1b961a3c87dd2,0x12275b9649ac,0x1e73371bdde,171571030371,-0x1662a5c9862,-49847832719,2121770210,-64117228,-418795,84788,12836,319,-4058,25,7],[0x215e919a7b0a,-0x19f026c9237,79483157751,-2433352669,76605874,-2511821,170104,1848,-64877,361,-115,5],[-2723442,207129,-11692,536,-22,1]],2^19*pk2 290 77 [[0x805164967483888365820bc,-0xe6ef0d6dc397792ebd65e,-0x262b381ab0d61b04f5aaf,0x98da89bb288e9a2c0a0,0xc6045502498d1b5396,-0x42a152be07b3a2ed4,-0x13dfd56505b53e42c,-0xbe1845e1eddb2f6,0xa993cf171f9ac376,0x21dacaa469c0f47,-0x6fb8fea7e96bb6,-0xe3ec62405c94,0x27d2868d7444,133834988637,-228118050966,-13015335455,55990297796,2079438151,-128516100,-4687935,181835,5894,-1057,-88,176,11],[0x33a444b20bcc5bd4e9,-0xfe685cd638861e4e,0xaa4815986f11245,-0x3dd56b5839d39a,0xefce79a9cd39,-0xa0308def799,0x2619aaeb05b,89974683279,-0x140e5661c9a,-8448168833,319207388,56223686,-37724,-76102,-1904,416,477,-115,-6],[-0x49ac134a67cf,0x3db370cfc38,-202978954349,7348061966,-257947490,8620431,-558108,4273,188129,-5140,372,-13],[4975424,-383427,22641,-1099,48,-2]],2^18*pk2 290 77 [[0x1187873bd8fa4f0b3515f009d,0xa4c4a25d12460bc9f416eb1,0xa31ba160d7b8d105e11f5,-0x290d7a7077cc6250eb76,0xb2abbd7fbfab36415b,-0x1a512d7213b22a365,-0x4f1868ace0af16a7f,-0x598c6c1c5d5888a1,0x2f89d378a05c2b2c8,0x1c1606b8fda09a0b,0x1ce9523457086d,-0x7690179dca50,0x16f88f76500,2893100271,-54752124620,-4031163051,16660456324,638092269,5195413,-41964,-5246,34,8],[0x1ddfb3f81a5d0d691db2,0x2180761733c98c49c5,-0x1b0353bf205381c08,0x8d8909875d99812,-0x1e5adbf8e7b22f,0x3f440e9bb8a8,-0x86ec3b9c3326,-0x53193332731,0x51526abe3b62,395278658126,-19749257722,402888060,-5408900,53696,-93468,-3610,28184,127,-6],[0x221b954b4b9,-156592856256,9167318557,-339439935,12162231,-432856,29788,-56,-9813,148,-19,1],[-618396,52524,-3386,173,-8]],1522079,2741313,12039093⟩,⟨⟨-303,-417,1024⟩,⟨-547,-1024,-456⟩,⟨1024,-671,59⟩⟩⟩,2^128*pk2 290 77 [[0x2440071701c24225cc5e,0xa00bc52421fd31a6e4,-0x3ce7316a19438e9f7,0x13301d7037c72dbc,-0x75f16f622b45f1,0x2decb15c4242f,-0xd799c8d25014,-0x799dd77331c,0x7c449e25764f,387474832491,64536115602,-1004915937,-82068125,1683519,511614,19168,-136820,-1724,352,3,-1],[0x287f91898c4d8f,-0x152d43a76b222,0xdd1c7f0624b,-485382743040,14523427947,-402035395,45436715,265086,-21242889,409198,-17119,388,-6],[-456794624,28128254,-1575105,72374,-2937,106,-7,1,2],[16,-1]],59280682460551673300894194570754771656349634786276858973388800,0x1f5397bf1e90a58774ad2e2bb781c44060⟩
set_option maxRecDepth 100000 in
def dtD_2 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[5166445105,-81752513,5652317,-148724,5674,-42,59,-42,-32]],⟨⟨-249,-471,1024⟩,⟨-448,-1024,-490⟩,⟨1024,-563,35⟩⟩,667892,1211942,3218972,6,4,20⟩,.no),
(⟨pk2 290 77 [[5661342106,-69906592,6886289,-145927,5504,509,-384,-307,137]],⟨⟨-259,-466,1024⟩,⟨-467,-1024,-487⟩,⟨1024,-585,37⟩⟩,862659,1481626,4670552,6,6,19⟩,.no),
(⟨pk2 290 77 [[6147622340,-54401232,6564563,-120718,-291,-566,461,342,-210]],⟨⟨-280,-448,1024⟩,⟨-506,-1024,-475⟩,⟨1024,-629,45⟩⟩,1065012,1801734,6492656,6,8,18⟩,.no),
(⟨pk2 290 77 [[6966012417,-51666613,4600742,-103138,-4220,390,-34,-122,5]],⟨⟨-303,-417,1024⟩,⟨-547,-1024,-456⟩,⟨1024,-671,59⟩⟩,1333772,2332772,8913792,8,10,19⟩,.no)]
set_option maxRecDepth 100000 in
def sD_4 : SU := ⟨⟨⟨2^22*pk2 290 77 [[0xbb14d479e1ab5c2e649ede1,0x5c6017dd406cc8e25ef042,-0xe7d375ae0d241dc3dbdb,-0x3a4f4af56724cc12b7e,0x3ee4ead439692bb976,-0xfd37248fabc0b954,0x13287f7014eac9f,0x140d7c08490d4c8,-0x221d09110933962,-0x11387f73fc3682,0x2fcd41a260e3,0xf0edfef8c9,-48830164960,486939175,-4230940,-3493169,3200634,114568,-477,-34],[0x2706b64588254fde28,0xf764baa9a894836,-0xc13de7ccf3e3e4,0xdc57181e56687,-0x6aafee6e57f0,717569936498,74742242162,-3205679579,-1254883302,301917569,-7163148,-69557,6218,-134,2],[0x11ecec39f91c,-717016288960,27895289645,-887282317,18953533,-214662,-3889,-180,992,-25],[-2152559,125633,-6575,263,-8]],2^21*pk2 290 77 [[0xfb69dfdb520e5b4ee16ea9,-0x5362f133f7f942417e54,0x10ecd8e2a9b7e0733d2e,0x2a8a5142720c7e57b4,0x9c3ba8f91a79bd04,-0x2c4c20f4ac8a1a83,0xde4dbceb96872d,0x5e26c5b25adbc,-0x4accddaa9a7ce,0xf9c4b6e6bcd9,0x84c4e359e70,-354173581510,-10374541238,584104349,1968680,-1103506,554764,-1701,-1248,13,2],[0x13299d940587559111,-0x5cfea5fb39b915eb,0x291951ce593a323,-0x120c8927fd2cca,0x49228eb046ae,119442368425,-52851516824,-1998747223,7876038499,-161623289,-137119,34750,1028,-19,-2],[-0x2c17898cc82b,0x1e065aa0f22,-90662034557,3206109878,-86946535,1842498,-22735,1146,-2848,87,-2],[4566162,-289976,16073,-689,24,-1]],2^21*pk2 290 77 [[0x1bd535ea35602daf4b305187,0x11131c8380782c62e2722c6,0x132875864307ca7a68d29,-0x6686cc9700634785ce2,0x2ac635d52f51d644ec,-0x757065c2427ba783,0x212f6deac43cb60,0x12529f218092da8,-0x20e6bf172204653,-0x147a4bdf9becec,-0x170483bc734a,533418029959,-13841429437,147904513,-2207062,-1433871,1274581,50397,225,-5],[0x2f6e98318dcb7e24eb9,0x4900ba2faa24a6e8b,-0x300c4991364f793c,0xb96aaf75981c08,0x1419523556a04,-0x22f26d1538d8,0x150683b7130,95805946456,-244176505723,-1490137998,61055848,-918032,-6228,677,-25,-2,2],[0x11a8218b75d,-51788300533,2448082762,-91601749,2502966,-51385,475,-28,97,-3],[-333106,23773,-1407,67,-3]],8162198,18178760,62697788⟩,⟨⟨-441,-180,1024⟩,⟨-660,-1024,-340⟩,⟨1024,-737,222⟩⟩⟩,2^128*pk2 290 77 [[0x18135f608878ec6e868c,0xb152576d4451ed4489,-0x47975540aae4f8fd1,0x1526072302ac356c,-0x231ebfa04f23f2,-0x15a15350d3184,0x173436d57a43,0x1625193b715,-0x4217029a798,-1030241523,194063974,1978722,30165,-7926,152,4,-1,1,1,0,-1],[0x4ae9f180323175,-0x23229f5974e50,0x15b3a3d240d5,-709551211762,15979986027,-268822309,675597,-283773,872317,-16569,459,-13],[-1520187320,84149694,-4359632,177749,-5990,171,-4,1],[101,-7]],39829798664644623324918969120141898230418702132968183576920064,0x2d5c2e0db4be5ab9001e6caf7e4dacfd48⟩
set_option maxRecDepth 100000 in
def dtD_3 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[7976379217,-60302098,2581507,-54713,-3309,300,-304,-28,171]],⟨⟨-328,-375,1024⟩,⟨-590,-1024,-431⟩,⟨1024,-710,80⟩⟩,1778766,3235060,12508704,10,14,20⟩,.no),
(⟨pk2 290 77 [[9204957314,-70059492,1592779,-932,-2710,150,124,-8,-69]],⟨⟨-359,-319,1024⟩,⟨-631,-1024,-400⟩,⟨1024,-743,112⟩⟩,2571352,4941888,17983616,13,17,23⟩,.no),
(⟨pk2 290 77 [[10381031468,-74237970,1133080,33477,-2838,55,-48,32,21]],⟨⟨-429,-197,1024⟩,⟨-664,-1024,-346⟩,⟨1024,-746,205⟩⟩,4336672,8747616,26929216,15,21,27⟩,.no),
(⟨pk2 290 77 [[12134252315,-77174104,760241,59835,-3487,94,23,-3,-11]],⟨⟨-441,-180,1024⟩,⟨-660,-1024,-340⟩,⟨1024,-737,222⟩⟩,5927392,12831904,41592000,20,22,26⟩,.no)]
set_option maxRecDepth 100000 in
def sD_5 : SU := ⟨⟨⟨2^26*pk2 290 77 [[0x441a4f13947fcb3531877c,0x25fdaa5d4143143393d57,-0xa5fc1312ab3efb4565,-0x2a22fe07a41b410a1a,0xf1d6dc2a9804a5cd,0x38a15c3ebd7eac6,-0xe02c1c509d112,-0x22c7510337af39,-0x14f6ca46159055,-0xa4729d34ce23,919899402001,53093735418,-1403545232,-17468959,965022,738353,227922,6528,-48,-2],[0x1fd5095b5986109a1,0x48beaae5610b3f2,-0x1b7937b39df3b2,0x37ecf267e160,0x24fb1938fc3,-100812831216,2663012109,-1450650233,-794293706,5683466,-19301,-5705,147,1],[0x293e664d43a,-89300231433,1868118505,-21417566,-359151,20316,-373,191,106,-2],[-535558,19116,-459,6]],2^24*pk2 290 77 [[0x29457ae3912528b7aaf83e,0x662cdde7adcdf8b51a32,0x188cbba8b603f5f1186,-0x6a6a30c8581aa3f80,0x16adba3185bc1718,-0x1c168b1806ab7ba,0xa8af337d3b57c,0x754c6868fb9bf,0x481388980ca0f,0x1a5e1a597a91,-394920451968,2104870209,50845473,-1245275,20815,29671,7855,-197],[0x395ab08a82778e489,-0x13c6d2e781c50ab0,0x5ca083bfeddc57,-0x13274e716e21d,-0x208f1f3673c,224798759440,-6636745186,2659524244,1377738818,-37333676,293431,5828,-329,8],[-0x10014b12db0c,635516598621,-18113261584,390116720,-4707304,10136,1018,-1747,-941,28],[2792637,-117798,3848,-96,2]],2^26*pk2 290 77 [[0x925fffb7d969f990456565,0x5c8f015891109534473bf,0x9715c09e2249b6cb779,-0x2fd74302a7a4e8a068,0x8d277de3c279ff7a,0x3ed1b6e041037c3,0x1ff36324b5eb3,-0x2005a426a2fbbf,-0x138bd16f6945bd,-0xbb17c9660f44,-0x12284bc86ed,25148934172,-310597662,-8312699,215221,272573,85670,3035,18],[0xf986a8ca8a016dac9,0x1cb14de0585b211f,-0xcdeca22f026eb1,0x8756b89e325b,0x16554b9619e5,-395459666051,8472899850,-14808316850,-8456838370,-57473375,1689251,-5813,-692,11],[129359031115,-6087820573,190630598,-4610183,61155,688,-73,15,6],[-65964,4204,-183,6]],409526460,298153259,156659701⟩,⟨⟨-1024,767,-77⟩,⟨36,-112,-1024⟩,⟨-771,-1024,54⟩⟩⟩,2^128*pk2 290 77 [[0x16504c8fa4bb983d385,0xc85509caa8fac9ef1f,-0x3b4bd99ed6619d9c1,0x8cd0117f9adb9cd,0x2f42cd9267a2a5,-0x1930e1b6d4598,0xcc462fffba5,-0xbc36a59d98c,-0x6814c30bc29,16267813710,228940899,-3889908,45406,-3956,154,69,22,1,1,0,-1],[0xa7db36bd36e880,-0x45a9cf486d333,0x1f67add2608f,-724262056453,8236891149,-4867965,-4182510,3961258,2081871,-45188,836,-12],[-6881707537,304111717,-11492772,336992,-7356,129,-2],[814,-44,1]],3522048171036169046659919887026190906138906511842415751462912,0x3d58edcfdbe46461e658cea3bbbc3923a0⟩
set_option maxRecDepth 100000 in
def dtD_4 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[13905428794,-74440871,182555,86310,-3934,78,9,-2,-5]],⟨⟨-1024,237,-494⟩,⟨-4,-1024,-596⟩,⟨-496,-481,1024⟩⟩,64396288,41908672,11890096,38,11,34⟩,.no),
(⟨pk2 290 77 [[16296513817,-67230054,-700163,119152,-4220,48,2,-1,1]],⟨⟨-1024,181,-564⟩,⟨9,-1024,-448⟩,⟨-559,-349,1024⟩⟩,116086400,56042752,31427808,29,17,35⟩,.no),
(⟨pk2 290 77 [[19255812683,-49723350,-2030585,155850,-4002,-5,-1,-3,2]],⟨⟨-649,-1024,-48⟩,⟨71,21,-1024⟩,⟨1024,-650,41⟩⟩,90206720,181047296,102065024,43,29,7⟩,.no),
(⟨pk2 290 77 [[22697016928,-13710892,-3872954,185561,-2813,-109,-2,16,4]],⟨⟨-1024,767,-77⟩,⟨36,-112,-1024⟩,⟨-771,-1024,54⟩⟩,284389888,191185664,125404288,23,28,14⟩,.no)]
set_option maxRecDepth 100000 in
def sD_6 : SU := ⟨⟨⟨2^29*pk2 290 77 [[0x1a45bab8752f37e1d1b50,0xc930a88398ecfa64603,0x1cb16f008195ac8fbb,-0x2c826e4c0e262181,-0xed7cd68ffd3b2e,0x167d9ec2dd8427,-0x21d02332b3428,-0x89ca960017776,0xb4913e30fd1f,0x4f93c4d06ae,20279292091,-290878810,-14943636,1735009,1541958,-310635,11605,322],[0x1eeb7d024f6756f8,0x589bf9d9643b2d,-0xca3aaba792ea,-0x367211ffcc5,96982705512,2095770023,-416904557,-1431862159,149460160,152303,-12569,267,-2],[600108948006,-12974820840,-39281948,4097332,-17543,-2193,85,79,-8],[-144035,-1052,135,-1]],2^28*pk2 290 77 [[0x43ee61aa1142c0cc7fae6,0x12d286bd4fed693fb869,-0x11aa92429786cf7485,-0xe69cd62a6d60e32f,0x8c8e82148803f93,-0x3a7b9eedec38b6,0x1e9eef978cb78,0x53aa710cf4c34,-0x71bb99ad99f6,-0x31c48015f36,46300200282,86255639,-4971579,-86032,-190527,37029,-1189,-60,1],[0x55a49e537e0f668f,-0x1f1eebf49879732,0x363e564133493,0xfd9ca52a62d,-559659861527,1113020788,670601975,1306039443,-194920281,6051635,-5505,-1984,42,-1],[-0x2bcc9f1dca5,69134235950,-361210854,-4674575,-198976,19708,-1039,-1590,199,-3],[635533,-3392,-272]],2^29*pk2 290 77 [[0x88ee8aab75f7e624fdc89,0x498df7402104e659022d,0x7a1fcd3ff1773116fa,-0xadaa71dbd9da589b,-0x182dfabeb2f7fca,0x2c0bf7fbf4f70f,-0x4a858606cd91f,-0x166afeeb9e690f,0x19460d4ff2f4a,0x12bf83fe90f9,149969703571,-660241747,-15662229,1620311,1883113,-343292,7987,622,5],[0xe9f7c22fc2bc5bbd,0x488e77c0194f56,-0x2b1124a8b2acd,0x84831382952,-349166114450,29526981544,-3006287945,-10134647962,1047835204,1814534,-47780,748,-44,4,3,-1],[31448840896,-2841175296,64740866,-117039,-29831,803,-1,0,-3],[-51528,2740,-56]],2580910935,2987276453,2080586739⟩,⟨⟨-422,-1024,-498⟩,⟨116,-608,1024⟩,⟨-1024,353,321⟩⟩⟩,2^128*pk2 290 77 [[-0x238aa93518409d8ea1ed,0xabe111be1c5fca26b6,-0x109e82cc221441dfd,-0xfc08d663402222,0x699557dbfc6e2,0x11d7ab8be0d24,-0x2615825807bb,-0x74a7a12fdf2c,0xd243bc1955e,-106097286682,194669361,26078267,-910115,24926,7524,-1542,54,3,1,0,-1],[0x1a6a4ccc220a043,-0x7e95821d19ecc,0x14f025d98e18,-102458166314,2512955958,-353126787,30992525,67243675,-8649997,172065,-909,-27,1],[-34718439861,848119071,-10477571,150229,-6917,362,-20,-32,5],[6300,-104,-1]],58198709829790502062775509805902892194226138841421121690009600,0xc016f76bd0c861ff1b7abc66e15078b778⟩
set_option maxRecDepth 100000 in
def dtD_5 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[25718107147,48358174,-5888978,183230,-392,-125,14,-18,-5]],⟨⟨-1024,934,-123⟩,⟨56,-186,-1024⟩,⟨-944,-1024,73⟩⟩,404345856,313863680,184044800,21,25,20⟩,.no),
(⟨pk2 290 77 [[31011909566,155138579,-8280139,143931,2940,-213,-98,20,52]],⟨⟨-889,1024,-201⟩,⟨73,-291,-1024⟩,⟨-1024,-910,101⟩⟩,631814144,534186496,318537216,24,26,28⟩,.no),
(⟨pk2 290 77 [[35420059460,311602369,-9368395,34321,5258,-62,207,-29,-122]],⟨⟨-523,-1024,-515⟩,⟨104,-677,1024⟩,⟨-1024,454,366⟩⟩,1312425984,1080125440,1054110720,20,31,22⟩,.no),
(⟨pk2 290 77 [[39135687814,508910669,-7993456,-101361,4884,-178,-82,123,59]],⟨⟨-422,-1024,-498⟩,⟨116,-608,1024⟩,⟨-1024,353,321⟩⟩,2063099904,2009866240,1611999232,14,25,16⟩,.no)]
set_option maxRecDepth 100000 in
def sD_7 : SU := ⟨⟨⟨2^30*pk2 290 77 [[0x1affabb21ec0a495a9e6,0x2b574a979f5d19ab3d,0x4b826f367a2785a1,0x155ad1c72107dec,0x1842debc26ad2d,-0xfa8d1234c2059,-0x267d04b80762c2,0xb3bc56e4953d3,0x13d2ca60314b48,-0x347c123b1900,-74519395941,25541679168,478179095,-496907813,-462884184,155692380,128947061,-3233999,19858,1061,-2,-20,-10,4,2],[0x472cc6bc3a3e5f0,-0x21df4e7c1bd04,-0x273432889d40,-615619740466,16769833716,-7754593604,-18274142734,5498591978,9406803658,-172301454,199127,45634,451,-539,-481,166,134,-4],[252391653418,-5078613157,-90860023,155524,33146,-2225,-5282,1706,2718,-101,2],[-12641,-4629,10,3]],2^29*pk2 290 77 [[0x2f42ef9514b184cb9327b,0x10f250685b05c2fe639c,-0xbe4cf192f5ab75054,-0x115dd9428435f3925,0x366d4db7234c1e1,0x1a1a2a0b5e4dd2,0x6c623193702579,-0x1e479b7e7b752a,-0x37c4f0d6026c2e,0x26e6d3904c0,0x9f35f338024,-73717339652,-3171796181,567975909,545391534,-166001322,-152492614,176146,111955,-1048,-24,7,4,-1,-1],[0x371f689e7db7344d,-0x163b359a8da0e50,-0x16e300613c2bc,0x1041401cd378,-53763844222,14684051525,26768252344,-9752663792,-13614546339,1046780206,-7164297,-311376,2971,414,375,-152,-104,8],[-0x28c59ca65fa,24906746187,631567449,10826191,-265439,-12736,-46138,13597,23618,-346,-13],[435777,23889,102,-15]],2^30*pk2 290 77 [[0x16ab3277110cdbed463c9,0x2eab27da0b3496c8642,-0x2c08fc6c58dcb9b3c0,0x32eec197f29188e5,0x3ab0ba2ba2348a8,-0x7991b9f2c372dd,-0x1273bbba1e03da1,0x510fce4f4d8b5c,0x9886b08967c190,0xc5dff4eb3501,-0x14c91653ff88,147242230966,9118394843,-2166720539,-2112634400,626038330,590744437,3038327,-315561,1857,142,-45,-26,9,5],[0x274e5bdb7bf600a8,-0xf4650f458382ec,0x90a31db64ace,0xd02e156fdba,-122837726178,-52846081226,-132262044271,41006280129,67940535422,-1818035896,9482857,395404,-2661,-3519,-3311,1124,922,-25],[-5126661218,-5649887529,36617922,2661181,-11060,-495,-1814,278,952,105,-3],[-96869,4108,45,-1]],4074991353,10133000892,6992322097⟩,⟨⟨-482,-1024,28⟩,⟨1024,-463,-232⟩,⟨246,-77,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x519a2cb11f910803dbc1,0x2407d72a071dba297c,0x21da730ea4c8e637,0xd639c95d65495b,0x1288057a87a0c2,-0xd24fea08da96c,-0x1fea3b184dc429,0x98a15f02b4771,0x106bdc01ca5067,-0x46174d713b20,222444643070,19186132953,-211519730,-23078908,-27193957,8227575,7575471,-4224,-5256,37,1],[0x3b2b76f5088f991,-0x7b24e800e3485,-0x1e9436fec65c,-409505866690,5305295544,2891387814,7359619445,-2268980207,-3777133416,96756807,378660,-17174,69,-30,-23,9,6,-1],[-125155427257,-91219838,12626543,861746,-7679,-1697,-5231,1516,2690,-24,-1],[23424,737,8]],131356869634311029347666862869401932544745034784803757045579776,0x3430ffae10774e305ac9a51cca39b7344d0⟩
set_option maxRecDepth 100000 in
def dtD_6 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[44018147391,764352436,-3748683,-195146,1090,285,1129,-143,-667]],⟨⟨-366,-1024,-492⟩,⟨124,-579,1024⟩,⟨-1024,296,300⟩⟩,2811162624,3182055424,2158235648,10,21,11⟩,.no),
(⟨pk2 290 77 [[48988407850,1061487866,3707782,-181861,-1801,670,-157,-453,245]],⟨⟨-256,-1024,-485⟩,⟨145,-532,1024⟩,⟨-1024,180,267⟩⟩,3926093824,4902273024,2723569664,5,16,7⟩,.no),
(⟨pk2 290 77 [[52249068635,1349350255,13054667,-54827,-583,-1636,-4661,1094,2793]],⟨⟨-222,-1024,-480⟩,⟨154,-517,1024⟩,⟨-1024,145,258⟩⟩,4507877376,6507929600,3104129024,3,13,7⟩,.no),
(⟨pk2 290 77 [[51224966150,1540924622,21819597,115537,-9431,4364,12572,-3103,-6959]],⟨⟨-482,-1024,28⟩,⟨1024,-463,-232⟩,⟨246,-77,1024⟩⟩,3524202496,8919334912,196751*2^15,9,8,5⟩,.no)]
set_option maxRecDepth 100000 in
def sD_8 : SU := ⟨⟨⟨2^29*pk2 290 77 [[0x31e986a145efa63c153,-0x39ac4d2afc3d245a,-0x798046f9db30bff,-0x428978eda2cdb5,-0x1e220e950588b,-0x1e8abbafe4a6,-0x6129bd59300,0x6aa1dc7fca9,0x2c6af778817,-67696416520,304459777,14008788,-322017,-6293,500,1591,292,-14],[0x8ff31cd4619ae0,-0xbc5d1bf42d8a,-0xfa2b5b24cf0,-380982171067,-2659136067,88851334,-2042701,11691315,4807658,-131565,-1006,13],[48425050920,-1767339956,-60447632,-227817,28393,1077,15,7,2],[4307,-3785,-50,3]],2^31*pk2 290 77 [[0xdd31c619cfd4f52b9d73,0x4b55429ec4ee0feb49e,-0x6a43317339ec001b7,-0x4b0dfa976faab02f,0x13ae099ccd26f20,-0x360811b44a374,0x2242e114076b,-0xd27ee2f67ee,-0x5a7f068fcb6,53540232446,1284899574,-137012910,887989,70606,-926,-1123,-195,12],[0x110c5b2ef898361b,-0x75743e85cbec43,-0xbba15dde3217,0x6a9a30dccdc,49966084376,726512429,3017916,-8876212,-2491493,274775,-12802,154,7],[-877698281854,-1350207197,349723404,9988324,-51589,-74,-153,21,8],[-138686,15179,386,-1]],2^31*pk2 290 77 [[0x28e68c57971d47ecea94,-0x39394ec4bf77d3f6d5,-0x290c3988a406f8113,0x344b99429c0189aa,-0x478418007e53b7,-0x71e58933e20b3,-0x12afad9c6175,0x24f82e00a0df,0xe60de78e480,-692297381955,-8088371972,748764858,-3359237,-347664,3976,6234,1157,-53,-1],[0x21de802a607ea50,-0x1da625cc0cb52f,0x130b879ef1739,-0x44b6410dfcc,-215391104434,5104806616,105953012,-10675469,-7707954,-935853,73331,-825,-42,1],[-162477325061,9098471921,-427148763,379970,338177,2419,-176,-56,-15,3],[43616,-10759,380,10]],16736723552,12117341467,3314283249⟩,⟨⟨-9,-7,-1024⟩,⟨-1024,-243,-723⟩,⟨-147,1024,222⟩⟩⟩,2^128*pk2 290 77 [[-0x9199270d8806e92719a4,-0x19ef4c9adff8c761d,-0x36b2240c8e17bf4e,-0x1e2ae43c6d1f031,-0xdf2435e26d5d4,-0xe1539c133ea8,-0x2bf75340c824,0x2fed0355dbfd,0x13fc519596ed,-478987838942,2936667533,113552954,-1884745,18888,-461,313,67,0,1,0,-1],[0x40bb6daa9f00e84,-0x500799592fad4,-0x6702a32c7ccd,-0x23b8c27d03c,-15331330876,1013675623,106747348,-61828908,-25183046,730748,4146,-163,-1],[-52499211130,-8745326590,-123368583,3462396,133517,1918,-99,42,20],[-192179,1455,207,6]],233979033805410137053778724073203917189896696103090829016432640,0xd669b73e8b8ce9ab81b419cb175e896c480⟩
set_option maxRecDepth 100000 in
def dtD_7 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[38568761103,1326551095,23371467,229036,4210,-3659,-8918,2500,4599],[302424,3483,-1,-2]],⟨⟨-451,-1024,20⟩,⟨1024,-432,-233⟩,⟨241,-79,1024⟩⟩,134291*2^15,317935*2^15,109057*2^16,9,5,5⟩,.t 4 30 114),
(⟨pk2 290 77 [[74427879945,1367684908,21901349,9252,-2624,-99,37,-1,-19]],⟨⟨-24,-18,-1024⟩,⟨-1024,-256,-663⟩,⟨-144,1024,174⟩⟩,14232698880,347439*2^15,1378770944,3,1,30⟩,.no),
(⟨pk2 290 77 [[91523847310,1800742735,28281285,-37493,-5145,-81,-40,-39,31]],⟨⟨20,-15,1024⟩,⟨1024,-253,674⟩,⟨145,1024,-182⟩⟩,455203*2^15,11583537152,2305839104,3,1,10⟩,.no),
(⟨pk2 290 77 [[117904095958,2441020428,38281452,-50718,-6699,-128,62,-18,-38]],⟨⟨-9,-7,-1024⟩,⟨-1024,-243,-723⟩,⟨-147,1024,222⟩⟩,15679635456,11898765312,2962186240,4,1,7⟩,.no)]
set_option maxRecDepth 100000 in
def sD_9 : SU := ⟨⟨⟨2^29*pk2 290 77 [[0x1f37ffbf6d9748a3c,-0x291c4cb18f2fb6,-0x3a27dc1799e70,-0x30e65eca9a63,-0x24cde3b2c17,-117831085498,-19583504194,471497216,7037600112,-203994369,-395621,5688,-1254,-10,-4,0,1],[0x15daa74fdfa90,-708922291851,-104196062898,-2354030986,-11887288,137382,-115451,5843,64671,-2064,-18],[1831354110,-15591395,-1163234,-17380,290,16],[4828,-122,-6]],2^32*pk2 290 77 [[0x7a9aca67c8c0cecc8aec,0x2e33f95b8a80206c62f,0xfba80d75453ee915,-0x9718a267eec77d9,0x101b08ead81c294,0x44f2d5e7b143,0x293488c6543b,0x103b8015f3c,-0x183c416655d,-73771679062,-1129938756,3481856,-112737,-16108,-303,-8,3],[0x9d6eae72dcbab73,-0x367931702bb7fb,-0x45d5a725f37b,0x2041366852e,5645785206,1473819348,44027037,-195355,-4018651,-3330,2185,19,-1],[-483751851917,-4104299208,46157715,5719573,59060,724,-122,-2],[-162992,6763,391,6]],2^31*pk2 290 77 [[0x140f74090181d625c7af,0xe11b246c9cbf51a006,0x370a7e656cdca96e1,-0x28e8e79f0c4608b,0x177c9b1eeb932c,0x33ab9e21ef1d9,0xf888bace078,440178151289,-334490759648,-63231776043,548479015,-14988963,-1886683,48424,68,-40,16,-2],[0x31eccbd0abbff40,0x90952313c918,-0x6ed7fff53287,-0xee5214108e,76867322066,197206663,4083108,828327,-1946483,-45592,2644,-109,3],[-23333133909,-10392033000,-2332590,5158905,6920,-123,-4,-2,-1],[-232518,3583,264,5]],23888626701,14580158557,3969475045⟩,⟨⟨0,0,-1024⟩,⟨-1024,-233,-933⟩,⟨-161,1024,469⟩⟩⟩,2^128*pk2 290 77 [[-0x11897472d28346791925d,-0x1d8e7ae311d9f5b3b,-0x29e3230b2b6cf28b,-0x235f3ff31399e80,-0x1acb6c1d9c8a9e,-0x141e630c44fd3,-0x34db39207e0a,0x139fd2b93f6,0x12d8d83ba864,-594139935330,-769640704,30476679,-3148227,-2714,-1965,-48,36,2,1,0,-1],[0xfb64b7177901270,-0x61faa3b857a2c,-0xfa4ddc3ef066,-0x4e44523542d,32423731323,3436328425,245037549,382080,-31056051,667906,3375,-97],[-653711685577,-25768628957,-360735896,7537746,266668,4818,-242,-7,22],[-330025,7226,746,23]],450905305527478794903835392702085185540512910894312174485766144,0x2f1f5ee7520ac4e5f4a5dc3fa7d8575b4f18⟩
set_option maxRecDepth 100000 in
def dtD_8 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[149498849052,3247768756,53785058,101618,-4180,-189,-105,37,54]],⟨⟨-3,-3,-1024⟩,⟨-1024,-237,-773⟩,⟨-151,1024,270⟩⟩,32075*2^19,375743*2^15,3461296128,5,1,4⟩,.no),
(⟨pk2 290 77 [[172522631232,3966873203,74093555,578985,6457,-56,54,28,-24]],⟨⟨-1,-1,-1024⟩,⟨-1024,-234,-824⟩,⟨-154,1024,324⟩⟩,558813*2^15,3041*2^22,3747299328,5,1,1⟩,.no),
(⟨pk2 290 77 [[205517588178,5086843360,112412605,1703432,37309,703,80,-19,-26]],⟨⟨0,0,-1024⟩,⟨-1024,-233,-874⟩,⟨-158,1024,386⟩⟩,607719*2^15,404969*2^15,3840217088,5,2,1⟩,.no),
(⟨pk2 290 77 [[235985783100,6425076002,173019907,4068455,122580,3474,124,17,-4]],⟨⟨0,0,-1024⟩,⟨-1024,-233,-933⟩,⟨-161,1024,469⟩⟩,330807*2^16,430175*2^15,3901833216,6,2,1⟩,.no)]
set_option maxRecDepth 100000 in
def sD_10 : SU := ⟨⟨⟨2^8*pk2 290 77 [[0x181056ff2c38d51aed4a,68491238069,-231543645052,-208094987471,-347632972517,-313517279878,176691752870,33656083567,-289548517103,-86308952500,27104550720,60079979606,2053887184,120981164,7766051,496218,32557,2128,138,9,-1],[64525992073,-48149298845,139887516664,48622545156,-19014166686,-101582155636,-161555228952,57560127122,2129371688,142531468,10505020,622593,44370,3057,208,14,1],[-254119899084,-116357891242,78425774980,4688068990,415103089,38472627,4008162,199286,16402,1229,92,7],[13286467,2533805,111323,12071,1123,106,11,1]],2^33*pk2 290 77 [[0x446153754486d17d1931,0x21466a403683708c5d6,0x989b9ed378b97a61d,0x7a9da4959c7c50c6,0x89c0e0f6345455a,0x8ea6af14aea3b9,0xa57c5c1cc385b,0xc52f9a35f2e5,0xf2ef3d8bd1f,0x13328622445,104397683813,5172174210,230614049,13043337,842768,55285,3683,246,16,1],[0x804234101d4181b,0x2ddc8c994bd34e,0x5534c36f26acd,0x70f7899dfaf0,0x98032e8ab02,906621127145,87978693514,4768500955,231063972,14710865,1083143,71066,4951,351,25,2],[463886405608,92159296892,6579789654,463925615,40012064,3713941,376684,24422,1822,142,11,1],[1090811,221665,15624,1419,139,13,1]],2^32*pk2 290 77 [[0xc46bb178e08075e7754,0xbb83121dd987fea8df,0x61040c6c1d84ba3fc,0x431dfb9b4371fddc,0x476a18b209e1a89,0x4dac06f93c5d72,0x59456b98cf65b,0x6b159888c79c,0x843471630c7,718542937373,57281340476,3484984730,184509520,10765639,694113,46511,3154,214,15,1],[0x2d2c398388a3c2d,0x24ffd2491ab2af,0x2acedacdec93e,0x3c255ce28d43,0x523a9eafc59,489036046198,46043854707,3106670397,179338267,11690801,853449,59595,4212,302,22,2],[335937956969,44229577733,4286989406,339130204,29644945,2755810,274906,20630,1557,122,10,1],[648764,149100,13463,1245,122,12,1]],8264448,0x319af6c2fd90,0x2275c6e28c04⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^114*pk2 290 77 [[-0x6a9ce6f73ce22553c00f44c8,0x3b7eef3d261fb,-0xc9222dc9309a6,-0xb4c3b779ded8b,-0x12df9dfd4f9691,-0x110574cc1ddcff,0x997c5531b97f0,0x1d3c5e1d1861e,-0xfb852d84db6bf,-0x4af9331a6cdbc,0x178b73aa52e40,0x343074f8d8a2a,0x1c8bd30ab93a,0x1ae74dd80db,118678383185,7583045542,497529142,32512224,2112930,130837,-8761,390,21,1],[0x380d26d161406,-0x29d356761fceb,0x7983e2bf4854d,0x2a3c93c5ea8d0,-0x1084545f575e3,-0x583d9f2b695bd,-0x8c564e1a2e3a9,0x320018f80a34a,0x1d9866d585d8,0x1fb222b3ad9,160534449833,9514277216,678045005,46711184,3185039,211774,13307,717,40,3],[-0xdcbea344e3714,-0x65136b0a7bf83,0x442027d068e5b,0x41285d10433a,0x5c4f4abae97,587926752670,61251484629,3045432251,250645899,18774766,1401248,101571,6946,411,25,2],[203039673544,38720815640,1701196080,184466990,17161214,1624278,161201,14292,1011,74,6],[105205,41385,5517,459,41,4]],685281295306704858073423141076356153311326115381218497131446272,0x7535e242b5726808d8d8988020702fcd4768⟩
set_option maxRecDepth 100000 in
def dtD_9 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[203468745273,6136374708,199380052,6347637,241183,9089,311,16,27],[1793161,58182,1822,65,3],[2]],⟨⟨0,0,-1024⟩,⟨-1024,-233,-1010⟩,⟨-165,1024,597⟩⟩,736283*2^15,234205*2^16,3976974336,5,2,1⟩,.t 14 15 114),
(⟨pk2 290 77 [[255461611974,8794297067,361802597,16192757,851393,47498,2873,178,14]],⟨⟨0,0,-960⟩,⟨-1024,-232,-1024⟩,⟨-169,1024,711⟩⟩,142561*2^18,411329*2^16,1301920,5,1,63⟩,.no),
(⟨pk2 290 77 [[271531173864,10742903571,541482997,30358415,1905031,124040,8316,602,84]],⟨⟨0,0,-852⟩,⟨-1024,-232,-1024⟩,⟨-174,1024,909⟩⟩,308161*2^17,841631*2^15,3958300,5,1,4⟩,.no),
(⟨pk2 290 77 [[203174653407,9190116098,555539744,37747550,2800950,214283,16877,1329,65,13,1],[1689596,148822,13201,1147,100,9,1],[5,1]],⟨⟨0,0,-561⟩,⟨-1024,-232,-812⟩,⟨-179,1024,1024⟩⟩,333801*2^17,53971*2^19,6441872,4,1,1⟩,.t 19 8 114)]
set_option maxRecDepth 100000 in
def sD_11 : SU := ⟨⟨⟨2^12*pk2 290 77 [[0xb1f2d4bc0db9edd6,0x92906c49f432f1b7,0x372affc2455e6ee0,0xc6b6cc171987d09,0x1d3d76f2415c520,0x2d9abd4c515d11,0x2bd79ffe24ea4,0x115eb59d7a15,-807202336704,-77132713880,-6305882313,-1499039280,-215385401,-13162536,514210,177684,17342,1019,54,5],[0x1142081577dea,0xd1c260453929,0x47c6c0b97814,0xe610685d597,0x1d190df2da9,156881692677,6394338506,14753447,-1116898,2105599,357297,47283,6706,861,87,7],[3849448591,2719593297,864526408,162937393,20571817,1990344,187875,20577,2283,227,22,2],[36550,24841,7794,1538,227,29,3]],2^33*pk2 290 77 [[0x4f4a64396102cda61809,0x1c9f2b576740cb293e9,0x5fbc84dcadbc28560,0x5e43f398c2604dfd,0x6923e121073f0d3,0x69a9dae694b4c3,0x7791c652e60d4,0x9d2b8e71aa6f,0x28200c79802d,0x25516074f8a,134126042193,5516222739,250208370,15124840,1018092,73292,7844,587,39,2],[0xab6d8034c63ffcf,0x12ba14cd6aafd3,0x648d4304c1d85,0x752611c3c000,0x9efff037684,952051478250,94236372856,4209053477,300478213,15686589,1261028,84211,6401,496,41,3],[822920076549,101372154042,7844302255,480563068,45144713,4160331,433765,22960,2073,161,13,1],[1822809,305562,17402,1705,169,15,1]],2^33*pk2 290 77 [[0x83432e44367e06ddd1d,0x5cbcdfffc76cfde4d5,0x2319ce024ba5f53d3,0x1971be9bfa01643c,0x1c51d43521c6415,0x1dcf5ed3aaec97,0x2170e3bf9bb99,0x2accfe02a545,0x908a7fa2682,730955273802,41651916040,2037794358,103315717,6259801,421840,30310,2975,239,17,1],[0x22b720dae596a90,0xf8e80bbb49254,0x17dd9191fb57b,0x213290fe5743,0x2c640725241,264387646837,25419891836,1466630237,110527330,6722099,504292,35810,2694,210,17,1],[317962613046,25736191136,2756596968,191919661,17367867,1621966,165445,10559,898,71,6],[679877,110663,8817,777,79,8,1]],86248727356,90712,52373197366⟩,⟨⟨0,476,0⟩,⟨-1024,470,-231⟩,⟨-203,1024,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x2383c306cace7bffddeb3,0x127c7c93c89bc6e1b876,-0xa791166d7babfebe62,0x3f977ea5a290c7285,-0xb91757520f2fcc9,0xefa342e509f1e,0x831af97973ab7,-0x9a63a057a569,-0x102ed961389c8,0xda771302b4c,218707478301,54808239005,2093463321,130991136,8780483,635477,76021,5047,321,15,-1],[0x22d402253e104eaa,-0x23a7bdd331cc557,0x1755d48654123b,-0x581783c4d62e,0x567526ca198,248816594185,-89614062398,44038728760,2930008822,121039912,11657856,683570,54782,4172,345,20],[0x1eb147b8f20,74555192390,74305791325,4408925278,418152490,38351939,4119733,158594,17081,1301,98,8],[17698260,2932729,95725,13249,1183,110,10,1],[6,3]],943902901354395172800419705745945050330344441837036256616251392,0x117c5948e2fc6ce4498d1c89d8749c46b17f8⟩
set_option maxRecDepth 100000 in
def dtD_10 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[254806805180,-20574633711,378907018,-15613430,-240926,-22570,-1995,-150,41]],⟨⟨0,0,-146⟩,⟨-1024,-231,-398⟩,⟨-187,1024,1024⟩⟩,451505*2^17,342623*2^17,95767,5,2,63⟩,.no),
(⟨pk2 290 77 [[278324924695,-22118312388,391354974,-16642088,-283462,-25625,-2614,-125,234]],⟨⟨1024,0,0⟩,⟨0,1024,-231⟩,⟨0,189,1024⟩⟩,37179,976717*2^16,709595*2^16,5,6,2⟩,.no),
(⟨pk2 290 77 [[288766076008,-22527432470,379686769,-16816193,-321740,-27745,-1673,-293,-342]],⟨⟨0,-258,0⟩,⟨-1024,-109,231⟩,⟨-196,-1024,-1024⟩⟩,268025*2^18,160819,740087*2^16,6,1,2⟩,.no),
(⟨pk2 290 77 [[298555014704,-22804322972,362283552,-16940547,-368438,-31806,-3853,261,605]],⟨⟨0,476,0⟩,⟨-1024,470,-231⟩,⟨-203,1024,1024⟩⟩,588417*2^17,89168,193113*2^18,7,1,2⟩,.no)]
set_option maxRecDepth 100000 in
def sD_12 : SU := ⟨⟨⟨2^13*pk2 290 77 [[0xe0936ece535848,0x144f04dcdf99189,0xdf98ad5cb4b44d,0x610a2b48564834,0x1dae0962be12ec,0x6c396eafa5a2a,0x12eaeb986455f,0x290a954c9f61,0x44ac7825c62,367608101215,18329312091,-143422503,-205138448,-40171979,-5598894,-552295,-29279,1208,463,63,8,1],[0x39b8e1e0f6a,0x4f6776dbcc2,0x33b20fd1d22,0x15194a118b2,413823336177,87114085819,13867922485,1676992849,151147025,9475237,292804,-19933,-5024,-596,-21,10,3],[128872330,168795315,104195842,40123918,10743721,2108309,310935,34747,2939,190,11,1],[2898,3623,2129,778,197,37,5,1]],2^34*pk2 290 77 [[0x30a5cdac3a143e0fe5b0,0x8c9145f0832c9705c5,0xc28fdba1cc205602,0x130aedc86ac1e292,0xe08ab4d5f55dbc,0x4605098d68be9,-0x426a9ff01d3c7,0xf11499688c9a,0x20edad52708c2,0xbfc2d97417a,188146915148,8520000480,405011398,7732584,-5282959,1237523,1437654,48496,1019,40,2],[0x7fd5891c9daf6c5,-0x1f59678c209d3b,0x4b86bb340b55a,0x338dbcef3e23,0x51f63932033,474374551251,43640747058,2510982777,2797623124,-7850469,6480997,372258,32643,2797,239,19,10],[858178047111,39248334930,5988627579,172874094,28102780,2214533,239433,9717,8214,206,52,2],[1961457,194532,11128,927,115,8,1]],2^33*pk2 290 77 [[0xc3c3f67c8cf8083e066,0x44ea7111bb4f43f87d,0xbbca36d1dcf05acc,0xa4a10d171a380d2,0x87a2e082836eb6,0x36a25a8386d18,-0x2003584c8664d,0x70ea4c2cb483,0x10384ee891898,0x895ab7dddb5,174356426756,7042122158,354274025,8857047,-3738546,857699,1049534,45869,1153,44,2],[0x3eac4b9e9441787,-0x4dd93b897d9e3,0x233c5552d3fec,0x20b18472d3a3,0x2d8d69dba22,266638971611,22924639742,1816115412,2039930118,15260347,4731178,328697,27097,2309,188,18,10],[748958807452,13099004094,4763748331,157586693,22126109,1836601,187422,10343,8316,168,50,2],[1903960,135579,14570,799,119,9,1]],142175505771,125855,71750714184⟩,⟨⟨0,-376,0⟩,⟨1024,-1024,-229⟩,⟨243,-516,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x29fea2b375e7e3391a060,0x2079b345e34b53b29a3c,-0x125bae0e5111d170633,0x6fd5e53daf6fb2396,-0x14b37b98f5a344b8,0x113713b3ed944b,0x1f94570efa8154,-0x7dfda80d9adb5,-0xaf1dbeb459403,0xe26fd2cad89c,0x14a5f7cf4b8,154558662961,6518797516,79236181,-106873023,25760231,28404390,668891,11809,473,19],[0x5c4d914fa70cd104,-0x69426e6a07bf270,0x48c07e7e67ac2b,-0x1b20997cd4f55,0xccca9c0f962,57442095108,-156594041344,50294416100,55355350931,-737286885,134122884,5745599,574259,48815,4404,253,134],[0x6bc8767609d,118443119387,89982875352,3410378214,492198725,38846386,4439278,103910,98965,4918,651,23,2],[29531647,3649458,78101,15846,1407,116,9],[6,3]],1133801865756280219882490779364915257744881525579608323436576768,0x23a637bb2fd8769efe6675a4b45077abbcec8⟩
set_option maxRecDepth 100000 in
def dtD_11 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[308246907729,-22980845594,338624239,-17135448,-438338,-34771,-1679,-1057,-948]],⟨⟨0,639,0⟩,⟨-1024,842,-230⟩,⟨-212,1024,1024⟩⟩,657307*2^17,68026,405821*2^17,7,1,3⟩,.no),
(⟨pk2 290 77 [[319172042571,-23143150927,307010089,-17712227,-557602,-46750,-535,329,-1259]],⟨⟨0,621,0⟩,⟨-1024,1024,-230⟩,⟨-221,856,1024⟩⟩,732733*2^17,71575,864951*2^16,8,1,3⟩,.no),
(⟨pk2 290 77 [[332551238572,-23386712116,259139189,-19525294,-796683,-59350,-458,-3958,-3690]],⟨⟨0,-493,0⟩,⟨1024,-1024,-229⟩,⟨231,-647,1024⟩⟩,415045*2^18,92168,462443*2^17,8,1,4⟩,.no),
(⟨pk2 290 77 [[349438134918,-23996095383,161548318,-25362735,-1335511,-124284,-47348,10248,19653]],⟨⟨0,-376,0⟩,⟨1024,-1024,-229⟩,⟨243,-516,1024⟩⟩,939615*2^17,123525,1009601*2^16,9,1,5⟩,.no)]
set_option maxRecDepth 100000 in
def sD_13 : SU := ⟨⟨⟨2^14*pk2 290 77 [[0x55d907fb683f8e,0x7f97efa4ecc264,0x5a4f8da9a4f42e,0x2861d46a0cc849,0xcc06f3b710e61,0x3022c41c72686,0x8be02fdb5b10,0x13ce52fa407d,0x22e3c076bf4,200825008801,12233528311,554527749,43423999,8801691,1449866,152791,8054,-386,-125,-11],[0x2afca0cae50,0x3bb018998c0,0x272d9981546,0x1017e848be9,316844032161,66659517817,10523650070,1242705468,105545087,5657138,105936,2239,4177,1074,156,15,1],[184849537,239207560,145121801,54502289,14065182,2608317,350640,33080,1923,32,-2,1],[7895,9498,5307,1813,418,68,7,1]],2^35*pk2 290 77 [[0x1f2d8d9bb30f80e9db56,-0x54c502b95c7d08c4c4,0xcc157cf420f515ac,-0x9562af376445c59,0x1ae93f6c497485,0x539ef3929eff0,-0x204e023f0088a,-0x2497b330cdc6,0x12b463f1823b5,-0x5c5fb43b799,120301790234,-4063303438,69588240,5869527,-2487526,-152549,713698,-19756,498,-17],[0x678faa196996958,-0x5ff645122ad1fc,0x68e6d74bc29bb,-0x15716a78ab9b,0x3d7a7bc6458,198194578359,23536805041,-658633118,2026644222,-134984628,9301128,-202402,20831,650,91,-3,6,-1],[987804601324,-51497058939,9349788722,-408401928,39537444,29564,175415,-7485,8007,-598,78,-4],[2604709,-64667,21909,-1282,204,-5,1]],2^34*pk2 290 77 [[0x9e98069cd6fa4ab8d6b,-0x343bd33f20fb6c53d8,0xbe99da3847dba77f,-0x6efd54f33ab1af1,0x201684dfd9019d,0x2f066d842c602,-0x145663e4098ea,-0x1367e423570c,0xb898e070425c,-0x558bbdb25c6,129017121289,-4370459619,97546741,4501140,-2296180,-116481,648097,-24088,675,-23,1],[0x3fd013420be00ff,-0x45087d21c2d405,0x4b2c68d8d7ec7,-0x198eb8cb5b9c,0x2a73b7faf6c,93074724907,12475688864,-551897454,1840115917,-139894815,9748062,-281124,21873,373,72,-4,8,-1],[0xee8084dfb8,-85092830358,10718743189,-536573964,43435646,-474493,160663,-8260,9929,-932,108,-6],[3297124,-234693,41187,-2915,321,-12,2]],142157,261054343220,116465681657⟩,⟨⟨1024,0,0⟩,⟨0,1024,-225⟩,⟨0,308,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x2a5f0e23932064774e104,0x215bf495241eea842de6,-0x12dc7c0c89d42501de3,0x731b0f702a1e544ca,-0x158b8955ec9f6f2c,-0x859b055f1b75d,-0x939841979f24a,-0x3731ded552cb,0x7d30ac77396ef,-0xc0a8eb6e92b8,0x1cacc775351,-111162580309,1153745005,204930845,-77221538,-5603228,22601619,-407586,9940,-311,4],[0xb3d26510dd0245e5,-0x11945a33ca755800,0xd8d8cc7f129231,-0x7e11c225f0a1e,0x353e5950e3aa,-0xff16ed7d7b,-74247891883,-22497551020,64189818758,-3660716395,254299247,-3391988,589532,27189,3343,-76,135,-10],[0x11188ce854be,-990185333742,188209418088,-6000273368,976655810,17887104,5654059,-184096,159616,-6873,1354,-52,2],[57529786,2034830,175345,-91,3043,-7,18,-2],[6,3]],1144960132548024496915804882085632258925368398007393671033389056,0x42f2e968451a9cfdd0976bc6485bfa13712d0⟩
set_option maxRecDepth 100000 in
def dtD_12 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[369062733442,-26835838119,-101860576,-36174857,-1419847,-29634,31781,-3885,-17098]],⟨⟨0,-261,0⟩,⟨1024,-1024,-228⟩,⟨257,-425,1024⟩⟩,270683*2^19,182383,564413*2^17,10,1,6⟩,.no),
(⟨pk2 290 77 [[362930863475,-38581472685,467824748,1296128,567901,25243,-1763,-3474,2637]],⟨⟨1024,0,0⟩,⟨0,1024,-227⟩,⟨0,274,1024⟩⟩,47494,79037*2^21,644895*2^17,6,11,7⟩,.no),
(⟨pk2 290 77 [[286702356420,-31333972559,372815900,11381405,481310,-30075,-21830,11008,11069]],⟨⟨1024,0,0⟩,⟨0,1024,-226⟩,⟨0,292,1024⟩⟩,52450,375037*2^19,750469*2^17,23,9,4⟩,.no),
(⟨pk2 290 77 [[263685323775,-17362512128,-416058124,-28163157,-628165,78095,5039,-12590,-848]],⟨⟨1024,0,0⟩,⟨0,1024,-225⟩,⟨0,308,1024⟩⟩,75610,862633*2^18,831675*2^17,40,9,4⟩,.no)]
set_option maxRecDepth 100000 in
def sD_14 : SU := ⟨⟨⟨2^20*pk2 290 77 [[0x15f8e4e678d097,0x182debcea3e6d8,0xc720af898d777,0x3f4a61d5a1c02,0xdc95c5f486f8,0x2270b48deaac,0x3e4100ea3e8,339709321545,16920328494,289064557,-18043159,371095,383226,57123,5829,440,18],[0xfc09982c33,0xfb2956fbe4,495342870537,137515324685,25332217037,3164548087,254789891,9903758,-330039,-62654,-2127,172,26,2],[96610485,86468144,34976903,8303632,1242403,112757,4382,-247,-37,-1],[5861,4665,1635,322,36,2]],2^36*pk2 290 77 [[0x12a1096a6ac6003eb7df,-0x69548972e8efe2a1f8,0x19c0e3c7faa87ee3f,-0x17e38eebcf919142,-0x618e38c48e42e7,-0xa712f6556ca28,-0xc0de33b8186b,-0x18cfda25a770,0x2f350e51813,194463226076,14008295115,-731894594,12371142,-1104494,-15215,-4041,-98,7,2],[0x4913e25d6df2f65,-0x5d76e3f14d3b3b,0x680748a6f71f8,-0x36c4a74fd1f9,0x3a32d2f9644,23662119604,16402479570,-1061393046,44116721,-1846261,105696,-10211,785,-27,4],[874312609963,-86320677496,11509707793,-769716677,56239963,-1902542,195537,-13911,1157,-51,4],[2650452,-249342,40666,-3835,391,-23,2]],2^34*pk2 290 77 [[0xdfd298bb8a54a549e65,-0x9894e271080cfcfa9a,0x3d9ba7b47b56d9af1,-0x2dfcbc3fb00bd01d,0x34cd08843494cc,-0xe9965ee2bd421,-0xc23a1a618e87,-0x1eb9ad1ec8ad,0x4fc9f6bb684,184259954549,16764971164,-1443806761,39670350,-2726411,11490,-8363,-33,18,4],[0x69dc47bc84cf801,-0xa91d00c38792fa,0xc90619e4a22a6,-0x8fc10afb2a2d,0x7e99a103911,-149480729934,25204577978,-2197924765,121090630,-5715564,326592,-27719,2186,-99,11,0,0,-1],[0x1e20c73f7f3,-275660127864,33049262600,-2448646340,172940525,-7696047,563481,-41514,3338,-185,13,-1],[7934717,-1144197,171923,-17216,1616,-107,8]],5973735,397378081282,169380698868⟩,⟨⟨1024,0,0⟩,⟨0,1024,-222⟩,⟨0,370,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x2672eeaef1b96d9443f30,0x18b30dbfd2b649a831aa,-0xe089a412ec69391335,0x553895e81050f12fa,-0xf641500319fcbb5,0x180c2030591828,0x823559c11485d,-0x125772e882854,0x7d9ec151d13e,0x2ea3db84a2e,81733843472,-43110814079,295408740,-54318736,-1851862,-243410,-10101,221,115,4,-5],[0x101755289340e932d,-0x1ac1be707eb30b7a,0x16d50f47a4104b2,-0xefec2c930a357,0x70c242a3bad6,-0x35faddd97d4,136761431312,-60937289171,1636852298,-64698189,3781316,-445497,31875,-605,210,19,-11,-7,-1],[0x1d3fbcf24a19,-0x26f2f88c741,380734706088,-22118397168,1975771621,-32230448,8575398,-511834,46371,-1258,149,-4,-7],[95454351,-2197272,717164,-59656,8693,-416,46,-4,-1],[6,3]],1029702121465240012527044588027029576184492804243413532571336704,0x5fa8e02989d2a8226468b148a948e76e4f330⟩
set_option maxRecDepth 100000 in
def dtD_13 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[225607332170,-11866411971,-181302476,-20530141,-1681529,-123745,1411,3092,-3773]],⟨⟨1024,0,0⟩,⟨0,1024,-225⟩,⟨0,325,1024⟩⟩,142419,993343*2^18,231885*2^19,51,8,4⟩,.no),
(⟨pk2 290 77 [[196854398943,-9684509200,-107706562,-10800314,-984040,-74447,907,-2723,-4462]],⟨⟨1024,0,0⟩,⟨0,1024,-224⟩,⟨0,341,1024⟩⟩,318277,70289*2^22,515223*2^18,58,7,3⟩,.no),
(⟨pk2 290 77 [[174307322897,-8292845193,-92541195,-6821779,-638307,-47735,2237,-519,-3280]],⟨⟨1024,0,0⟩,⟨0,1024,-223⟩,⟨0,355,1024⟩⟩,793856,626961*2^19,35113*2^22,62,6,3⟩,.no),
(⟨pk2 290 77 [[155670481818,-7207539394,-91578151,-4968145,-472988,-33426,-4878,-45,1371]],⟨⟨1024,0,0⟩,⟨0,1024,-222⟩,⟨0,370,1024⟩⟩,2108424,344013*2^20,614267*2^18,66,6,3⟩,.no)]
set_option maxRecDepth 100000 in
def sD_15 : SU := ⟨⟨⟨2^26*pk2 290 77 [[0xc1af752c24845,0x7a5554312ac29,0x224861dd83283,0x57d13d9f127a,0x87743c81410,489839290726,5102232949,-875661098,-17762936,6623109,1296334,194695,20712,1209,0,-6,-1],[756790687340,394819002827,86239949120,9555467912,436529393,-15150773,-2538579,-38798,7517,601,93,15,1],[85541268,35394526,5478831,290254,-16189,-2366,7,11],[6559,2019,175,-6,-2]],2^36*pk2 290 77 [[0x155730c290ffe51345c4,-0xab24c097c1e79407cf,0x3b3bbe865c2244f93,-0x2e1b06aae0d899f8,-0x1fbd45fe98a020,-0x110672e155894c,-0x11457b5102398,-0x13a1a875e7e7,0x2ec82674a38,267006844649,12616616820,-1099189650,32077837,-2293035,3424,-5715,-98,13,2],[0x5eee96fa8b7082f,-0x94220bf3e70beb,0xb10b73ed84047,-0x7d113de5e289,0x70f8a98e7d6,-126985552049,23112072661,-1748105076,73764056,-2854174,106885,-13491,1255,-63,7],[0x136fc97183f,-177037505548,22969305516,-1820765062,133068854,-6441038,450856,-31908,2394,-128,8],[4549933,-661250,104422,-11382,1128,-82,6]],2^35*pk2 290 77 [[0x91610b332fe789ca797,-0x8c056ec884d6a505eb,0x4fc0f678fec494a27,-0x3a630b1755d991ba,0x1206fad193222cb,-0x11f93104c1fd54,-0x653758d9a7e0,-0xb31a87ca20f,0x2d112affe50,143359200808,6200189287,-1127528638,51435829,-3460499,74995,-7788,91,17,2],[0x4dab2e2190ff4d7,-0x9be8ee71ae092c,0xd160c023fed8a,-0xbf9a56edd284,0xa934650a813,-412402073513,27771931574,-2225338476,124829440,-5734235,251380,-21687,2043,-127,11],[0x1987b6b8cc2,-300478230854,38523347976,-3377285362,254657931,-14665753,916293,-62288,4490,-274,17,-1],[7678537,-1522729,243190,-28040,2763,-216,16,-1]],500264637,551432860529,229160875610⟩,⟨⟨1024,0,0⟩,⟨0,1024,-220⟩,⟨0,422,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x21737ceb6dc311aa19c13,0xe2d24769984046ea208,-0x8110e14f90cb89bb6f,0x30c662b76e47cb810,-0x8fc3cf37e3d25d8,0x8c8fc8d55a697,0x3c5c27754cfe6,-0x8e6deebda04,0x940ab011a010,0x7886637ec21,72130384059,-61609186870,893301287,-89697877,-2255862,-299087,-12913,383,124,4,-5],[0x146b45e4939192caf,-0x23e83249d16ba928,0x214d01e1e346aaf,-0x178731f57f6485,0xcc57c7792c1a,-0x64bed2c2b9c,309280446278,-87613179654,2114084948,-74083742,1934648,-538186,42935,-1412,265,18,-11,-8,-1],[0x2a5ec239464f,-0x487d65cf548,660887805040,-46772029075,3675652773,-123254726,13665580,-928098,74324,-2890,224,-6,-7],[141951944,-9857542,1817946,-186925,21110,-1365,114,-7,-1],[6,3]],883681120699172891185298880824453331673180915682890835193495552,0x7a87a259d12eef077c230f2a90a0ee0746b08⟩
set_option maxRecDepth 100000 in
def dtD_14 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[140530705268,-6335524004,-93986152,-3956389,-389701,-27082,-2076,405,-125]],⟨⟨1024,0,0⟩,⟨0,1024,-222⟩,⟨0,383,1024⟩⟩,5975496,378403*2^20,671221*2^18,68,6,3⟩,.no),
(⟨pk2 290 77 [[128245801240,-5625573743,-96938764,-3333370,-340445,-21764,-1000,-196,-403]],⟨⟨1024,0,0⟩,⟨0,1024,-221⟩,⟨0,397,1024⟩⟩,17440512,830761*2^19,183309*2^20,70,5,2⟩,.no),
(⟨pk2 290 77 [[117999221772,-5031447069,-99541420,-2909501,-306395,-19206,-2096,-121,312]],⟨⟨1024,0,0⟩,⟨0,1024,-221⟩,⟨0,410,1024⟩⟩,52529856,897581*2^19,787143*2^18,71,5,2⟩,.no),
(⟨pk2 290 77 [[108933078202,-4510979312,-101242252,-2593870,-281301,-17416,-1540,-64,172]],⟨⟨1024,0,0⟩,⟨0,1024,-220⟩,⟨0,422,1024⟩⟩,160723456,485193*2^20,844185*2^18,72,5,2⟩,.no)]
set_option maxRecDepth 100000 in
def sD_16 : SU := ⟨⟨⟨2^32*pk2 290 77 [[0x5af297c6c31c5,0x1112bfc637c2b,0xfeba938054c,9725144819,-25461305904,242091978,51599581,-638289,-520450,436037,83899,3335,-200,-14],[419050135914,30498641861,-1494641115,-106673157,4587934,129446,-9071,-1162,-362,113,8,-1],[55791604,-2256300,-263257,19033,192,-57,3],[5033,-765,35,2,-1]],2^37*pk2 290 77 [[0xbd112e58cf9e265c02b,-0x749a158f1f17e31fa1,0x3109a4822de30a955,-0x242c170ab015445b,0x37a8d79931005f,-0xbeb1fb68c38de,-0x96e61fa01d94,-0xc0014d8cfc0,-0x145d3b6c840,405049546094,-5414498622,-188469998,13369688,-1215380,26755,-3274,-111,-22,2],[0x39bb4fca3a3d143,-0x66af245ab21a71,0x82cc6d529aaf4,-0x6b8e6d374750,0x5f284a39fd2,-182059067445,16920530676,-1338641070,34581437,1635253,-311728,17001,-618,11,2],[912788216496,-143604307429,19034264918,-1660786300,125768400,-7057668,451945,-30977,2067,-99,3],[3404369,-622218,101623,-12001,1218,-97,7]],2^35*pk2 290 77 [[0xb0d2266751b6d9d811b,-0xd0e470297f4b2085c5,0x90cd0abdda86e162a,-0x6e573ae1124bdd9e,0x30e3954cfaba7d3,-0x2483eafed04540,-0x1bc084de1dd,-0x10a139d2fc64,-0x19214bd3c60,804237198810,-35347166172,653549497,4253729,-2776921,129259,-11189,26,-54,8],[0x676d25021e14332,-0xf05a41bad0e76a,0x162d645fa2da5d,-0x173657e592941,0x15b62e182639,-0xf4a02e6f82,58521900626,-4216735979,175199582,1253080,-939748,77156,-3992,147,1],[0x25c1cce127d,-518829744207,71187900366,-6898913638,556408572,-36128028,2272628,-149658,9765,-523,20],[12534714,-2985871,511155,-64263,6705,-573,44,-3]],31537265685,791152377970,327107504075⟩,⟨⟨1024,0,0⟩,⟨0,1024,-218⟩,⟨0,468,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x1cad6fd524193abbb20eb,0x436a6761184ca36b827,-0x266199cc0fa5ea807a,0xe7954a7a562ef4fc,-0x2af036f211fe0d2,0x215413c0f8033,0x1860eb0381236,-0x38ce22891a85,-0x156557e4b059,0x1ec62dd10bc7,-532356286531,-50008952973,1394925132,-90529137,-137218,-245196,-18575,-2376,143,8,-5],[0x18141de2ee6412e44,-0x2c489ce7c19b48fd,0x2b95d747b4bd1d2,-0x209698a91a0c44,0x134c80667c589,-0x9fb82faa2de,512025509462,-116760121459,651328540,173048136,-21459768,553739,-10889,-664,185,30,-12,-8,-1],[0x371a45e4378f,-0x6dfa0075850,990359833912,-77378667790,5903974337,-252663324,20949623,-1468626,102927,-3832,157,8,-8],[191944164,-20038468,3404233,-380829,40634,-2955,228,-11,-1],[6,3]],744355202743862236888041767370840165294799392806662922339090432,0x935681dee7f38bf60f0a6bd597b04a8496f78⟩
set_option maxRecDepth 100000 in
def dtD_15 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[99973558359,-4018183373,-101156293,-2328123,-258564,-15923,-746,-97,-232]],⟨⟨1024,0,0⟩,⟨0,1024,-219⟩,⟨0,435,1024⟩⟩,500337664,262705*2^21,455393*2^19,72,5,2⟩,.no),
(⟨pk2 290 77 [[89558142607,-3494040027,-97532450,-2059368,-232206,-14328,-1225,-85,104]],⟨⟨1024,0,0⟩,⟨0,1024,-219⟩,⟨0,446,1024⟩⟩,1555091456,4437*2^27,974827*2^18,69,5,3⟩,.no),
(⟨pk2 290 77 [[77368684148,-2933658688,-89649695,-1769454,-201687,-12508,-926,-61,15]],⟨⟨1024,0,0⟩,⟨0,1024,-218⟩,⟨0,458,1024⟩⟩,4610236416,613971*2^20,530661*2^19,64,6,3⟩,.no),
(⟨pk2 290 77 [[66588250336,-2458939405,-81237586,-1522311,-174617,-10907,-584,-52,-99]],⟨⟨1024,0,0⟩,⟨0,1024,-218⟩,⟨0,468,1024⟩⟩,385511*2^15,168551*2^22,574553*2^19,58,7,5⟩,.no)]
set_option maxRecDepth 100000 in
def sD_17 : SU := ⟨⟨⟨2^20*pk2 290 77 [[0xd895dc626bffe6f8d,-0xfb36873274a046,-0x23c3cd939e4d31,-0x40a6c4bad36e0,-0x66f2aaef2b67,-0x9a80a5d662b,-638511591251,-40698797645,-185782345610,-26935817450,-279163117,202030704,-5030846,296911,-2159,351,78,22,2],[-0xad32778aa6326,-0x3c4140fbe93b,-0xbac17ae47f2,-920551119744,-84549781891,-8713412945,-1410776061,250972295,-3050319,899335,25791,-125,272,6,2],[25054433608,-849921882,294215696,58357579,928725,402844,37433,-2355,183,-13],[2083,6390,232,-896,1,-8,-1]],2^39*pk2 290 77 [[0x33ec6be0c37910c437d,-0x1ff0262d8a18ced51c,0x100ccd2aa5ad42a86,-0x99fdb733d2b902d,0x2f14c3544e00ed,-0x1cbf27e12f607,-0x6977120b72e,-448002567074,-320289037574,-44364845651,-1428862296,202156724,-9649535,545834,-17477,797,-7,2],[-0x8b34ad363be19d,0x8e45b94e86d55,-0xaf31c1cce5d3,0x3c512d3c9f7,-486017135301,-15048697634,-3111915375,290667851,-11838116,874928,-16518,469,105,-2,1],[80530520074,-13788755906,791432425,6461146,227407,220817,9881,-1045,141,-6],[16774,16631,372,-235,25,-2]],2^39*pk2 290 77 [[0xd3a28eaa5f4e2dce19,-0xf89c075099bd359f9,0xbffaba53dac00da4,-0x8b60fa5cbcd77ac,0x4c232fbbbbee96,-0x2a5983f66d9d5,0xd840500b720,-470356896412,-144076386343,-16476134950,-104499652,106953748,-8010934,531299,-24693,1143,-34,2],[-0x43b97c93bcb1d8,0x69be7a9a98351,-0x8a886ee594cf,0x649192dd27f,-437503433434,6364158114,-1595061296,195408369,-11421142,829814,-32208,1052,49,-3,1],[60547431541,-10584267282,918988504,-32275335,1722890,66045,6031,-1032,132,-9,1],[-75802,27105,-2073,-11,11,-2]],9412359,0x49a12ed33d3,0x525a8ae5d0d⟩,⟨⟨-1024,0,0⟩,⟨0,-1024,-214⟩,⟨0,-214,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x1792257af63a7131cba85,-0x1a0885d2bb8516397,-0x3b5c34113630ea6c,-0x6b776b6a9db247e,-0xab7d48b62393fa,-0x102102a572c722,-0xfa6ffb25a879,-0x10260a75d7a9,-0x47c3e41b9bb0,-0xa6c317de939,-125223149521,84879542547,-2205507725,119663477,-1331992,134401,4828,805,99,2,-5],[-0x11f2cf9d4dd6506e,-0x65357b38464dea,-0x1391458b631ae5,-0x16b33cedc82d6,-0x2198c3287c2d,-0x378fa7c5555,-610236443532,105336356192,-2321623380,216623999,2179902,75216,38082,701,210,25,-12,-8,-1],[0x27ef34f8367,-705363083232,54179119547,18487368721,-291686597,95704281,4992612,-185107,35722,-383,130,4,-7],[66463557,-3035980,1170215,-118109,8870,-548,8,13,-3],[-915,142,-22,3]],606043517643379544974097765948954424768149899636353224478294016,0x1168069d4c5c7dd8e1a2ddf9885248ac4fc748⟩
set_option maxRecDepth 100000 in
def dtD_16 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[61160523449,-2202575547,-77992259,-1402567,-161176,-10041,-576,-105,-60]],⟨⟨1024,0,0⟩,⟨0,1024,-217⟩,⟨0,477,1024⟩⟩,962527*2^15,754193*2^20,321349*2^20,56,10,8⟩,.no),
(⟨pk2 290 77 [[57413256981,-2017148191,-76193540,-1324131,-151845,-9757,-808,51,77,-26,-2],[-21839443,472374,-57214,-1714,-221,-18,-2],[11,-4]],⟨⟨-1024,0,0⟩,⟨0,-1024,-215⟩,⟨0,-215,1024⟩⟩,73029*2^20,74369*2^25,517803*2^22,55,17,12⟩,.t 19 8 114),
(⟨pk2 290 77 [[84158759811,7714363707,482573341,33205756,2510395,195060,15496,1252,103]],⟨⟨0,0,-1024⟩,⟨214,-1024,0⟩,⟨-1024,-214,0⟩⟩,234453*2^24,257213*2^24,194843,12,5,142⟩,.no),
(⟨pk2 290 77 [[77959131259,6670971603,366185747,21797584,1449963,99200,7091,523,-12]],⟨⟨-1024,0,0⟩,⟨0,-1024,-214⟩,⟨0,-214,1024⟩⟩,1827604,139145*2^25,283235*2^24,104,5,11⟩,.no)]
set_option maxRecDepth 100000 in
def sD_18 : SU := ⟨⟨⟨2^25*pk2 290 77 [[0x12e1efdd4514361c50,-0x5d1e2bcedcb1b6,-0x8fbfafbdfedc4,-0xa7deac298f0f,-0x988f4084160,-652399541386,-269906329262,54821047159,126965937267,-8909404232,321041810,-10540165,267492,-5675,-52,30,22,-3],[-0x52d3339c7c8f9,0xf5a24b00f72,-0x1e6489085a1,-15263283409,238852583,-419264801,33876181,1125040,-1249661,99119,-5651,237,-8],[9362577304,-895929329,-462399627,57163365,-3358487,158295,-5934,169,5,-1],[154299,-27947,7390,-766,54,-3]],2^40*pk2 290 77 [[0x1c5609066e57e44dc4c,-0xfc2d02bfe8753065d,0x8d964c93f7e67324,-0x49315600be6f31c,0x1d86e18ad63e63,-0x9d747cf6bbb4,0xf5b685532c,102691839803,60999286703,-4294911852,223385684,-9811844,359441,-11334,282,-4],[-0x3f79bb52518cfe,0x51bdf71a766d2,-0x4b3b4e3de548,0x32255d8d22b,-128359576442,3462953609,-73685161,1494163,-327557,34512,-2488,136,-6],[43222653983,-5660905059,130468243,7741189,-1029679,72981,-3837,163,-4],[690,-924,1447,-212,19,-1]],2^41*pk2 290 77 [[0x3e849d03f9787d2916,-0x423709f72436ade42,0x35323da83aab9b73,-0x248b7fc55f5a11d,0x150d2261e09efa,-0xa7d6cb33250e,0x422833c608b,-68658181245,16852853221,-1605404338,107168411,-5827990,266593,-10586,361,-10],[-0x10aac78d6cfd5f,0x1d871c066e4e2,-0x222ac61bbd17,0x1dc1a623f64,-94326335085,3610038220,-116972065,3269362,-186747,17136,-1396,91,-5],[15708419000,-2497558622,152309696,-4971518,-14666,16299,-1426,85,-3],[-20217,3898,61,-55,7,-1]],361224058,0x8e802ea6cc4,0xabf9738d81c⟩,⟨⟨-1024,0,0⟩,⟨0,-1024,-203⟩,⟨0,-203,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x123e02fd0145a9fa59941,-0x6eaf50e0e21ed24a,-0xaaef1e5cdc57c05,-0xc7bea7aa30b19e,-0xb5bd5c0c6aa87,-0xb52504f12676,-0x4abf045283de,0xf29dc04af92,0x23238eee5872,-0x27687f12abd,97774375798,-3198804582,81592849,-1688316,9354,1004,255,-57,-19,-5,-5],[-0x627340521d057db,0x12213bba9654af,-0x24499ca9f49c7,-0x472a7260340,57038231931,-128626600187,9943281933,414582109,-219920383,17045106,-946856,39223,-1406,16,50,19,-12,-8,-1],[0x1bf6a17b8f3,-251065759969,-143499054098,17393759086,-1023192013,47570062,-1754802,51298,-494,-97,3,1,-7],[56284085,-9687910,1677909,-154895,10456,-583,12,11,-3],[-821,150,-23,3]],469029363140509875184685458438155062313147898699782892180996096,0x1eb155e3fc309be22ddeb25d751dad5dc844f8⟩
set_option maxRecDepth 100000 in
def dtD_17 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[70762949062,5695332612,276420203,14270532,842115,51220,3120,240,85]],⟨⟨-1024,0,0⟩,⟨0,-1024,-213⟩,⟨0,-213,1024⟩⟩,9438896,603933*2^23,168841*2^25,92,4,9⟩,.no),
(⟨pk2 290 77 [[62975522687,4803673509,208018440,9347455,494171,27149,1612,81,-8]],⟨⟨-1024,0,0⟩,⟨0,-1024,-211⟩,⟨0,-211,1024⟩⟩,40339840,322459*2^24,389869*2^24,81,4,8⟩,.no),
(⟨pk2 290 77 [[47913679360,3498973065,137425941,5443569,262334,13281,743,13,-5,13,1],[1669363,150483,13134,1149,100,9,1],[5,1]],⟨⟨0,0,-1024⟩,⟨209,-1024,0⟩,⟨-1024,-209,0⟩⟩,221539*2^25,172225*2^25,147191552,5,3,63⟩,.t 14 15 114),
(⟨pk2 290 77 [[59040415486,4121035008,144374963,4745931,190220,7493,268,20,22]],⟨⟨-1024,0,0⟩,⟨0,-1024,-203⟩,⟨0,-203,1024⟩⟩,67979776,273553*2^25,619725*2^24,106,4,8⟩,.no)]
set_option maxRecDepth 100000 in
def sD_19 : SU := ⟨⟨⟨2^33*pk2 290 77 [[0x25056044a5be90e68,-0x5e9beb430def5,-0x85e48b15ad04,-0x8ec7ab635e5,-494092650677,-21814601659,-62345543,-292264378,364233359,-46258557,2622192,-99249,2788,-50],[-0x2d367b9331172,0x9f0f7019280,-0xf4668f9ba4,-3405571570,-727344200,-80511298,3182863,205848,-34069,2763,-158,7],[9717838531,-402207422,-42170844,7053693,-402416,21257,-791,20],[-66526,2270,1585,-209,15,-1]],2^41*pk2 290 77 [[0xf3cf5c1fd1d940b3cd,-0x7e1ad56df0bc08997,0x4adcf737a222e5b6,-0x24f6f8c28abb2c8,0xf73eb44f08f3a,-0x4d9d8ae3d23c,669610526543,41426877369,-2116263556,17330862,2689488,-217444,10596,-387,10],[-0x24710551e8ff98,0x2c259f3bd0391,-0x28cd40c7fa9f,0x1a825a82e4c,-68524590013,1777119065,-39117423,841125,-37937,2896,-195,11],[26140650213,-3243221612,70774931,4085529,-551930,39136,-2047,86,-2],[-5873,327,794,-118,11,-1]],2^41*pk2 290 77 [[0x47ced022c0451720df,-0x468a403fb8931a7e4,0x39a32e0a3f63a109,-0x26c2e8f887127fa,0x16609bb88b8b6c,-0xaf9ddad763f9,0x45a88c25449,-77686120712,-87552186,43766196,-407434,-108414,9648,-524,22,-1],[-0x1463fcc11ea4f1,0x21ce7967c4f89,-0x26b97c3de30a,0x2102a1be3a5,-104128237365,3911204215,-126305300,3547300,-96168,3406,-183,11,-1],[20297942772,-3037655230,178208639,-5820705,-9264,18073,-1579,93,-4],[-31273,5623,37,-63,8,-1]],0x10467b9488ea,0xbd9ff726793,93149987867⟩,⟨⟨0,-1,-1024⟩,⟨181,-1024,1⟩,⟨-1024,-181,0⟩⟩⟩,2^128*pk2 290 77 [[-0xd688da4a7d57c5a229f3,-0x395be0087fd57008,-0x5131832d3ea203b,-0x569d3ef56ee2d9,-0x45d5dedf1222c,-0x3163a39c3a92,-163977088454,-726253911580,904449647889,-114841446528,6510128366,-246407206,6919590,-124401,-628,120,-38,-37,-20,-5,-5],[-0x1b694ae958acfaad,0x60290819de3e34,-0x94802cd659804,-0x81cc1b30fa7,-0x1aa983a60a5,-201332071717,7868466027,495447656,-67592891,4470056,-218395,8713,-241,-37,50,19,-12,-8,-1],[0x535b3e2bac9,-493464793591,-156817666302,18015317644,-1063006388,49280851,-1810978,52355,-813,-43,1,1,-7],[55863691,-9728682,1797771,-165089,11129,-598,8,11,-3],[-821,150,-23,3]],344746001612419411555085070388243208954984898639822127988998144,0x302761873a5eb2da346d5fd4bb6273eb4c4248⟩
set_option maxRecDepth 100000 in
def dtD_18 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[56548711442,3778460922,118536626,3255773,113981,3839,147,0,-6]],⟨⟨0,0,-1024⟩,⟨203,-1024,0⟩,⟨-1024,-203,0⟩⟩,704423*2^24,583691*2^24,361457664,8,4,92⟩,.no),
(⟨pk2 290 77 [[49482870842,3178817974,89706345,2020820,61312,1719,119,0,-29]],⟨⟨-1024,0,0⟩,⟨0,-1024,-197⟩,⟨0,-197,1024⟩⟩,1539915776,626841*2^24,803401*2^24,77,4,6⟩,.no),
(⟨pk2 290 77 [[43391442095,2694645412,69021560,1254495,32849,730,-22,1,18]],⟨⟨-1024,0,0⟩,⟨0,-1024,-190⟩,⟨0,-190,1024⟩⟩,158113*2^15,674261*2^24,888529*2^24,67,4,6⟩,.no),
(⟨pk2 290 77 [[36935359499,2228437739,52302068,750562,16646,271,16,0,-4]],⟨⟨0,-1,-1024⟩,⟨181,-1024,1⟩,⟨-1024,-181,0⟩⟩,492095*2^25,181879*2^26,818235*2^15,5,4,79⟩,.no)]
set_option maxRecDepth 100000 in
def sD_20 : SU := ⟨⟨⟨2^35*pk2 290 77 [[0x7624f8ad7a566a75c,-0x94cce98771cf9,-0x9b8477d5b4b1,-0x75e243942d8,-213200600780,3207274193,1207288928,-3862272702,1427517850,-161870357,8772941,-329011,9129,-161,-1],[-0x34e371e1fb1b7,0x1a03e5060893,-828969513720,23752148453,114350837,-527025025,18389321,439212,-93741,7200,-390,17],[5540129857,-831236733,-229715495,23847870,-1428499,69442,-2694,75,-1],[66140,-8603,3764,-425,31,-2]],2^41*pk2 290 77 [[0x10060697cb8e3809d8a,-0x7ec3ac0799035f314,0x4d51bf6d7f1b6c2a,-0x25a5de3dcc64ad1,0xfbcde7f1f308d,-0x4eb568886d00,655548905602,41009436371,-2017766655,8139657,3160736,-238542,11339,-408,10],[-0x20b663b0a7e061,0x2d1396c1cb42b,-0x273053bee473,0x1b1b140796c,-66221966726,1621915636,-31286460,517438,-27589,2661,-194,11],[23304240428,-3162863504,47979476,5185542,-624452,42751,-2236,94,-2],[8107,-1180,836,-121,11,-1]],2^42*pk2 290 77 [[0x2786ccbaea1fb3d330,-0x2507f4e2b1d7cc9d1,0x1e751cd886dc7b46,-0x144a5eeaec2473b,0xbaa2468cc1860,-0x5b094e0f9ab5,0x23cf8fcc762,-39723723138,-15894345,17965261,97953,-71892,5644,-293,12],[-0x992186863d028,0x113d9e07977cc,-0x134aab8b774e,0x10d19f280c3,-52305601556,1922989437,-59987052,1589750,-40368,1472,-89,6],[9087069280,-1480525802,78363534,-2117119,-60933,12338,-970,55,-2],[-8422,1920,95,-38,5,-1]],293674002039,0x13ae5514693a,0x1a75f2c1ad4c⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x9d5fbd09c3be30883d5e,-0x1c44cf172d7c598f,-0x1d8c995ccc7ce71,-0x166786f2e31022,-0x9712b458cc8f,0x2427f866122,939102733377,-0x2bbc0953735,0x1029ec5be51,-125941656469,6825454035,-255985281,7101483,-125049,-831,141,-37,-37,-20,-5,-5],[-0xa0c31c47beb3496,0x4f071018a35b02,-0x24b1e46d2c05a,0x10c8ee222211,88716008197,-410065760324,14307846808,320855369,-64720751,4490082,-222968,8979,-199,-36,50,19,-12,-8,-1],[0x1ac02b28ae9,-494798402883,-185503649947,18814750598,-1116717947,51319007,-1913539,55466,-840,-43,1,1,-7],[69653556,-10977712,1807599,-168088,11212,-636,2,11,-3],[-798,147,-22,3]],252891227616587061728138889844888037348826108648015709230596096,0x3f763f2d10d55a7185259e62ab5609bcd2a8f8⟩
set_option maxRecDepth 100000 in
def dtD_19 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[27908725411,1645526439,35889393,401678,7389,64,1],[1037903,45979,1778,77,3],[1]],⟨⟨-1024,-2,0⟩,⟨1,-1024,-172⟩,⟨0,-172,1024⟩⟩,406275*2^18,49185*2^28,537419*2^25,53,3,4⟩,.t 9 23 114),
(⟨pk2 290 77 [[33138394035,1909052842,38354513,278687,2171,-124,-4,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,605547*2^15,1017335*2^24,160415*2^27,60,5,7⟩,.no),
(⟨pk2 290 77 [[32317236051,1820212312,33758899,129384,-1171,-170,-1,1,-1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,779141*2^16,275173*2^26,716451*2^25,58,5,6⟩,.no),
(⟨pk2 290 77 [[29509740703,1627759178,27922664,13155,-3085,-163,-5,-3,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,485645*2^18,37215*2^29,196865*2^27,53,5,6⟩,.no)]
set_option maxRecDepth 100000 in
def sD_21 : SU := ⟨⟨⟨2^38*pk2 290 77 [[0x76ae008e8c211b341,-0x303a632e9bba3,-0x310e9430aba1,-0x117e30791a8,15378470140,-55797747867,-90163259367,31792843338,56581356353,-3042612737,120630538,-3725738,97867,-1949,-21,17,11,-1],[-0x1a0f9a89c81f6,0xfaf105ddf3c,-410208570959,11288726238,824240219,-581716042,19019674,210398,-439536,38582,-2090,90,-3],[858712114,-587767601,-260052251,25238109,-1490118,69982,-2665,77,1,-1],[101203,-13706,3205,-338,24,-1]],2^42*pk2 290 77 [[0x84ebc0479d0471eb75,-0x3ff0b00fab26e56e2,0x278a172d5bf506e7,-0x132702951a4bbb4,0x7f9116320aec1,-0x27d815e58095,298350560780,31106219208,13292570764,-924244382,51511074,-2254332,83935,-2634,68,-2,-1],[-0xfd5555808a98c,0x16b82d292a39f,-0x13aed5666a04,934846432613,-33194289972,832139875,-15549413,175325,-50079,6804,-523,30,-1],[11104293959,-1516212229,33879700,1853473,-276968,19928,-1075,46,-1],[1709,-368,304,-49,5,-1]],2^42*pk2 290 77 [[0x2a91798eba898f2a12,-0x2697cd75c203ae147,0x1fcf6741fd1ebbac,-0x1512a3451fd7431,0xc0f94689ab0c2,-0x5dc1ca47f229,0x245f03150f1,-32381303933,10435990773,-895826421,59471905,-3145011,141695,-5516,185,-5],[-0x99d7932d66c19,0x11b2646f98c2d,-0x13c21e60080c,0x1133a1477dc,-53338264905,1949003752,-60194518,1539375,-90728,9107,-748,49,-2],[8840380046,-1471054970,75146388,-1712931,-94081,14405,-1079,60,-2],[-5521,1440,140,-43,5,-1]],0x218e8110580,0x1c51cbb0cf7c,0x23bc280b685a⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x6e998e1587b4aaa3b8f3,-0x91ef60032686681,-0x94734e52c8e67e,-0x34f27bc92f702,0xad2655b5d5f,-0x274fbd87d62e,-0x3f85e4579d6c,0x16660c00e4c6,0x27dd085856dd,-0x224b31fcbd3,93448066539,-2886099590,75792300,-1475086,8740,1096,143,-51,-19,-5,-5],[-0x4edbd810dbad53e,0x2f735295d48be6,-0x1210e75d9d100,0x7f412c079bc,638575266705,-450761966877,14502381890,254091908,-196926557,16545714,-879083,37435,-1172,-10,49,19,-12,-8,-1],[70196879560,-410551714060,-203355740274,19618364702,-1153705648,52645460,-1957064,56771,-444,-91,2,1,-7],[79295567,-12076289,1857749,-171732,11433,-670,-3,11,-3],[-794,146,-22,3]],177727429080509521487510568697677672244983280727139077190582272,0x4f8724641d2df61e7fee5074dee2c4b70cb228⟩
set_option maxRecDepth 100000 in
def dtD_20 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[25753895333,1395089803,22284993,-58413,-3785,-158,2,6,-2]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,8753*2^25,322457*2^26,216769*2^27,46,5,5⟩,.no),
(⟨pk2 290 77 [[20150356641,1075890646,16194798,-84621,-3436,-101,-5,-5,2],[460404,10086,4,-4]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,72315*2^23,697779*2^25,938129*2^25,35,5,4⟩,.t 6 27 114),
(⟨pk2 290 77 [[24492956393,1289620572,18250034,-148095,-4746,-144,-35,8,16]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,523847*2^20,188739*2^27,499569*2^26,47,6,5⟩,.no),
(⟨pk2 290 77 [[22642324361,1177359454,15765935,-167011,-4598,-110,4,1,2]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,68647*2^24,103723*2^28,540503*2^26,44,7,5⟩,.no)]
set_option maxRecDepth 100000 in
def sD_22 : SU := ⟨⟨⟨2^41*pk2 290 77 [[0x4819b972acacda6fe,0x18b14978f0091f,0x92786de462be,0x4b491e94d2f,-21974584087,-54173751012,86522364649,27879091390,-36059756793,1772759581,-66306703,1956673,-50150,1027,-42,-11,8,-1],[-0x94e627d52914,0x5e2966d622d,-150031803434,5297360678,608871505,-365615565,10903785,156724,134356,-12865,704,-31,1],[-355002937,-293056682,-164692340,15723695,-922383,42665,-1605,46,-1],[66263,-9365,1784,-180,12,-1]],2^43*pk2 290 77 [[0x4362911a883a09a3e2,-0x208002d84cb788733,0x1408c4ec5c36411c,-0x9b1996947bfc02,0x407b64a6a3ba7,-0x140fd54db7c0,157995808149,10285299524,-344454902,283575859,-17552909,827661,-32069,1029,-18,4,-3],[-0x7d1bacd9418bc,0xb686b8bb6d56,-0x9e84549221f,470172283731,-16859634102,498686776,-8619683,10692,-748,-858,101,-7,1],[5634962292,-684789451,56036582,-1835105,3655,3867,-323,18,-1],[-13951,1694,-155,3,1]],2^43*pk2 290 77 [[0x165d5c17f8056a1c1d,-0x13f91814bb7ccd9a1,0x1069dd122df98b75,-0xad70ba9a3c5fce,0x62f5dc5171958,-0x2fea292818e1,0x12cc0550f9b,-16487300590,-5223296871,518875875,-32532971,1639749,-70876,2659,-85,3],[-0x4e3e5e8dfd66e,0x90ed691b3f46,-0xa1b0a7673e4,603756240695,-27213942159,999752692,-30499783,766531,9450,-3478,314,-20,1],[4452025973,-732410041,42077801,-1030978,-43643,7318,-557,31,-1],[-4005,828,53,-20,3]],0xb1ac9a7b7b2,0x2efa73e8e3b0,0x2e13f4e437b2⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x4b1ce6fa9ac8d5f82516,0x7afcfb49b83ff106,0x2d838c022b3ae21,0x17601bf7f391e0,-0x1a2a2c0dba53,-0x3ed5684eb707,0x6457e5e5c7c3,0x205292b6dac7,-0x29d216f4cab0,0x20f2bbe07b9,-84648874395,2500550916,-64178223,1249364,-10390,-520,-21,-58,-18,-5,-5],[-0x2e5a2660bda2e75,0x1d5fdda262525f,-0xae3ff0cf60b6,0x627b1f0029f,775596267250,-466389489965,14162902263,260789212,78169800,-8315977,468409,-20748,959,-74,50,19,-12,-8,-1],[-658224657018,-357349169521,-210663839412,20095571555,-1176535101,53506675,-1984374,57417,-1106,3,-4,1,-7],[83329225,-12616898,1888658,-173924,11605,-757,-9,11,-3],[-797,146,-22,3]],120704937421286898462846124635221596186719787787004850024218624,0x61c997423ba0496f98c4bfb8da53db2ebbb948⟩
set_option maxRecDepth 100000 in
def dtD_21 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[21087841852,1086188991,13942875,-174080,-4355,-89,63,0,-33]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,549869*2^22,463995*2^26,585489*2^26,40,8,5⟩,.no),
(⟨pk2 290 77 [[18671580072,956213696,11978189,-162033,-3776,-65,-34,-8,15],[265219,3475,-109,-3]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,258207*2^24,526337*2^26,158367*2^28,35,9,4⟩,.t 4 30 114),
(⟨pk2 290 77 [[14114079036,723393672,9125591,-118315,-2726,-70,-47,10,23]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,610855*2^23,606495*2^26,84333*2^29,28,7,3⟩,.no),
(⟨pk2 290 77 [[13562654810,696463421,8910031,-108316,-2647,-75,90,6,-41]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,474737*2^24,677193*2^26,44207*2^30,27,8,4⟩,.no)]
set_option maxRecDepth 100000 in
def sD_23 : SU := ⟨⟨⟨2^43*pk2 290 77 [[0x396f204621195663c,0x122359fa71f10c,0x8110e0f7edcb,0x3c6fbec2476,116080687097,-38387517773,-142389950351,32562992728,86349578960,-4840496620,182087601,-5586144,146125,-2935,-140,51,48,-6],[-0x144f22ee91dc0,0xd3997929b36,-334808689155,10472246747,349285020,-282344751,10950551,-107009,-736506,72039,-3968,173,-5],[1135296583,-334262332,-120358880,12389597,-734550,35039,-1371,41,3,-1],[46131,-6050,1719,-199,14,-1]],2^44*pk2 290 77 [[0x20f2fa4ab821806a28,-0x10d3da0d353ecff51,0xa053e2de233286a,-0x4e2f689234d45f,0x208b552604b40,-0xa0933ba207e,140975337199,-6047237385,-37858899791,816492088,-17738350,9299,19051,-1090,150,-30,-32,3],[-0x3826665b7ae7e,0x5a5c54761104,-0x4fdd031c456,236133949096,-8766374036,365823462,-6348680,-2888,334246,-24258,1068,-40,1],[2444741393,-219556926,81704534,-4906389,211245,-7741,198,-1,-2],[-26549,2915,-763,73,-4]],2^43*pk2 290 77 [[0x16e43e04453f26b1e2,-0x14a4557cbebf6a5f6,0x10bf304471c39134,-0xb118ab4bd23249,0x64d6e9b7d87dc,-0x30a9acbb2702,0x12bca51b77b,-15910023842,4609199682,-1351655498,92590677,-5047926,230161,-8973,333,-16,-9,1],[-0x50ce351e0d951,0x97365163bfa5,-0xa7e1f513e30,624241227371,-28137802131,1059267571,-31109194,740261,-12720,7683,-901,66,-4],[4673917575,-741309817,60713854,-2062553,3751,5349,-498,30,-1],[-10524,1501,-137,-3,2]],0x35bdbeea5189,0x62a96f87aba8,0x3d4682dab05d⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x311a2c17a2f42461f11f,0x716967a36a920170,0x325e39c743f580f,0x178e54b66e8e66,0xa84e4a73ad1b,-0x37e93d0bedd2,-0xcf4a32c31aa5,0x2f6bfcaa65d6,0x7db4b660126c,-0x70e80e14c6e,291764350330,-8956427896,233994587,-4509444,55380,-2272,-7754,97,-19,-5,-5],[-0x7efc8d5680368a8,0x52d923254d3238,-0x1e7f0c24b4ceb,0xf453cb24359,558491097603,-452363344769,16345709427,159427296,-445771794,43430697,-2384043,102046,-3491,124,47,19,-12,-8,-1],[274385338400,-409365157313,-198079548198,20056377824,-1178910211,53670220,-2004230,58498,82,-115,39,-2,-7],[78095828,-12298918,1796500,-169758,11596,-722,-7,11,-3],[-797,146,-22,3]],78907313206841221950968593681116221015035182859035145482010624,0x7b94d2a9c84f5c91f4cd30ee1094b3d3110948⟩
set_option maxRecDepth 100000 in
def dtD_22 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[13461529577,695329902,9202442,-95665,-2446,-36,-4,-15]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,727813*2^24,384855*2^27,754951*2^26,27,10,4⟩,.no),
(⟨pk2 290 77 [[12808151520,668715862,9367150,-71016,-2040,-15,-83,-25,34]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,556779*2^25,901013*2^26,804049*2^26,26,11,4⟩,.no),
(⟨pk2 290 77 [[12396399732,657956952,9989780,-37261,-1622,-100,-2,21,12]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,838553*2^25,33483*2^31,214085*2^28,25,13,5⟩,.no),
(⟨pk2 290 77 [[10933051937,593210272,9946923,8474,-661,-84,-52,19,30]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,155397*2^28,328727*2^28,231627*2^28,22,13,5⟩,.no)]
set_option maxRecDepth 100000 in
def sD_24 : SU := ⟨⟨⟨2^44*pk2 290 77 [[0x3f5009e3c0c08fde9,-0x16caf3e69f13da5b,0xba54cc00ccfe8c,-0x5b0c4e7f78b9e,0x31a73459ee4e,-0x1af2838735a,130105057246,3215012047,-26425287885,2142677618,-109093742,4589750,-172283,5938,-209,6,3,-1],[-0x8750fe41e834,0xbfb28e5b304,-742742252361,34624052588,-782348334,-246145705,15709759,-230156,111263,-14237,1101,-66,3],[1057826398,-329265835,-108790139,15159159,-1130781,64672,-3092,126,-5],[43016,-7648,1572,-188,16,-1]],2^45*pk2 290 77 [[0xf629ffe5c4574f604,-0x830bacfd69e4f8ca,0x4d432b82bef6638,-0x25c6b2400e50f9,0xf64d31d27d75,-0x48623a009be,-18182286891,-359498672,14422195726,-776311854,36721361,-1499913,56689,-2008,81,-1,-3],[-0x1deb1a920c9cb,0x29e2c7a745a5,-0x24a74044295,108342663265,-4172842470,266120860,-7698545,2368,-40694,5268,-399,24,-1],[927849126,-15642983,78570153,-7363815,466949,-24351,1098,-43,2],[-27933,4342,-722,77,-6]],2^43*pk2 290 77 [[0x16cb929f96c75f5daf,-0x153756c504287c7f5,0x11259a8f99290547,-0xb61e548fe8d2d5,0x67ecb196092c9,-0x325c3a0eca57,0x1381df812af,-22956373882,3736624333,141533636,-14628767,929615,-44581,1753,-47,2,-1],[-0x515394ebdd324,0x95d196240c92,-0xa88486ebf1c,631171216514,-28702960881,1141891468,-34385265,789661,-11588,-766,115,-9,1],[4585230002,-695562214,86955311,-4805546,186230,-4327,-42,11],[-20694,3296,-315,18]],0x81ad78ee527c,0xbf9c6049e7bf,0x54115f0635b3⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x1f5b8433771d00fb9f73,-0x8148919c825bd77063,0x2ac8db37eeb903822,-0xe15015e1ef3ba1d,0x6f5d9f03655fb1,-0x3304f69ad15cc,0x70610464a8b9,0x85ce9a2a0c8,-0x22d53f40243f,0x20b257d21ef,-80258621350,2400920419,-60460370,1111365,3000,391,-1811,20,34,-5,-5],[-0x2ff87f82328085a,0x32b04877366db7,-0x223bfdb9f4644,0x13c42efa2040,260373436831,-396543665992,15376528084,254960714,70139609,-7143079,410787,-18268,1043,-142,53,18,-12,-8,-1],[0x1325f335435,-414472786370,-171241735720,18686081444,-1117864848,51453485,-1911699,55116,-970,-133,-35,5,-7],[65294270,-10750951,1737050,-161327,11037,-721,-6,11,-3],[-833,150,-22,3]],51218282804069340834088934876054388860735386136165072376954880,0xa19da10d6d2d05ba622dd8449612a78448cd18⟩
set_option maxRecDepth 100000 in
def dtD_23 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[8317679406,462337028,8568906,45832,312,-6,95,-16,-58],[264515,4093,-70,-3],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,880687*2^26,808365*2^27,501991*2^27,17,10,4⟩,.t 2 33 114),
(⟨pk2 290 77 [[9475368553,190596278,-1637317,-39073,2525,-23,57,-8,-32]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,824679*2^26,946261*2^27,267319*2^28,20,10,5⟩,.no),
(⟨pk2 290 77 [[9268115759,197507224,-1247217,-35686,2492,-61,-58,23,38]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,565015*2^27,34615*2^32,578447*2^27,20,10,5⟩,.no),
(⟨pk2 290 77 [[9458460554,215130188,-895267,-30967,2465,-7,50,-8,-24]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,96777*2^30,162079*2^30,312923*2^28,20,12,6⟩,.no)]
set_option maxRecDepth 100000 in
def sD_25 : SU := ⟨⟨⟨2^46*pk2 290 77 [[0x20482a203739869e5,-0x18a00afe809d0b56,0x100d9601d306a70,-0x8ebdf384b286f,0x4989d0bdfd17,-0x244cc10a8ac,116695371982,42817229352,-16131403663,1600339160,-98826185,4826183,-199587,7217,-233,6,1],[-0x91044c10fe06,0xfb74287207d,-0x10b977a397f,59504706002,-2373025815,-13582467,6325076,-567347,118002,-14527,1198,-76,4],[871193648,-203625460,-27592927,6139300,-576157,38903,-2130,99,-4],[12929,-2675,661,-95,9,-1]],2^47*pk2 290 77 [[0x331df01ef340bc3b9,-0x19e2cea4bb7e4af0,0xe8c8b4ab5fea66,-0x6da43f158800d,0x26bd43c355d7,-446970623626,-50211868726,-31905741819,10390880311,-771822979,42747937,-1964424,78806,-2843,85,5,-2],[-0x3fa7a97b65b1,0x4d3ea58e278,-230649823833,6912720292,-247650999,69945624,-3746331,252526,-62914,7275,-563,34,-2],[-103857555,68254241,28349701,-3755121,293384,-17918,918,-41,2],[-10924,1868,-397,51,-5]],2^46*pk2 290 77 [[0x2b6024d7c608286b6,-0x2a401c08eb468564,0x22344f17abc77ea,-0x16e23e1bdcb237,0xd0cb525fd3b1,-0x6504c100031,159652652250,-11630715456,2529375451,-133383285,6359414,-256275,9441,-344,8,4,-1],[-0x994086b3051a,0x11f9f2205254,-0x147315dc791,77169854973,-3554715506,155004929,-5111951,163653,-16881,1635,-118,7],[495851348,-67410357,15794511,-1339650,83259,-4294,191,-8],[-4488,741,-124,14,-1]],0x199af37cede2c,0x3a88a904dabed,0x142db29a671a3⟩,⟨⟨-139,795,-1024⟩,⟨-283,-1024,-736⟩,⟨-1024,175,343⟩⟩⟩,2^128*pk2 290 77 [[-0xf5c5783109b90f05857,-0x111f0c850af9b04f293,0x4a1907e27e54032f6,-0x1027a4e146fa6cf8,0x489788bad4a887,-0x1a8796e13e442,0x7600a77a0896,0x798f991c9a09,-0x2458f6cd9fb3,0x22ff39715d6,-80506096368,2258459415,-46669395,198466,-19597,43319,-7892,377,26,-5,-5],[-0x64d3a0b4ea4577f,0x61eaddcb345992,-0x3d37d6bc45b82,0x1ede6406ec92,-201830305034,-277205741996,13089482125,-176755330,61069287,-4039618,144857,-2910,794,-180,53,18,-12,-8,-1],[0x15f3150adb2,-343533763120,-113604781962,13947903363,-843054608,38319234,-1369084,35979,353,30,-53,6,-7],[44672782,-7979708,1174800,-100838,6450,-645,-5,11,-3],[-833,150,-22,3]],26432900114725280962593158020295242293142153124145012378959872,0x1954089e921d2a2d669fb82c2ec5b0ec04d25c8⟩
set_option maxRecDepth 100000 in
def dtD_24 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[9709700319,238707051,-524843,-20496,2548,-26,-112,9,54]],⟨⟨-21,939,-1024⟩,⟨-298,-1024,-865⟩,⟨-1024,278,273⟩⟩,268973*2^29,713207*2^28,360273*2^29,14,32,3⟩,.no),
(⟨pk2 290 77 [[10050687888,271724548,-131276,-735,2453,-15,-37,16,21]],⟨⟨-48,903,-1024⟩,⟨-304,-1024,-828⟩,⟨-1024,261,294⟩⟩,710227*2^28,305531*2^30,798253*2^28,15,25,4⟩,.no),
(⟨pk2 290 77 [[10475182058,317763188,369190,30156,2664,139,17,-58,-14]],⟨⟨-87,857,-1024⟩,⟨-300,-1024,-787⟩,⟨-1024,227,317⟩⟩,246427*2^30,946893*2^29,918085*2^28,14,22,7⟩,.no),
(⟨pk2 290 77 [[10863072165,376325363,1227465,68996,3688,-192,170,122,-64]],⟨⟨-139,795,-1024⟩,⟨-283,-1024,-736⟩,⟨-1024,175,343⟩⟩,21989*2^34,710017*2^30,142901*2^31,11,19,9⟩,.no)]
set_option maxRecDepth 100000 in
def sD_26 : SU := ⟨⟨⟨2^48*pk2 290 77 [[0xc3bb55b934ae5d23,-0xc5ed23f4fd7fa24,0x7fff851864af2f,-0x43d8f6f53c66f,0x1b5bea05d14b,-663397798349,-3249955893,669745887,6690328829,-1303464740,102037114,-5646517,250404,-8851,334,-4,-15,2],[-0x3d1bf886d7eb,0x7287126407e,-526319512314,26539643103,-1053107157,20654704,1283703,-107385,-10307,4399,-502,37,-2],[259734819,-51500942,-217050,986905,-121393,9196,-536,25,-1],[1435,-500,86,-12,1]],2^49*pk2 290 77 [[0x8cf808062415b9dd,-0x4050a7e66cab145,0x21fb3a22845a66,-0x1227e7a415d04,0x776a1db37eb,-23818286222,26270337130,2124711981,-10429099405,970369428,-56431380,2655990,-104533,3465,-113,1,3],[0x5c7199bfd76,-821171429265,64127640766,-3442481864,104409069,14766972,-1354119,28972,45787,-6349,494,-29,1],[-109563944,28772216,6580801,-1060743,87070,-5379,273,-11],[-2800,545,-102,12,-1]],2^48*pk2 290 77 [[0x983f1d4d08c92bcd,-0xa34da6266096053,0x8431be3411e4ed,-0x5ae7376e1c0d6,0x342aee95eb40,-0x18c7053ae5b,54742961380,403852771,-4307012993,312945999,-16293372,698044,-24776,775,-15,0,-1],[-0x1e8526134e8f,0x3e0318ee40e,-314689526600,17819789381,-849314536,40812932,-1572324,32904,23908,-3161,242,-14,1],[79523246,-9098995,4811139,-504951,34747,-1918,89,-4],[-1480,257,-48,6]],0x53033adb6f084,0xb21fcc88614ec,0x57f1117175d6d⟩,⟨⟨-1024,529,347⟩,⟨-539,-1024,154⟩,⟨428,-25,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x60660b00dad6f470a49,-0x16b24c11414201a88c1,0x333c6034af8e12ebf,-0xac899dbce2baec1,-0x63436aa8f339b0,-0x13e6729730f92,-0x6f918339df40,-0xf2595fb001,0x2ded2cee8ad3,-0x6035ab089ff,220141731658,-7362124663,186948688,-785280,588209,48975,-121434,10475,-581,24,-6],[-0x701ea2d8bcdf022,0x60c074631f69ac,-0x35adac63d6a30,0x18fb48fd18b2,-384340768917,-100984262354,9749865994,-38123777,126805561,-17341450,1391532,-76872,1859,33,9,19,-12,-8,-1],[749177489307,-133933871760,-31278795404,7157494199,-463626241,21849051,-808342,21477,-3464,938,165,-27,-4],[16266936,-4215170,346497,-14983,-196,-808,22,12,-3],[-833,150,-22,3]],11981707102097297775122016616210316991982141423323795188350976,0x4dd42ed484a1089081d5be611e0d57d78badcd0⟩
set_option maxRecDepth 100000 in
def dtD_25 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[10833455651,431434588,2754838,106974,6313,334,-270,-159,106]],⟨⟨-139,795,-1024⟩,⟨-283,-1024,-736⟩,⟨-1024,175,343⟩⟩,839045*2^29,959031*2^30,330611*2^30,12,16,12⟩,.no),
(⟨pk2 290 77 [[10849990989,494124254,5259016,152709,8466,-132,530,70,-229]],⟨⟨-1024,644,272⟩,⟨-630,-1024,209⟩,⟨401,38,1024⟩⟩,1030347*2^29,702535*2^31,358811*2^31,14,14,9⟩,.no),
(⟨pk2 290 77 [[11354576107,585827055,9141333,215710,10225,-96,-154,-13,63]],⟨⟨-1024,644,272⟩,⟨-630,-1024,209⟩,⟨401,38,1024⟩⟩,80283*2^33,437921*2^32,413453*2^31,16,13,10⟩,.no),
(⟨pk2 290 77 [[12074200296,696297310,13869404,213050,-4,-1063,-563,-43,183]],⟨⟨-1024,529,347⟩,⟨-539,-1024,154⟩,⟨428,-25,1024⟩⟩,502419*2^31,296715*2^33,292693*2^32,19,13,13⟩,.no)]
set_option maxRecDepth 100000 in
def sD_27 : SU := ⟨⟨⟨2^51*pk2 290 77 [[0x168d922e1e70be61,-0x1fc9a1fd1520dc3,0x1bf3a736bfc032,-0xf010c50b9953,0x1faf30884f3,279332783554,378507173,-625509014,-2388568064,173877416,-1288748,-752052,69725,-2783,-9,8,-4,1],[-0x4318e6f1efe,645733154193,-58207388827,3761974723,-168518347,5251341,-43429,-12938,23015,-3600,324,-20,1],[-2017700,1289646,803179,-101335,4949,57,-27,2],[-230,31,-9,1]],2^51*pk2 290 77 [[0x1270d64353bfedca,-0x273f5c0d719315,0x6f741df5e5d12,-0x555e11753a19,746749948566,198144480052,-4684463855,613327363,-3073273486,301740168,-22384104,1306061,-54638,1070,7,-4,7,-1],[0x3c34a65070d,-383243495590,21809947793,-1145398860,44501625,1118453,-182465,8838,-2031,603,-56,3],[-13555538,2943853,790984,-126213,11976,-865,48,-2],[-387,86,-10,1]],2^51*pk2 290 77 [[0xe16874dea2b5718,-0x11b379be91f9e9a,0x1185dfb769955c,-0xc35c2b5d434e,0x5de05bb8467,-101952852696,4694658655,10049993,-1369579325,120609900,-7053710,300290,-9116,176,-8,0,1],[-0x250ae7109e9,387438098142,-34203468088,2137341087,-103446712,4680272,-179288,3873,5336,-749,64,-4],[5065310,-495606,548890,-67580,5166,-296,13,-1],[-179,35,-6,1]],0x33d0f1aad39f51,0x3550ab9388fce6,0x26484db3e06a94⟩,⟨⟨-1024,-198,541⟩,⟨191,-1024,-118⟩,⟨563,-14,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x7da4b1bbd11c052775b,-0x1fa2985668a6a784507,0x585fe16d6339226e5,0x353c5b8c3c9963d7,-0x3324660859da4f6,-0x1f5c3656b7ea,0x49d79e55deb17,0x1a7ff33614d0,-0x906f917c3b99,-0x254a47f57c4,460444600508,-22081437935,171374084,46151516,-1106273,145057,-361803,37494,-2951,144,-11],[-0x42c6805cccb27f0,0x3781ff1f69b706,-0x36cd8a078bf3b,0x20b1724d9e18,-216309367785,23583135051,4806890317,-571536666,989635882,-89294722,5042028,-267525,5596,700,5,19,-12,-8,-1],[-558223010956,116849830622,55523162433,-1504102257,-117158293,12755320,-526436,6550,-6596,1054,300,-42,-3],[-16157935,1079624,-327745,32951,-1884,-1491,16,13,-3],[-833,150,-22,3]],15832210929596646288280143597065924666016426647025102438268928,0x19e790e0d50951152a64dfce44cfcc35b2063700⟩
set_option maxRecDepth 100000 in
def dtD_26 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[13387196225,838531278,16586317,-294064,-60625,-5233,34,49,-101]],⟨⟨-1024,393,419⟩,⟨-425,-1024,90⟩,⟨457,-71,1024⟩⟩,420035*2^32,410677*2^33,13305*2^37,22,15,17⟩,.no),
(⟨pk2 290 77 [[15333338890,960284309,4337368,-2492736,-185682,-3826,-756,439,777]],⟨⟨-150,-532,-1024⟩,⟨1024,167,-267⟩,⟨245,-1024,489⟩⟩,630723*2^33,752367*2^32,750297*2^32,17,24,24⟩,.no),
(⟨pk2 290 77 [[17425154877,859894954,-40529119,-4440784,93313,28222,1901,-623,-881]],⟨⟨-1024,-198,541⟩,⟨191,-1024,-118⟩,⟨563,-14,1024⟩⟩,391609*2^34,518543*2^34,587417*2^33,26,16,25⟩,.no),
(⟨pk2 290 77 [[20241738653,430271643,-72543772,1058989,353037,-20510,-2210,114,368]],⟨⟨-1024,-198,541⟩,⟨191,-1024,-118⟩,⟨563,-14,1024⟩⟩,294885*2^35,667145*2^34,870837*2^33,23,17,23⟩,.no)]
set_option maxRecDepth 100000 in
def sD_28 : SU := ⟨⟨⟨2^54*pk2 290 77 [[0xc8a921b81a8459,-0xa04138d77f1d2,0x74565c1ecf24,-0x4988a10819c,190812648905,-6464642728,300152197,-107492714,-47626202,3718533,-181995,6750,-219,6],[43920164683,-7273293155,150477150,14417448,-1692053,200949,-9642,231,67],[-533868,118633,50610,-6216,429,-22,1],[-20,4]],2^54*pk2 290 77 [[0x132d673908bf8b8,0xdc28bdea3ed23,-0x953faf4eb79,-0x2a136a07294,100461074997,-1551137559,-2074398,-19181263,-14169663,-295645,30891,-1107,16],[278677144773,-5116762169,-616593559,35976245,-1037433,29891,2526,-348,-77,9],[12778,-39693,18972,-399,-27,3],[-7,1]],2^54*pk2 290 77 [[0xd688a68c09f03b,-0xd86d5897d99b8,0xe4f21b3d58f1,-0xaa86119114e,449343568670,-14855996679,473118460,-63387645,-24953462,1976690,-117379,5562,-224,8],[-113169400592,19446459227,-1756566177,109019526,-5611442,300480,-12420,496,54,-9,1],[295967,-27239,34247,-3826,283,-17,1],[-12,2]],0x159d4cf98192fb8,0x21bcdd1128062b1,0x1b3f0f17488c45b⟩,⟨⟨-246,-1024,-482⟩,⟨238,-525,1024⟩,⟨-1024,124,354⟩⟩⟩,2^128*pk2 290 77 [[-0x2494f353ea4f3bf75485,-0x11ecdc3478825ce2191,0x5dae165c83d02ea4c,-0x1a4c07270cd83aed,0xa53a3f57a15c28,-0xec38d64b1f17,0x9f18fcbb637f,-0xa4c0be61b47f,-0x5a2fbdf67594,0x23dc45512b7,-11018577119,-1696290736,62522874,-1058249,-43263,-2542,25456,-2716,-9734,365,-5,-1],[0x124d17055954e7b,-0x21e020ec413d7a,-0x159ce2881f916,0x21b16d8c7afa,-0x173be12e407,221138745599,-370311001,-190697723,200077662,-4942403,-339229,-15422,-826,555,-58,20,-10,-8,-1],[-0xf0b9a97037,180035173956,105726816945,-6924475871,245277514,-5048080,-28796,5129,-17270,1941,329,-61,-1],[-36829466,5153452,-595372,62003,198,-1572,17,13,-3],[-833,150,-22,3]],60622488162032344225396397995149152189682276605020075412422656,0x1ed17f3ca523186d087642ba5e4ecf99685c49a68⟩
set_option maxRecDepth 100000 in
def dtD_27 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[24572894527,-58061612,-37952834,3355157,-153225,-3410,3013,-179,-820]],⟨⟨-449,-905,-1022⟩,⟨208,-1024,1024⟩,⟨-1024,189,656⟩⟩,762747*2^34,993603*2^34,838743*2^34,32,17,28⟩,.no),
(⟨pk2 290 77 [[30394139579,-300849570,-4163629,674985,-72896,4759,-1404,198,503]],⟨⟨-449,-905,-1022⟩,⟨208,-1024,1024⟩,⟨-1024,189,656⟩⟩,78909*2^38,649319*2^35,325895*2^36,30,23,26⟩,.no),
(⟨pk2 290 77 [[37636538350,-402460159,5764137,-256017,-8483,1523,-112,-74,18]],⟨⟨-246,-1024,-482⟩,⟨238,-525,1024⟩,⟨-1024,124,354⟩⟩,85623*2^39,409397*2^37,51501*2^40,23,31,25⟩,.no),
(⟨pk2 290 77 [[46894846390,-550702044,13132537,-694624,12738,-104,-266,279,123]],⟨⟨-246,-1024,-482⟩,⟨238,-525,1024⟩,⟨-1024,124,354⟩⟩,122999*2^39,333535*2^38,152699*2^39,23,32,24⟩,.no)]
set_option maxRecDepth 100000 in
def sD_29 : SU := ⟨⟨⟨2^55*pk2 290 77 [[0x35c96d69921fd,-107686191972,5228506843,-541521404,19892189,-821249,260156,-116102,-120517,2538,9,-3],[2049159373,49611259,-7038316,306009,-8254,2633,-26,-4],[7859,594,1026,-61,2]],2^56*pk2 290 77 [[0x47273c0032240d,0x2a9993ef46f10,0x7c5265407f1,-0x10565ff8c53,37726478550,-750705421,-151422,833384,-11083,-1256,158,-6],[43520901304,432781462,-194750876,11080249,-390035,7526,90,-16,1],[18023,-11878,851,-29,-1]],2^55*pk2 290 77 [[0x185b17d8e785bf,-0xdeaf0118227f,0x16223c5e96cc,-842761639803,11671951898,369943151,-36510474,1445036,-361191,26977,-1375,48,-1],[-8916615198,2847786632,-201988962,7740394,-161472,3791,24,-14,3],[86217,-9928,3386,-354,24,-1],[-1]],0x980eab47cae7c0c,0x4c50d4a9fef31e8,0x4b5263349c7bc6b⟩,⟨⟨-36,-19,-1024⟩,⟨-1024,-260,-356⟩,⟨-103,1024,37⟩⟩⟩,2^128*pk2 290 77 [[-0x70ce19f96e2933b4919f,-0xa766e299154efdae,0x81e4d6370a6e18d,-0xd74487162214ca,0x7e2d51facd411,-0x5321fafe47a3,0x1a77bcf19602,-0xbd2d8e7c8aa,-0xc479605cc50,282894347579,1081469883,-342855614,12418075,-489267,19700,-24317,20040,-2734,-9419,377,-5,-1],[0x32f7c32474502b4,0x13d60d8a52db27,-0x2cd9fff673955,0x1f2f6eb005e3,-917902599999,294320866837,-2912613731,-411175347,43007816,-346672,324578,-18653,-733,589,-59,19,-10,-8,-1],[631833321351,54575733432,116486473521,-6829187007,214527362,-2743949,110355,-1093,-17521,1958,325,-60,-1],[-42577681,5729220,-753673,69012,-125,-1537,22,12,-3],[-837,151,-22,3]],181275186260469188606955909254509725301296278781227468075302912,0x14e08792c7cb20b1efbbf8bf56de43204735025370⟩
set_option maxRecDepth 100000 in
def dtD_28 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[55898570273,-769742282,23229203,-1224235,37331,-401,355,-155,-180]],⟨⟨-149,-1024,-378⟩,⟨239,-394,1024⟩,⟨-1024,57,294⟩⟩,425751*2^38,324033*2^39,525673*2^38,14,29,20⟩,.no),
(⟨pk2 290 77 [[66095450900,-1055845767,35215298,-1845774,67635,-1952,-124,0,91],[233304,-6526,-836,38,-2],[-1]],⟨⟨-1024,136,-376⟩,⟨-388,-247,1024⟩,⟨43,1024,297⟩⟩,1034113*2^38,547165*2^38,180795*2^40,24,12,16⟩,.t 3 31 114),
(⟨pk2 290 77 [[78649016071,1485185571,39757421,-936631,16344,-845,-125,14,69]],⟨⟨-36,-19,-1024⟩,⟨-1024,-260,-356⟩,⟨-103,1024,37⟩⟩,982619*2^39,577253*2^39,11461*2^43,8,3,63⟩,.no),
(⟨pk2 290 77 [[99542369678,1779013930,49963339,-1331714,25629,-1219,149,-4,-58]],⟨⟨-36,-19,-1024⟩,⟨-1024,-260,-356⟩,⟨-103,1024,37⟩⟩,278641*2^41,302593*2^40,989147*2^38,7,2,14⟩,.no)]
set_option maxRecDepth 100000 in
def sD_30 : SU := ⟨⟨⟨2^15*pk2 290 77 [[0x1be6c6fdafc9979bf459,108307066229,56814971946,522806055377,-644063684324,-166995117706,-501457284003,-253922856058,-346305512055,49403657368,-1492213388,-2638032,-2185040,-334393,22300,-30516,24925,-3399,-11709,469,-6,-1],[515379353866,-613218320231,514422396376,-22076959195,-462823312459,703482072753,-25057806042,63621803,40011421,357033,511538,-28275,-728,728,-73,24,-12,-10,-1],[354352709554,-105648545979,157670469694,-9902302807,313528332,-9833563,272201,-11152,-21561,2439,404,-75,-1],[-51179924,6672971,-959166,87418,-387,-1901,27,15,-4]],2^57*pk2 290 77 [[0x2658e519d8cae6,0x16c0ac5ebbe29,0x71bed5b6197,-592693250152,19411616800,-390430127,-349367,416542,-21189,674,-14],[23541772769,602068955,-108046999,5976046,-216341,4419,-18,-7,1],[20384,-6492,524,-36,1]],2^56*pk2 290 77 [[0x3ffb8ea6705da,0x46a8cb28d5a0,0x2fb81426bf7,-71830810865,-88665019,17478899,991102,-126459,6509,-204,3],[4569379354,324131262,-16141935,228476,-2554,583,-84,5],[10080,-1047,33,-5]],0x44df2c54908000,0x48793e345a9f2ea73c,0x1d36eb300798a42119⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^114*pk2 290 77 [[-0x4e8e8f3ce988556195ad017e,0x51245cb94635d,0x2a909f448dc08,0x187adb280c1c21,-0x1e285dda7627d3,-0x7d1c39905979f,-0x177af2fd5af4a2,-0xbe3c3756868e3,-0x1037269e6c7044,0x25033223877e0,-0x11e31947b0b9,-34768738970,-28798399737,-4407228439,293913302,-402197491,328500312,-44803808,-154320813,6176772,-81920,-16384],[0x1821d51e5ad6e2,-0x1cb69fda17ad82,0x18165c8a1236a0,-0x108a2baab4959,-0x15abd8622006d8,0x20f09cd03063ba,-0x12c5df0eae79f,838522868416,527342671991,4705631109,6741967771,-372658620,-9594579,9594889,-966487,311363,-163847,-131072,-16384],[0x10979cbfcf7555,-0x4f267b1db785f,0x761fd673d52d2,-0x76b2d26616d9,0x3c21cce9204,-129604425392,3587556703,-146977142,-284167469,32141291,5318521,-982595,-16396,1],[-674541352290,87948452168,-12641615576,1152153130,-5096029,-25054664,349433,196909,-49156],[-13736304,2457578,-359707,49073,3]],504944112332306980229375727824650606229274215532185280632061952,0x6ece2336e17b26e0d84fb13913cd389831b20d7400⟩
set_option maxRecDepth 100000 in
def dtD_29 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[133615991222,2336823805,70516029,-1844202,40738,-1862,72,-11,-12]],⟨⟨-11,-6,-1024⟩,⟨-1024,-243,-354⟩,⟨-100,1024,37⟩⟩,311297*2^41,631409*2^39,655427*2^39,7,2,8⟩,.no),
(⟨pk2 290 77 [[172241301932,3027532655,98463351,-2288082,59672,-2661,79,-5,-7]],⟨⟨-3,-1,-1024⟩,⟨-1024,-238,-360⟩,⟨-100,1024,39⟩⟩,348165*2^41,327153*2^40,189375*2^41,6,1,4⟩,.no),
(⟨pk2 290 77 [[222089353698,4010517075,140081593,-2605347,87630,-3606,70,2,8]],⟨⟨0,0,-1024⟩,⟨-1024,-236,-369⟩,⟨-101,1024,41⟩⟩,384109*2^41,668131*2^39,101487*2^42,6,2,1⟩,.no),
(⟨pk2 290 77 [[281771164242,5330012728,200295501,-2485228,134467,-4433,115,-5],[1056851,56221,-2577,124,-6],[2]],⟨⟨0,0,-1024⟩,⟨-1024,-236,-380⟩,⟨-103,1024,44⟩⟩,424021*2^41,347987*2^40,824793*2^39,7,3,1⟩,.t 14 15 114)]
set_option maxRecDepth 100000 in
def sD_31 : SU := ⟨⟨⟨2^46*pk2 290 77 [[481347,-279,-35,-3],[12,1]],2^58*pk2 290 77 [[0x15e83a55954078,0xffb2c98084a3,0x875b0a4f67e,-126126497091,18364384568,170863897,24645482,1305885,67565,3765,147,5],[15296399627,650603037,-48850767,3529917,-99389,4394,-14,3,1],[17841,-3566,271,-21,1]],2^57*pk2 290 77 [[0x28e22f2be6012,0x3ae3bee95624,0x33db6c67cf9,63467104159,4362009126,180400938,13629735,503325,41717,1933,102,4],[3522901322,304504750,194261,441000,3777,1903,-27,6],[8316,-297,11,-2]],0x1ae93a4e84448bc9,0xb13a923c0bc074c,0x2661263ee9e1e⟩,⟨⟨0,0,1024⟩,⟨1024,-235,454⟩,⟨115,1024,-67⟩⟩⟩,2^128*pk2 290 77 [[-0x2dd1f9e8c6dd7a574f02a,-0x35449d53faaa0d22d,-0x6c1f47f26e9b04b2,-0xa13a738c701896a,-0xdc7cc3f3aa4d6b,-0x1194d508334e9b,-0x166af74dea42f,-0x2085e9e49418,-0x3d0a0e0c737,0x17359ea4238,46920579676,1014146286,96305633,2699157,191843,-16504,20399,-2719,-9418,377,-5,-1],[0x2532e9161bb7493a,0x22a09676baa2522,-0x11fe29f48ea202,0x1f802cda95e73,-0xa8be2d082f9,0x16e91e01f8b,-24715022525,1783161097,155852070,6336141,516506,-7459,-371,615,-58,19,-10,-8,-1],[0x2be05de84f4,-705509776471,166749373118,-11336890472,319663385,-11401750,382121,-16993,-17109,1945,325,-60,-1],[-40522431,5246957,-772346,70477,-399,-1525,21,12,-3],[-838,150,-22,3]],1178108850524284523272134951624477858659941685746625387400527872,0x1b0b14eebc5212704056e77b554654eddaec0deba48⟩
set_option maxRecDepth 100000 in
def dtD_30 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[310391919614,6283063926,258348456,-832699,228023,-1715,309,7,2]],⟨⟨0,0,-1024⟩,⟨-1024,-236,-392⟩,⟨-105,1024,47⟩⟩,633891*2^41,586553*2^40,437607*2^29,4,1,63⟩,.no),
(⟨pk2 290 77 [[399496089918,8731506784,392750762,2095507,429482,2486,610,15,1]],⟨⟨0,0,1024⟩,⟨1024,-236,406⟩,⟨107,1024,-51⟩⟩,674821*2^41,37403*2^44,147543*2^32,5,2,2⟩,.no),
(⟨pk2 290 77 [[528974242583,12850431727,651290374,11007932,1010393,24279,1896,71,5]],⟨⟨0,0,1024⟩,⟨1024,-235,425⟩,⟨110,1024,-57⟩⟩,364967*2^42,621847*2^40,609189*2^30,6,4,1⟩,.no),
(⟨pk2 290 77 [[536914958315,14831357455,864569164,26591528,2057355,88699,5994,321,21]],⟨⟨0,0,1024⟩,⟨1024,-235,454⟩,⟨115,1024,-67⟩⟩,801409*2^41,167483*2^42,309433*2^31,6,5,1⟩,.no)]
set_option maxRecDepth 100000 in
def sD_32 : SU := ⟨⟨⟨pk2 290 77 [],2^59*pk2 290 77 [[0xda9707bce52ce,0x941f805f790a,0x4bf027830c4,-55230962120,14426877254,301662894,30178943,2099711,131920,12137,602,19,1],[11824092164,424450280,-41084121,3243460,-80302,3991,101,5,1],[20626,-2751,168,-12,1]],2^58*pk2 290 77 [[0x1f9a574546d91,0x2a2a8b2f38f0,0x23431709ad9,43239555224,4328606891,229703419,17245998,976600,78023,5839,379,19,1],[3365964070,256979446,-2690835,537097,10057,2201,19,9],[10814,-209,-6,-1]],0x36ed6b29944e0205,0x1b4259cf3d796ce3,0x19c9186186187⟩,⟨⟨0,0,1024⟩,⟨1024,-234,655⟩,⟨139,1024,-171⟩⟩⟩,2^128*pk2 290 77 [[-0x4e5a143d02c01491f1da9,0x2fd1bcac3fb536e8ef42,-0x1021ef98786a896e588,-0x131299a5eb7a17c29d,0x24c31bd85a272f423,-0x1ed8e899d16d58d1,0xa68b98852e7dd9,0xb1a7334073c17,-0x161aa541f1ab4,0xecba9571fb1,379464943753,-2237286968,1168312744,24418481,2226026,102588,27336,-2323,-9394,378,-5,-1],[0x6f0346732cea451f,0xd12355bc3b7e5e,-0x6757fa0d4fc390,0xd1527bae7b2a1,-0x9ade900e556a,0x5824e6e4d8d,249726854261,-25250590852,2436230448,-19791060,-416358,169394,-4620,969,-59,20,-10,-8,-1],[0x9c961eb8720,-0x22b13ead4d5,330809985906,-23111960566,923998828,-18151282,-726223,74563,-20666,2060,318,-59,-1],[-36787131,4278330,-677377,67899,-980,-1416,11,13,-3],[-838,150,-22,3]],2093106196234155774445865785235762643706571166053153521713283072,0x518da96a14ef31441674294a556f07bf69263643600⟩
set_option maxRecDepth 100000 in
def dtD_31 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[536915053259,17034539480,1149433497,52729333,4218485,258048,19224,1344,99]],⟨⟨0,0,1024⟩,⟨1024,-235,488⟩,⟨119,1024,-80⟩⟩,440535*2^42,732657*2^40,39301*2^34,7,5,1⟩,.z 37),
(⟨pk2 290 77 [[649244938459,-53262429461,508347891,66626726,-8977225,391992,-11336,-761,62]],⟨⟨0,0,1024⟩,⟨1024,-235,527⟩,⟨125,1024,-97⟩⟩,2265*2^50,78055*2^44,201483*2^31,9,6,1⟩,.no),
(⟨pk2 290 77 [[649244939483,-53273901219,508393608,66662122,-8977029,392091,-11334,-760,62]],⟨⟨0,0,1024⟩,⟨1024,-234,584⟩,⟨132,1024,-126⟩⟩,667457*2^42,173823*2^43,818733*2^29,9,7,1⟩,.no),
(⟨pk2 290 77 [[649244939438,-53288129684,508565924,66711491,-8977107,392201,-11333,-760,62]],⟨⟨0,0,1024⟩,⟨1024,-234,655⟩,⟨139,1024,-171⟩⟩,191985*2^44,393271*2^42,415869*2^30,10,8,1⟩,.no)]
set_option maxRecDepth 100000 in
def sD_33 : SU := ⟨⟨⟨pk2 290 77 [],2^60*pk2 290 77 [[0x92f89030ba4a4,0x424e04f48092,0x12fc5743e5c,-75824232996,7329520127,-18258351,6640235,752250,21182,11354,344,-7],[10579103580,82183417,-50504365,4217782,-162603,2618,235,-17,1],[28848,-3562,107,2]],2^59*pk2 290 77 [[0x1c467d0a142a7,0x190038bce35e,857186770963,-15886057661,2101997814,53817663,3955825,266178,20701,4518,246,3],[3988955483,136990114,-16483158,982324,-17271,632,-2,4],[18568,-958,-64,7]],0x724df1ec9b9c66e9,0x36012c1af1712430,0x45c8596596597⟩,⟨⟨0,0,-403⟩,⟨-1024,-232,-663⟩,⟨-182,1024,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x688f94081c43a5319258b,0x65dbb8dadf0d270930fd,-0x27151e9df634d28b571,-0x283c50d2529b27e6df,0x52435bb9e88d4aefd,-0x46f401d681ee1b3e,0x18762bf0479b062,0x19261284cefd2a,-0x32fbb368de5d9,0x1f6799781f40,173783308152,-41392394771,2935140237,-111681020,3324502,213950,9282,-1432,-9362,378,-5,-1],[0xef5e5d954076d041,-0x6ee46586c01d4f2,-0x1132fcd0576ee58,0x2745e6dff85292,-0x256078010d402,0x1034d1a9ab08,909343964141,-128425965093,8474886099,-152866370,-6585325,649681,-15183,618,-54,24,-10,-8,-1],[0x1c9cba78b8e2,-0x60da2377550,667245197165,-36438861139,1409232534,-31170965,-69830,-105633,-8558,2344,191,-48,-1],[-19729450,-615607,-187243,63663,-5007,-880,-29,15,-3],[-838,150,-22,3]],2856262833482035237481454631050532208491362741724803280769384448,0xc3eaa6e609c22223bbf64369c957dcfca4dd97be920⟩
set_option maxRecDepth 100000 in
def dtD_32 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[649244938776,-53305780729,508946857,66778712,-8977831,392321,-11332,-760,62]],⟨⟨0,0,1024⟩,⟨1024,-233,748⟩,⟨148,1024,-246⟩⟩,224657*2^44,908693*2^41,844949*2^29,11,8,1⟩,.no),
(⟨pk2 290 77 [[649244940723,-53327569945,509662982,66867312,-8979862,392458,-11331,-760,62]],⟨⟨0,0,1024⟩,⟨1024,-233,879⟩,⟨158,1024,-392⟩⟩,266581*2^44,262727*2^43,429185*2^30,11,9,1⟩,.no),
(⟨pk2 290 77 [[649244939981,-53354068143,510902631,66978184,-8984297,392635,-11330,-760,62]],⟨⟨0,0,-961⟩,⟨-1024,-232,-1024⟩,⟨-169,1024,709⟩⟩,39551*2^47,618737*2^42,464585*2^30,12,10,1⟩,.no),
(⟨pk2 290 77 [[649244946517,-53385150512,512923590,67104165,-8992758,392914,-11327,-761,62]],⟨⟨0,0,-403⟩,⟨-1024,-232,-663⟩,⟨-182,1024,1024⟩⟩,190589*2^45,371567*2^43,562727*2^31,13,11,1⟩,.no)]
set_option maxRecDepth 100000 in
def sD_34 : SU := ⟨⟨⟨pk2 290 77 [],2^61*pk2 290 77 [[0x6f4de9bd3762b,483,608,-8821,556,28565,-1334,-37972,1200,17016,-410,-19,2],[11895920534,-564980123,-46068463,8642138,-649351,23565,518,-143,11],[54970,-9206,361,43,-7]],2^60*pk2 290 77 [[0x1fcb7cd84d5d7,268,337,-4897,309,15859,-740,-21081,666,9447,-228,-11,1],[6604258609,-313660034,-25575830,4797856,-360500,13083,288,-79,6],[48979,-6864,99,58,-7]],6,0x5795df2435cf1ace978,0x3cff86ebe311f0e9ec1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^128*pk2 290 77 [[-0x743c9e4030cc29fce578b,0x80f44d7896ee83d5a32d,-0x372ddf9c5325de38318,-0x30bf60cbcfd7759626,0x6cda71880af4d46db,-0x624460d79ccf23dd,0x2484d8245e289fe,0x20c24bb5ff491c,-0x4721005380a4e,0x40c0ed2c8cf7,-0x1a4c617bf45,-75671322031,10758718307,-717102825,23138143,461576,-93846,5570,-9398,364,-4,-1],[0x1f10dd0129667dd84,-0x2149897a705293c0,-0x1a7aeb0c55a6850,0x6c064bef3ee66c,-0x8daa1816cdbeb,0x590f2462560f,0x198fe8cffe3,-571429813587,45297815789,-1502512205,-29120612,6198997,-294534,379,773,-10,-12,-8,-1],[0x5acb5e644b02,-0x142392572bd2,0x1a943f67d03,-24945706533,-7459800478,682653931,-6504788,-4516392,501622,-22824,-299,140,-17,1],[88667148,-37722153,4400215,-4586,-57538,6743,-481,6,1],[-838,150,-22,3]],3201692764690918069065256666976645230803356242015417311141298176,0x1e0e99b2dfda526513932a032bfd40472afe45732318⟩
set_option maxRecDepth 100000 in
def dtD_33 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[649244956370,-53418510436,516001540,67218525,-9007033,393450,-11327,-762,62]],⟨⟨0,-285,0⟩,⟨-1024,-149,231⟩,⟨-197,-1024,-1024⟩⟩,466927*2^44,808355*2^31,911941*2^42,14,1,13⟩,.no),
(⟨pk2 290 77 [[649244928373,-53445708862,520136439,67255332,-9027000,394481,-11343,-763,65]],⟨⟨0,678,0⟩,⟨-1024,958,-230⟩,⟨-214,1024,1024⟩⟩,290155*2^45,690385*2^30,578261*2^43,15,1,14⟩,.no),
(⟨pk2 290 77 [[649245015366,-53441474889,523858935,67098676,-9043343,395966,-11399,-767,63]],⟨⟨0,-451,0⟩,⟨1024,-1024,-229⟩,⟨235,-594,1024⟩⟩,366049*2^45,131795*2^33,749757*2^43,17,1,16⟩,.no),
(⟨pk2 290 77 [[649244836939,-53333420497,519733759,66725103,-9019193,395219,-11435,-766,60]],⟨⟨1024,0,0⟩,⟨0,1024,-228⟩,⟨0,261,1024⟩⟩,943495*2^29,952247*2^44,1010867*2^43,13,19,18⟩,.z 76)]
set_option maxRecDepth 100000 in
def sD_35 : SU := ⟨⟨⟨pk2 290 77 [],2^64*pk2 290 77 [[0x196381065cd76,-0x145a26802e5e,594173085702,-8264972566,-3990754077,369468900,-33564068,427160,56910,1712,-273,20],[4742292514,-679318068,25252730,3492991,-711695,67001,-3718,9,24,-3],[42033,-11724,1212,-8,-15,2]],2^64*pk2 290 77 [[0x65665d89a1a9,-0x9b5987a15da,518426577448,-15596385806,-1623479856,257470113,-25557718,1086430,9819,-1417,35,5],[2262395627,-423670141,28433346,817629,-417619,52448,-3945,128,13,-2],[30605,-9388,1139,-31,-11,2]],404777222,0x67a26daa8ce07e37d,0x53d39d37d9d7a149d⟩,⟨⟨1024,0,0⟩,⟨0,1024,-219⟩,⟨0,444,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x61f6b341d6426c6c58f2a,0x53ea48b9e0e787fb0f88,-0x1e9b7bc91d8d449ff31,-0x2bf903427a24ddecd5,0x4b1fc177703fe029f,-0x2a1b8c4483991575,-0x135a03749daade9,0x2b1757ff0c6f20,-0x46e1de4de00a,0x685cde88b18f,-0x61403da7666,214781452209,17967948843,-1961202623,170601009,-11818907,-35578,35119,-12223,491,-6,-1],[0x4629582733055be92,-0x845515192ea5bdf1,0x10e7f1ccba79316,0x10828d249b859ed,-0x232b6e8b13fdaf,0x271f8b632df57,-0x14aa05826b25,-0x1588e9ec119,294446891583,-21337040029,769106280,9702444,-3976700,294408,-9423,-464,48,-9,-1],[0x170ba0bb8be25,-0x648bbe059251,0x9d9eb9a8b46,-53695350744,-110904222971,13269924767,-734383607,-6736342,7232565,-858160,53009,-281,-308,37,-2],[1160914160,-518878810,90025195,-5504587,-704551,193324,-20111,759,96,-20,2],[-838,150,-22,3]],2657002719282280763733357040676575487961695098552280937071116288,0x6888b58d35296b8bffadb214075b7a21807a75e1bea8⟩
set_option maxRecDepth 100000 in
def dtD_34 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[625172742862,-42440212575,-376027696,-26597347,-7000726,162101,-49168,-1324,-110]],⟨⟨0,36,0⟩,⟨1024,1024,226⟩,⟨292,312,-1024⟩⟩,778781*2^45,6,662603*2^45,20,109,13⟩,.no),
(⟨pk2 290 77 [[625172791977,-41442945922,-477363348,-23780128,-6986459,127768,-45633,-1647,-87]],⟨⟨-149,0,0⟩,⟨1024,-1024,-224⟩,⟨254,-330,1024⟩⟩,14,265125*2^47,212655*2^47,255,23,19⟩,.no),
(⟨pk2 290 77 [[625172872862,-38474004234,-867028093,-5473927,-7233423,2176,-28710,-3199,-35]],⟨⟨1024,0,0⟩,⟨0,1024,-222⟩,⟨0,379,1024⟩⟩,119,188859*2^48,37987*2^50,455,28,26⟩,.no),
(⟨pk2 290 77 [[472682314102,-23930218973,-1399047895,29432398,-4628653,-383799,16229,-4403,-93]],⟨⟨1024,0,0⟩,⟨0,1024,-219⟩,⟨0,444,1024⟩⟩,153994,580985*2^47,246153*2^48,500,24,21⟩,.no)]
set_option maxRecDepth 100000 in
def sD_36 : SU := ⟨⟨⟨pk2 290 77 [[0x872db9e901b7,694,2124,-236,-2273,737,-1321,2075,-580,1547,-937,-320,531,-24,1],[-222,1503,1313,1343,1867,806,-1311,758,295,-33,-1],[-87,-1408,2416,-1191,217,-18,3],[-8,4,-1]],2^66*pk2 290 77 [[0xa4a24defc742,-0xf542b46669e,738987121340,-5126278380,-3963530398,366838859,-22473552,149493,50084,-8378,268,-24,9,-1],[-991277668,100291361,-2452315,-872569,118301,-9644,194,34,1,-1],[2827,-199,-26,-11,4,-1]],2^66*pk2 290 77 [[0x3f5459ebef6b,-0xb12e1067b5d,0xeaef313833,-41440166516,-2102187114,490794766,-43955644,1918869,23728,-13334,1153,-63,8,-1],[-716113964,128347357,-9183645,-340331,146091,-17448,1035,6,-4],[3686,-595,14,-4,2,-1]],421271,0x88e2156743abcf4cf042,0xce043db8f07c901c9c63⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^114*pk2 290 77 [[-0xfc81158cee5ca3eb2fe3dd91,0x1ccc06622da5dc,0x5828c934a1658d,-0x9d00956f1f6c4,-0x5e5ed18db9b549,0x1e9306876b8b57,-0x36d499d80ceba3,0x5620d706eaad44,-0x18180d088abffb,0x40384629ee7ff0,-0x26e1404fe62c33,-0xd4517ef8721c5,0x160cb3d388b988,-0xfdf8dcdf187f,0x88e4dd3c98b,0x15ebb8056e7,-133737679632,8994629593,-207728589,-8375313,1685773,-159639,-3394,-1043,95,-8],[-0x9364b4db79cf2,0x3e6229f9ff8d05,0x3681f78c0557f6,0x37bacf9c918dfa,0x4d7e519e554330,0x2177905e9bc82c,-0x366ffdd95d3447,0x1f79908d5cd5e2,0xc402e3d43f7ee,-0x16315a9fe6c0c,-0x8d8e5c16e60,0x34cefcb7543,-46541527855,-5590122503,976363331,-457454,-2463932,-60781,26879,1569,160,5,-2],[-0x39f892d357239,-0x3a75d8e602e889,0x644deaad9aee59,-0x316ed8a3598528,0x904ee2eb14d46,-0xba63cbc231c2,0x220d294a71bc,9261613531,-737064709638,97432144954,-4104940051,-276622670,48458214,-2326241,-82173,12767,-641,-45,4],[-0x57d118c96dbc,0x2c50aee3b16a,-0x8c465c966f1,915244448040,22915337017,-16528271507,482835074,1679521,14024340,-3319507,241986,8972,-3801,401,-17,-1],[3082910895,-1409487313,247336914,-10984368,-3883207,885983,-59090,-2138,657,-44,1],[-1176,83,249,-94,15,-1]],1623034646783444533050700277005991624749069381440518532959830016,0x111391c07bbda7e9b4e23b60b2c072b53b2409985c670⟩
set_option maxRecDepth 100000 in
def dtD_35 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[372993356538,-12154325986,-1965297180,24877221,2924006,-932196,10400,1364,-488]],⟨⟨635,0,0⟩,⟨-1024,1024,-216⟩,⟨-169,509,1024⟩⟩,652749824,840515*2^47,184099*2^49,516,21,18⟩,.z 60),
(⟨pk2 290 77 [[361834559850,-17961833746,-455748856,35247711,-10048611,-861761,93060,3730,-1513]],⟨⟨1024,0,0⟩,⟨0,1024,-213⟩,⟨0,575,1024⟩⟩,44406,761357*2^48,261023*2^50,675,25,16⟩,.no),
(⟨pk2 290 77 [[289962100552,-2494848037,-1507642012,-53710769,6826799,-412256,-121268,3422,1315]],⟨⟨832,0,0⟩,⟨-1024,1024,-210⟩,⟨-149,657,1024⟩⟩,2260656128,557899*2^49,712705*2^49,655,22,15⟩,.no),
(⟨pk2 290 77 [[118915926540,2483331729,-640661589,-77811826,1294016,615946,-14369,-9915,-147,-148,-9,-1],[-41377513,707833,111058,-28325,1278,-106,-6],[16,6,-2]],⟨⟨909,0,0⟩,⟨-1024,1024,-206⟩,⟨-142,741,1024⟩⟩,930769*2^26,48789*2^53,961341*2^49,300,10,4⟩,.t 45 0 114)]
set_option maxRecDepth 100000 in
def sD_37 : SU := ⟨⟨⟨2^32*pk2 290 77 [[59690913523,-8652910,139237,-81720,-4838,-110,-64,7,3,-5],[-1409486,-15757,3144,-774,29,-1,1,-1],[22,0,0,-1]],2^68*pk2 290 77 [[0x3330face2baa,-0x4361f4dcd2c,216791125288,-338895513,-1063595554,106568060,-5651126,69014,17759,-2026,115,-4],[-291366250,29720793,-503122,-249372,35260,-2555,83,-7,2],[945,-46,-16,-4,1]],2^69*pk2 290 77 [[0xbe71a71420d,-0x1d29406f23d,161314982846,-5926410142,-368316523,78709836,-6614848,278895,5678,-2048,183,-9],[-126094370,21356190,-1379862,-69494,24587,-2737,164,-7,1],[676,-95,-2,-1,1]],48138379154,0x6432e7b906edcefa0d,0xb201421db32d36fa1b⟩,⟨⟨1016,0,0⟩,⟨-1024,1024,-200⟩,⟨-134,904,1024⟩⟩⟩,2^128*pk2 290 77 [[-0x2afb1ba317416af3bbf70,-0xd53b19a5534618bf,0x36a6c018cb70ae1,-0x203683d71b30836,-0x1e9907bbd729c4,-0xb340484de683,-0x674e68675a2a,0xbce0bbe8050,0x49e12546399,-0x8592fd7b7cd,731830871348,-218033566450,51926445270,-3386863363,-1123907097,-97482095,-9821664,-728635,-60312,-5471,-508,-43,-4],[-0x22bbc7bfd4e24ee0,-0x64b1d170153961,0x13d79ceb6da072,-0x4e44ded74cf62,0x2effa4133503,-962439382689,0x17bf295744f,-0x1a973e63812,342635522982,-37206453830,-2622394527,95948816,-13279568,-1320387,-29324,-6272,-1005,-62,-4,-1],[0x8da9d955ba3,83877793198,553206962071,-0x1041f4fa45d,176080715616,-21911645570,673525556,-145192822,-56115740,4918335,-330300,-26448,2189,-220,-13],[-6033216070,2963733196,-583865944,54153436,1527379,-1059125,15778,-1266,689,-221,13],[189209,-85911,15074,-678,-236,54,-4]],1105088277127417524792598902139232998260395717379621394898223104,0x1fbc9bfe141b499a339d5242c2f636a0c09ba7bb52548⟩
set_option maxRecDepth 100000 in
def dtD_36 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[108090953072,14715886583,1350687527,98787536,9241631,851181,81336,7952,782]],⟨⟨960,0,0⟩,⟨-1024,1024,-203⟩,⟨-138,811,1024⟩⟩,2767,629181*2^50,556569*2^51,395,11,4⟩,.no),
(⟨pk2 290 77 [[99314183362,12722998736,1053064872,63397387,5245420,417579,34924,2929,254]],⟨⟨1024,0,0⟩,⟨0,1024,-203⟩,⟨0,822,1024⟩⟩,1305056,746819*2^50,298115*2^52,330,10,3⟩,.no),
(⟨pk2 290 77 [[90950230703,11030390670,829492300,40496266,2993801,206198,15249,856,62,102,10,1],[2262569,349822,31492,3741,387,42,5],[11,2]],⟨⟨993,0,0⟩,⟨-1024,1024,-201⟩,⟨-136,863,1024⟩⟩,243217664,870407*2^50,320491*2^52,317,9,3⟩,.t 34 0 114),
(⟨pk2 290 77 [[78004872074,9006633220,620552184,23989777,1591856,92985,5991,340,25]],⟨⟨1016,0,0⟩,⟨-1024,1024,-200⟩,⟨-134,904,1024⟩⟩,188262144,180647*2^53,705287*2^52,352,8,2⟩,.no)]
set_option maxRecDepth 100000 in
def sD_38 : SU := ⟨⟨⟨2^50*pk2 290 77 [[36886858976,-3547553,206655,-21703,-658,112,-16,3,-1,-1],[-1237475,5091,4567,-631,37,0,0,-1],[26,-1]],2^69*pk2 290 77 [[0x1e2f46dba908,-0x24b528a4f87,120044926918,36091170,-585602115,57939191,-2998449,32825,9724,-1048,55,-2],[-163089071,16793890,-219983,-140470,19643,-1381,42,-5,1],[551,-33,-9,-3,1]],2^70*pk2 290 77 [[0x814a7d63c5a,-0x1228fd3b853,97508540745,-3310601818,-241815281,47536045,-3853505,154189,3998,-1193,100,-5],[-80683891,13237407,-792839,-48872,15274,-1633,93,-4,1],[432,-62,-1,-1]],0x20f9622d71e2bac80a6,0x1090a8193680b8c46ee,0x275d7b6839448a⟩,⟨⟨0,0,-1024⟩,⟨194,-1024,0⟩,⟨-1024,-194,0⟩⟩⟩,2^128*pk2 290 77 [[-0x1a27619c0f269c68f0691,-0x8d776650962b177d,0x83be7e246007dc3,-0xdd5b102b0166e6,-0x6be15e71e4873,0x123ba03d7c28e,-0x29685fabaf3a,0x8122a46fdc7,-0x2143aded636,-0x14efc137c38,-350187965540,-224967971018,53457444339,-4408073950,-1128575331,-100456436,-9787634,-730432,-60812,-5456,-509,-43,-4],[-0x3158d6dc5a3cacd2,0x32c0d6b09c86f5,0x2eb32cdfa430c3,-0x67186a7861cfd,0x6189113ebf54,-0x114b0602d34,0x124147a22b8,-0x203e993c41a,397137608912,-31521933021,-2123507665,108579094,-12588215,-1283403,-28424,-6163,-1004,-61,-4,-1],[0xc92ca5e9635,-0x1ba6d3f9b15,515975555996,-0x13e0185d2fc,194718125738,-18405312385,925200445,-137134904,-55520148,4990113,-327359,-26162,2204,-218,-13],[-6035849390,2996371651,-587498769,52753350,1670454,-1033913,17116,-1160,698,-220,13],[189833,-85916,15062,-682,-235,54,-4]],672446344585160079845726885396387761298149835056449238887038976,0x3a1d33d34cb2f0bd5192eb033e63c50c440a17dcf4698⟩
set_option maxRecDepth 100000 in
def dtD_37 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[72435176721,8018575808,511089166,15367192,941102,47225,2766,118,9]],⟨⟨1024,0,0⟩,⟨-1013,1024,-198⟩,⟨-131,942,1024⟩⟩,728803*2^16,818255*2^51,371579*2^53,289,8,2⟩,.no),
(⟨pk2 290 77 [[67480675370,7185871287,425542194,9426253,546678,23293,1287,29,2,2],[1423973,163974,6678,657,40,3],[5]],⟨⟨1024,0,0⟩,⟨-995,1024,-197⟩,⟨-128,981,1024⟩⟩,539509*2^23,230913*2^53,782475*2^52,278,8,2⟩,.t 24 1 114),
(⟨pk2 290 77 [[52255277059,5378090285,298687295,4542760,259468,9190,499,-1,1]],⟨⟨0,0,-1024⟩,⟨195,-1024,0⟩,⟨-1024,-195,0⟩⟩,347089*2^54,896041*2^52,97583*2^25,15,6,289⟩,.no),
(⟨pk2 290 77 [[48863062120,4891878918,257203677,2439372,151421,4514,275,-10,1]],⟨⟨0,0,-1024⟩,⟨194,-1024,0⟩,⟨-1024,-194,0⟩⟩,879779*2^53,986681*2^52,144475*2^31,13,6,227⟩,.no)]
set_option maxRecDepth 100000 in
def sD_39 : SU := ⟨⟨⟨2^25*pk2 290 77 [[0x1de16b9c22609dd29400,0x3c1441152ee,-0x3005711add3,198812658424,-46477458588,0x33c91a14ff9,0x1c6773005a4,42550734513,-0x372dd4b5a99,-0x1753a123a46,-612320947429,-385760922451,72432282292,-6657614247,-1518870144,-134409811,-12949896,-974938,-80828,-7260,-677,-57,-5],[0x1ce8c136410,759933496078,-886890889996,-0x356a78480b1,0x1c64cb69b67,-0x15935726564,0x2bcb0cb5f0b,-0x34985428b98,592598993277,-36106430069,-2413779669,149497207,-16807031,-1714294,-37406,-8214,-1336,-81,-5,-1],[919551991080,-0x2afa88192f1,952906986207,-0x1fde35384b0,301893746863,-19218442368,1471131174,-181697129,-73402618,6720081,-434958,-34763,2936,-290,-17],[-7937214233,4020246767,-789240333,67517310,2627701,-1326133,22917,-1485,933,-293,17]],2^71*pk2 290 77 [[0x8c1f4f47e44,-686501382249,32740914245,53239172,-160884032,15625038,-793366,7626,2646,-278,14,-1],[-40376545,4395665,-57841,-35920,5031,-355,12,-2],[125,-7,-2,-1]],2^72*pk2 290 77 [[0x2a88b999331,-382455119482,29010212071,-914094221,-77263008,14134481,-1109088,42145,1334,-347,28,-1],[-22494079,3715733,-215824,-14376,4278,-450,26,-2],[107,-15,0,-1]],0x15cce22ccd8470000000,0x1427681aa3ffa9b753f400,0x1c5a6fd046989fa683d000⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^114*pk2 290 77 [[-0x2747479e752a5245033c1286,0xb4839bd9c7811c,-0x9048f3e816a7f0,0x8b150f1e737a5,-0x208393f3e531e,0x9b985f32e1c17a,0x5557d798429851,0x1dc458cb24716,-0xa5ca8f7f9b7119,-0x4616653e4dadc6,-0x1ac5ba27b812e0,-0x10ddd5774a3663,0x32abc9c4e50de,-0x4a84d55df56b,-0x110031d186a8,-0x18123d767cd,-159372655500,-11998429343,-994743222,-89342858,-8331211,-704149,-65485,3],[0x56dc5ab4893ee3,0x2139f57e50df05,-0x26c6ff39448d54,-0xa07e65f67d9368,0x554fddb2f612df,-0x40d376a581ea04,0x8394ca5a3e25c7,-0x9e0701cb6cbde6,0x19e8fa8e0e2fb7,-0x19423effb1f8b,-0x1b047b886ae3,0x1ac5f25aaf9,-206841901513,-21097587460,-460354280,-101089722,-16437376,-998698,-65422,-16378],[0x283492dc5d96ca,-0x812246a0d681a8,0x29a9eacafbdf5e,-0x5fc033ed94f8d9,0xd331b217a9c71,-0xd71cd4605cd9,0x10776710e47e,-0x208a34936f6,-903356287084,82703145811,-5352973312,-427827846,36132122,-3569805,-212811,4],[-0x58d76b6842d3,0x2cffadc95462,-0x8d58073ebf2,830926586060,32338762542,-16320541164,282032236,-18273923,11476950,-3602850,213098,-6,-2],[3121193717,-1407773726,246535189,-11258507,-3833374,885250,-65519],[9]],252472056177424612568636328395853203905241387730650026660069376,0x8300b6f64bd197b86e852b1fb47e461c91bc9b081b298⟩
set_option maxRecDepth 100000 in
def dtD_38 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[46556345321,4541492023,226576131,916760,83062,2051,172,-14,1],[871136,80297,483,119,2],[2]],⟨⟨0,0,-1024⟩,⟨193,-1024,0⟩,⟨-1024,-193,0⟩⟩,270303*2^55,543925*2^53,322483*2^35,11,6,220⟩,.t 16 12 114),
(⟨pk2 290 77 [[52625389427,4992338464,235745219,-410389,39920,847,137,-16,1]],⟨⟨1024,0,0⟩,⟨0,162,1024⟩,⟨0,-1024,0⟩⟩,966043*2^35,699203*2^54,265349*2^55,320,25,8⟩,.no),
(⟨pk2 290 77 [[45746594003,4226031561,188694036,-1415117,3781,222,105,-14,1],[542178,42617,-789,25],[1]],⟨⟨1024,0,0⟩,⟨0,162,1024⟩,⟨0,-1024,0⟩⟩,582609*2^43,518279*2^55,75245*2^57,238,17,10⟩,.t 10 21 114),
(⟨pk2 290 77 [[45754736596,4121165724,174624678,-2264747,-15371,219,103,-14],[242386,17273,-585,6],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,51421*2^48,918969*2^54,338695*2^56,307,23,20⟩,.t 7 25 114)]
set_option maxRecDepth 100000 in
def sD_40 : SU := ⟨⟨⟨2^34*pk2 290 77 [[0x178b56362a2bc06cfc15,0x36b514a06ad,0x1b039b51043,0x10fc6b0c113,-0x28d0e147e76,0x1b35d30ea16,-0x25f66050491,835198959526,0x12b4fad5858,-0x148b6c2295d,-478222315476,-339255993208,53306790452,-5428974830,-1071180448,-84069495,-7796853,-559551,-46342,-4282,-405,-34,-3],[997931912855,0x28ec45dceb4,-246285773152,-0x2d90c804a46,0x31658e10d7d,-0x1d654f70edc,0x256d93dc8f6,-0x29e306b6c0b,444424240995,-29463475503,-1690663904,137085180,-12200648,-1165449,-8636,-4854,-877,-45,-3,-1],[0xea74e30037,-0x198fdd4efd8,712203116648,-0x18e9f9b3af3,225441237010,-15362715451,1080566704,-133198776,-52317778,5413914,-330118,-24309,2502,-214,-11],[-5704345154,2958682277,-595432989,52994072,1649726,-999599,24760,-729,715,-217,14]],2^75*pk2 290 77 [[603353861921,-45570973580,2101856713,5150737,-10543981,1014013,-51023,459,172,-17,1],[-2680255,283375,-3441,-2358,326,-22,0,1],[8,0,0,1]],2^74*pk2 290 77 [[826345993346,-106125284262,7893434151,-239582800,-21774050,3851073,-297344,11003,382,-93,7],[-6241754,1012655,-57158,-4108,1169,-121,7],[29,-4]],0x5cbdf2bd58eec800000000,0xe40f02966e92ccf46bd000,0x5f6f63032408a735271400⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^114*pk2 290 77 [[-0x59c77f21155d177c46827ca,0xd09c4db0878879,0x6702a7e244fd34,0x40c56db4997205,-0x9ba3c4326ae53e,0x67c22583868cab,-0x90c233dd2d2981,0x2e5842f001e3f5,0x475561e3fd1b45,-0x4e574746243dc3,-0x1a894c08cbee94,-0x12d33cb27ae9e8,0x2f53d5467f5e8,-0x4d1eca9dc0ee,-0xf376966e9d3,-0x131b9475998,-121778313689,-8739576450,-723803613,-66874081,-6332933,-526185,-49602,942,35],[0x375fef0c939726,0x9c0c38a3e2db64,-0xdaa90ef5a46ca,-0xadc040aab3602b,0xbc5c25d01c9821,-0x70179551c79551,0x8eb88f8cf0cf26,-0x9fb924b09ced8c,0x18a92f50fbeeb7,-0x1a289b093414c,-0x180433499706,0x1f284b938cb,-190560773128,-18203037250,-134886367,-75818412,-13698084,-706861,-42024,-13850,189,11],[0x37e083411509f3,-0x61791ffa3f3d76,0x2785113407a376,-0x5f008e1ad9b0a0,0xc8276888b8f39,-0xda3b6ed890fa,0xf598b9fc108,-0x1e462a39c86,-817146426337,84559416232,-5156085200,-379675368,39073197,-3346076,-177324,3206,139,7],[-0x5108312e1913,0x2a076cc9540d,-0x87553e126aa,827709383719,25766907651,-15612636533,386719654,-11381026,11168141,-3389414,220730,9,-85,1],[3167236524,-1426379858,248924406,-11237546,-3885032,891777,-65026,-6,-3,1],[43,-17,3]],36067436609792632265186786355893843975391125229461861207900160,0x161a503241248a0db0d79cd950cbb3ba5bedb200118198⟩
set_option maxRecDepth 100000 in
def dtD_39 : List (SF6 × Ev) := [
(⟨pk2 290 77 [[29359325349,2592357819,105311404,-1827839,-15737,268,67,-9,1],[152469,10332,-432,3]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,714361*2^47,660411*2^55,464545*2^56,223,19,14⟩,.t 5 28 114),
(⟨pk2 290 77 [[28603935183,2498839761,99406158,-1934887,-16340,358,66,-9],[146969,9712,-443,3],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,847357*2^50,890775*2^55,579141*2^56,225,60,25⟩,.t 3 31 114),
(⟨pk2 290 77 [[14194074408,1247676742,50645945,-864225,-5691,147,30,-4,1],[73382,4968,-205,2]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,61909*2^57,572899*2^57,107321*2^59,103,26,15⟩,.t 2 33 114),
(⟨pk2 290 77 [[14481164215,1317088186,58318823,-430584,6651,226,33,-4],[77465,5816,-139,4]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,101443*2^58,862795*2^57,543677*2^57,114,49,23⟩,.t 1 34 114)]
set_option maxRecDepth 100000 in
def fD_41 : Sf := ⟨⟨pk2 290 77 [[0x10000000010116898c4b99fea7116,-0xd457aba583f4bd8a6a8,0x1cc2afdab69432300256,-0x150b16ccf8d28e38247b,-0x1c0d069aab90f869c4e6,0xd3b4c5e79afd36120b6,0x89de7e77209ff1ef6d1,-0x13c5b1905cf2115f517,0xe32ce05d202f8a36c7a,-0x1247013040433fbda6ab,-0x3a65bd2922963174448,-0x307388d39ba859c47f0,0x87d82c7bd7eccf96d5,-0xd4ca40aedda5e90de,-0x2772a1993c60343a0,-0x2b16f4d58752f061,-0x3be5be1165d0bb5,-0x3d369ed0d327c1,-0x4e31e8255c258,-0x77803961f7fa,-0xb93b5c38367,-0xf6f08ec3fc,-91679583452,3996572078,53971492,-18397068,-1526766,-253820,-69487],[-0x18e4f76f01ba2282db01,-0x1a3669c20b92a259282a,0x21ed92195a6c1885e036,0xc982023548cf7f67243,-0x1cf0e990e08235ea1945,-0x14a5c54fb9904d0cfe62,0x17110bece990ed421e09,-0x18c0b8aecb7822b553d0,0x48644fc76bbb5df924c,-0x480bab24fc0144575f,-0x3dd9533b375f62437,0x638c5d0128a54cda,-0x736a9df639f1fd4,-0xa58a5391531148,0x1abea480d0d4d,-0x8a728517103c,-0x1de5ed3149b1,-0x1511ae1b811,-128920961653,-26636989419,-438046719,-195778856,-11804313,-1671799,-280655,-30271,-3414,-506,-125],[-0x9adb6db6ea31d9bb4ee,-0xe437960d39227f4ca03,0x705074663039a8ed8d3,-0xd9c85e94a78740994c3,0x26bc5962efe12d30c24,-0x23d2e993cd30ed65a9,0x29eb834f9f6a9f806,-0x50255507a21e1843,-0x1f0dd3ce54ff70ee,0x397555b226dd27c,-0x3472c3b5ddd548,-0x38ebbc4ed8021,0x709626fcfd35,-0x7f6b4ab03e1,-890921015149,76605794338,-2964890916,-514022143,-6168601,-3376244,-365541,-35843,-6206,-878,-159,-92,-86,-84,-84],[-0xd6599780876906751,0x717466a8471193904,-0x174ea5e3e35e9a12d,0x236f40232f9ad1a1,0xf6549e3712aebd,-0xa067743fac2dd9,0x4f963d96ee9c2,-0x91333f8bea6,0x1c66ded0d671,-0x821e144553e,88150453101,74830665130,-3547874669,-98524105,-25052129,-11110290,1014722,-100523,-10750,327,-170,-96,-84,-84,-84,-84,-84,-84,-84]],pk2 290 77 [[0x3e190cf9dee1f164d5fdfa10f9bea,-0x588db3e0c7768697f400b8e957c6,0x3c27f3df39daa0beb0fc31bc9b6,0x161e9add82ab7185640c2dba1,-0x526dd1044283c711194c2a55b,0x7b5d13c19bb9926d059543b0,-0x6554257d81b4cb1aac05ff3,0xd4364bcc03952ecd36596,0x54c88f1d89b6934e4ad36,-0x7e26c3720133fe56eb72,0xa150ca6ff7873306b9f,0x1c27682f0b0e4a645c4,-0x425e2a210aa097b12f,0x6806a6362a8fedc4e,0x174958a08a0a360eb,0x214197781990c5a7,0x3129162c4898448,0x399c8fe8244612,0x4afbd7fac7e20,0x6bd58a0dd9bd,0xa18804a7c1c,970526941961,84136327519,462887028,114007768,20102295,1694956,235824,57105],[-0x15554366fc3dade93eb52f40d,0x21960500a6391777db8038e7,-0x754cee62e4cf20d4c8b2b9,-0x4b92939c26c0696ee2a0b7,0xa4f24b1e89d04336e9aae,-0xa53070f9dd0a0108e258,-0xc759e1611f17fdf9af9,0x152e620fb742a1578ebd,-0x24eceda842538c8456c,0x1f60c42129ce4af255,0x25140164996f60e8d,-0x234d09b35f5e99e4,0x3b3e86b95f83d47,0x68b88d40feeae0,0x2649d9d29e608,0x761a05e3e501,0x141bf0b2dd58,0x162aa24b147,140543137158,16415527467,1096294436,198389762,12752560,1650126,250439,27246,3010,383,51],[0x48e90761935904359151,0x7a9dad94f7cd514eccc,-0x3d7eb8506848543ad72,0xf0f01218e4c17d6a4df,-0x13ed59e90b30519c0e3,0xf400992893a555623,-0x1675dbf588469ab80,0x2ab81f89408a8715,0x11c774fdf43fda59,-0x19ddcb2d4cd3129,0x1955ea6ce45f19,0x221b186fd195c,-0x2c55b781623e,0x3f472774817,658850430629,-42598900915,2611839702,419645497,11681449,3160436,338539,34196,5393,703,83,21,16,16,16],[0x7800a66b6fe05cd0c,-0x3d165d1a552c8e9c7,0xbe8ec04bced58821,-0x106ea5541166b87a,-0xc16e6a2a2444f2,0x519cc5f5896703,-0x135146422f9e7,0xe8f111b8330,-0xddc4081c2da,0x420c5d22639,163895577364,-53232881009,2163559267,79149653,22699495,8953195,-679511,78864,8820,-179,87,25,15,15,15,15,16,16,15]],pk2 290 77 [[0x3029abbcab76bb4e59eea1d418642,-0x652fc99ad1ad7712877a9283f87e,0x76a59ff88208c5afb61d194a5e9,-0x39e35332c5b15fc9427b253369,-0x55149aecd882ff5c2ad711aff,0xee1e9d15bbaf33b0061353bc,-0x1260c18a99136c75bc38a7e9,0xacd92130e0960a33471427,0x613ffff83a4813e94600e,-0x177a9989b2ff1a001a595,0x1cb9aaf9e11eb8780de9,0x48e98233a5adc1790,-0x557b589fd46771cd8,0x45e48b4101622294,0x163a67966a1c19a9,0x27e01a7828a50db,0x3f610a8efb8dd8,0x551e8b8ff9437,0x71b8b8f4cda6,0x9ffe89e8e0f,0xec91d26e67,90578964299,7889150224,300233729,21540517,2057390,183914,20836,3958],[-0x1860611705ec50fe0f49ae2e6,0x3e6c805e9318b88bf66ef0a5,-0x3888d30363f74150d086ad5,-0x41ee1c6ae7cb888f6d7cae,0x1283fa2e9b4b3d32c5f8ea,-0x1e8150521241b8c28835a,0x1abdf822e240b0f8b37a,0x1b4e030b79e67a433a8,-0x1adf4fc985499b70dc,0x17feeed388ec0362b,0x239651b179410068,-0xaed425b93aa72d,0x358710fedb6294,0x735246803ac94,0x5e20e0c10ab7,0xacc34042e29,0x17d97a4b319,146855753184,13685361741,1399535138,112414972,17520648,1580109,178752,22387,2406,233,2,-25],[0x75891524413b681d1cdd,-0xf1d53568428d0c8d2db,-0x244eb00f85c899f576,0x173ba373ec5198bf7d7,-0xaf5bfca825c12b71e,0xe03887553619750f,-0x133933a17aeeaf51,0x268149e15b0f75b,0x10b4ecbe28d3241,-0x10c762ef373e0e,0x152aca4f2c264,0x21c8f3ed32ac,-0x14a76da457e,245767095492,49745517881,-994357713,174715177,32496961,2307611,301271,33772,3505,426,27,-24,-29,-30,-28,-28],[0x6cce94e83cc72aae,-0x3532f017c4160cb4,0x9bfc78ed7bb53c6,-0xa53a51e2da1aff,-0xbfcd82ec474ae,0x420f56a3a7f71,0x725a6e7f737,0x17acf381d41,-681948262108,236296869138,27961419417,-2015383308,105051134,6974595,2133197,667887,-19502,5128,638,-18,-23,-27,-28,-28,-30,-31,-32,-31,-31]],0x9be1c21e4aa502214e98,0x9c36ab28676069ca0a39,0x2a0f8cf5e181c4ad511f⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_40 : List SF6 := [
⟨pk2 290 77 [[8114709726,814539047,44950126,769520,55583,2636,152,17,11]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,379875*2^58,467069*2^59,781813*2^57,63,28,16⟩,
⟨pk2 290 77 [[7695134288,803493807,48978702,1374953,95971,5196,342,6,-9],[95164,9765,266,34,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,256135*2^60,725921*2^59,502931*2^58,58,36,20⟩]
set_option maxRecDepth 100000 in
def eD : St := fD_41.out
set_option maxRecDepth 100000 in
def runA_0 : runU fd cfgA dtA_0 sA_0 sA_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_1 : runU fd cfgA dtA_1 sA_1 sA_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_2 : runU fd cfgA dtA_2 sA_2 sA_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_3 : runU fd cfgA dtA_3 sA_3 sA_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_4 : runU fd cfgA dtA_4 sA_4 sA_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_5 : runU fd cfgA dtA_5 sA_5 sA_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_6 : runU fd cfgA dtA_6 sA_6 sA_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_7 : runU fd cfgA dtA_7 sA_7 sA_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_8 : runU fd cfgA dtA_8 sA_8 sA_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_9 : runU fd cfgA dtA_9 sA_9 sA_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_10 : runU fd cfgA dtA_10 sA_10 sA_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_11 : runU fd cfgA dtA_11 sA_11 sA_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_12 : runU fd cfgA dtA_12 sA_12 sA_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_13 : runU fd cfgA dtA_13 sA_13 sA_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_14 : runU fd cfgA dtA_14 sA_14 sA_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_15 : runU fd cfgA dtA_15 sA_15 sA_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_16 : run6 fd cfgA dtA_16 sA_16.s fA_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_0 : runU fd cfgB dtB_0 sB_0 sB_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_1 : runU fd cfgB dtB_1 sB_1 sB_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_2 : runU fd cfgB dtB_2 sB_2 sB_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_3 : runU fd cfgB dtB_3 sB_3 sB_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_4 : runU fd cfgB dtB_4 sB_4 sB_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_5 : runU fd cfgB dtB_5 sB_5 sB_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_6 : runU fd cfgB dtB_6 sB_6 sB_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_7 : runU fd cfgB dtB_7 sB_7 sB_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_8 : runU fd cfgB dtB_8 sB_8 sB_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_9 : runU fd cfgB dtB_9 sB_9 sB_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_10 : runU fd cfgB dtB_10 sB_10 sB_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_11 : runU fd cfgB dtB_11 sB_11 sB_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_12 : runU fd cfgB dtB_12 sB_12 sB_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_13 : runU fd cfgB dtB_13 sB_13 sB_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_14 : run6 fd cfgB dtB_14 sB_14.s fB_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_0 : runU fd cfgD dtD_0 sD_0 sD_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_1 : runU fd cfgD dtD_1 sD_1 sD_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_2 : runU fd cfgD dtD_2 sD_2 sD_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_3 : runU fd cfgD dtD_3 sD_3 sD_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_4 : runU fd cfgD dtD_4 sD_4 sD_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_5 : runU fd cfgD dtD_5 sD_5 sD_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_6 : runU fd cfgD dtD_6 sD_6 sD_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_7 : runU fd cfgD dtD_7 sD_7 sD_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_8 : runU fd cfgD dtD_8 sD_8 sD_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_9 : runU fd cfgD dtD_9 sD_9 sD_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_10 : runU fd cfgD dtD_10 sD_10 sD_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_11 : runU fd cfgD dtD_11 sD_11 sD_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_12 : runU fd cfgD dtD_12 sD_12 sD_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_13 : runU fd cfgD dtD_13 sD_13 sD_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_14 : runU fd cfgD dtD_14 sD_14 sD_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_15 : runU fd cfgD dtD_15 sD_15 sD_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_16 : runU fd cfgD dtD_16 sD_16 sD_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_17 : runU fd cfgD dtD_17 sD_17 sD_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_18 : runU fd cfgD dtD_18 sD_18 sD_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_19 : runU fd cfgD dtD_19 sD_19 sD_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_20 : runU fd cfgD dtD_20 sD_20 sD_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_21 : runU fd cfgD dtD_21 sD_21 sD_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_22 : runU fd cfgD dtD_22 sD_22 sD_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_23 : runU fd cfgD dtD_23 sD_23 sD_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_24 : runU fd cfgD dtD_24 sD_24 sD_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_25 : runU fd cfgD dtD_25 sD_25 sD_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_26 : runU fd cfgD dtD_26 sD_26 sD_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_27 : runU fd cfgD dtD_27 sD_27 sD_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_28 : runU fd cfgD dtD_28 sD_28 sD_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_29 : runU fd cfgD dtD_29 sD_29 sD_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_30 : runU fd cfgD dtD_30 sD_30 sD_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_31 : runU fd cfgD dtD_31 sD_31 sD_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_32 : runU fd cfgD dtD_32 sD_32 sD_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_33 : runU fd cfgD dtD_33 sD_33 sD_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_34 : runU fd cfgD dtD_34 sD_34 sD_35 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_35 : runU fd cfgD dtD_35 sD_35 sD_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_36 : runU fd cfgD dtD_36 sD_36 sD_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_37 : runU fd cfgD dtD_37 sD_37 sD_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_38 : runU fd cfgD dtD_38 sD_38 sD_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_39 : runU fd cfgD dtD_39 sD_39 sD_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_40 : run6 fd cfgD dtD_40 sD_40.s fD_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
def pfd : fd.pure = true := by decide +kernel
set_option maxRecDepth 100000 in
def kA : cfgOk cfgA = true := by decide +kernel
set_option maxRecDepth 100000 in
def iA : iniOk fd cfgA bxA stA_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def jA : startOk cfgA stA_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem guA : GoesU fd cfgA sA_0 sA_16 :=
  (((((((((((((((goesU_of kA pfd (by simp [dtA_0]) runA_0).trans
    (goesU_of kA pfd (by simp [dtA_1]) runA_1)).trans
    (goesU_of kA pfd (by simp [dtA_2]) runA_2)).trans
    (goesU_of kA pfd (by simp [dtA_3]) runA_3)).trans
    (goesU_of kA pfd (by simp [dtA_4]) runA_4)).trans
    (goesU_of kA pfd (by simp [dtA_5]) runA_5)).trans
    (goesU_of kA pfd (by simp [dtA_6]) runA_6)).trans
    (goesU_of kA pfd (by simp [dtA_7]) runA_7)).trans
    (goesU_of kA pfd (by simp [dtA_8]) runA_8)).trans
    (goesU_of kA pfd (by simp [dtA_9]) runA_9)).trans
    (goesU_of kA pfd (by simp [dtA_10]) runA_10)).trans
    (goesU_of kA pfd (by simp [dtA_11]) runA_11)).trans
    (goesU_of kA pfd (by simp [dtA_12]) runA_12)).trans
    (goesU_of kA pfd (by simp [dtA_13]) runA_13)).trans
    (goesU_of kA pfd (by simp [dtA_14]) runA_14)).trans
    (goesU_of kA pfd (by simp [dtA_15]) runA_15)
set_option maxRecDepth 100000 in
theorem gfA : GoesF fd cfgA sA_16.s fA_17 :=
  goes6_of kA (by simp [dtA_16]) runA_16
set_option maxRecDepth 100000 in
theorem okA : RunOk fd cfgA bxA stA_0 eA := ⟨kA, iA, by decide +kernel, GoesU.goes jA guA gfA⟩
set_option maxRecDepth 100000 in
def kB : cfgOk cfgB = true := by decide +kernel
set_option maxRecDepth 100000 in
def iB : iniOk fd cfgB bxB stB_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def jB : startOk cfgB stB_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem guB : GoesU fd cfgB sB_0 sB_14 :=
  (((((((((((((goesU_of kB pfd (by simp [dtB_0]) runB_0).trans
    (goesU_of kB pfd (by simp [dtB_1]) runB_1)).trans
    (goesU_of kB pfd (by simp [dtB_2]) runB_2)).trans
    (goesU_of kB pfd (by simp [dtB_3]) runB_3)).trans
    (goesU_of kB pfd (by simp [dtB_4]) runB_4)).trans
    (goesU_of kB pfd (by simp [dtB_5]) runB_5)).trans
    (goesU_of kB pfd (by simp [dtB_6]) runB_6)).trans
    (goesU_of kB pfd (by simp [dtB_7]) runB_7)).trans
    (goesU_of kB pfd (by simp [dtB_8]) runB_8)).trans
    (goesU_of kB pfd (by simp [dtB_9]) runB_9)).trans
    (goesU_of kB pfd (by simp [dtB_10]) runB_10)).trans
    (goesU_of kB pfd (by simp [dtB_11]) runB_11)).trans
    (goesU_of kB pfd (by simp [dtB_12]) runB_12)).trans
    (goesU_of kB pfd (by simp [dtB_13]) runB_13)
set_option maxRecDepth 100000 in
theorem gfB : GoesF fd cfgB sB_14.s fB_15 :=
  goes6_of kB (by simp [dtB_14]) runB_14
set_option maxRecDepth 100000 in
theorem okB : RunOk fd cfgB bxB stB_0 eB := ⟨kB, iB, by decide +kernel, GoesU.goes jB guB gfB⟩
set_option maxRecDepth 100000 in
def kD : cfgOk cfgD = true := by decide +kernel
set_option maxRecDepth 100000 in
def iD : iniOk fd cfgD bxD stD_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def jD : startOk cfgD stD_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem guD : GoesU fd cfgD sD_0 sD_40 :=
  (((((((((((((((((((((((((((((((((((((((goesU_of kD pfd (by simp [dtD_0]) runD_0).trans
    (goesU_of kD pfd (by simp [dtD_1]) runD_1)).trans
    (goesU_of kD pfd (by simp [dtD_2]) runD_2)).trans
    (goesU_of kD pfd (by simp [dtD_3]) runD_3)).trans
    (goesU_of kD pfd (by simp [dtD_4]) runD_4)).trans
    (goesU_of kD pfd (by simp [dtD_5]) runD_5)).trans
    (goesU_of kD pfd (by simp [dtD_6]) runD_6)).trans
    (goesU_of kD pfd (by simp [dtD_7]) runD_7)).trans
    (goesU_of kD pfd (by simp [dtD_8]) runD_8)).trans
    (goesU_of kD pfd (by simp [dtD_9]) runD_9)).trans
    (goesU_of kD pfd (by simp [dtD_10]) runD_10)).trans
    (goesU_of kD pfd (by simp [dtD_11]) runD_11)).trans
    (goesU_of kD pfd (by simp [dtD_12]) runD_12)).trans
    (goesU_of kD pfd (by simp [dtD_13]) runD_13)).trans
    (goesU_of kD pfd (by simp [dtD_14]) runD_14)).trans
    (goesU_of kD pfd (by simp [dtD_15]) runD_15)).trans
    (goesU_of kD pfd (by simp [dtD_16]) runD_16)).trans
    (goesU_of kD pfd (by simp [dtD_17]) runD_17)).trans
    (goesU_of kD pfd (by simp [dtD_18]) runD_18)).trans
    (goesU_of kD pfd (by simp [dtD_19]) runD_19)).trans
    (goesU_of kD pfd (by simp [dtD_20]) runD_20)).trans
    (goesU_of kD pfd (by simp [dtD_21]) runD_21)).trans
    (goesU_of kD pfd (by simp [dtD_22]) runD_22)).trans
    (goesU_of kD pfd (by simp [dtD_23]) runD_23)).trans
    (goesU_of kD pfd (by simp [dtD_24]) runD_24)).trans
    (goesU_of kD pfd (by simp [dtD_25]) runD_25)).trans
    (goesU_of kD pfd (by simp [dtD_26]) runD_26)).trans
    (goesU_of kD pfd (by simp [dtD_27]) runD_27)).trans
    (goesU_of kD pfd (by simp [dtD_28]) runD_28)).trans
    (goesU_of kD pfd (by simp [dtD_29]) runD_29)).trans
    (goesU_of kD pfd (by simp [dtD_30]) runD_30)).trans
    (goesU_of kD pfd (by simp [dtD_31]) runD_31)).trans
    (goesU_of kD pfd (by simp [dtD_32]) runD_32)).trans
    (goesU_of kD pfd (by simp [dtD_33]) runD_33)).trans
    (goesU_of kD pfd (by simp [dtD_34]) runD_34)).trans
    (goesU_of kD pfd (by simp [dtD_35]) runD_35)).trans
    (goesU_of kD pfd (by simp [dtD_36]) runD_36)).trans
    (goesU_of kD pfd (by simp [dtD_37]) runD_37)).trans
    (goesU_of kD pfd (by simp [dtD_38]) runD_38)).trans
    (goesU_of kD pfd (by simp [dtD_39]) runD_39)
set_option maxRecDepth 100000 in
theorem gfD : GoesF fd cfgD sD_40.s fD_41 :=
  goes6_of kD (by simp [dtD_40]) runD_40
set_option maxRecDepth 100000 in
theorem okD : RunOk fd cfgD bxD stD_0 eD := ⟨kD, iD, by decide +kernel, GoesU.goes jD guD gfD⟩
set_option maxRecDepth 100000 in
def f0 : finOk fd cfgA eA ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m0 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v0 : cov cfgA eA bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar0 : ArOk fd cfgA eA cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f0, m0, v0⟩
set_option maxRecDepth 100000 in
def f1 : finOk fd cfgA eA ggA (2 ^ 40) bxB.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m1 : cmpt cfgB bxB stB_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v1 : cov cfgA eA bxB = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar1 : ArOk fd cfgA eA cfgB bxB stB_0 ggA (2 ^ 40) := ⟨rfl, f1, m1, v1⟩
set_option maxRecDepth 100000 in
def f2 : finOk fd cfgB eB ggD (2 ^ 40) bxD.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m2 : cmpt cfgD bxD stD_0 ggD (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v2 : cov cfgB eB bxD = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar2 : ArOk fd cfgB eB cfgD bxD stD_0 ggD (2 ^ 40) := ⟨rfl, f2, m2, v2⟩
set_option maxRecDepth 100000 in
def f3 : finOk fd cfgD eD ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m3 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v3 : cov cfgD eD bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar3 : ArOk fd cfgD eD cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f3, m3, v3⟩

set_option maxRecDepth 100000 in
theorem fd_ok : FdOk fd := Fd.ok_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem chaotic : ∃ Φ, CF fd Φ ∧ 0 < Dynamics.coverEntropy (Φ 1) (Kinv Φ Box) := by
  obtain ⟨Φ, C⟩ := exists_CF fd_ok
  exact ⟨Φ, C, ent4_of C okA okB okD okA ar0 ar1 ar2 ar3 ar0 ar1 rfl (by decide +kernel)⟩
end Chem

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_chem_chaos_six_terms_few_quadratic.main) := fun H => by
  obtain ⟨Φ, C, h⟩ := Chem.chaotic
  obtain ⟨h1, h2, h3⟩ := Chem.chaos_data C
  exact H (Chem.sysP Chem.fd) (Chem.sysP_cds (by decide +kernel)) (fun i d hd => Chem.sysP_deg (F := Chem.fd) i d hd)
    (by
      show ∑ i, (Chem.sysP Chem.fd i).support.card = 6
      simp only [Chem.sysP_card (F := Chem.fd) (by decide)]
      decide +kernel)
    (Or.inr (by
      show ∑ i, ((Chem.sysP Chem.fd i).support.filter fun d => (∑ j, d j) = 2).card = 3
      simp only [Chem.sysP_card2 (F := Chem.fd) (by decide)]
      decide +kernel))
    ⟨_, Φ, h1, h2, h3, h⟩

