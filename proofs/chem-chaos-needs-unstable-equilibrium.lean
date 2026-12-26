import OMAStatements.S_chem_chaos_needs_unstable_equilibrium

/-!
Problem: Must a chaotic chemical system with at most seven terms have an unstable equilibrium?
Upstream: statements/chem-chaos-needs-unstable-equilibrium.lean (declaration OMA.S_chem_chaos_needs_unstable_equilibrium.main)
Credit: @djinyus

DISPROOF. The system

  x' = (3 + 2057 x^2 - 2500 x y) / 2500
  y' = (780 x^2 - 574 y z) / 2500
  z' = (1852 y - 500 z) / 2500

is a quadratic chemical system with 7 monomials. It has no equilibrium at all, stable or unstable, and it is
chaotic in the sense of the problem: its flow has a compact invariant set in the nonnegative octant on which
the time-one map has positive entropy.

No equilibrium (`no_eq`): y' = z' = 0 gives 390000 x^2 = 1063048 y^2, and then x' = 0 reads
1063048 (3 + 2057 x^2)^2 = 6250000 * 390000 x^4, where the left side is larger for every x.
So the answer does not depend on how stability of an equilibrium is defined.

Chaos. On the section `x = 1` there is a return map with a saddle fixed point near (y, z) = (0.344, 0.805) whose
unstable curve comes back to it. Seven thin boxes around pieces of that curve have return maps
`A → {A, B}`, `B → C1 → C2 → C3 → C4 → D → {A, B}`, each stretching a box across its targets (`ent7_of`).
Every sequence of the two loops is then realised by a complete orbit, and the entropy is positive.
The seven runs are enclosed by Taylor polynomials in time and in the two box coordinates, with integer
coefficients packed into one integer and an error box in a moving frame, checked by kernel computation.

Source: proofs/chem-chaos-seven-terms-all-factorable.lean by @agi2029. The whole verified integrator and the
horseshoe argument (everything before `ent7_of`) are taken from that proof; only theorems not needed here were left out.
New here: the system, `ent7_of`, `fd`, `no_eq` and the data.

Scope. This settles the question as stated, with one explicit system. No claim is made about systems with
fewer monomials.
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

/-- the chain `A → {A, B}`, `B → C1 → C2 → C3 → C4 → D → {A, B}` -/
theorem ent7_of {F : Fd} {Φ} (C : CF F Φ) {cA cB c1 c2 c3 c4 cD : Cfg} {bA bB b1 b2 b3 b4 bD : Bx}
    {sA sB s1 s2 s3 s4 sD eA eB e1 e2 e3 e4 eD : St} {gH g1 g2 g3 g4 gD : Crv} {B0 : ℕ}
    (A : RunOk F cA bA sA eA) (B : RunOk F cB bB sB eB) (R1 : RunOk F c1 b1 s1 e1) (R2 : RunOk F c2 b2 s2 e2)
    (R3 : RunOk F c3 b3 s3 e3) (R4 : RunOk F c4 b4 s4 e4) (D : RunOk F cD bD sD eD)
    (l1 : ArOk F cA eA cA bA sA gH B0) (l2 : ArOk F cA eA cB bB sB gH B0)
    (k1 : ArOk F cB eB c1 b1 s1 g1 B0) (k2 : ArOk F c1 e1 c2 b2 s2 g2 B0) (k3 : ArOk F c2 e2 c3 b3 s3 g3 B0)
    (k4 : ArOk F c3 e3 c4 b4 s4 g4 B0) (k5 : ArOk F c4 e4 cD bD sD gD B0)
    (l3 : ArOk F cD eD cA bA sA gH B0) (l4 : ArOk F cD eD cB bB sB gH B0)
    (hq : cB.q = cA.q) (hd : (bA.cI + bA.rI < bB.cI - bB.rI) ∨ (bB.cI + bB.rI < bA.cI - bA.rI)) :
    0 < Dynamics.coverEntropy (Φ 1) (Kinv Φ Box) := by
  obtain ⟨_, hA⟩ := A.g
  obtain ⟨_, hB⟩ := B.g
  obtain ⟨_, h1⟩ := R1.g
  obtain ⟨_, h2⟩ := R2.g
  obtain ⟨_, h3⟩ := R3.g
  obtain ⟨_, h4⟩ := R4.g
  obtain ⟨_, hD⟩ := D.g
  have pB := ((((pc_of C B hB k1.f).comp C.F (pc_of C R1 h1 k2.f)).comp C.F (pc_of C R2 h2 k3.f)).comp C.F
    (pc_of C R3 h3 k4.f)).comp C.F (pc_of C R4 h4 k5.f) |>.comp C.F (pc_of C D hD l3.f)
  have hdis : Disjoint (bset cA bA sA) (bset cB bB sB) := by
    rcases hd with hd | hd
    · exact disj_of (ini_of (cfgOk_spec A.k) A.i) (ini_of (cfgOk_spec B.k) B.i) hq hd
    · exact (disj_of (ini_of (cfgOk_spec B.k) B.i) (ini_of (cfgOk_spec A.k) A.i) hq.symm hd).symm
  have m0 := ((((link_of C B.k R1.k B.i R1.i k1.q B.h hB k1.f k1.m k1.v).comp C.F
    (link_of C R1.k R2.k R1.i R2.i k2.q R1.h h1 k2.f k2.m k2.v)).comp C.F
    (link_of C R2.k R3.k R2.i R3.i k3.q R2.h h2 k3.f k3.m k3.v)).comp C.F
    (link_of C R3.k R4.k R3.i R4.i k4.q R3.h h3 k4.f k4.m k4.v)).comp C.F
    (link_of C R4.k D.k R4.i D.i k5.q R4.h h4 k5.f k5.m k5.v)
  exact two_ent C.F isCompact_Icc (by unfold rh; norm_num) (pc_of C A hA l1.f) pB
    (hdis.mono_right (fun p hp => hp.1.1.1.1.1))
    (link_of C A.k A.k A.i A.i l1.q A.h hA l1.f l1.m l1.v) (link_of C A.k B.k A.i B.i l2.q A.h hA l2.f l2.m l2.v)
    (m0.comp C.F (link_of C D.k A.k D.i A.i l3.q D.h hD l3.f l3.m l3.v))
    (m0.comp C.F (link_of C D.k B.k D.i B.i l4.q D.h hD l4.f l4.m l4.v))

def fd : Fd := ⟨2500,⟨3,0,0,0,2057,-2500,0,0,0,0⟩,⟨0,0,0,0,780,0,0,0,-574,0⟩,⟨0,0,1852,-500,0,0,0,0,0,0⟩⟩

/-- the system has no equilibrium at all -/
lemma no_eq (p : Fin 3 → ℝ) (h : ∀ i, MvPolynomial.eval p (sysP fd i) = 0) : False := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [sysP_eval] at h0 h1 h2
  simp only [pf, Fd.row, fd, Row.ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  push_cast at h0 h1 h2
  have e0 : 3 + 2057 * p 0 ^ 2 = 2500 * (p 0 * p 1) := by linarith
  have e1 : 780 * p 0 ^ 2 = 574 * (p 1 * p 2) := by linarith
  have e2 : 1852 * p 1 = 500 * p 2 := by linarith
  have e3 : 390000 * p 0 ^ 2 = 1063048 * p 1 ^ 2 := by linear_combination 500 * e1 - 574 * p 1 * e2
  have e4 : 1063048 * (3 + 2057 * p 0 ^ 2) ^ 2 = 6250000 * p 0 ^ 2 * (390000 * p 0 ^ 2) := by
    rw [e3, e0]; ring
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 0 ^ 2)]

set_option maxRecDepth 100000 in
def ggH : Crv := ⟨412121094540293430570909696,51,[1061550972310036611764060160,-129281722437294167183851520,22836779602642133302902784,-3042592779498104930959360,576682982918380343787520,-131249891276370491736064,32832391486028092801024,-8632347306171895382016,2342602031479566368768,-513926483266676719616,79567618728232222720]⟩
set_option maxRecDepth 100000 in
def ggC1 : Crv := ⟨534293776042812195179855872,194,[780371807055661140409319424,-1576235609761834084597760,496110497978595810476032,-5745560450657272463360,143384420880310337536,-1697461059239018496,46287775229542400]⟩
set_option maxRecDepth 100000 in
def ggC2 : Crv := ⟨351301706468698742360899584,205,[2478523479263206520366563328,103634456907982804134920192,-15600607437602174229544960,4129492098133973002092544,-1374277599685413254987776,513531541067027082903552,-205810099839576427200512,86453523930026325573632,-37564226657010061410304,14420166933268920270848,-4697655798826040033280,1113077812775023017984,-143739260457925476352]⟩
set_option maxRecDepth 100000 in
def ggC3 : Crv := ⟨691524906600970809247793152,691,[1012579152582596085785034752,6589821494077293189922816,66662627249686514237440,-21038755053221869256704,-12539401286259671302144,-4594863163904110886912,-750179401504854638592]⟩
set_option maxRecDepth 100000 in
def ggC4 : Crv := ⟨422157830631086578863177728,216,[949645271344973706201923584,-20701405948348948100939776,742381225180128947994624,-11080366247763981107200,180792852171030790144,-4912522379143413760,471829683911000064]⟩
set_option maxRecDepth 100000 in
def ggD : Crv := ⟨430881731021895783856209920,103,[977708449560742169608716288,-49292851165884241879760896,4318850578171103427952640,-227714328804429605634048,16781299772795446624256,-1488816631306807934976,148048865415860846592]⟩
set_option maxRecDepth 100000 in
def cfgA : Cfg := ⟨240,81,11,216,90,34,30,32,4,16,2⟩
set_option maxRecDepth 100000 in
def bxA : Bx := ⟨432386965922956245274198016,20193270898209981112254464,446658521802161617108992⟩
set_option maxRecDepth 100000 in
def stA_0 : St := ⟨pk2 240 81 [[1237940039285380274899124224]],pk2 240 81 [[432386965922956245274198016,20193270898209981112254464]],pk2 240 81 [[967997360448281662363106124,-80216223727099293294965428,11798264815391905985489408,-1010402627231719696095635,122283883757679936654083,-15987963167187935388247,3679317676053387583704,-89729797215193390036,224080627204254448212,28701305176634526859,12633065246893613910],[446658521802161617108992]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsA_0 : Sf := ⟨stA_0, idF⟩
set_option maxRecDepth 100000 in
def fsA_1 : Sf := ⟨⟨(2 : ℤ) ^ 25 * pk2 240 81 [[68875886505320218268,-1110940938709060840,-64809281431378592,8904244495145433,-933555527835541,198153653913720,-3398786300176,1017275005118,1021314557264,209941907434,66146376298,4159255680,-173148371,15628256,464008,521576,32110,-2924,279,45,11,2],[-810351250740356,235407697079578,4291364993142,-492921210918,-8801965849,8865701022,633334108,-356098650,-194012033,-44646432,-13285774,-876638,43951,-1566,-126,-77,-6],[-336715907791,-44662873918,841043568,43787383,4162194,-2656052,-161583,38804,10034,1825,577,-15,-9],[29360180,2405063,-239716,-6589,244,148,-6,-1,1],[-277,228,37]],(2 : ℤ) ^ 25 * pk2 240 81 [[32737673792518161741,770420314600442011,-79835131758239970,6076314228013544,-701430708874524,146288024062386,-8023275019796,-765336565568,-380225492040,-83530634638,-27108857023,-937582749,39397326,-2207075,826815,46514,37672,4470,1615,294,49,4],[-3024004358855524,-74612445966957,12205149218113,-600871068883,54026603170,-11130235313,1126223887,46439890,15759685,3015259,1223669,-20702,235,-4,-170,-30,-8,-1],[91102790568,-5906398611,-748799300,41286147,-595650,-399751,-189021,6627,1268,199,38,-2,-2],[6885649,1527015,-6612,-5710,12,90,13,-1],[-523,-24,13,1]],(2 : ℤ) ^ 25 * pk2 240 81 [[38689654317352877472,-1151165727527341106,272853335884217449,-24421055274226940,2934043339687499,-358228380125710,93712258947609,-3536175101428,5224569833161,602921586326,285400700407,-2621065936,73363363,-11368642,558261,-282180,6019,1601,459,88,15,1],[9145708675019178,-204436004343012,6850340703126,-493989086671,78616934234,-17957084514,990652580,103436380,96817958,19773636,6546577,384366,488,25,-30,-3,-2],[232440241117,14958403729,-210124217,-2188229,-453358,132783,-29086,-3963,-1077,-293,-88,-8],[-1268615,47122,18208,-199,-13,8,4],[-51,-16]],239207,207932,162622⟩,⟨⟨-4096,530,38⟩,⟨-525,-4096,-552⟩,⟨-33,-557,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_0 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[113417,-1895,-565,30,-5,1],[-18]],⟨⟨-4096,506,42⟩,⟨-501,-4096,-653⟩,⟨-37,-658,4096⟩⟩,1494,767,320,103⟩,
⟨2 ^ 16 * pk2 240 81 [[95770,4634,142,1],[1]],⟨⟨-4096,530,38⟩,⟨-525,-4096,-552⟩,⟨-33,-557,4096⟩⟩,7591,3978,1737,75⟩,
⟨2 ^ 16 * pk2 240 81 [[82053,4059,172,0,1],[0,-1]],⟨⟨-4096,530,38⟩,⟨-525,-4096,-552⟩,⟨-33,-557,4096⟩⟩,24736,12965,5664,76⟩]
set_option maxRecDepth 100000 in
def fsA_2 : Sf := ⟨⟨(2 : ℤ) ^ 25 * pk2 240 81 [[108106490549405362272,-3942781642011315442,-107664392069875234,10413264198645544,-1091441407757847,251368877819211,12030537976382,8280349789504,6093422246675,1328046518251,413846552437,26911516317,-646523182,59602315,-431127,2850601,408151,111006,38355,8149,1445,163,8],[5677450226475892,1553809094212846,-61032273175725,42406149447095,-2821488256594,84964827014,670084200,-1366173239,-878650496,-175436907,-65016842,-715344,-56488,253923,21184,-1088,-15,-54,-14,-3,-1],[-2896252495573,-488225992928,-90843468099,-1547019486,1208707545,-34686053,20859097,-2723054,-210946,-139126,-41442,-9638,-1307,-156,-1],[-12605437,-65835656,-10775956,-4296727,-371762,-61151,-1061,658,16,32,5,1],[67075,28353,7836,1361,87,1,-4]],(2 : ℤ) ^ 25 * pk2 240 81 [[68830035570349695832,794524078587684264,-183596346889967519,10784988249156882,-1565186147807893,315445747199422,-8746699934545,2825053038224,2087918494218,555007150647,159556219806,19580872428,615845650,58854036,5493061,1982788,423394,86414,28741,6383,1186,151,11,1],[-5219242307164676,158383119463954,-102999159811102,29839905992905,199951859653,-75714373333,11107827902,-2294148120,-570393943,-206982912,-66923003,-8013857,-920417,65071,16837,-419,-94,-53,-15,-4,-1],[-1268369578191,-367454627188,-61815877865,-7784734239,369894399,-68996081,12653381,-779088,-139395,-46505,-16939,-4503,-692,-119,-9,-1],[144184898,21573551,8237217,-295512,-155158,-38109,-5562,363,4,30,7,2],[28223,16403,4650,1096,125,16]],(2 : ℤ) ^ 25 * pk2 240 81 [[57226733179760930735,616160801263927803,283350807829409136,-18181611565598878,2399330272802177,-241295928551388,83527012772433,-3435480905204,4723317633118,555775543720,261270407382,-532043544,368050089,22870157,3883143,326770,120335,21044,5853,1336,262,37,4],[4300087229403653,-859230286086848,-126451241140574,1035331724547,803083622287,-46190025345,6139561505,-719670470,75126629,-23670103,-5573081,-2338026,-374979,-49178,-995,-199,-49,-14,-4,-1],[311464545557,10485288234,4848785600,-2225238396,-119691174,-40093011,-161016,17515,-5955,5325,1483,273,55,-1,-1],[46621206,18627904,5585240,896167,79951,4134,-823,19,-2,4,1],[-736,372,48,54,11,3]],16613749,9804695,7803235⟩,⟨⟨-4096,599,15⟩,⟨-596,-4096,-301⟩,⟨-29,-303,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_1 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[70025,3876,196,3],[-3]],⟨⟨-4096,530,38⟩,⟨-525,-4096,-552⟩,⟨-33,-557,4096⟩⟩,263624,207936,162626,87⟩,
⟨2 ^ 16 * pk2 240 81 [[60686,3978,233,8,1],[-5,-2]],⟨⟨-4096,588,18⟩,⟨-586,-4096,-344⟩,⟨-31,-347,4096⟩⟩,1339321,867280,686298,78⟩,
⟨2 ^ 16 * pk2 240 81 [[53112,4205,296,19,1],[-7,-2,-1]],⟨⟨-4096,599,15⟩,⟨-596,-4096,-301⟩,⟨-29,-303,4096⟩⟩,5120860,2998440,2380698,74⟩]
set_option maxRecDepth 100000 in
def fsA_3 : Sf := ⟨⟨(2 : ℤ) ^ 30 * pk2 240 81 [[3800288139405857398,-359577634987013443,15975712210326647,-350463129428316,35081938977439,-5332818828207,1921916000896,348990505140,297539343162,42134661797,17822583829,-609381324,-41165229,7596448,-545003,101285,4924,5462,1258,143,24,-3],[872029958465162,61388181676106,-4250984148822,878759356598,-263593503007,36859099464,-3088713594,403832570,27497321,22889352,4609385,815620,-20179,5700,-1584,184,5,3,1],[-74332438310,19336876890,-510146965,763596598,-50302038,1213842,184909,-114701,11994,-5811,-146,105,27,6],[-49022119,-9598048,-1173492,-6156,37540,-1447,598,-132,3,-5,-1],[-3105,-3045,-552,-128,-1]],(2 : ℤ) ^ 30 * pk2 240 81 [[3373452353200420285,-156040173732283199,-3728930340398990,649957844820745,-72665046661814,13723488306863,-140982140358,342509305398,237247373158,40938001334,14580785310,89685849,-63919838,7067908,-123067,177709,30659,9686,2995,493,81,4],[191296325042179,60591002758160,-3884943363854,1641938957495,-211076677962,17192527123,-592208850,69971958,10082259,9099398,1516383,633812,-2748,10505,-714,25,11],[-135049733026,-7868608386,-1999074305,344400278,31696560,-4925560,957457,-221746,-2974,-10098,-2045,-270,-8,2,1],[-25210049,-8908462,-1034837,-179975,17236,-1565,391,-46,-5,-2,-1],[3740,-148,-30,-53,-7]],(2 : ℤ) ^ 30 * pk2 240 81 [[2578158862619566623,32296975420088182,5392975410583382,-477416752476264,47938218301187,-3231601223157,2477193728365,-35551457726,188728533922,28099815580,11202240270,285862353,9950609,1346071,158539,50931,13213,3051,948,198,35,4],[36823313473762,-23400451729672,-3426187516598,504432639371,9714739339,-1466768775,249139818,-39817087,-7014983,-2916664,-912012,-88355,-11289,1270,142,-19,-2,-1],[-21138188706,-7074667575,-1037773613,-138373149,5451379,-1330472,182519,-32316,-4080,-1960,-574,-121,-14,-2],[2882219,217557,112932,-16074,-2048,-494,-27,5],[1238,502,116,17,1]],445781887,254940386,204765302⟩,⟨⟨-4096,598,12⟩,⟨-596,-4096,-266⟩,⟨-27,-267,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_2 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[46979,4259,359,33,3],[-8,-3]],⟨⟨-4096,598,12⟩,⟨-596,-4096,-266⟩,⟨-27,-267,4096⟩⟩,17443759,9876912,7901467,71⟩,
⟨2 ^ 16 * pk2 240 81 [[42237,3078,204,19,2],[-8,-2]],⟨⟨-4096,598,12⟩,⟨-596,-4096,-266⟩,⟨-27,-267,4096⟩⟩,53362895,30214855,24171694,68⟩,
⟨2 ^ 16 * pk2 240 81 [[38759,-2040,-474,-54,-6],[4,3]],⟨⟨-4096,598,12⟩,⟨-596,-4096,-266⟩,⟨-27,-267,4096⟩⟩,155711394,88166080,70532311,66⟩]
set_option maxRecDepth 100000 in
def fsA_4 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 240 81 [[173991390467623066,-3046554185080556,97950860974105,-15431738070454,1366671413661,-119009100330,-9971050012,52127249354,6745587236,4655980659,777003885,151747456,-15482690,-108619,-110131,10863,-2382,671,32,34,5,1],[11629811735959,971949686755,111455573805,48729831450,-6799315069,674960492,-140481319,8842773,-5551242,-971,-112179,86454,14206,503,-87,-20,-2,-1],[-9782316063,-653316428,191110640,26274958,-738814,23993,-25897,-12547,-3714,-1305,-301,-35,6,1],[-2886390,-933713,-53429,7470,1535,74,0,-4,-1,-1],[-45,-188,-57,-6]],(2 : ℤ) ^ 34 * pk2 240 81 [[234928829085111012,-20399275577353654,1467133186588298,-144671184121573,15273815280669,-2170032334928,419591518295,-17973553752,21056470973,2105661532,1035447323,-59024055,-7665407,-92528,-19422,11252,1576,996,138,42,3],[42970176729341,-1680170444595,183460555102,5345408674,-2004361611,174639307,-7449103,15138663,4064824,1752101,415489,79645,2708,-127,-119,1,-1],[2794424476,577259482,80316327,10228222,-688418,27744,-29575,-1124,-1137,-133,-25,20,6,1],[-1626888,-316115,12645,9995,955,-9,-9,-3,-1],[-465,-226,-31,0,1]],(2 : ℤ) ^ 34 * pk2 240 81 [[215463973030342082,-11862609081897555,538668085953566,-68387402499233,6804069225570,-1126437597251,295041075757,-16621265402,16615351511,1309774823,811840748,-54295137,-1566287,-5042,20316,1895,1412,212,66,9,1],[39785617294179,2147673083158,45104780368,-19949715406,1323022316,-119281664,33290787,4968839,3358728,857873,242051,21238,-1627,-354,-20,1],[3924589638,865101196,10225091,-6393873,-29613,-9429,-1331,1789,586,248,70,17,2],[183434,154850,26853,1915,55,-10,-2],[-67,-21,0,1]],11623858412,5662993729,3307606555⟩,⟨⟨-4096,530,4⟩,⟨-529,-4096,-208⟩,⟨-23,-208,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_3 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[36783,-9709,-684,-47,1,-1],[26,6,1]],⟨⟨-4096,530,4⟩,⟨-529,-4096,-208⟩,⟨-23,-208,4096⟩⟩,450878266,265731884,208636899,84⟩,
⟨2 ^ 16 * pk2 240 81 [[35706,-7384,-898,-33,-2],[24,7,1]],⟨⟨-4096,530,4⟩,⟨-529,-4096,-208⟩,⟨-23,-208,4096⟩⟩,2048557142,997597746,783254524,55⟩,
⟨2 ^ 16 * pk2 240 81 [[35502,-175,-304,-29,-3],[6,3]],⟨⟨-4096,530,4⟩,⟨-529,-4096,-208⟩,⟨-23,-208,4096⟩⟩,6654760389,3217367369,1862393265,35⟩]
set_option maxRecDepth 100000 in
def fsA_5 : Sf := ⟨⟨(2 : ℤ) ^ 36 * pk2 240 81 [[22054628249371995,482243364819085,-39235737187331,3276363175283,-389300593895,1792492503,-15970321836,6121331154,-571185602,388314453,36076894,27937407,161724,-95757,-6801,-2386,-728,-185,-39,-8,-1],[-617015689680,81165156134,-26738452111,8345410640,-637409627,8975257,-12166933,-2639876,-1535861,-418339,-107974,-10056,977,34,10,-3],[-1609933276,-301538537,-1177119,2539891,73039,-28627,4267,-1584,-243,-146,-38,-11,-1],[-40766,-76141,-11387,-701,-5,7,2],[88,28,1]],(2 : ℤ) ^ 36 * pk2 240 81 [[48578314783056084,-3767623225800347,291992321596756,-24358197411779,2691046144663,-405051145533,69480090628,-1233104057,3123195120,522934410,184238261,7201108,-528824,23503,-8255,774,-149,76,2,4,1],[6757638332901,-564494293397,-8807786030,8072366365,-895635100,55332122,-10728438,1153276,-475833,10360,-16052,4065,405,83,-9,-2,-1],[-281874041,-121679270,-6641357,2817836,-153442,1670,-3744,-1145,-487,-161,-44,-7],[-258887,-90920,-9467,-49,44,1],[4,-9,-3]],(2 : ℤ) ^ 36 * pk2 240 81 [[66174651672833837,-2897012734817274,197584823350598,-16972490597911,2216136294194,-254952785874,77301812845,-2281756885,5128363436,589448275,279194030,-5549913,-160953,17274,4053,1115,398,104,27,6,1],[10026216162346,373103853843,25755020649,-3839920171,354190195,-12514363,5204266,1218771,750942,213033,60510,8272,335,6,-2],[640450681,168770910,6334472,-987273,30577,6229,-1827,-35,-63,-10,-3,1],[-62311,-2189,512,4,23,2],[-13,-8,-2]],43978417427,27600985163,12793845520⟩,⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_4 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[36172,3096,214,22,2],[-4,-1]],⟨⟨-4096,530,4⟩,⟨-529,-4096,-208⟩,⟨-23,-208,4096⟩⟩,11853179858,6115282908,3307607551,31⟩,
⟨2 ^ 16 * pk2 240 81 [[37712,3986,291,24,1,1],[-6,-1]],⟨⟨-4096,439,8⟩,⟨-439,-4096,-195⟩,⟨-13,-196,4096⟩⟩,19584160420,10625801793,5445722150,26⟩,
⟨2 ^ 16 * pk2 240 81 [[39987,4193,270,17,1],[-7,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,31375283862,19620872646,9027599757,21⟩]
set_option maxRecDepth 100000 in
def fsA_6 : Sf := ⟨⟨(2 : ℤ) ^ 38 * pk2 240 81 [[2404023700202260,138741213888999,-8234470539406,620046360020,-57304852133,7387663138,-3278517610,339439610,-189753529,-3468827,-5608324,2149844,196680,-16926,14,-399,-90,-38,-8,-2],[-179346058506,18799841456,-3197447642,697255240,16890833,-6406109,-255143,-511858,-162286,-63701,-14940,-2453,-10,-2,1],[-148065018,-41948894,-2099053,105242,32666,-4673,617,20,18,3,0,-1],[21739,-959,-912,-73,-6],[7,4,1]],(2 : ℤ) ^ 38 * pk2 240 81 [[7834910491655384,-694953564250304,41847301974603,-3151937886707,276839630697,-42475179805,5209154378,26933804,127395839,41160808,8884508,1273946,-104382,6901,-2269,-39,-112,-14,-6,-1],[992325790372,-111184126293,-12903340550,2577616577,-239505030,17947661,-2817342,124581,-173781,-25009,-10759,-820,-86,4],[-26463895,-31302597,-4638587,607867,-21476,-2070,143,-122,-37,-15,-4,-1],[-10807,-8294,-1168,22,3,-1],[5,1]],(2 : ℤ) ^ 38 * pk2 240 81 [[18608501803304169,-780811846366926,57300503054224,-4874702769114,616559885265,-80747886282,20202881380,-482915048,1315335648,165696516,73751867,-316058,5812,8445,218,188,46,18,4,1],[2440298754827,37057799426,2934066410,-836667000,56025644,-1828710,522499,202439,96790,30929,7726,1054,-10,1,-1],[85401877,23771982,521043,-270799,-9021,2666,-577,-63,-39,-11,-3],[-21364,-3524,-399,-98,-5,1]],79782900021,60629234133,58256875019⟩,⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_5 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[43004,4268,264,15],[-8,-2]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,43978430624,27600993447,12793849362,17⟩,
⟨2 ^ 16 * pk2 240 81 [[46998,4326,294,15,1],[-7,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,57479115272,36074063161,23427350103,12⟩,
⟨2 ^ 16 * pk2 240 81 [[52070,4298,358,21,2],[-7,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,69435776960,52505421208,50443791865,8⟩]
set_option maxRecDepth 100000 in
def fsA_7 : Sf := ⟨⟨(2 : ℤ) ^ 39 * pk2 240 81 [[585509308629539,73567777025533,-411689315950,44801771628,12664609753,2337379479,-244259560,41348614,-47859501,-7957468,-2218876,317007,99487,874,-156,-49,-22,-10,-3,-1],[-80594169335,3472425831,2183503393,-2221655,-5988481,-43719,-106181,-120119,-44456,-17864,-4946,-969,-71],[-31043611,-13321317,-1228227,498,-3420,-1088,-21,20,11,4,1],[9555,1634,-261,-49],[1,1]],(2 : ℤ) ^ 39 * pk2 240 81 [[1926962547975750,-159509929007226,631648542179,-67936755645,-29614522679,-4497228858,744761259,76464111,-71571421,-538505,-3293496,427580,-29824,-18,-348,-43,-24,-6,-2],[170094847214,-12459421912,-782210237,-69627881,-4162069,-2081601,89823,-56579,-39616,-10613,-3135,-339,-14,-2],[-5162016,-6835707,-349427,-31049,-1454,-601,33,-6],[2956,-509,-125,-7,1],[1]],(2 : ℤ) ^ 39 * pk2 240 81 [[9448296871804205,-455115381973939,26709471360698,-2780334496349,248071988144,-44313526227,8589683052,-216632991,548532892,70110267,30312004,-217872,-53182,331,-664,-5,-3,2],[1195229888527,3109435006,-618592648,9862472,-9694865,-1272621,-26110,59245,19908,6946,1597,161,-30,-6,-1],[32841064,5906174,-186205,-53247,-6623,-723,-185,-39,-15,-5,-1],[-8230,-1653,-119,-13,-1],[1]],106242950674,80951957832,145585403141⟩,⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_6 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[58377,4028,439,31,3],[-6,-2]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,79782923959,60629252325,62721951748,8⟩,
⟨2 ^ 16 * pk2 240 81 [[65934,3330,484,43,5,1],[-6,-1,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,90495185633,68769796491,103935152888,5⟩,
⟨2 ^ 16 * pk2 240 81 [[75164,2215,416,55,5,1],[-6,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,97909025544,74403778658,135108432132,4⟩]
set_option maxRecDepth 100000 in
def fsA_8 : Sf := ⟨⟨(2 : ℤ) ^ 39 * pk2 240 81 [[387997315260743,73385179360388,4693148602813,284405801232,29367715639,6100203570,521771989,80030207,-16994440,-5028339,-1409316,152562,86570,9508,648,17,-10,-7,-3,-1],[-67832705393,-3969884739,1312517394,126521049,2698052,-374080,-51607,-80454,-36318,-15157,-4686,-1094,-150,-13,-1],[-19633557,-11101242,-1924928,-164724,-14127,-2229,-306,-16,8,4,1],[8237,2601,123,-32,-4],[0,1]],(2 : ℤ) ^ 39 * pk2 240 81 [[683518122315392,-18470141524080,-1840055630480,-56534979317,-12141556604,-639115441,193511158,75244527,-56063659,-6390456,-3152427,153413,19448,1361,165,-9,-6,-3,-1],[7518262820,1396866822,-666943305,-61166731,-2464550,-1058906,12459,-20117,-15417,-6038,-1747,-346,-39,-4],[-1776524,-3056555,-581794,-68124,-5274,-664,-72,-3,3,2],[3126,816,65,-2]],(2 : ℤ) ^ 39 * pk2 240 81 [[8380658587061365,-421116210307930,20697692343715,-2740937795599,179581584151,-45527922969,7481751751,-178653537,388162676,49887240,21335709,-76752,-44216,-4367,-771,-66,-10,-2,-1],[1058931671240,6196125133,-1050284930,-99017077,-17431619,-3536857,-19382,24973,4105,1674,89,-100,-53,-8,-1],[35515299,3130870,-524127,-76292,-9110,-1264,-205,-32,-8,-2],[-3308,-630,-49,-10],[1]],189183085865,110513145186,212268913617⟩,⟨⟨4096,134,-32⟩,⟨10,4096,1⟩,⟨32,-43,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_7 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[87697,1059,187,56,4,1],[-5,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,123804064830,80951982121,157169674218,4⟩,
⟨2 ^ 16 * pk2 240 81 [[100253,479,-98,42,2,1],[-6,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,136008036773,86215492895,167388871472,6⟩,
⟨2 ^ 16 * pk2 240 81 [[117220,978,-233,34,2],[-9,-1]],⟨⟨4096,134,-32⟩,⟨10,4096,1⟩,⟨32,-43,4096⟩⟩,165135440028,95832701223,185554466390,8⟩]
set_option maxRecDepth 100000 in
def fsA_9 : Sf := ⟨⟨(2 : ℤ) ^ 40 * pk2 240 81 [[185843793803559,44356679304080,5688830028772,830497253510,153087059326,35012570626,8285396025,2120799863,554737314,139740536,30668395,6450392,1375886,297023,65564,14664,3274,718,157,34,8,2],[-38967161169,-7612322715,-968474705,-311583617,-101942551,-26086063,-5943303,-1440042,-375454,-96638,-23363,-5553,-1276,-292,-68,-16,-4,-1],[-9589449,-6371170,-1591321,-251527,-38285,-8198,-2016,-493,-122,-30,-7,-1],[5559,2767,666,149,41,12,3,1]],(2 : ℤ) ^ 40 * pk2 240 81 [[96774757044427,4327832997304,272792276097,72074150414,10751794651,2953792785,603187174,119914023,40146583,65933367,12602533,2727555,562331,118207,25150,5285,1037,193,54,13,3,1],[-6954877670,-492415673,-158338397,-2987747,-59131347,-12775322,-2908167,-694197,-175339,-37445,-7726,-1653,-305,-94,-24,-6,-2],[707181,-572993,-216725,-30117,-6615,-2127,-573,-195,-37,-8,-2],[1233,760,233,57,14,4,1]],(2 : ℤ) ^ 40 * pk2 240 81 [[3103214439834195,-179660672556198,4276986246576,-2489845964868,-224325823144,-95115615279,-17094323735,-5938990465,-1249900966,199757758,18144555,4081976,671775,156000,29205,6162,978,143,38,9,2],[464069066328,14812360031,3057229984,1211483635,-254487197,-29564299,-8987611,-2152715,-560124,-44207,-8973,-1606,-217,-63,-14,-3,-1],[30181340,4348593,563047,285697,-7021,-2371,-755,-300,-69,-13,-2],[1167,907,285,75,16,4,1]],595207935070,241511689614,485992006378⟩,⟨⟨4096,783,29⟩,⟨280,4096,164⟩,⟨-294,-193,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_8 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[135712,2582,-92,66,9,2],[-12,-2]],⟨⟨4096,134,-32⟩,⟨10,4096,1⟩,⟨32,-43,4096⟩⟩,189183142624,110513178344,212268977301,11⟩,
⟨2 ^ 16 * pk2 240 81 [[161631,5491,485,198,36,8,2],[-18,-3,-1]],⟨⟨4096,811,24⟩,⟨264,4096,171⟩,⟨-260,-219,4096⟩⟩,290456878803,157789912089,308039471865,11⟩,
⟨2 ^ 16 * pk2 240 81 [[185553,9847,2062,648,165,44,12,4,1],[-24,-8,-2,-1]],⟨⟨4096,783,29⟩,⟨280,4096,164⟩,⟨-294,-193,4096⟩⟩,472998678175,189735479469,385990131974,14⟩]
set_option maxRecDepth 100000 in
def fsA_10 : Sf := ⟨⟨(2 : ℤ) ^ 44 * pk2 240 81 [[16163353012974,2502860633949,-15094306133,-26432825335,-1988396952,-108898383,-61797671,-11832793,822147,1334870,338945,69141,10393,759,62,18,3],[-1254500928,500562814,147459272,7688117,-1348486,-775885,-257087,-58364,-11595,-2338,-390,-43,2,1],[-1902328,-635714,22128,26985,4280,576,89,9],[289,-112,-73,-7,1]],(2 : ℤ) ^ 44 * pk2 240 81 [[2869514519824,960163586696,177484940819,30972779556,5600241085,1095282394,236071904,55567793,13254734,2918666,545883,97154,18139,3490,692,135,25,4,1],[-1084614743,-418994965,-100962718,-23251098,-6108889,-1671875,-398771,-84420,-17328,-3527,-697,-137,-26,-5,-1],[9827,36872,31469,10994,3073,782,168,34,7,1],[-7,-34,-12,-1]],(2 : ℤ) ^ 44 * pk2 240 81 [[112868045739907,19711768938591,818184362922,2018419839,16898495115,4925039156,861046688,208984127,22232366,290611,89563,48879,5948,-307,-224,-68,-15,-3,-1],[-12944803676,838400161,356405106,-132050344,-21529052,738149,403140,48748,11323,2269,277,87,27,6,1],[-289763,-720537,-103088,4076,-4967,-1363,-107,-30,-12,-3,-1],[234,88,-4,-2,1]],5912954274922,2434801001564,4831619824264⟩,⟨⟨4096,783,29⟩,⟨280,4096,164⟩,⟨-294,-193,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_9 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[216028,14502,6187,2363,884,341,135,55,23,10,4,2,1],[-28,-17,-8,-4,-2,-1]],⟨⟨4096,783,29⟩,⟨280,4096,164⟩,⟨-294,-193,4096⟩⟩,595208113636,241511762071,485992152180,22⟩,
⟨2 ^ 16 * pk2 240 81 [[256132,-54943,-3524,-1813,-624,-262,-105,-45,-19,-8,-3,-2,-1],[68,5,5,3,1,1]],⟨⟨4096,783,29⟩,⟨280,4096,164⟩,⟨-294,-193,4096⟩⟩,841659273053,341511833328,687221481265,34⟩,
⟨2 ^ 16 * pk2 240 81 [[308156,-277111,3068,-2886,-677,-178,-50,-16,-5,-2,-1],[312,5,9,4,1]],⟨⟨4096,783,29⟩,⟨280,4096,164⟩,⟨-294,-193,4096⟩⟩,1437728483999,583372994418,1173916726240,89⟩]
set_option maxRecDepth 100000 in
def fsA_11 : Sf := ⟨⟨(2 : ℤ) ^ 49 * pk2 240 81 [[964324830092,68400612385,-5422476152,-1537612095,-130418518,-17186795,-4385250,-1146542,-185665,48698,10594,3294,199,-52,-7,-1],[-20903863,26824519,6666448,98066,-78041,-34066,-5682,-1054,-298,-81,-11,1,1],[-219114,-34776,4906,1277,138,5],[16,-13,-4]],(2 : ℤ) ^ 49 * pk2 240 81 [[201702126181,7795713554,1719022824,107956843,28679106,5291274,598209,56043,39826,34062,4623,1241,58,-4,1],[-7266834,-2799443,20547,-114795,-47214,-15653,-2664,-533,-121,-27,-3],[-60327,-3674,1749,241,38,2],[1,-4,-1]],(2 : ℤ) ^ 49 * pk2 240 81 [[2102707424176,588353928686,35479165894,-3274255321,414712796,114749540,9472930,3440688,810588,71951,2373,2829,326,29,5,1],[-350242630,32890046,25424824,-1914104,-541998,47450,4878,-748,67,20,-5,-1],[-32246,-23633,159,782,-127,-18,4],[2,2,-1]],173827208787394,123203133005781,168153672525582⟩,⟨⟨-43,2161,4096⟩,⟨-183,4096,1349⟩,⟨-4096,0,1672⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_10 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[313699,-143346,8095,-7883,-1748,-929,-405,-192,-93,-46,-23,-12,-6,-3,-2,-1],[107,-4,28,9,6,3,2,1,1]],⟨⟨-105,-1576,4096⟩,⟨-193,-4096,983⟩,⟨4096,0,1421⟩⟩,7515892490615,4220846787088,6844674567331,70⟩,
⟨2 ^ 16 * pk2 240 81 [[279710,-21901,16457,3310,1790,804,377,181,89,45,23,12,6,3,2,1],[-17,-44,-15,-9,-5,-3,-2,-1,-1]],⟨⟨-105,-1576,4096⟩,⟨-193,-4096,983⟩,⟨4096,0,1421⟩⟩,22632910529729,12710406357084,20611644895262,81⟩,
⟨2 ^ 16 * pk2 240 81 [[234097,-20094,9028,824,374,110,34,11,4,1],[-7,-24,-3,-2,-1]],⟨⟨-43,2161,4096⟩,⟨-183,4096,1349⟩,⟨-4096,0,1672⟩⟩,89950072214407,63432250428639,86937316102693,41⟩]
set_option maxRecDepth 100000 in
def fsA_12 : Sf := ⟨⟨(2 : ℤ) ^ 52 * pk2 240 81 [[234087434553,9197217544,-1104891425,-106626186,5822422,-1206036,101528,-62768,-84106,5484,813,917,22,-21,-1],[-3346143,3601401,265223,24587,44678,-5142,-865,-135,-70,-26,-5],[-91605,-10531,1874,67,-2,2],[7,-3]],(2 : ℤ) ^ 52 * pk2 240 81 [[71694682474,-2561332614,149356947,29269785,-968903,63905,85294,-45723,-36273,4709,-165,367,-18,-8],[1151078,-686868,-154606,60683,16092,-3558,-30,-62,-30,-8,-1],[-39187,-1311,832,-58,6],[1,-1]],(2 : ℤ) ^ 52 * pk2 240 81 [[231264716073,52658932968,5288816506,-578484784,-19643302,8333716,-362609,-71759,13284,10878,-406,445,-12,0,1],[-30572734,1614372,3882346,103579,-79933,-898,1236,-172,-25,-2,-1],[-25315,-1390,156,83,7,-6]],1289336258764567,939644704133945,1305964761224638⟩,⟨⟨58,2289,4096⟩,⟨-125,4096,1367⟩,⟨-4096,41,1708⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_11 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[198398,-23983,5589,53,84,16,4,1],[4,-14,-1]],⟨⟨-43,2161,4096⟩,⟨-183,4096,1349⟩,⟨-4096,0,1672⟩⟩,173827260935734,123203169966848,168153722971855,41⟩,
⟨2 ^ 16 * pk2 240 81 [[166641,-22660,3774,-86,31,3,1],[7,-10]],⟨⟨-43,2161,4096⟩,⟨-183,4096,1349⟩,⟨-4096,0,1672⟩⟩,331538847092770,234984068143864,320717769746468,43⟩,
⟨2 ^ 16 * pk2 240 81 [[139634,-18773,2639,-116,20,1],[7,-7]],⟨⟨58,2289,4096⟩,⟨-125,4096,1367⟩,⟨-4096,41,1708⟩⟩,655902059461858,476476824557784,663826157418414,42⟩]
set_option maxRecDepth 100000 in
def fsA_13 : Sf := ⟨⟨(2 : ℤ) ^ 53 * pk2 240 81 [[137438953470,1,0,0,1,0,-2,-1,1,0,0,-1,-1],[1,1,-1,2,2,-1,0,2,-1,1,1],[1,-2,0,2,0,-1,1],[2,1]],(2 : ℤ) ^ 53 * pk2 240 81 [[45741759372,-4346171778,596042226,698341,-2878244,951793,-109965,3737,-143,-510,-57,-35,0,1],[1834862,-1581580,-2473,25010,-5279,965,-29,-1,3,0,1],[2294,47,-107,8,-3,-1],[1]],(2 : ℤ) ^ 53 * pk2 240 81 [[117943070490,23195554010,3429484499,-393094637,-11736379,4868196,-372804,-5580,1539,295,398,172,51,-1,-1],[-13714756,-466359,2315553,52194,-43739,3273,8,-64,-17,-6,-1],[-8236,-6475,-310,181,-9,-2],[3]],2422049199170783,1771541428795598,2455392423777701⟩,⟨⟨58,2289,4096⟩,⟨-125,4096,1367⟩,⟨-4096,41,1708⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_12 : List SF := [
⟨pk2 240 81 [[5927929108,-1887349165,393725875,-33294460,3739483,93873,-67811,27477,10151,-2093,289,-191,18],[703074,-854365,105582,-26903,-5847,1785,-233,62,6,3,1],[15450,-236,-104,36,-7,1]],⟨⟨58,2289,4096⟩,⟨-125,4096,1367⟩,⟨-4096,41,1708⟩⟩,1289336645566737,939644986028300,1305965153015376,39⟩]
set_option maxRecDepth 100000 in
def stA_13 : St := fsA_13.out
def runA_0 : runF fd cfgA dtA_0 fsA_0 fsA_1 = true := by decide +kernel
def runA_1 : runF fd cfgA dtA_1 fsA_1 fsA_2 = true := by decide +kernel
def runA_2 : runF fd cfgA dtA_2 fsA_2 fsA_3 = true := by decide +kernel
def runA_3 : runF fd cfgA dtA_3 fsA_3 fsA_4 = true := by decide +kernel
def runA_4 : runF fd cfgA dtA_4 fsA_4 fsA_5 = true := by decide +kernel
def runA_5 : runF fd cfgA dtA_5 fsA_5 fsA_6 = true := by decide +kernel
def runA_6 : runF fd cfgA dtA_6 fsA_6 fsA_7 = true := by decide +kernel
def runA_7 : runF fd cfgA dtA_7 fsA_7 fsA_8 = true := by decide +kernel
def runA_8 : runF fd cfgA dtA_8 fsA_8 fsA_9 = true := by decide +kernel
def runA_9 : runF fd cfgA dtA_9 fsA_9 fsA_10 = true := by decide +kernel
def runA_10 : runF fd cfgA dtA_10 fsA_10 fsA_11 = true := by decide +kernel
def runA_11 : runF fd cfgA dtA_11 fsA_11 fsA_12 = true := by decide +kernel
def runA_12 : runF fd cfgA dtA_12 fsA_12 fsA_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def kA : cfgOk cfgA = true := by decide +kernel
set_option maxRecDepth 100000 in
def iA : iniOk fd cfgA bxA stA_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goA : Goes fd cfgA stA_0 stA_13 :=
  GoesF.goes (((((((((((((goesF_of kA (by simp [dtA_0]) runA_0).trans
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
    (goesF_of kA (by simp [dtA_12]) runA_12))
set_option maxRecDepth 100000 in
theorem okA : RunOk fd cfgA bxA stA_0 stA_13 := ⟨kA, iA, by decide +kernel, goA⟩
set_option maxRecDepth 100000 in
def cfgB : Cfg := ⟨240,81,11,216,90,34,30,32,4,16,2⟩
set_option maxRecDepth 100000 in
def bxB : Bx := ⟨384174348667078968646565888,3830205238960170383441920,446658521802161617108992⟩
set_option maxRecDepth 100000 in
def stB_0 : St := ⟨pk2 240 81 [[1237940039285380274899124224]],pk2 240 81 [[384174348667078968646565888,3830205238960170383441920]],pk2 240 81 [[1246700787957581381272911476,-31440149843509950372101184,1030358158263916619879067,-36786217547834172669031,1800542097313342890417,-93221849594518731122,4393249602535828025,-168818956029752007,4771547072357714,-86731043934877,761486983175],[446658521802161617108992]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsB_0 : Sf := ⟨stB_0, idF⟩
set_option maxRecDepth 100000 in
def fsB_1 : Sf := ⟨⟨(2 : ℤ) ^ 27 * pk2 240 81 [[18942744853459280725,-58736719467157316,-640062669020260,44067894670798,466238478366,-68794302323,3104031931,-87271531,658925,66455,-3240,66,-1],[40575876735510,18024953132336,-134174895615,5800008740,-27407688,7706417,-422699,15260,-253,-5],[-52898045380,-842031678,23900141,-755676,9130,-275,24,-1],[2333136,-37218,-1326,31,-1],[27,6]],(2 : ℤ) ^ 27 * pk2 240 81 [[8355705521025366125,50468756356633891,-1156564222070475,52085230696808,-806714918131,27400178174,-1340320751,50740353,-1105766,-2286,1181,-55,2],[-536532694069463,520943921448,73263748620,-2985691139,109507131,-2086841,78685,-2440,64],[10738155045,-238886029,3553825,-75052,-5379,157,-1],[300515,-5153,-640,13],[1,2]],(2 : ℤ) ^ 27 * pk2 240 81 [[11179536290507810613,-147280251201632842,6065727205908544,-209386378147599,11024491891099,-562640430888,26503023776,-1029425181,29944787,-586038,6742,-50,1],[2420622855203954,-6937544729299,103915713556,-5472966160,107243539,-5127217,240817,-8939,234,-3],[29136343437,40214020,-681094,40144,-1741,56,-2],[-169165,-1863,-48],[4]],297831,382962,292047⟩,⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_0 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[117548,-650,-14],[-3]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,127,64,23,108⟩,
⟨2 ^ 16 * pk2 240 81 [[96709,1144,-1,1],[-3]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,731,355,131,81⟩,
⟨2 ^ 16 * pk2 240 81 [[80778,941,3],[-3]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,2654,1276,474,84⟩]
set_option maxRecDepth 100000 in
def fsB_2 : Sf := ⟨⟨(2 : ℤ) ^ 27 * pk2 240 81 [[32710225518301599793,-238162661251228863,-1657454843420346,-25026381323997,5494236187229,-445983988186,20336554427,-602391873,7080730,263991,-12222,74,4],[1460166488785294,90844040329921,2682774799389,-13700080165,-394886463,27559440,-1442294,-9570,3100,-160,1],[-702608653757,-33172956144,235073317,25592450,190422,3287,166,-9],[-3046081,-3022363,-286424,-7587,51,3],[13010,1459,42,-1]],(2 : ℤ) ^ 27 * pk2 240 81 [[20124407180636001524,93473983227561723,-3294822560549384,58530289324339,754531209460,-123292119269,4244425553,-65492428,-2437148,166699,-2001,-153,7],[-1326875554460493,-5299707736070,2576245217325,15467651442,-314587098,23577304,-370643,-31537,2260,-72,-1],[-321721951744,-23038411367,-392959133,5563456,203213,2826,121,1],[31036608,1632574,-83640,-6437,-80],[5777,821,44,1]],(2 : ℤ) ^ 27 * pk2 240 81 [[15952318633631115362,-24860080803549546,5696774176480060,-171917447286722,10041074140140,-515163826590,23943887582,-927111056,26943804,-535649,6835,-82,2],[1240608176534218,-51384741748504,233700241557,7036815235,1867364,2494398,176586,-6801,74,9,-1],[54543505364,621473838,-140028124,-3612405,-14250,68,-1,1],[8945336,924862,25051,-233,-18],[-61,13,4]],34037985,25253907,19260692⟩,⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_1 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[67820,844,4],[-4]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,518297,382966,292051,81⟩,
⟨2 ^ 16 * pk2 240 81 [[57473,834,7],[-5,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,1855979,1371371,1045813,93⟩,
⟨2 ^ 16 * pk2 240 81 [[49508,891,10],[-7]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,8028601,5932283,4523984,91⟩]
set_option maxRecDepth 100000 in
def fsB_3 : Sf := ⟨⟨(2 : ℤ) ^ 33 * pk2 240 81 [[586935164990725933,-14064749318189688,217460403538244,-6528122470231,219241418677,-14266409575,899610692,-41324526,1342444,-26411,124,7],[126087582853435,1546132755959,-80453115133,1513581013,-40573245,-1411031,54112,1121,-194,11],[-4860110403,873845192,12007835,-156614,5192,-423,-32,2],[-5010266,-92622,10312,146],[-573,-73,-1]],(2 : ℤ) ^ 33 * pk2 240 81 [[537604069174007870,-6124816251425697,-691233120488,1118765185778,35903708333,-10568397281,668967116,-26453178,614428,-2032,-294,0,1],[37491741190087,2201954432651,-14440844723,900501338,-6269313,-763287,-31508,3478,-184,6],[-15589642634,126903755,22022259,78198,2734,391,-32,1],[-3244302,-197009,1987,126,1],[188,-29,-2]],(2 : ℤ) ^ 33 * pk2 240 81 [[362849163174414465,54940776818084,56525545301143,-1164895255477,151879996529,-9520283174,437314495,-15835632,394727,-5484,33,-2],[9986674228271,-337823176395,18130608665,145330643,4510623,252451,-12630,326,-1],[-2770557446,-155287890,-419227,21977,-468,113],[162217,-11705,-1086,-22],[105,7]],1512499919,1125807676,864805469⟩,⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_2 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[43200,952,17,1],[-7,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,34037999,25253918,19260701,88⟩,
⟨2 ^ 16 * pk2 240 81 [[38466,724,10],[-7]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,136092290,100971376,77009021,83⟩,
⟨2 ^ 16 * pk2 240 81 [[35126,-755,-31],[6,1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,502928088,373139002,284586291,69⟩]
set_option maxRecDepth 100000 in
def fsB_4 : Sf := ⟨⟨(2 : ℤ) ^ 37 * pk2 240 81 [[23334639185147511,-45290796467706,510977480439,40095309159,-10658479228,827050497,-52266903,2925006,-140294,5702,-203,7],[648245028184,56006582190,4307921534,-69986331,-2859358,175123,-6882,72,14,-1],[-1144744262,-30288536,2372745,1859,652,-77,3],[-153210,-18696,-241,14,1],[29]],(2 : ℤ) ^ 37 * pk2 240 81 [[36976540829849133,-738533024795885,16109680658076,-578898827647,25077822013,-1190041156,52584821,-1780321,31126,874,-107,6],[5924399494705,-42084883797,1885030827,-80387506,733814,-3265,186,-16,3],[138252817,12392560,1174602,-2658,-862,3,1],[-149453,-8189,306,12],[-17,-3]],(2 : ℤ) ^ 37 * pk2 240 81 [[30756211119381384,-414082897766219,7248762389760,-341285104803,19777347206,-1085409195,53192870,-2154962,67329,-1571,31,-1],[4667444889960,39758612800,-1995600564,21460424,-24297,-4371,-342,79,-6],[300070063,18669166,-275806,1618,-290,11],[-4836,1657,80,1],[-4]],70335001238,37854178077,15036327263⟩,⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_3 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[33072,-2439,-28,-1],[23,1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,1512500376,1125808017,864805732,95⟩,
⟨2 ^ 16 * pk2 240 81 [[32217,-910,-33,-1],[11,1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,7717277319,5025853187,3860681910,50⟩,
⟨2 ^ 16 * pk2 240 81 [[32287,449,1],[-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,40367541533,21624207256,8484678244,35⟩]
set_option maxRecDepth 100000 in
def fsB_5 : Sf := ⟨⟨(2 : ℤ) ^ 40 * pk2 240 81 [[1151732077074753,6452474802682,-146251080952,7870664922,-1046016262,70467220,-3683674,156807,-4893,79,2],[-42587889135,4743738658,105687607,-790943,-104790,1924,148,-22,2],[-45370542,-2462559,35718,-61,60,-4],[4812,-288,-23],[1]],(2 : ℤ) ^ 40 * pk2 240 81 [[3584269328301904,-70094754214437,1568593990318,-50339635946,1637376417,-59165547,2117848,-52227,-392,133,-9],[501061022778,-3842709340,143161614,-3799122,-57614,7443,-376,13],[6189191,-181222,39452,-471,3,-1],[-3609,-423,-1],[1]],(2 : ℤ) ^ 40 * pk2 240 81 [[4744276749410436,-50042823888074,1088101517157,-42027648754,2522262276,-141025474,6836056,-267615,7720,-145,1],[566776058609,1381139936,-73067365,1493628,1904,-278,-36,6],[13597117,1246542,-4816,345,-21,1],[-3444,-77,2]],177546465810,140043707376,72685953279⟩,⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_4 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[33227,796,9,1],[-6]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,70335022342,40710651216,15036331777,27⟩,
⟨2 ^ 16 * pk2 240 81 [[35206,861,8],[-6]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,107605934229,69274375951,23004165985,19⟩,
⟨2 ^ 16 * pk2 240 81 [[37899,884,6],[-6,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,145139431866,114305378014,58500847829,12⟩]
set_option maxRecDepth 100000 in
def fsB_6 : Sf := ⟨⟨(2 : ℤ) ^ 41 * pk2 240 81 [[196850748012412,2984917061618,-52383277593,1844294616,-189688583,11873424,-522733,16743,-178,-19,2],[-17937999547,850438981,10218592,-464171,9933,-1579,131,-8],[-4466964,-479893,-1408,-99,5],[1742,57,-3]],(2 : ℤ) ^ 41 * pk2 240 81 [[1049799272421943,-24531145908232,436670655003,-13841118316,287326690,-1449623,-225530,19141,-1117,56,-3],[152766290156,-497021972,-36508660,35005,-57438,4031,-182,7],[11308189,150738,-7651,-189,2],[1469,8,-1]],(2 : ℤ) ^ 41 * pk2 240 81 [[2657847520426283,-28289085414710,601340809786,-22654527888,1200426799,-66724984,3198595,-123235,3410,-54],[290905974411,396641274,8537150,222974,-309,218,-48,4],[2639306,362697,1375,121,-5],[-1808,-72]],251406648330,234939374660,302614278903⟩,⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_5 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[41613,914,7,1],[-7]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,177546519078,165956158670,127979743601,8⟩,
⟨2 ^ 16 * pk2 240 81 [[46821,953,9],[-6]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,201385263975,188238693699,158831127601,8⟩,
⟨2 ^ 16 * pk2 240 81 [[53218,954,14],[-7,-1]],⟨⟨4096,36,-19⟩,⟨-7,4096,11⟩,⟨11,-9,4096⟩⟩,228424779921,213513051215,275855522007,5⟩]
set_option maxRecDepth 100000 in
def fsB_7 : Sf := ⟨⟨(2 : ℤ) ^ 42 * pk2 240 81 [[41703060839788,1409893279555,-3409109189,304507319,-23452498,1482821,-44410,504,65,-5],[-7608040367,-106055726,5635058,-70938,3829,-342,19,-1],[-578828,-134977,-4065,-28],[483,40]],(2 : ℤ) ^ 42 * pk2 240 81 [[217235952327405,-4214323646358,7416150709,-222751844,-49457032,5779023,-322479,14161,-492,13],[21780728677,-204296991,-12408587,-71535,-4140,636,-22],[2327755,-63394,-2217,-65,2],[522,7]],(2 : ℤ) ^ 42 * pk2 240 81 [[1321067705152606,-16265528519879,285870022087,-11532460670,510033185,-26548081,1234512,-45956,1187,-13],[148311756230,177750520,-6345495,-47306,-5822,205,-20,1],[3053860,165423,-402,-10,-2],[-514,-21]],292655707402,395554938757,1065931586889⟩,⟨⟨4096,151,-40⟩,⟨-50,4096,-37⟩,⟨33,-155,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_6 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[61095,854,19],[-6]],⟨⟨4096,151,-40⟩,⟨-50,4096,-37⟩,⟨33,-155,4096⟩⟩,259232748148,352739748411,614592599489,3⟩,
⟨2 ^ 16 * pk2 240 81 [[70640,604,20,1],[-5]],⟨⟨4096,151,-40⟩,⟨-50,4096,-37⟩,⟨33,-155,4096⟩⟩,271774226119,369805022052,806788280695,2⟩,
⟨2 ^ 16 * pk2 240 81 [[82213,256,9],[-3]],⟨⟨4096,151,-40⟩,⟨-50,4096,-37⟩,⟨33,-155,4096⟩⟩,280470537706,381638151866,1042140536502,1⟩]
set_option maxRecDepth 100000 in
def fsB_8 : Sf := ⟨⟨(2 : ℤ) ^ 42 * pk2 240 81 [[27410280218294,1230339723326,14539103861,353590206,-9033133,638160,-14623,181,30,-2],[-6023605565,-202303323,979116,16463,2963,-178,7],[-263525,-90245,-4468,-99,-1],[359,39,1]],(2 : ℤ) ^ 42 * pk2 240 81 [[58994429714439,-213090677539,-6445895453,-48214431,-31992735,2545298,-118547,4595,-115,1],[480333290,-41731255,-379469,-136138,945,-14,3],[570107,-22958,-829,-37],[156,10]],(2 : ℤ) ^ 42 * pk2 240 81 [[1114416951920260,-14050113504737,253962884210,-10564168289,385162394,-17994822,825136,-31075,844,-12],[129101091238,-76686136,68759,-429571,1907,-88,1],[4601703,95813,-1333,-35,-1],[-145,-4]],741139075388,449829504555,1265299877724⟩,⟨⟨4096,151,-40⟩,⟨-50,4096,-37⟩,⟨33,-155,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_7 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[97010,16,-11,1],[-4]],⟨⟨4096,151,-40⟩,⟨-50,4096,-37⟩,⟨33,-155,4096⟩⟩,397496931722,395555057427,1126717663937,1⟩,
⟨2 ^ 16 * pk2 240 81 [[113403,76,-26],[-4]],⟨⟨4096,151,-40⟩,⟨-50,4096,-37⟩,⟨33,-155,4096⟩⟩,558686553178,401833829687,1144602414687,2⟩,
⟨2 ^ 16 * pk2 240 81 [[134989,446,-30,1],[-9]],⟨⟨4096,151,-40⟩,⟨-50,4096,-37⟩,⟨33,-155,4096⟩⟩,688983274629,414691826704,1181227739246,4⟩]
set_option maxRecDepth 100000 in
def fsB_9 : Sf := ⟨⟨(2 : ℤ) ^ 43 * pk2 240 81 [[13429032048141,686212551461,14578638168,457504775,6565824,540303,3327,310,18],[-3292133089,-170822179,-3950517,-145410,-3689,-225,-2],[-54583,-36551,-2305,-82,-2],[206,28,1]],(2 : ℤ) ^ 43 * pk2 240 81 [[6085663899004,78166964046,94887688,61236685,-1492745,401903,-9142,469,-3],[-571046322,-9801134,-1640218,-76940,-1526,-83,1],[151258,4429,-68,-13,-1],[25,5]],(2 : ℤ) ^ 43 * pk2 240 81 [[377251622287716,-5690256826696,90613781517,-5109404074,152560066,-5804924,276303,-10477,322,-7],[54092255026,354520564,-11622296,-403074,-4178,-22,-1],[3652020,142737,-778,-50,-1],[83,13]],1390074535288,767794034117,1851876282382⟩,⟨⟨4096,331,-37⟩,⟨132,4096,-163⟩,⟨5,-212,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_8 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[159218,1037,-21,1],[-13,-1]],⟨⟨4096,151,-40⟩,⟨-50,4096,-37⟩,⟨33,-155,4096⟩⟩,779759256069,449829639508,1265300257319,6⟩,
⟨2 ^ 16 * pk2 240 81 [[187725,1859,2,1],[-19,-1]],⟨⟨4096,331,-37⟩,⟨132,4096,-163⟩,⟨5,-212,4096⟩⟩,1052077822246,576424253878,1403765507982,7⟩,
⟨2 ^ 16 * pk2 240 81 [[225800,1819,50,4],[-19,-1]],⟨⟨4096,331,-37⟩,⟨132,4096,-163⟩,⟨5,-212,4096⟩⟩,1174691882889,643603427251,1567366893244,10⟩]
set_option maxRecDepth 100000 in
def fsB_10 : Sf := ⟨⟨(2 : ℤ) ^ 45 * pk2 240 81 [[4478529562643,204532539637,2682544180,14072130,-1643113,159037,2102,53,4],[-835108514,-19184445,1513527,61086,783,-80],[-158515,-31300,-1508,-17,1],[96,9]],(2 : ℤ) ^ 45 * pk2 240 81 [[578070711078,45585291094,1370497537,32426826,309159,11606,-371,-54],[-266870342,-20519801,-536617,-12498,-187,-4,1],[40121,1287,-37,2],[3,1]],(2 : ℤ) ^ 45 * pk2 240 81 [[46297517223344,1094758570380,14571074015,102620524,-26988311,-947497,3231,-358,17],[-4480470233,-106597475,-157908,52555,3415,75,-2],[91524,-11114,-978,-29],[33,5]],3580342856365,2000693554647,4755661355949⟩,⟨⟨4096,331,-37⟩,⟨132,4096,-163⟩,⟨5,-212,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_9 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[273398,-10548,34,-9],[69,1]],⟨⟨4096,331,-37⟩,⟨132,4096,-163⟩,⟨5,-212,4096⟩⟩,1390074952315,767794264459,1851876837950,14⟩,
⟨2 ^ 16 * pk2 240 81 [[322683,-22797,45,-6],[147,2]],⟨⟨4096,331,-37⟩,⟨132,4096,-163⟩,⟨5,-212,4096⟩⟩,1732966995401,957187320981,2308682301172,19⟩,
⟨2 ^ 16 * pk2 240 81 [[379811,-17258,-44,0,1],[95,2]],⟨⟨4096,331,-37⟩,⟨132,4096,-163⟩,⟨5,-212,4096⟩⟩,2337434705167,1291059131159,3113962440302,26⟩]
set_option maxRecDepth 100000 in
def fsB_11 : Sf := ⟨⟨(2 : ℤ) ^ 48 * pk2 240 81 [[1130319655171,-1,-2,5,-1,-3,2,0,2],[5,-5,-5,1,-5,4,1],[1,-4,-2,1],[8,-1]],(2 : ℤ) ^ 48 * pk2 240 81 [[213363088495,-6567843163,277247063,4534399,153524,5512,453,1,1],[22040798,-2933680,-126234,169,-288,-3],[13170,809,-34,1],[2]],(2 : ℤ) ^ 48 * pk2 240 81 [[2246039148486,214218994189,8481685295,9654590,-3707077,20228,4639,-149,1],[-866621367,-64548503,1566166,129770,-1212,-121,-2],[-42544,-36039,-2440,15,2],[102,12]],49470728159722,29431727871936,35664974439558⟩,⟨⟨-113,2012,4096⟩,⟨-293,4096,1256⟩,⟨-4096,0,2150⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_10 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[446448,-16639,217],[73,-2]],⟨⟨-70,-1082,4096⟩,⟨-224,-4096,675⟩,⟨4096,0,1345⟩⟩,5984550830907,2694230718394,4112017993456,28⟩,
⟨2 ^ 16 * pk2 240 81 [[521246,-29890,1076,-32,1],[120,-9]],⟨⟨-1,-1469,4096⟩,⟨41,-4096,917⟩,⟨4096,0,1708⟩⟩,10080115249610,5301240226345,7029089207837,41⟩,
⟨pk2 240 81 [[30899049368,-5097710628,160057788,-4021497,108203,-13492,688,-29,1],[19507689,-1413681,19286,991,-39,2],[12470,244,-22,1]],⟨⟨-113,2012,4096⟩,⟨-293,4096,1256⟩,⟨-4096,0,2150⟩⟩,21797182748847,12905507151198,15657008054798,51⟩]
set_option maxRecDepth 100000 in
def fsB_12 : Sf := ⟨⟨(2 : ℤ) ^ 51 * pk2 240 81 [[321474958166,1,0,1,-1,-1,0,-2,1],[-2,-2,-1,-1,1,-1,1],[-1,1,-2,-1],[4,-1]],(2 : ℤ) ^ 51 * pk2 240 81 [[106125082317,-2679144135,36571233,1199166,-32171,-262,53,-1],[10177804,-405333,-32824,1411,-20,-2],[3217,290,-15,-1],[1]],(2 : ℤ) ^ 51 * pk2 240 81 [[249653902449,9408816665,718638128,1165408,-378186,-235,389,-14],[-39137668,-5672983,74640,13793,-142,-8],[4137,-2181,-219,1],[9,1]],454017098127168,284187462386037,333886379568835⟩,⟨⟨-259,-2579,-4096⟩,⟨-508,-4096,-1610⟩,⟨-4096,0,-2519⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_11 : List SF := [
⟨pk2 240 81 [[26344147079,-273296154,11781103,-79262,5615,44,13],[959354,-114390,-1221,52,-11],[506,12,-1]],⟨⟨-259,-2579,-4096⟩,⟨-508,-4096,-1610⟩,⟨-4096,0,-2519⟩⟩,59538796970578,37140920389135,43668127637811,41⟩,
⟨pk2 240 81 [[20968365813,-273763994,9544640,-95994,1122,16,7],[1008223,-89857,-607,125,-9],[436,10,-2]],⟨⟨-259,-2579,-4096⟩,⟨-508,-4096,-1610⟩,⟨-4096,0,-2519⟩⟩,113557700896031,70838474123637,83287745626349,42⟩,
⟨pk2 240 81 [[17202480363,-266790298,8375397,-83664,-1126,68,3,-1],[1005501,-77335,-567,156,-9],[394,10,-2]],⟨⟨-259,-2579,-4096⟩,⟨-508,-4096,-1610⟩,⟨-4096,0,-2519⟩⟩,220025264488408,137254046903246,161375301855212,45⟩]
set_option maxRecDepth 100000 in
def fsB_13 : Sf := ⟨⟨(2 : ℤ) ^ 53 * pk2 240 81 [[137438953471,0,1,-1,-1,-1,0,-1,1],[0,1,0,-2,2,1,1],[1,0,-1,-1],[3,-1]],(2 : ℤ) ^ 53 * pk2 240 81 [[59318525205,-1293192543,11219822,736324,-25506,141,18,-1],[5009674,-133002,-17360,795,-9,-1],[1389,151,-8,-1],[1]],(2 : ℤ) ^ 53 * pk2 240 81 [[86638674794,319437904,180755092,513329,-113240,948,72,-3],[-1765718,-1475626,2773,4110,-75,-1],[2849,-332,-58],[2]],2176784644960937,1417119291329267,1713030197827706⟩,⟨⟨-270,-2773,-4096⟩,⟨-488,-4096,-1622⟩,⟨-4096,-96,-2451⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_12 : List SF := [
⟨pk2 240 81 [[14028722581,-253896218,7650986,-72276,-2682,143,-1],[970115,-69582,-559,175,-10,1],[362,9,-2]],⟨⟨-200,-2709,-4096⟩,⟨-483,-4096,-1606⟩,⟨-4096,7,-2461⟩⟩,462705894784784,288919999172876,351869266060050,44⟩,
⟨pk2 240 81 [[7269644799,-149503331,4556623,-45309,-2193,132,-2],[575631,-40924,-271,114,-7],[211,5,-1]],⟨⟨-283,-2697,-4096⟩,⟨-513,-4096,-1562⟩,⟨-4096,12,-2473⟩⟩,939213614665989,587777562544620,718095190347994,27⟩,
⟨pk2 240 81 [[5947900091,-135333002,4294029,-49908,-2213,160,-5],[523314,-38163,-122,108,-7],[193,3,-1]],⟨⟨-270,-2773,-4096⟩,⟨-488,-4096,-1622⟩,⟨-4096,-96,-2451⟩⟩,1450459936250917,940641977263479,1138319010149132,25⟩]
set_option maxRecDepth 100000 in
def stB_13 : St := fsB_13.out
def runB_0 : runF fd cfgB dtB_0 fsB_0 fsB_1 = true := by decide +kernel
def runB_1 : runF fd cfgB dtB_1 fsB_1 fsB_2 = true := by decide +kernel
def runB_2 : runF fd cfgB dtB_2 fsB_2 fsB_3 = true := by decide +kernel
def runB_3 : runF fd cfgB dtB_3 fsB_3 fsB_4 = true := by decide +kernel
def runB_4 : runF fd cfgB dtB_4 fsB_4 fsB_5 = true := by decide +kernel
def runB_5 : runF fd cfgB dtB_5 fsB_5 fsB_6 = true := by decide +kernel
def runB_6 : runF fd cfgB dtB_6 fsB_6 fsB_7 = true := by decide +kernel
def runB_7 : runF fd cfgB dtB_7 fsB_7 fsB_8 = true := by decide +kernel
def runB_8 : runF fd cfgB dtB_8 fsB_8 fsB_9 = true := by decide +kernel
def runB_9 : runF fd cfgB dtB_9 fsB_9 fsB_10 = true := by decide +kernel
def runB_10 : runF fd cfgB dtB_10 fsB_10 fsB_11 = true := by decide +kernel
def runB_11 : runF fd cfgB dtB_11 fsB_11 fsB_12 = true := by decide +kernel
def runB_12 : runF fd cfgB dtB_12 fsB_12 fsB_13 = true := by decide +kernel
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
def cfgC1 : Cfg := ⟨240,81,11,216,90,34,30,32,4,16,2⟩
set_option maxRecDepth 100000 in
def bxC1 : Bx := ⟨534424480589095169911947264,11196395620744306196742144,21314842079430979878912⟩
set_option maxRecDepth 100000 in
def stC1_0 : St := ⟨pk2 240 81 [[1237940039285380274899124224]],pk2 240 81 [[534424480589095169911947264,11196395620744306196742144]],pk2 240 81 [[780339729172215155954957424,-2730029867534079272087949,1526266134669658306431572,-30973130944252354288738,1357367346951149235715,-28134792298552026417,1350667477525098973],[21314842079430979878912]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsC1_0 : Sf := ⟨stC1_0, idF⟩
set_option maxRecDepth 100000 in
def fsC1_1 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 240 81 [[136393849103723517,-2013521420574280,-3712881729669,1284834583138,-7578323050,-68956099,19457782,674556,-8304,-204,12],[41295801618,42463764367,-1144273562,-3025146,678879,-11006,-278,3],[-7265263,-41854,17048,-547,-1],[33,-4]],(2 : ℤ) ^ 34 * pk2 240 81 [[82578496487873614,76168328784905,-37907704630793,666496019359,39555808,-225377825,2428989,36626,1155,-82,4],[-490765226271,21573606317,-78358817,-16045082,443735,-411,-227,2],[-968010,-170237,9764,-94,-7],[25,-1]],(2 : ℤ) ^ 34 * pk2 240 81 [[84400268315182456,873498270580557,54236497250562,-1718992930288,67272904919,-1533831129,62208892,-348961,1470,13],[514094626044,-4542543472,325268840,-6282236,114863,-558,87],[2710143,-64207,642,42,-2],[4]],33761672,36295467,31169980⟩,⟨⟨-4096,2018,-2036⟩,⟨-2628,-4096,11⟩,⟨-2034,1135,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC1_0 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[154731,-1678,-208,-1],[-2]],⟨⟨-4096,2094,-2023⟩,⟨-2605,-4096,0⟩,⟨-2023,1034,4096⟩⟩,2500,1128,1209,89⟩,
⟨2 ^ 16 * pk2 240 81 [[128420,3301,96,1]],⟨⟨-4096,2094,-2023⟩,⟨-2605,-4096,0⟩,⟨-2023,1034,4096⟩⟩,10159,4586,4915,68⟩,
⟨2 ^ 16 * pk2 240 81 [[107579,3374,92]],⟨⟨-4096,2018,-2036⟩,⟨-2628,-4096,11⟩,⟨-2034,1135,4096⟩⟩,29624,13574,14757,65⟩]
set_option maxRecDepth 100000 in
def fsC1_2 : Sf := ⟨⟨(2 : ℤ) ^ 32 * pk2 240 81 [[671458248960271988,-23690722432141586,654656519297128,-893665440108,-43349840051,7519547226,165268861,8621018,-114138,11362,100,2],[8180933284688,99972295273,-18057398447,1093650165,-25111523,372812,7974,-97,6],[-45143348,10435498,-465562,4647,697,-43,1],[-1294,59,4,-1]],(2 : ℤ) ^ 32 * pk2 240 81 [[583646349862730919,-13486375953699290,27340307045216,8517092460483,-116345008551,3834806693,140191707,5128546,-51121,6066,199,1],[1598995100020,360828450603,-18925754378,565746610,-1719512,-142043,9896,46,4],[-64551987,6603036,-9688,-13717,830,-24],[-604,-49,8]],(2 : ℤ) ^ 32 * pk2 240 81 [[573228257997439677,5144116517948803,90118201800599,-5589248176321,255937817976,-4736357608,274868651,877026,49303,1275,86,2],[161560845898,137523600577,279817819,-57704274,3181046,-6561,903,41,2],[-10109208,-697500,101848,-2810,22],[106,-30,1]],962546902,541512039,546546278⟩,⟨⟨-4096,1449,-2406⟩,⟨-2805,-4096,-193⟩,⟨-2185,870,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC1_1 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[92552,3451,99,2]],⟨⟨-4096,1449,-2406⟩,⟨-2805,-4096,-193⟩,⟨-2185,870,4096⟩⟩,65587981,39909957,34901307,60⟩,
⟨2 ^ 16 * pk2 240 81 [[81422,2988,84,1],[-1]],⟨⟨-4096,1449,-2406⟩,⟨-2805,-4096,-193⟩,⟨-2185,870,4096⟩⟩,181130582,102670784,96434238,55⟩,
⟨2 ^ 16 * pk2 240 81 [[73682,-191,-67,-2]],⟨⟨-4096,1449,-2406⟩,⟨-2805,-4096,-193⟩,⟨-2185,870,4096⟩⟩,439855728,244126748,248449270,49⟩]
set_option maxRecDepth 100000 in
def fsC1_3 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 240 81 [[57840584188177724,132102651370767,-8322896990346,222627562319,-8982692025,1194137166,-40298774,2519821,-13816,-3038,49,-1],[59368246517,97727857737,-2814910527,-6363031,-176151,36912,1178,-131,10],[-14038180,1512110,89960,-6968,89,-1],[-273,-24,5]],(2 : ℤ) ^ 35 * pk2 240 81 [[75885540796394948,-2362377749056882,72878298882920,-2211383745493,60739217616,-1410598378,35274971,251713,-39268,-71,-11,1],[562051844367,26760757797,-2131806105,37040191,-1350006,90453,-2779,91],[-1174153,1825501,-45444,-1671,25,1],[-226,22,2]],(2 : ℤ) ^ 35 * pk2 240 81 [[102666094640509333,-1976250075546400,43563508974101,-1068408479161,43879324480,-1323137155,54209896,-502745,-18639,445,2],[1211829624046,-34656937411,306494041,-9807551,638465,-5296,51,17,-1],[8173994,203898,-25680,30,5,1],[23,12]],10705733827,5421868181,7637967281⟩,⟨⟨-4096,2405,-1827⟩,⟨-2896,-4096,52⟩,⟨-1790,1124,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC1_2 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[68958,-6274,-199,-2],[3]],⟨⟨-4096,2473,-1750⟩,⟨-2614,-4096,53⟩,⟨-2099,1196,4096⟩⟩,1263170656,521556763,664554741,51⟩,
⟨2 ^ 16 * pk2 240 81 [[66637,-3516,-256,-6],[2]],⟨⟨-4096,2473,-1750⟩,⟨-2614,-4096,53⟩,⟨-2099,1196,4096⟩⟩,2820153908,1164427260,1628719668,45⟩,
⟨2 ^ 16 * pk2 240 81 [[67241,1793,48,3],[1]],⟨⟨-4096,2405,-1827⟩,⟨-2896,-4096,52⟩,⟨-1790,1124,4096⟩⟩,5746447266,2885098358,4088515950,39⟩]
set_option maxRecDepth 100000 in
def fsC1_4 : Sf := ⟨⟨(2 : ℤ) ^ 38 * pk2 240 81 [[3563547265313529,87525014536506,-1704910222986,65288223065,1038525916,623282064,7065761,32075,37310,-298,80],[-4351440697,4753979609,62742153,-5192568,100446,3698,929,-20,-1],[-1060005,-47330,4299,-95,-14],[-5,-3]],(2 : ℤ) ^ 38 * pk2 240 81 [[6154099002037723,-181478968851153,3803964818770,-126848198756,-1572445713,697460935,-17638120,1004411,-8261,828,25,-1],[22328304826,3015514426,-57283281,933261,-53016,12248,182,-14],[-600242,33388,1230,-120,-5],[-13,-1]],(2 : ℤ) ^ 38 * pk2 240 81 [[15431449926923533,-234573434530152,9155888937263,-109253467844,9496126612,-349177832,13381953,58396,11439,1180,-6,2],[130799613980,-406211644,49718468,3465684,136103,10339,-23,11],[540378,48569,152,1],[-6]],46519641663,31750454017,54292481392⟩,⟨⟨-4096,2348,-1644⟩,⟨-2633,-4096,-143⟩,⟨-2000,1180,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC1_3 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[70214,3344,155,6],[-1]],⟨⟨-4096,2405,-1827⟩,⟨-2896,-4096,52⟩,⟨-1790,1124,4096⟩⟩,10705737042,5957815749,8948840142,35⟩,
⟨2 ^ 16 * pk2 240 81 [[75128,3556,163,6,1]],⟨⟨-4096,2405,-1827⟩,⟨-2896,-4096,52⟩,⟨-1790,1124,4096⟩⟩,18577897432,10338726749,16072636614,32⟩,
⟨2 ^ 16 * pk2 240 81 [[82591,3493,183,8],[-1]],⟨⟨-4096,2348,-1644⟩,⟨-2633,-4096,-143⟩,⟨-2000,1180,4096⟩⟩,31444943867,21314973380,36799762745,24⟩]
set_option maxRecDepth 100000 in
def fsC1_5 : Sf := ⟨⟨(2 : ℤ) ^ 40 * pk2 240 81 [[513757909500795,33373320798701,758217570079,57606589914,6415138283,493064712,108996371,9305646,563405,46852,4151,259,27,2],[-535689773,533931530,43115839,1270958,121549,15868,1793,264,23,2],[-164272,-21076,-763,-42,-7,-1]],(2 : ℤ) ^ 40 * pk2 240 81 [[665233828783546,-12393041471878,-338952719239,-22670193620,-2980850912,-770490872,131302840,3503814,333907,24907,2026,-20,15,1],[493812117,230702675,4584640,-352358,-27989,-6479,1124,153,11,1],[-92438,-8685,-341,-30,-4]],(2 : ℤ) ^ 40 * pk2 240 81 [[3846092445654386,-67320173303777,1562313825811,-80629777756,-3993157756,-938579319,16213516,-1030196,94069,7265,987,240,9,1],[27531181226,215406417,7793686,128728,-45816,-12819,707,20,1],[36486,2052,-287,-48,-5,-1],[-2]],234067813373,187082582351,150993891984⟩,⟨⟨-2047,-1261,4096⟩,⟨-1390,-4096,787⟩,⟨4096,0,3999⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC1_4 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[92432,3220,220,13,1]],⟨⟨-4096,2348,-1644⟩,⟨-2633,-4096,-143⟩,⟨-2000,1180,4096⟩⟩,46519655622,31750463546,54292497683,24⟩,
⟨2 ^ 16 * pk2 240 81 [[105711,2691,246,20,2],[-1]],⟨⟨-2047,-1261,4096⟩,⟨-1390,-4096,787⟩,⟨4096,0,3999⟩⟩,126594655142,112202623928,89870054875,17⟩,
⟨2 ^ 16 * pk2 240 81 [[122398,2086,243,27,3,1],[-1]],⟨⟨-2047,-1261,4096⟩,⟨-1390,-4096,787⟩,⟨4096,0,3999⟩⟩,184634756126,146647059997,118734350257,14⟩]
set_option maxRecDepth 100000 in
def fsC1_6 : Sf := ⟨⟨(2 : ℤ) ^ 42 * pk2 240 81 [[131330335922467,15632315299068,1176712173628,113487677362,14755033020,2131729602,284369527,33508983,3828758,453405,54934,6568,775,91,11,1],[-165019634,150372365,26485772,2764338,326915,47580,7416,1061,138,17,2],[-60110,-13164,-1437,-149,-20,-3]],(2 : ℤ) ^ 42 * pk2 240 81 [[59619306921695,4375423626791,304162543353,30937817361,3955794523,585338387,121887225,15677591,1830582,218613,26585,3195,398,49,6,1],[-195147444,20440744,6956949,853366,100499,14582,2675,434,61,8,1],[-17146,-4884,-646,-70,-9,-1]],(2 : ℤ) ^ 42 * pk2 240 81 [[763240810370204,-7337634438979,131502904731,-30290037699,-3577187107,-572736335,99288199,7277798,861304,99425,11977,1395,163,18,2],[5502807882,65725070,4620394,-117822,-39980,-6305,1202,186,23,3],[-2659,-3571,-420,-46,-6,-1]],1380254002987,820786728638,1141483270086⟩,⟨⟨-719,-1567,4096⟩,⟨-1160,-4096,978⟩,⟨4096,0,1617⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC1_5 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[143356,1921,274,41,5]],⟨⟨-1619,1427,-4096⟩,⟨-1356,4096,-891⟩,⟨4096,0,-3330⟩⟩,275051794258,199241031125,223666576333,20⟩,
⟨2 ^ 16 * pk2 240 81 [[170126,1941,454,84,14,3,1],[-2]],⟨⟨-859,1560,-4096⟩,⟨-1233,4096,-973⟩,⟨4096,0,-1888⟩⟩,514696452738,312457510713,422810418197,24⟩,
⟨2 ^ 16 * pk2 240 81 [[201393,-9761,-322,-36,-5,-1,-1],[-1]],⟨⟨-719,-1567,4096⟩,⟨-1160,-4096,978⟩,⟨4096,0,1617⟩⟩,799647034548,471617101798,658990732337,34⟩]
set_option maxRecDepth 100000 in
def fsC1_7 : Sf := ⟨⟨(2 : ℤ) ^ 46 * pk2 240 81 [[14822677234251,109,8,19,22,44,-179,-88,-15,-31,36,3],[-36,-126,53,-165,124,43,43,3],[56,-17,-32,-2]],(2 : ℤ) ^ 46 * pk2 240 81 [[4129896064815,187027695240,31258720925,1032637926,54722569,3564550,404328,34899,2825,262,37,2],[-22139636,136576,821876,80900,5248,344,49,4],[-525,-328,-42,-1]],(2 : ℤ) ^ 46 * pk2 240 81 [[36533871836705,2376211441348,-40737774087,-2234335352,204954792,-4557506,14681,18752,319,95,-14,-3],[212716149,53631584,707967,-127118,6863,161,-30,-3],[-10502,-334,83,3]],13371137388620,8027721238504,16641568321838⟩,⟨⟨636,1614,4096⟩,⟨1067,4096,999⟩,⟨-4096,44,1467⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC1_6 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[210021,-101713,1867,-380,-19,-3],[3,-1]],⟨⟨636,1614,4096⟩,⟨1067,4096,999⟩,⟨-4096,44,1467⟩⟩,1431599258232,851044209338,1378437805742,65⟩,
⟨pk2 240 81 [[12263495787,-1696274829,54220087,-8328107,-301122,-89605,-8362,-1085,-135,-18,-2],[-182028,-11427,4319,-437,-31,-5,-1],[33]],⟨⟨636,1614,4096⟩,⟨1067,4096,999⟩,⟨-4096,44,1467⟩⟩,3984595034829,2368726102259,4323578117439,47⟩,
⟨pk2 240 81 [[7214613284,222489583,41813486,3989913,493165,58819,7503,959,125,17,2],[-20613,-612,723,144,25,4,1],[-1]],⟨⟨636,1614,4096⟩,⟨1067,4096,999⟩,⟨-4096,44,1467⟩⟩,8352899818326,4965556513594,10425320899565,29⟩]
set_option maxRecDepth 100000 in
def fsC1_8 : Sf := ⟨⟨(2 : ℤ) ^ 47 * pk2 240 81 [[8796093022113,74,39,54,114,32,-119,-127,51,22,2],[-102,48,10,0,96,99,5],[105,45,-15,-1]],(2 : ℤ) ^ 47 * pk2 240 81 [[2496148755920,65089592785,13768024911,249184967,10064883,232902,56009,3873,165,21,1],[-12411292,-349901,341935,27252,1243,59,4],[-105,-122,-18]],(2 : ℤ) ^ 47 * pk2 240 81 [[17610968535770,1117043238540,-18802134351,-1209634288,94711597,-2650567,-31840,4956,-233,-9,-2],[98107115,25057342,308452,-68967,2575,-10,-13],[-4922,-180,34,1]],20727993044223,13019360630339,26831878350794⟩,⟨⟨774,1686,4096⟩,⟨1092,4096,1034⟩,⟨-4096,147,1467⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC1_7 : List SF := [
⟨pk2 240 81 [[5902873499,107274439,21699300,1268713,130080,10308,1023,92,9,1],[-15746,-754,378,54,7,1]],⟨⟨774,1686,4096⟩,⟨1092,4096,1034⟩,⟨-4096,147,1467⟩⟩,13370422400084,8270490212442,17326540929592,27⟩]
set_option maxRecDepth 100000 in
def stC1_8 : St := fsC1_8.out
def runC1_0 : runF fd cfgC1 dtC1_0 fsC1_0 fsC1_1 = true := by decide +kernel
def runC1_1 : runF fd cfgC1 dtC1_1 fsC1_1 fsC1_2 = true := by decide +kernel
def runC1_2 : runF fd cfgC1 dtC1_2 fsC1_2 fsC1_3 = true := by decide +kernel
def runC1_3 : runF fd cfgC1 dtC1_3 fsC1_3 fsC1_4 = true := by decide +kernel
def runC1_4 : runF fd cfgC1 dtC1_4 fsC1_4 fsC1_5 = true := by decide +kernel
def runC1_5 : runF fd cfgC1 dtC1_5 fsC1_5 fsC1_6 = true := by decide +kernel
def runC1_6 : runF fd cfgC1 dtC1_6 fsC1_6 fsC1_7 = true := by decide +kernel
def runC1_7 : runF fd cfgC1 dtC1_7 fsC1_7 fsC1_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def kC1 : cfgOk cfgC1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def iC1 : iniOk fd cfgC1 bxC1 stC1_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goC1 : Goes fd cfgC1 stC1_0 stC1_8 :=
  GoesF.goes ((((((((goesF_of kC1 (by simp [dtC1_0]) runC1_0).trans
    (goesF_of kC1 (by simp [dtC1_1]) runC1_1)).trans
    (goesF_of kC1 (by simp [dtC1_2]) runC1_2)).trans
    (goesF_of kC1 (by simp [dtC1_3]) runC1_3)).trans
    (goesF_of kC1 (by simp [dtC1_4]) runC1_4)).trans
    (goesF_of kC1 (by simp [dtC1_5]) runC1_5)).trans
    (goesF_of kC1 (by simp [dtC1_6]) runC1_6)).trans
    (goesF_of kC1 (by simp [dtC1_7]) runC1_7))
set_option maxRecDepth 100000 in
theorem okC1 : RunOk fd cfgC1 bxC1 stC1_0 stC1_8 := ⟨kC1, iC1, by decide +kernel, goC1⟩
set_option maxRecDepth 100000 in
def cfgC2 : Cfg := ⟨240,117,11,216,90,34,26,48,4,20,2⟩
set_option maxRecDepth 100000 in
def bxC2 : Bx := ⟨353106262435003536957767680,8845299422756648697987072,229018907267795683115008⟩
set_option maxRecDepth 100000 in
def stC2_0 : St := ⟨pk2 240 117 [[1237940039285380274899124224]],pk2 240 117 [[353106262435003536957767680,8845299422756648697987072]],pk2 240 117 [[2508199797940566841710638184,139574283476655249236101998,-26859386380217735087460542,8973607105697437941015325,-3770940689583255552244867,1770079973550115620023052,-921499907486705420540369,443017379045140193832287,-282367799140876248572368,155352153589668749042018,-85744560734808614235251,39798806646860281871028,-14020932144729489612814],[229018907267795683115008]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsC2_0 : Sf := ⟨stC2_0, idF⟩
set_option maxRecDepth 100000 in
def fsC2_1 : Sf := ⟨⟨(2 : ℤ) ^ 15 * pk2 240 117 [[50054591579354312436261,-120849455579779141175,-53198742837480679211,17784709997897021977,-7532389548210401155,3445723700748908372,-1858421371366200639,921817999871466063,-610119937528279869,309782803879797150,-156564428961474242,142260488269683807,-4134835359066778,-1095981698483272,425147816885948,-180171259890221,81721931477828,-38576803492948,17743975062343,-8610888619762,3670152090762,-1455410087312,582012978598,-55522498220,-17103255226,6285707256,-2609410542,1118998399,-479088733,199177138,-81034978,29724876,-9684161,2659234,-267721,-125439,37257,-14851,5913,-2292,845,-293,87,-20,2,1,-1],[468582330086740365,-2498233758712145,-1606506835664515,530159515693654,-224342138493871,102882441765099,-55309361372789,27235031895173,-18025906117538,9207732594470,-4703464767137,3995835878048,-169629171265,-44591774003,17123541461,-7329430045,3333919733,-1583346739,729130582,-357279292,151457767,-60349415,25840410,-1756310,-499960,168901,-70299,30052,-12852,5283,-2148,754,-233,63,7,-7,2,-1],[7130346570038,25109518606,-32639784761,10684001468,-4534748470,2076816904,-1120595643,555252943,-367530621,186634356,-94587287,85185185,-2461434,-586278,232015,-99495,45039,-21484,9835,-4875,2014,-785,373,11,-14,5,-2,1],[94454455,-268385,-302236,99265,-41347,18699,-10114,5039,-3350,1678,-829,835,5,-12,5,-2,1],[640,-9,-5,2,-1]],(2 : ℤ) ^ 15 * pk2 240 117 [[15322504390337759429458,70319384977467804558,4460063254411672195,-1454344208360464916,600611731343841456,-317072938954848743,142396676840275229,-52122295744954546,28518805692460167,-24546066201131962,19262305486901606,19680174723640304,10141293489799086,390875643410947,-120938833358185,52081856047435,-24379206991996,11529340451030,-5436323080570,2619191962856,-1226527051358,536130530625,-155509295269,93682263303,-7921329883,5886866365,-2411229260,1023416863,-435497988,181346777,-73116660,27328639,-9098338,2603453,-414722,-7396,32766,-12387,5185,-2135,854,-331,121,-42,14,-4,1,-1],[-50879076075546537,-7556747403988317,430631528002894,-138996541710212,61844042194759,-29189342198857,15662018516887,-7835766952532,5026568896026,-2653860169287,1415479537739,-1043642678574,156876451577,-41837700100,16114035742,-6790703468,3081767180,-1444998436,667665932,-318848957,138518483,-55449925,20428756,-3664409,-206223,126095,-54023,24019,-10648,4604,-1975,781,-291,103,-27,8,-4,2,-1],[-1706888054279,42071960083,-30017453201,9823846646,-4218224226,1958799047,-1048041826,510952078,-337014212,175089620,-91960063,66510781,-6462795,-532486,159230,-71333,33232,-16169,7606,-3840,1685,-721,346,-55,17,-8,3,-1,1],[91499001,1783512,-182471,64026,-27821,12843,-6959,3588,-2297,1179,-595,601,-36,20,-7,3,-1,1],[337,-33,7,-2,1]],(2 : ℤ) ^ 15 * pk2 240 117 [[73972623649518650477641,3936309061486544787121,-739276282176809660586,247907467755046541388,-104257594717789178697,48970251004432774301,-25486687527543007418,12261533156818179009,-7805449297749112818,4299690242043546525,-2375144539836090753,1096951768853463199,-394287775411665710,2252332183162706,-955372909623112,402973073462928,-183372395034392,85892348017135,-39853046901571,18996158928709,-8419590868502,3438687435818,-1182995956104,329646892294,-1099924957,904377298,-367010900,153236118,-64298562,26274808,-10356596,3696537,-1135020,279944,9797,-27699,17565,-6887,2761,-1090,416,-151,51,-15,4,-1],[6296463650509193294,-9605834185417705,3556302852518101,-1164852284374041,497316525498263,-230991824128432,123032667557577,-60289220183922,39317817003343,-20629206107256,10878277374085,-7702441954760,964789657915,-5449232965,2548188146,-1056635027,473634240,-220147083,100828921,-47668724,20369044,-7882016,2798837,-309600,-150527,76738,-31776,13620,-5837,2443,-995,374,-126,37,-7],[-15349752576076,-24114706768,-4914199272,1600076901,-669413857,307888706,-163794706,79192000,-52424667,27217749,-14197397,10102366,-878082,-276701,103795,-44364,20248,-9575,4430,-2146,927,-374,149,-22],[14885152,300586,-130360,42029,-18208,8445,-4549,2237,-1479,760,-395,315,-21],[292,4]],598,827,1062⟩,⟨⟨-162,-2858,-4096⟩,⟨-470,-4096,-1783⟩,⟨-4096,0,-1174⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_0 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[64515,-1346,-441,122,-53,25,-13,6,-4,2,-1,1],[4]],⟨⟨-162,-2858,-4096⟩,⟨-470,-4096,-1783⟩,⟨-4096,0,-1174⟩⟩,37,43,63,61⟩,
⟨2 ^ 16 * pk2 240 117 [[56878,1480,96,-11,5,-3,1],[-1]],⟨⟨-162,-2858,-4096⟩,⟨-470,-4096,-1783⟩,⟨-4096,0,-1174⟩⟩,101,117,195,33⟩]
set_option maxRecDepth 100000 in
def fsC2_2 : Sf := ⟨⟨(2 : ℤ) ^ 11 * pk2 240 117 [[1059130751613305994421000,235807623298780329895,-1172350807251252380719,408620355361211064499,-174236170740734202782,82427218105890001525,-43881269749704090883,21392521205472147924,-14030076026375957507,7345344884268490833,-5585800049718520554,977491736587112116,-324962016085829464,-20464176471350285,5791796311232882,-2586462898460583,1210420492486048,-552603580005393,270689098108645,-116593328669555,49460519119364,-12605152326786,2383636214767,928429544077,-194141722034,30625872528,-13632743793,5622630978,-2284030932,808926983,-248453070,39655943,5702934,-10473203,2049288,-374144,189933,-80345,29145,-9521,2685,-532,6,66,-30,-8,5,-4,6],[9603303131491015866,130287054357836241,-17991681884746781,6511520818023000,-2812860631332938,1341270281362104,-728592117373870,361037931205031,-241153518724207,121062869033500,-115943693375147,2045001065635,-932091660420,-198916917864,80097395830,-36336888174,17240980316,-7794319855,3876416838,-1553880360,742915978,-17719342,-3769643,9203048,-2846404,988807,-418822,171657,-69972,25091,-8372,1427,-160,-113,49,-34,5,-13,-5,6,-2,1],[66651011659580,806142616946,-120970354621,43611394628,-18808587885,8966938614,-4897133488,2425868855,-1637265448,809713344,-820425918,-16592079,4831401,-3276445,1284401,-569261,266471,-120567,59158,-24289,11322,-1120,259,64,-52,12,0,1,6,-7,3,-1],[295386373,6903457,-1323527,481240,-206851,98316,-53242,26070,-17542,8814,-8102,264,-114,-50,18,-5,1,8,-9,4,-2,1],[2702,103,-25,16,-14,-13,7,-3,2,-1,1,-1]],(2 : ℤ) ^ 11 * pk2 240 117 [[357527392430546181932564,-436228601476557822999,358439013829968622674,-124351960961269776166,52223178957028545999,-24425387201783323650,12348125233056236210,-5766227561849673831,3546722648869192499,-2104497876747045838,452370560513516654,-942513649059172755,347990093748905475,-8218627397642111,4037140683934222,-1681790436321928,754403274865619,-346644309088016,161774736286268,-73015094600752,33759822305600,-11650717849137,4374519002483,-1414385226541,235677577077,15044808929,-5353016540,2348598051,-956799650,322822367,-84888928,-4306465,15585045,-11008160,3862962,-891247,-43928,82911,-32485,12997,-4967,1782,-576,154,-27,2,-5,-7,-2],[-3843713106924080978,-23285328737780070,-13978238295785501,4932799194750571,-2099415378188951,989971337213958,-517412418588810,246730357757265,-159457169532927,87065994708086,-47354708959332,21982311178235,-7863388190239,-208863554369,22037314046,-12448671766,6527262006,-2962248770,1623784892,-624459781,253148073,26490025,-35239311,30713877,-3889339,-990019,353081,-154558,65826,-27911,11088,-4280,1279,-301,30,2,3,0,-6,-2,1],[68733308651271,1690264093155,-12829707110,7942280259,-3780569320,1925131135,-1222904939,715139387,-503828067,195821483,-511115228,-175085344,56688759,5164077,-1053618,476413,-221504,102745,-49990,23043,-9189,4346,-1105,-43,-34,28,-14,11,5,3,-1],[-82069102,-15518382,980477,-402924,175577,-84153,45430,-22787,14802,-7610,6837,-484,261,-72,28,-11,10,5,3,-2,1],[-1861,82,-15,12,-5,4,-2,1,-1]],(2 : ℤ) ^ 11 * pk2 240 117 [[1177421959471072821789715,58531399119476706969459,-11000880452522542645801,3672179670867120764729,-1542875289480869177629,724215104519455521496,-376980396742649310599,181372187937006417741,-115487210682810907468,63568012425866981900,-35139150167004755583,16298524070687836928,-5744542513443296215,19481670993624070,-5668562141459271,2496541036738112,-1155569976280726,531278364599562,-257133700235145,114872793374576,-47931262489777,17219288460882,-4241008672968,-265488260243,30394588359,11320470466,-4270295906,1820156181,-758686306,297903253,-109273390,32461322,-7791132,773766,268675,-159318,-4151,11812,-4599,1924,-782,307,-104,33,-3,-5,-2,-2,-1],[93151702053759956441,-165809587506795670,18284469713917983,-6522021314089655,2797905577036302,-1329814875653040,714342175733102,-353431530958707,231875794544824,-119534071745131,102717951778999,-9768921441859,3521695964499,-104370671088,25331713941,-11501144907,5394759720,-2472540219,1214892954,-528638388,223875703,-63581249,13911010,3078676,-237853,-147004,49033,-21287,9043,-4021,1717,-738,257,-73,0,2,-3,2,-2,-1],[-67518702523972,430558388292,-36072001796,14253984697,-6190804296,2962638331,-1611253246,803065024,-533166598,268197067,-258757692,4226549,-3532804,676656,-168135,72499,-32296,14942,-6944,3364,-1252,862,-227,6,1,0,-1,1,2,1],[92553314,-455814,179016,-71836,30871,-14653,7765,-3727,2447,-1296,850,-233,91,7,1,0,1,2,1],[-480,-21,0,1,0,1,-1]],1365,1876,2400⟩,⟨⟨-162,-2858,-4096⟩,⟨-470,-4096,-1783⟩,⟨-4096,0,-1174⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_1 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[50660,792,97,-25,11,-5,3,-2,1,0,0,-1],[-1]],⟨⟨-162,-2858,-4096⟩,⟨-470,-4096,-1783⟩,⟨-4096,0,-1174⟩⟩,602,831,1066,27⟩,
⟨2 ^ 16 * pk2 240 117 [[45296,366,104,-33,14,-6,3,-1,1,-1],[-1]],⟨⟨-162,-2858,-4096⟩,⟨-470,-4096,-1783⟩,⟨-4096,0,-1174⟩⟩,926,1276,1635,23⟩]
set_option maxRecDepth 100000 in
def fsC2_3 : Sf := ⟨⟨(2 : ℤ) ^ 12 * pk2 240 117 [[698350425223492470356586,998099246384328503377,-781916062565155550233,276196302953325856854,-118672808927444779781,55328261070068569367,-27870129369710551186,14638194342233940012,-8384497878335897408,6111384000386373051,-3370408412235888108,1559535344567249243,-550038038940405027,1182351342593962,-4430384518293944,1789129865917284,-788035392181668,342309750106730,-141791517213547,52818565693870,-18340281505729,4399893080999,-1574238072497,423856157673,-61553823279,-10684601336,5750195575,-2483871324,1072203885,-447813621,172773353,-63860762,22676810,-7709808,2599463,-826629,270413,-97382,37879,-14243,5246,-1885,638,-195,54,-34,15,-4,7],[6320095193464352683,105184067781264769,26763951783599985,-8850095582921266,3723811294576958,-1781977869760555,969543429940067,-419391739688634,306106042093702,-110300960963595,61375059984580,-28400046263321,9969498817140,32393870081,-18820114988,8256520273,-4067309610,2493409458,-1332659373,724044673,-375636975,180158029,-69057733,22196965,-6097585,1642282,-756389,306080,-123894,48582,-18402,6613,-2236,702,-207,42,-16,-7,-5,7,-3,1],[-134190938780176,-381513730316,-48750073609,23453779082,-8131267293,3869523883,-2386438419,613639902,-777319344,-206156597,127048308,-58970387,23629207,-3964522,3903342,-1596180,719008,-323989,145190,-62391,26161,-9557,3557,-1084,232,-50,28,-12,7,-9,4,-1],[284183268,-24866590,-6377358,1992069,-865508,417413,-225455,101384,-71358,29900,-16904,7851,-2826,86,-71,32,-17,12,-13,6,-3,1],[15111,338,81,-24,3,-21,11,-5,4,-1,1,-1]],(2 : ℤ) ^ 12 * pk2 240 117 [[263049239797518494446166,-1289451193538925244059,397673299312566361418,-137642508746107929503,57757834809455985053,-27577036471229479294,14917823173476234281,-6578986837642176130,4664331715776417706,-1779914116366183195,978160687192564982,-462699473049727512,170657150598895053,-10626545879061414,3508910916662129,-1489664409088826,674511711520945,-314508602327316,150528410490390,-71901132334231,33463649613467,-14295333046555,5264901765236,-1607017696831,375317581356,-66293218917,28617302979,-12054478101,5109022646,-2132163998,861245341,-332415174,120451972,-39961539,12065030,-3260627,860457,-270993,108045,-42137,16098,-5963,2109,-708,223,-72,20,-10,3],[-3876575804139038568,75681705456360192,-10745374140801362,3922005555604193,-1670733392710208,786707597023012,-406997217822519,201994690489308,-123573442590157,73507989983513,-40222307580358,19005147089695,-7022549881678,449099907159,-197016045439,82912238075,-37463195954,17512423965,-8205382559,3796677285,-1716894060,705365724,-261136883,79994557,-18937523,3499686,-1518241,633151,-265480,109370,-43726,16691,-5989,1971,-593,158,-45,12,-10,3,-1,1],[45899168656097,-1016777152337,330977611767,-114124501552,49293962204,-23338839688,12128499160,-5984394521,3716392496,-2172131887,1201289472,-564304901,206930998,-11263193,5944779,-2480539,1118220,-514293,236970,-106794,47063,-18639,6904,-2112,492,-91,39,-14,11,-4,2,-1],[-943941945,698881,-7841873,2636781,-1135261,541235,-286487,134931,-89006,44358,-24678,11559,-4211,195,-105,45,-19,14,-6,2,-1,1],[17858,85,112,-35,13,-11,6,-3,2,-1,1]],(2 : ℤ) ^ 12 * pk2 240 117 [[601060249941824687918225,27430176566791448686741,-5090674117756495659884,1692845124350546693296,-710476116013616959194,333224164430109982326,-173297793734217133836,83417689995525866925,-53059320814856803675,29346883844514589670,-16206811724600826406,7523950928077246687,-2649825937137166694,-1262341984460137,2203983741889088,-903985237487722,403120044807528,-177523136917859,77223238609835,-31599406295628,12480006794975,-4109262501068,1501083309443,-448555350305,99425428891,-15004700494,6732721000,-2805638494,1174305084,-482068918,191330726,-72405160,25727941,-8379439,2498794,-660975,169179,-52157,20790,-8023,3028,-1106,388,-128,42,-15,2,-3],[42986301797422314319,-27005175109421526,-12075500289399022,4034544520806087,-1702790469938599,815126111353274,-442390147352232,193865918448140,-139215788165169,52614920855317,-28974283812355,13503463705360,-4824019518531,92034695816,-52318039203,21870289969,-9858417952,4543128286,-2097187664,948451246,-419130834,166430709,-61187340,18464237,-4214186,704866,-314032,130362,-54376,22232,-8803,3326,-1180,386,-118,31,-10,4,-3],[60011068591048,-28854363180,100107535264,-34430939453,14795513634,-7039159996,3717070076,-1760804228,1151772610,-587902453,324625371,-151768104,54991180,-2108423,1284564,-534348,240933,-110406,50645,-22662,9914,-3876,1433,-436,102,-18,7,-2,3],[-308967015,-1369269,-1754393,587580,-253225,120919,-64278,29990,-20036,9668,-5369,2507,-910,38,-21,9,-3,4],[4090,31,24,-7,3,-1]],2835,3924,4927⟩,⟨⟨-134,-2860,-4096⟩,⟨-492,-4096,-1755⟩,⟨-4096,19,-1165⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_2 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[40629,100,110,-37,16,-8,4,-2,1,-1,1],[-1]],⟨⟨-134,-2860,-4096⟩,⟨-492,-4096,-1755⟩,⟨-4096,19,-1165⟩⟩,1381,1916,2409,22⟩,
⟨2 ^ 16 * pk2 240 117 [[36758,-67,113,-40,17,-8,5,-2,2],[-1]],⟨⟨-134,-2860,-4096⟩,⟨-492,-4096,-1755⟩,⟨-4096,19,-1165⟩⟩,1957,2714,3411,22⟩]
set_option maxRecDepth 100000 in
def fsC2_4 : Sf := ⟨⟨(2 : ℤ) ^ 13 * pk2 240 117 [[454493913410171080403869,981018492781690330589,-532765806225456818586,191955985706511593295,-81737291447590349350,39448700147488382500,-20581728734537676554,10648912763529144274,-7123972439981899581,3187194935902432390,-2002673841505107017,1925195371538864074,-690621575905963327,25839509467920965,-14482103194130889,6124995629660893,-2728424949526311,1231825844448734,-560017261801591,238548689763740,-97658131385718,32267273155515,-4998554533191,-1125904588676,273988884460,-69439948141,35956733265,-16770113694,8066694228,-3902900100,1841516767,-838554976,348745348,-118544824,32128404,-9859585,3863928,-1475672,556057,-201179,68075,-20807,5380,-1015,96,-9,3,5,2],[4173295581700864538,-14002138076855432,68234798167148942,-23411495118352320,10012870914945988,-4696494632121400,2452834160193479,-1153104718300537,715303838079798,-427419377764116,226032352208150,-60170129570941,21238186958463,-44332525391,-21914751202,9651594498,-8411207307,6588859455,-3914360202,2801820511,-2214898715,1446352481,-664771347,266443808,-81442352,24459914,-10451781,4348886,-1787955,713263,-269220,91048,-26277,6227,-1201,202,-70,7,-3,4,-1,-1,1],[-314295082657219,586058962747,-555405193665,181108751133,-70022498768,30188733889,-15357637016,6031713778,-3339541149,2959568067,-1244497208,-1000951390,420789381,-88841270,45199434,-19257888,8695989,-3996256,1853132,-827124,357601,-134966,39768,-8501,2349,-590,232,-88,31,-15,4,0,-1],[1891826032,-5758972,-60817495,21227847,-9306059,4426803,-2322825,1112974,-692361,402158,-217295,75681,-28549,2375,-1068,451,-199,89,-47,20,-7,1],[138696,-748,1524,-524,213,-115,60,-27,17,-10,5,-2]],(2 : ℤ) ^ 13 * pk2 240 117 [[191728638830197019392784,-1417361303386560135723,360930887757419150605,-123380450455068450226,52455752540872113442,-24244084999566163587,12621846981207667872,-5705014316661924265,3354566786114993670,-2302850515685431025,1138114409940510650,64210330358097719,-24623456764935932,-552951992191343,-1376695111913506,584248118020684,-260100927417749,115569826732822,-49434358611496,17682947000559,-7207530391134,1598568623332,1860832887575,-1495310280684,334876108821,-59672649573,28043646445,-12710497054,5952158665,-2803478018,1294906731,-584046839,244514590,-85437475,24354207,-7295603,2600559,-973278,381667,-145857,53460,-18448,5819,-1631,423,-125,39,-13,5],[-3378053605457592743,72873367418180777,7421600573549088,-2568619866382791,1140512393316331,-541780044897566,286203512773115,-133226685229938,83795072700736,-50577713792095,26334547027113,-5662028645777,2071603884342,167959947605,-57097923559,23311335343,-12362964919,7086513512,-3769416726,2297533090,-1528051693,913667826,-428044050,171632832,-48825659,13276994,-5727686,2426342,-1025598,426233,-170461,63063,-20906,6084,-1575,417,-144,45,-19,7,-2,1],[-39197182496768,-1337755388640,-195456667412,67226431910,-26631264246,11416065178,-5849557121,2128792374,-1090893412,1195396950,-456039638,-626188085,251092617,-42297737,21180960,-9016338,4112099,-1920019,900112,-413830,190530,-79039,26105,-7034,2035,-554,226,-90,37,-15,5,-2],[793844672,7253442,-24253946,8420406,-3745570,1802358,-949015,464154,-292438,162091,-90106,42249,-16337,1714,-793,338,-150,70,-34,14,-6,2],[53410,-201,964,-334,140,-72,38,-18,11,-6,4,-1]],(2 : ℤ) ^ 13 * pk2 240 117 [[313835291050681454382686,12822601780191542115137,-2327796854549350468729,770366074183824589691,-322662256289858121616,151341641760925189282,-78747500820511850896,37901326202018059682,-24245503720095743342,13230991694748926349,-7325571373395585716,3533637182611498766,-1243937294155830685,-6635280026700333,3449228543321414,-1465382611177785,653599840908720,-295504265614973,135959208123512,-59335606168881,23824471718146,-8007419137932,2259680657161,-417143331479,95972940010,-17870777581,8036264632,-3492852390,1548569856,-684191078,295774042,-124646283,49439411,-16873188,4859573,-1425368,485900,-181321,73204,-28955,11127,-4097,1417,-453,139,-45,13,-6,2],[19633288933807740957,31524571432447897,-16298233635946153,5572400578184362,-2370944284516877,1109642535560668,-578800134298916,271710031371240,-167903964396378,101084884649894,-53345792994773,13446939583124,-4732677818470,97848132774,-40278113698,16916035832,-7817041692,3758804490,-1808660310,894844372,-452199599,214229613,-89373318,32007925,-8532853,2112958,-925493,396934,-171161,73076,-30300,11862,-4270,1379,-404,121,-43,16,-7,2,-1],[74028563009409,-480259146623,42020614130,-15136581843,6537059549,-3179687634,1659201491,-873305188,571368882,-259241938,164723614,-158325801,58830197,-6101226,3007699,-1277332,586632,-276975,131013,-61649,29451,-12878,4619,-1412,413,-116,49,-20,10,-3,1],[-94613633,5418918,-3046495,1046541,-466767,225970,-119098,59228,-37782,20042,-11454,6622,-2554,281,-136,58,-26,14,-6,2,-1],[6416,-24,139,-47,20,-10,5,-2,2,-1,1]],6194,8539,10710⟩,⟨⟨-134,-2860,-4096⟩,⟨-492,-4096,-1755⟩,⟨-4096,19,-1165⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_3 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[32595,-170,114,-40,17,-8,4,-2,1,-1,1],[-1]],⟨⟨-134,-2860,-4096⟩,⟨-492,-4096,-1755⟩,⟨-4096,19,-1165⟩⟩,2839,3928,4931,23⟩,
⟨2 ^ 16 * pk2 240 117 [[29257,-235,113,-40,18,-8,4,-2,1,-1],[-1]],⟨⟨-134,-2860,-4096⟩,⟨-492,-4096,-1755⟩,⟨-4096,19,-1165⟩⟩,4083,5647,7088,25⟩]
set_option maxRecDepth 100000 in
def fsC2_5 : Sf := ⟨⟨(2 : ℤ) ^ 15 * pk2 240 117 [[145607294718813055720022,445465435087844245493,-198370336946663753003,72240127630289430011,-31122230399447461402,14387767792791174461,-7820186978722622295,3610329682656930567,-2506299370770835473,1618101608451671449,-644894762026967736,272976840470551269,-384732818991911403,28126806840397052,-12829179039347755,5472062123366014,-2476007677457806,1138569996078122,-523573329064500,242358809381400,-103920931636076,39868941289955,-13359724235026,2818767737751,352869450337,-51291335104,29594695764,-14867850720,7744273149,-4002677422,2045382611,-1044008860,507828896,-235853584,103248977,-39020155,12978105,-5289875,2099379,-819718,309307,-111062,37078,-11101,2839,-543,35,26,-15],[1488742269808872057,-75699274281883540,49827441073106181,-17306396257696326,7387245191603365,-3515952073139613,1816618085158276,-893078853041005,550176833586736,-289067608857263,175084200210956,-85098013379697,14300759181527,-180880671807,-7685483501,8539566178,-7903785959,6468831085,-4589598522,2859363045,-2012379375,1135102300,-795857098,491050545,-183611412,64200304,-27061534,11525336,-4893921,2038592,-820134,310565,-106865,32685,-7932,1318,-247,55,0,-10,9,-7,4,-2,1],[-221919709906234,1386487889362,-442631341193,114916724112,-37565879888,16339921382,-7020048399,3326534535,-1709425900,102214905,-796685521,374656217,883731268,-216696353,95114822,-40967203,18670852,-8667533,4039520,-1881477,832417,-337454,121198,-33117,5044,-1554,555,-197,62,-17,0,4,-4,2,-1,1],[1559734673,147877901,-112458204,40553978,-17652789,8456884,-4391778,2173466,-1333781,713945,-422438,207933,-51456,6176,-2227,900,-385,164,-72,30,-10,2,1,-1,1],[245490,-6224,3004,-968,381,-182,91,-44,27,-13,8,-5,-1]],(2 : ℤ) ^ 15 * pk2 240 117 [[69108766000215635031336,-637427295676222639339,149534070607450870691,-50922614625320834749,21487897863804148674,-10388677049294472826,5188542818662326820,-2663414043658498794,1503101262808995182,-664970133631424730,546413566692048501,-286313533797062767,-93811870755694181,8633065816414175,-4360991911276522,1873072216712703,-854698330572269,397246243294978,-184386332432519,86908251657857,-38024916900598,14654423397511,-5638281781030,1680634601775,34878965258,51453602805,-17400335438,6241601110,-1862863171,342000147,105671093,-193343362,150465337,-90294244,48000916,-20378217,6690249,-2787992,1138624,-461537,182791,-70088,25710,-8870,2861,-858,235,-66,23],[-1382322521627121761,7138788741556627,15487401078168115,-5563612908476094,2419358929520403,-1158498444021729,603391107175200,-297007644848008,184309888383161,-98878071071717,57907146519389,-28124407231509,7270529651212,-641351155357,236534129548,-100503191552,43853433157,-18857643112,7913516514,-3305941227,1038235702,-243306849,-126112531,186191183,-89762246,30260603,-13010265,5649924,-2461385,1058477,-444411,179423,-67952,24331,-7803,2186,-683,254,-91,31,-9,2],[-70276749328469,679188832929,-659292908597,220724199238,-89744707235,42261094386,-21117964486,10446557059,-6162392334,2826956344,-2113975685,1045402319,305011811,-88548142,41483062,-18054500,8331904,-3932078,1866792,-886617,407664,-171791,70238,-25159,6052,-2138,853,-346,137,-53,18,-5,1],[2099399464,35443810,-42815274,15948654,-7163520,3468074,-1824562,906506,-561387,311201,-174759,86234,-34435,6021,-2423,1023,-455,206,-94,42,-17,6,-1],[91699,-3654,2586,-892,372,-179,91,-45,27,-14,9,-4]],(2 : ℤ) ^ 15 * pk2 240 117 [[83607779975787337403700,2953487124192779231279,-517564951861397097988,169852134805697960403,-70947299444877030061,33135434907347133627,-17287017346354695099,8241153941788375924,-5317506432280474528,2962106573420661143,-1589351264773162275,723828510351632262,-297609800345518774,-3389763092980517,1424369558386884,-606708681743319,272748140277452,-124289379095201,56874542532591,-25763672805879,10928042716652,-4320431681159,1193118902243,-103009999856,-3327373065,13315447626,-5177985076,2124875547,-833150026,307032487,-100861154,23420806,-31472,-3967642,3441313,-1746064,533447,-227437,97790,-42140,17955,-7517,3069,-1207,456,-166,57,-20,8],[4366940110076089427,21117693156069314,-5927922723719029,2015311756674281,-847745942400291,401932132315479,-206175904576486,101443096690777,-61941729084108,31892343886761,-20039386768759,9771236594423,-809526432929,-111139673984,47401798804,-20693886106,9343416595,-4218838439,1887899639,-850797161,334867621,-119280703,23679967,7338212,-6893261,1889702,-856782,387581,-178309,81721,-37078,16578,-7132,2990,-1167,406,-142,57,-23,9,-3,1],[26094398599067,-113529428465,-104435530767,36986056903,-15791968021,7576963688,-3866580866,1930375662,-1153573710,567115235,-385746106,192498548,10983852,-3501651,2059484,-911500,435453,-215593,107917,-53830,27255,-12470,6328,-3031,960,-349,147,-62,27,-11,4,-2,1],[333348065,1056363,-1189526,493883,-256038,128725,-71922,35832,-23487,15009,-6655,3239,-3746,783,-344,149,-68,32,-15,7,-3,1],[2057,-283,307,-110,48,-24,12,-6,4,-2,1,-1]],18378,23242,30974⟩,⟨⟨-35,-2501,-4096⟩,⟨-392,-4096,-1649⟩,⟨-4096,-21,-1059⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_4 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[26802,-287,116,-42,18,-9,5,-3,2,-1,0,-1],[-1]],⟨⟨-35,-2501,-4096⟩,⟨-392,-4096,-1649⟩,⟨-4096,-21,-1059⟩⟩,6838,8634,11556,31⟩,
⟨2 ^ 16 * pk2 240 117 [[24089,-322,117,-42,18,-9,4,-2,1,0,1],[-1]],⟨⟨-35,-2501,-4096⟩,⟨-392,-4096,-1649⟩,⟨-4096,-21,-1059⟩⟩,11146,14073,18834,30⟩]
set_option maxRecDepth 100000 in
def fsC2_6 : Sf := ⟨⟨(2 : ℤ) ^ 17 * pk2 240 117 [[45346374906005870001907,215384065598544903894,-82732507393721036763,30274190149435510866,-12964655229439291574,6192109986783142387,-3312069199385114052,1547287167085232732,-1060653146300079769,584372788880380031,-273980055222407729,238401007884013287,57208376861930268,25711740015825773,-9969167585183693,4067442794502415,-1809713840239273,832234484350732,-393636597485102,179778903029164,-84512309886748,36062050319999,-14064742258468,4895486399620,-1117524399662,42255198095,3061727049,-6865456190,4565027966,-2630392440,1379198573,-745086802,368755438,-194103006,97584433,-53021675,24573107,-13270021,5447956,-2220761,896739,-354701,135785,-49735,17115,-5450,1529,-390,62],[620962679878574867,-66311043151013334,29099055970089194,-10137226613692312,4332588052428685,-2045666989366858,1058791110115408,-521409282135303,319386407097193,-176643460938671,102701922325120,-39112218960568,27794801736608,-267697786704,-18031669284,46553731336,-30008293675,17111836240,-9047614437,5051819307,-2491528680,1321960767,-565972287,411444393,-110053474,120040620,-50498799,21364555,-9199126,3950176,-1672891,683794,-268240,97166,-31342,9167,-1824,276,-8,-36,31,-20,12,-6,3,-2,1],[-125692933365921,702810904143,32647371718,-64767764762,38850591575,-21345781680,12009603296,-6361107059,3939779691,-2295008202,1089490529,-1229796074,-169318281,-334237830,142479621,-59263331,26543343,-12256707,5797566,-2673351,1252990,-539195,217593,-73699,22235,-2236,407,13,-66,54,-35,22,-12,7,-4,2,-1],[233413078,288742989,-136026691,48809585,-20984561,9919327,-5127121,2534207,-1540782,854467,-494732,197792,-130475,6794,-1532,220,9,-43,32,-25,14,-10,5,-4,2,-1,1],[285128,-7959,1708,-295,51,-7,-2,5,-2,2,-1,3,1,2,-1]],(2 : ℤ) ^ 17 * pk2 240 117 [[24344469672346869922318,-259510744714305896570,58381493138707902275,-19932468347257838868,8531196035722047736,-4001377493088369987,2010434459321338137,-1046838614188754748,569938826804039958,-319017188811525525,221969366083104455,-14355220795537540,133418458011669952,9948445970414346,-4604491095247998,1942914428795294,-878729452479337,409033132287395,-195252932993696,90210514438402,-42734415403018,18655921987600,-7127860207866,3028928650374,-523728829250,214712649992,-81636241041,31506038056,-12729535369,5129056222,-2052300350,748871175,-259973426,65422814,-2363361,-10739314,10020803,-6396239,2765623,-1179388,496150,-205619,83285,-33099,12753,-4843,1807,-686,254],[-521668133997043796,-16997153566267099,13480806927762691,-4886338919516914,2124704216908930,-1013018760360870,527798386212355,-260925529382587,160475040255259,-89024648188039,50895953000374,-21999168098888,12122848308660,-1116138823854,444351083079,-163312280603,68078089843,-29669807983,13579168369,-5779964764,2680869356,-1036462071,417025223,-26136809,21506123,57137296,-25463003,11274303,-5009924,2216535,-966118,412461,-169771,67435,-24963,9708,-3172,1375,-518,193,-70,24,-7,2],[-57784390967317,1434392808776,-598191420645,189011091904,-75376967110,34055295917,-17035879446,8264926892,-4910490155,2671863279,-1708447115,199006214,-764123342,-150879888,70677195,-31053418,14344107,-6775055,3254412,-1538746,730264,-326344,134269,-55493,16531,-6428,2506,-973,390,-155,60,-21,7,-1,0,1],[1855910161,105864941,-66167917,25223043,-11232172,5412215,-2829414,1414035,-860747,480381,-272901,129002,-62157,12454,-4969,1872,-786,344,-157,67,-30,11,-4,0,0,-1],[134444,-8902,3753,-1212,485,-221,111,-53,33,-18,11,-3,3,1]],(2 : ℤ) ^ 17 * pk2 240 117 [[22647713912734057930923,659536532872423330549,-108487350227605413312,34944290883378238739,-14464424647297440818,6746367975819443205,-3524354443680218128,1658807685532794490,-1091965685073938487,597186177154107640,-316836048848916517,165934072106769015,-24550266531700358,-1934620725853129,508222175335068,-192614232619422,82532982350491,-36899030536166,17006938200700,-7614204131782,3484314596704,-1390359936524,626740748895,-47158437707,92275803826,45069214091,-19377105871,8079604226,-3460079226,1480701845,-628671287,255802690,-101037586,36440274,-11268647,3220442,-370236,-55838,43915,-26237,13718,-6888,3349,-1638,781,-377,180,-84,38],[924639826671644112,8189026970791817,-1444914942984176,465361871359265,-190350849078378,87598672293893,-44444900685713,21788107507881,-13051003710050,7191799066281,-4413212969680,1042947759961,-1651475249015,-212512047367,104869861067,-42676346623,18948934072,-8696435064,4117445691,-1879664708,890951885,-383044766,159116866,-49918772,17644329,677315,-466297,280552,-146202,73288,-35282,17204,-7963,3834,-1753,917,-389,213,-88,36,-15,6,-2,1],[6232365512346,170260322548,-140188561867,49789656887,-21335765122,10070358308,-5188885723,2577536454,-1550458489,859040218,-512486846,170551853,-165346729,-1679360,1336613,-829677,445809,-231852,117792,-60852,29770,-14705,6194,-3794,1033,-928,400,-170,74,-32,13,-6,2,-1],[411980941,-1018538,-1317388,686194,-359546,187501,-102902,53052,-33065,18810,-9807,7636,-501,1607,-736,308,-139,64,-31,14,-7,3,-1],[2023,-870,514,-186,81,-39,20,-10,6,-3,2,-1]],144799,253664,110951⟩,⟨⟨-62,-2198,4096⟩,⟨135,-4096,-2195⟩,⟨4096,102,135⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_5 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[22042,-360,123,-45,20,-9,5,-2,2,-1],[-1]],⟨⟨-35,-2501,-4096⟩,⟨-392,-4096,-1649⟩,⟨-4096,-21,-1059⟩⟩,18382,23246,30978,37⟩,
⟨2 ^ 16 * pk2 240 117 [[20015,-398,130,-48,21,-10,5,-3,1,-1,1,0,1],[-1]],⟨⟨-62,-2198,4096⟩,⟨135,-4096,-2195⟩,⟨4096,102,135⟩⟩,48400,84982,36821,69⟩]
set_option maxRecDepth 100000 in
def fsC2_7 : Sf := ⟨⟨(2 : ℤ) ^ 20 * pk2 240 117 [[6762160963443316028140,55678709191586557565,-19363266084915266568,7151328775407794065,-3117000583496368819,1478216283759507957,-769531828492658381,387550280265872361,-239756269223436747,141191375201722580,-75617614483495418,35384113858790914,-7989643643352493,6937990586017543,-2574349957755750,1051748668399387,-466853436201730,214068257517504,-99553159433738,45593549621924,-20862064329412,8635939262670,-3214862309741,916359720943,-123313337805,-70403667457,37257541775,-18059578840,8582341495,-4047255952,1890248934,-872485671,395164921,-177100173,77949382,-34017308,14568586,-6090413,2350183,-898372,334196,-117567,37357,-9580,1100,834,-868,548,-287],[151544743831709606,-20445804695407649,7182662761924159,-2481431029922360,1050177139057906,-496181334530174,258621138108164,-124556893738357,77986764632983,-41888572266538,23636225832087,-11471803597335,5338801773478,320942580572,-189135939986,93367916413,-45579033842,22464086760,-11148644206,5554430290,-2710500636,1303757860,-599062915,269042587,-117421731,55165948,-21820806,8849454,-3643146,1481410,-581531,212771,-68428,15696,176,-3188,2517,-1413,666,-305,138,-61,27,-12,5,-2,1],[-29767445580696,-263206263245,235473493177,-108000736645,50998903444,-25222445648,13278727509,-6968554363,4055914867,-2363127956,1326851404,-699918864,303780001,-158745633,60511095,-24215045,10523859,-4734696,2160390,-966125,430330,-169033,56927,-11297,-2640,4888,-2476,1187,-560,262,-121,56,-25,11,-5,2,-1],[-477702596,160849379,-57578611,19561359,-8064269,3740411,-1928423,914133,-573194,305161,-171105,81358,-37130,-6038,3617,-1809,886,-437,217,-108,53,-26,12,-5,2,-1,1],[117364,1005,-1803,913,-445,222,-117,62,-35,21,-12,6,-3,2,-1]],(2 : ℤ) ^ 20 * pk2 240 117 [[4140752709353249729132,-48996825435282124335,10647022890757270113,-3640121378076381624,1532200245429746975,-734415688935908530,385111820162867896,-181356486173248823,110931787000342206,-53113052788568578,32946499015607617,-17871896927743798,14423398000237089,3821476171439360,-1603976031642564,680252310436942,-308555741765757,143973675833181,-68075253337720,31901051314260,-14856779139541,6427248053530,-2551910819775,872589514073,-239111976402,59070328054,-19457736064,6664833550,-2289216060,713990922,-164432928,-9149358,46683412,-44177669,30558019,-18267759,9624047,-4540256,1901010,-788880,323158,-129574,50386,-18805,6655,-2203,668,-178,35],[-83191828394510871,-9355669581241594,4486887449686244,-1633951979812950,708812607485147,-338741510948672,177206511461565,-87120006774437,53774317346737,-29488003796946,16593679381768,-8197994620985,3689431930394,-339443158065,104118161080,-33808777980,12571269491,-4837949722,1836838880,-580311632,170820171,29258099,-72807128,75715220,-56480782,38796517,-16693869,7226824,-3153809,1368766,-583950,241574,-95369,35142,-11852,3565,-926,197,-13,-22,21,-15,9,-5,3,-1,1],[-18136530987260,537947933108,-144134047607,36721086991,-12335016929,5106365266,-2537670734,903486961,-702424511,269266564,-157493337,49631037,-44845213,-102297070,44008708,-18952365,8625914,-4030125,1906906,-895060,417009,-181771,73377,-25826,7450,-1590,366,-51,-18,26,-21,14,-8,5,-3,1,-1],[465343126,86306594,-39206147,14707892,-6410789,3058329,-1592648,787470,-479146,264118,-148534,74131,-33680,4465,-1145,270,-62,6,7,-9,7,-5,4,-2,1,-1],[75308,-4731,1190,-256,68,-23,10,-1,2,0,0,0,0,1]],(2 : ℤ) ^ 20 * pk2 240 117 [[3105986526005894517767,68864235342519463830,-9814691589297102241,2986754622199047586,-1209870981731765010,552925906864320921,-285668317993108579,133686245704728929,-89645601125651607,50565045623308407,-26659004683716349,10925161061069648,-992556029954894,-172227223678040,17987286911343,-2685309698175,-60857660780,490000239139,-433628216179,332785094538,-196589257050,130062909669,-74305604795,46223785043,-27451052104,20144290062,-8293842265,3460608006,-1469040892,619728501,-255692949,101030481,-37297284,12071580,-3116061,392234,174112,-163805,82573,-39752,18704,-8680,3980,-1804,807,-357,155,-66,27],[89634570823200500,1112418461719663,-32956275249144,-3462597585794,4922787341943,-3082722648989,1760543722060,-1167168026500,620827180367,-448476724948,239110646928,-136459120741,28992734138,-102791634841,42992997429,-17674425735,7857638064,-3606514302,1679101783,-769583811,354033359,-147811152,56174649,-16577131,2555176,1297507,-686117,339847,-164151,78461,-37119,17365,-7984,3640,-1635,729,-319,136,-54,21,-8,3,-1],[161385597679,117831659596,-55813595489,19694524634,-8355243553,3953654360,-2059593067,993559999,-617737879,330191649,-187429724,92130826,-45395261,-2878149,1708847,-865972,430882,-214936,107676,-54109,26631,-12933,6027,-2759,1235,-595,244,-101,43,-18,7,-3,1],[152826944,1046762,-1380054,649182,-316778,159184,-84587,44652,-26168,15248,-8600,4553,-1989,1069,-437,180,-80,36,-17,8,-4,1],[2274,-700,301,-106,45,-21,11,-5,3,-2,1,-1]],607558,1169341,1198028⟩,⟨⟨-648,-2429,-4096⟩,⟨63,-4096,99⟩,⟨-4096,-51,152⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_6 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[18365,-447,142,-53,23,-11,6,-3,2,-1,0,-1],[-1]],⟨⟨-433,-3155,-4096⟩,⟨-16,-4096,1336⟩,⟨-4096,151,199⟩⟩,153132,258259,188424,41⟩,
⟨2 ^ 16 * pk2 240 117 [[16876,-505,159,-60,26,-13,7,-3,2,-1,1],[-1]],⟨⟨-648,-2429,-4096⟩,⟨63,-4096,99⟩,⟨-4096,-51,152⟩⟩,312754,606604,617977,41⟩]
set_option maxRecDepth 100000 in
def fsC2_8 : Sf := ⟨⟨(2 : ℤ) ^ 23 * pk2 240 117 [[948934168424345091500,15089180308576013470,-4966697401333752552,1862879864643502133,-817660336253296695,392990571475626211,-205074200704411797,102604428420906741,-63725446404576556,35844353909914657,-19034004513060121,9644573592313541,-4813288390309921,1594385907415896,-565958691249133,228653547783701,-100042119143008,45022251620216,-20403481708128,9097000378073,-3902496127815,1445340596804,-388608894156,-11486411212,93059043181,-64996813385,29403594117,-13243252086,5980374446,-2687102562,1191119983,-515954379,216249340,-86796470,33041828,-11726340,3788032,-1077592,241829,-10357,-38536,36839,-25258,15049,-8195,4148,-1965,875,-369],[35411368465813518,-2729014666842469,2111940067642353,-669735854192055,269364573905261,-123577387677727,63270608823593,-30922984083416,18300973255162,-10128908746524,6032046994361,-2948826121303,827141886504,221784190460,-147531448305,68851305009,-32523584611,15635683353,-7596068202,3686859747,-1769388370,816533203,-359671218,148490107,-56444249,19632530,-6676861,2204799,-680140,160081,2733,-40826,39122,-27891,17042,-9261,4530,-2034,867,-361,147,-58,22,-8,2,-1],[-6772862894574,838432129607,125594966389,-75508649804,35919459203,-17580479395,9159755900,-4721848195,2742926134,-1557510511,888725205,-473028412,224417672,-78188209,29639117,-10759635,4123048,-1654156,663486,-252290,82891,-12024,-13149,18150,-14167,8230,-3910,1756,-781,344,-148,62,-25,9,-3,1],[-351259105,86186934,-34616005,13472905,-4820427,1952842,-916769,428186,-236252,129749,-76214,36599,-7033,-7825,6116,-3047,1443,-686,329,-158,75,-34,15,-6,2,-1],[45546,-12963,-1122,1530,-786,388,-199,102,-57,33,-19,10,-5,2,-1]],(2 : ℤ) ^ 23 * pk2 240 117 [[671272737350076335040,-7936948801495164691,1570773046580388334,-526218164564943820,222123537138475082,-105002203666614503,55806371067797964,-27926447108767126,14770630573870826,-7869872249056207,6559171860472701,-3264025837435079,-94979183493884,1222729257872863,-490771015269864,209094910703425,-94869179291279,44182051307758,-20796458481544,9723282505596,-4445154268600,1872770494310,-706524789301,213670405976,-41830410042,547796854,2177554622,-1740602990,1094365294,-639147567,359388522,-197084050,105725997,-55204917,27641462,-13031417,5687746,-2312789,902111,-344891,126536,-43029,12634,-2526,-269,702,-534,313,-162],[-14422334122456155,2095553933472742,1543912311209089,-555138741121977,235962926645791,-111461571981143,57777951666669,-28863843235056,17153939982168,-9611677720017,5582933829222,-2808704746065,1043014439165,-103791949009,14754666398,-63801543,-1674502895,1411806443,-959723229,606879911,-370025524,226932130,-140219824,86149038,-48319360,23316995,-9877040,4116873,-1721696,709150,-281590,104331,-33904,8137,-191,-1401,1167,-688,355,-175,84,-40,18,-8,4,-2,1],[-5224935521751,695372763558,-65856000964,16725872114,-2695890131,307767947,65586548,-156206636,124527549,-84054900,31179982,-29579854,53447139,-55229122,29623651,-12771750,5649145,-2574425,1188596,-545981,245208,-101768,36763,-9579,452,1295,-951,541,-286,146,-74,37,-18,9,-4,2,-1],[95821296,-24149866,-21373569,11539848,-4871364,2228943,-1117554,557099,-316284,177707,-102499,52904,-20573,2816,256,-451,310,-180,99,-54,29,-16,8,-4,2,-1],[39216,-10888,1472,-190,-32,49,-33,20,-12,7,-4,2,-2,1,-1]],(2 : ℤ) ^ 23 * pk2 240 117 [[429235838675980008363,6193850498535911559,-531709604671251853,108067909493589612,-32414711681521653,11553918650519957,-5192970143640488,745810244083882,-2262851959532810,1099470019109567,132431817599375,-398317300869372,42594981487283,19228467483140,-17417221372858,8714389290378,-4351629834304,2195747322351,-1119553528651,571341912425,-288379467158,141879899761,-70307960459,35541636554,-17112299079,7363879787,-2971857123,1228099145,-510468785,208308180,-81503661,29430114,-9074225,1862791,189133,-482117,330964,-169569,77957,-35332,15842,-7012,3054,-1304,542,-219,85,-31,11],[5821725005398829,1652479901095966,20749080549704,-17261821702572,9039498858394,-4684843251921,2531664500644,-1322722546606,818418743052,-470791993076,253089926680,-132051906716,77137510659,-39594925583,18791270330,-7716912592,3397425245,-1546636189,712078028,-325229142,144672098,-58460061,19737650,-3917458,-763989,1128412,-594641,285696,-135629,63939,-29865,13763,-6232,2762,-1192,496,-196,74,-27,9,-3,1],[-153427660867,8807246621,-22726995755,11040029643,-4414409214,2014585686,-1020370685,508305649,-291012488,163516322,-96414549,49230932,-16902939,53676,1175897,-639287,324495,-162942,82004,-41197,20539,-9998,4771,-2226,1001,-424,172,-68,27,-10,4,-1],[55784927,-13295030,179748,346872,-200444,108499,-58863,31155,-18415,10551,-5981,3228,-1707,789,-376,158,-67,29,-13,6,-2,1],[1425,-254,212,-117,48,-21,10,-5,3,-2,1,-1]],3161518,5593059,7384675⟩,⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_7 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[15602,-570,179,-69,31,-15,8,-4,3,-2,1],[-1]],⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩,687708,1230403,1625901,44⟩,
⟨2 ^ 16 * pk2 240 117 [[14499,-622,197,-77,35,-17,9,-5,2,-1,1,-1],[-2,1]],⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩,1375119,2460270,3251093,51⟩]
set_option maxRecDepth 100000 in
def fsC2_9 : Sf := ⟨⟨(2 : ℤ) ^ 25 * pk2 240 117 [[246361084531340798468,7785075343903833222,-2365339048770300525,871922757892387309,-379932074879460584,181881033612423757,-95009552379249562,47533659295920645,-28926243839600679,16194332892351277,-9136719770474229,4583119378488296,-1836570435285550,328148906372654,-93867894344253,32856427735124,-12652551330629,4866527151792,-1779292587997,512715689810,-31673449526,-151426569014,172321969453,-131319073332,74632598004,-35347364698,14323349202,-5886666312,2411801368,-961037273,361287271,-121153533,31471880,-2294786,-4334838,4027350,-2466793,1277459,-611472,284437,-129678,57819,-25036,10412,-4089,1476,-466,112,-6],[17248528638677572,-1501728642183397,480842953283818,-121945612805999,43094626602848,-18390424719773,9175358114665,-4105165202872,2497885968445,-1435287616611,847642167236,-173671753118,-101327619122,188529509940,-88274071212,36917618110,-16278425355,7380320281,-3379654715,1522863246,-660652808,255034242,-78516717,11263519,6242792,-6794545,3892194,-1993757,987297,-482295,232789,-110612,51263,-22840,9568,-3672,1248,-353,65,11,-23,18,-11,6,-4,2,-1],[-1469810545002,61449358556,115512854731,-49960573359,20639368477,-9451083600,4772469982,-2370276979,1363855899,-777358838,445909011,-205167706,71242086,-2407687,-4826406,3408974,-1902793,1005392,-525465,274632,-143466,75188,-38795,19129,-8564,3426,-1217,398,-115,22,6,-11,9,-6,3,-2,1],[-240005505,52008021,-4926831,-404410,783842,-508619,285459,-161279,91713,-51635,29462,-19997,13073,-7601,3443,-1326,511,-202,80,-30,9,0,-2,2,-2,1],[1755,1181,-2350,1151,-438,178,-82,38,-21,12,-7,3]],(2 : ℤ) ^ 25 * pk2 240 117 [[205045984646779895301,-862875179290614167,-61314327373080746,45481826639044501,-24002717727545518,12101534701321375,-6114663705534426,3335622240702769,-2497816002421972,1094742960653208,-303380512253236,904887834261189,-732622336717516,471848301598598,-177348125425329,73267768155167,-32403065861429,14680482173830,-6701047753546,2984243119652,-1267730078894,460050197684,-120900153112,1238145910,20837521891,-15274819014,7152831602,-3299314797,1519497705,-695868491,314589264,-139205278,59566649,-24238134,9159388,-3117640,908513,-198397,5154,31937,-29150,19522,-11441,6149,-3076,1438,-629,258,-99],[325214100875455,-130680561747213,604953787002820,-202270583009527,82927153365000,-38470692941033,19793012046664,-9722572596660,5781646856337,-3297276543225,1901120305611,-797126214273,230911012112,45732845480,-32358962906,15841792297,-7655398502,3741298833,-1843589542,908243797,-444163159,212179405,-97421350,41780119,-16072355,5530637,-1751088,507157,-114000,-3132,29154,-27453,19420,-11900,6513,-3223,1453,-608,241,-92,33,-11,3],[-1924949139397,210694902861,23367917568,-15115421172,7823118092,-3924185069,2057250253,-1074878777,624042694,-352661588,200414171,-113423914,57964196,-23213465,8876618,-3109658,1152580,-441345,165438,-54014,10510,6170,-10007,8522,-5381,2804,-1253,535,-226,93,-37,14,-4,1],[-63330642,17784831,-10871252,4120235,-1421479,568097,-266186,121575,-68550,39204,-22389,7382,339,-3428,2177,-1021,465,-214,99,-46,21,-9,3,-1],[14824,-3158,-698,567,-272,129,-64,32,-18,10,-6,3,-1]],(2 : ℤ) ^ 25 * pk2 240 117 [[118937711395217192609,1039354353174114915,-8028418133521442,-18411765579614083,11472856077645596,-6560474708559948,3675143331948897,-2287931327413578,883066699482982,-683424987680909,547830602955284,-110175959158975,-13923676207323,33817758960591,-16371288748866,7426942361458,-3508524491018,1693861182164,-826943722493,401851934141,-193126806235,89424489978,-39413373979,16069464308,-5939945125,2085176673,-773008833,291765398,-107513411,36328406,-9845457,889736,1420826,-1486663,994018,-540412,255212,-110317,45458,-18456,7308,-2781,995,-323,87,-14,-4,6,-4],[847934693214295,431946747419959,39616156782829,-17391325633843,7954813069781,-3896224174784,2051756454335,-1049121746531,628356377218,-356077450045,201948924925,-104886064545,47853854598,-14302555047,5622443536,-2164603407,906411706,-391655622,169923826,-70768982,26875609,-7187110,-282843,2160549,-1738192,972154,-435250,189694,-82639,35594,-14959,6029,-2276,775,-221,42,4,-10,7,-4,2,-1,1],[-151816869411,20484260635,-8546524569,3423643527,-1272048085,558421928,-277835068,134346446,-76771832,44356515,-25785084,9850358,-1787490,-1735670,1141326,-521746,240283,-112801,53511,-25232,11677,-5103,2044,-708,199,-38,1,5,-4,3,-2,1,-1],[17266734,-3444157,-604352,404328,-183689,87783,-44979,22852,-13113,7467,-4269,2151,-923,239,-65,16,-3,0,1,-1,1],[1353,-349,90,-29,8,-3,1]],13380716,23464432,30967523⟩,⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_8 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[13569,-582,181,-71,32,-16,8,-4,3,-2,1],[-1]],⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩,3161522,5593064,7384681,50⟩,
⟨2 ^ 16 * pk2 240 117 [[12816,-249,54,-18,7,-3,2,-1]],⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩,6948128,12291964,16229427,40⟩]
set_option maxRecDepth 100000 in
def fsC2_10 : Sf := ⟨⟨(2 : ℤ) ^ 27 * pk2 240 117 [[58370698626768738464,2291512576061618487,-543102163368721811,183064795464723685,-77144130203901817,36142784866926379,-18818554841926336,9137919437189327,-5771217652274555,3143981354114947,-1646854495950146,903621365782223,-382337783192863,-18848411906176,8903014385524,-3768902606046,1699170155312,-795575204179,373259367247,-174536888787,82190360181,-37799598597,15023137705,-3322574708,1115999340,-799626490,233803192,-78992350,29224734,-10786686,3661568,-1091156,189610,113303,-149995,126209,-89886,45255,-16383,5979,-2137,712,-203,37,8,-14,10,-6,3],[4742086431116043,75730514097064,-27006974598012,9764842186050,-4158811678065,1963357727872,-1017763107667,502646383998,-309001855815,171824425977,-93687720336,46927418691,-21003812061,3938210788,-1004475606,289119558,-105762811,42462645,-17119379,6888758,-3004343,420372,69885,150634,321374,-412499,146553,-55430,21976,-8680,3284,-1149,332,-39,-39,44,-30,15,-6,2,-1],[102891705153,-6709718886,1112447674,-225593371,72124136,-27217214,14019623,-6510450,4384584,-1595955,-908502,-2145780,1325796,1165929,-398253,140763,-57890,25387,-11192,4919,-2225,812,-251,53,60,-70,28,-11,5,-2,1,-1],[-4007673,-1027324,373499,-105209,40730,-18053,9310,-4414,2863,-1455,551,-583,297,142,-54,21,-9,4,-2,1],[-875,-104,41,-13,6,-3,1,-1]],(2 : ℤ) ^ 27 * pk2 240 117 [[58677605041854416432,1269291949241393959,-358724237000410703,122641575565893160,-51602478794302880,24357267249874317,-12703615138967952,5985663434257657,-3920856113193048,2171923480089661,-1281760017273170,438942255332747,-100717549457676,25615803173830,-7424085905113,2576547963421,-1056368589380,465034461634,-204932862198,91125556536,-43284135671,16624106032,-6016609567,2040154409,1071920139,-1594489120,605465127,-244278035,101655180,-42161082,17008679,-6544501,2308574,-670311,112555,35411,-43748,24099,-10046,4099,-1643,642,-242,86,-28,8,-2,1],[3233018687059621,-17312446291406,15544314454270,-4064067317521,1595886174341,-697314899032,363300169674,-178148177165,113368692603,-53250458080,9233291968,-33407062133,20797019951,9946222615,-3449094054,1347935090,-586514485,266943433,-122639450,56063189,-25705482,10437001,-3816124,1142392,-7841,-230114,95740,-40471,17324,-7390,3092,-1248,477,-167,48,-10,2],[-82272179085,-16065130463,5091741478,-1645810764,683216013,-316566719,164634994,-79656693,50571657,-27102187,13294525,-8542011,3871789,692926,-272799,112177,-49766,22945,-10685,4958,-2301,992,-386,118,-26,1,2,-1,1],[-15348513,-755980,265665,-92160,38747,-18082,9355,-4580,2842,-1557,812,-452,206,-6,-2,2,-1,1],[-541,10,1,-1,1]],(2 : ℤ) ^ 27 * pk2 240 117 [[32912614908558152108,603803731042280175,-110010009571729000,36194665324079959,-15052855402609883,7093334414331210,-3698845257843701,1705255165338402,-1141694185653381,638185800404896,-398316709981593,102430941057953,-14306585047,7271282352953,-2890221733925,1156037854915,-509613420666,234843073635,-108762313066,50305992970,-23623425172,10221032218,-3995303152,1137025836,-125273428,-75714314,35553802,-16360292,7359966,-3265056,1424962,-602072,246223,-99191,38863,-16233,8153,-3764,1393,-523,194,-68,22,-6,1,1,-1],[978197018449831,-11243572984108,7832278985249,-2634881622810,1116818243533,-522326386014,272208453144,-133850147667,83562525861,-44993640831,21959080434,-14774496450,7217153801,631542576,-244250071,110443867,-51463708,24423234,-11691595,5540165,-2570553,1149508,-463979,144936,-60928,34162,-12639,4957,-2022,822,-323,120,-39,9,0,-2,2,-1],[-34878321101,-1289120782,415731684,-155938955,68715136,-33052934,17284086,-8494415,5294858,-2973691,1731895,-719752,266284,-97984,35059,-13180,5621,-2523,1142,-515,234,-91,32,-9,-2,4,-2,1],[-1118056,84702,-33876,10386,-4225,1930,-1002,481,-309,162,-74,56,-26,-8,3,-1,1],[79,7,-2,1]],48473543,84068467,111005723⟩,⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_9 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[12222,656,-245,102,-47,24,-13,7,-4,2,-2],[1]],⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩,13380724,23464443,30967536,40⟩,
⟨2 ^ 16 * pk2 240 117 [[11860,1725,-501,189,-83,40,-21,10,-6,4,-2,1],[4,-1]],⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩,25122149,44054209,58141173,40⟩]
set_option maxRecDepth 100000 in
def fsC2_11 : Sf := ⟨⟨(2 : ℤ) ^ 28 * pk2 240 117 [[24972575008752084094,487388198988953310,-109159800070008483,37302368735491791,-15762244544129276,7418136108158618,-3793575798710431,1843000148802284,-1112515402697189,615749044665693,-450004631138713,113658724919570,-60454861838461,23005786552772,-6994719400640,2823756936108,-1235885256897,564314905104,-252314067950,113241079677,-48887635109,17215810425,-4802633185,453980498,1095535192,-783794880,304632547,-129613269,55605271,-23637476,9787633,-3880060,1433517,-470495,125963,-21342,-2648,4165,-2439,1297,-665,332,-160,75,-34,15,-6,2,-1],[872108382719947,-107088329430235,17683106443146,-6299414135589,2687608794573,-1267298598220,677794679862,-318487823665,220007817555,-119040213550,44869473107,-38078865477,8842389162,5229840496,-1579067613,681156787,-308950951,145013103,-67897972,31869682,-14653586,6218683,-2389455,798681,-152405,-909,6657,-4850,2991,-1748,988,-537,287,-146,69,-31,13,-5,2,-1],[-100366939945,-13549550150,1797880550,-737416523,323884386,-155430794,81927917,-41064480,25425212,-14445976,6751985,-4519131,1695892,-110396,20893,-4555,523,397,-595,484,-347,286,-179,106,-62,27,-10,4,-2,1],[-4929645,278198,-56212,16753,-6140,2609,-1441,417,-532,214,-50,42,49,-67,19,-8,4,-2,1],[339,94,-11,5,-2,1,-1]],(2 : ℤ) ^ 28 * pk2 240 117 [[31472177702718631735,1030028756789699847,-258853236574288349,87603127764258549,-36901778042869429,17336894030130642,-9065162329829442,4328396610493493,-2805940831243743,1536353396170367,-821057769722471,396285673340927,-131642575051726,-11320252084751,3762941287820,-1629561385878,749569007765,-353716650362,169989584716,-80913846038,37641717486,-17332811708,7037156160,-2571583302,1006089976,-351342851,125755042,-49884138,19831133,-7601065,2688203,-812182,145892,45319,-65925,47022,-25745,11271,-4502,1820,-722,277,-101,34,-10,2],[2392607358199010,67228023958721,-12040420048624,4403500851039,-1907976899032,910691889710,-472766822635,237769823653,-142288900697,81013918388,-46974119219,21529624011,-9938699662,2541989672,-739439057,302901552,-132119086,59847663,-26606380,11778125,-5026308,1607827,-390825,-17368,153641,-99477,38914,-16810,7305,-3150,1328,-540,206,-72,21,-5],[40330525400,-6313523606,1031915051,-385116905,162872897,-76422818,40633102,-18817237,13052563,-6980408,2964842,-2067207,436565,311385,-92121,41096,-18849,8935,-4231,2012,-945,411,-168,63,-16,2],[-4312016,-518409,59755,-27933,12407,-6005,3153,-1626,962,-561,268,-182,76,-14,4,-1,1],[-99,25,-4,2]],(2 : ℤ) ^ 28 * pk2 240 117 [[18154877118997438480,534666781444766772,-113460696136752928,38709775241000056,-16393981849284322,7726212306044675,-4049362254471938,1956371640646338,-1256838795915370,694048817024966,-348021366200536,194379794909080,-65008147095898,-4104584966259,1238796653458,-526629527624,238375258687,-112061893906,52266749511,-24585984038,11312529470,-4792663237,1855052012,-628273536,110747195,-1007765,343498,229577,-265153,200701,-131326,79369,-45224,23971,-11497,5135,-2108,807,-303,114,-41,14,-4,1],[979529544746328,21715814529910,-2741163720625,1077226688083,-474620950291,228195259119,-120982824971,60633887865,-38009252484,21500934891,-9205586886,7188240478,-2528890673,53637279,-35786262,12786431,-5180343,2100207,-861406,309470,-86771,-15956,35952,-32054,18303,-8257,3116,-1296,540,-221,87,-32,10,-2],[10867270959,-55249376,120506195,-35525543,14322851,-6519051,3381860,-1457042,1051720,-532645,331315,-90591,6546,28826,-8653,3737,-1676,778,-358,165,-75,29,-10,3,0,-1],[-481844,-50825,6952,-2970,1290,-616,326,-159,102,-57,26,-18,6,1],[-18]],120168239,203155555,269187126⟩,⟨⟨-189,-1441,4096⟩,⟨-156,-4096,85⟩,⟨4096,-124,9⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_10 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[11689,1700,-463,173,-76,36,-19,10,-6,3,-1,1,-1],[3]],⟨⟨-201,-1416,4096⟩,⟨-167,-4096,80⟩,⟨4096,-140,38⟩⟩,48473561,84068496,111073640,30⟩,
⟨2 ^ 16 * pk2 240 117 [[11533,797,-227,87,-39,19,-10,5,-3,2,-1,1],[2]],⟨⟨-189,-1441,4096⟩,⟨-156,-4096,85⟩,⟨4096,-124,9⟩⟩,79547961,135253161,179239032,25⟩]
set_option maxRecDepth 100000 in
def fsC2_12 : Sf := ⟨⟨(2 : ℤ) ^ 29 * pk2 240 117 [[9644780241605359175,63665887577007843,-12905249469595155,4433069894498628,-1879375754964299,918533344189058,-421537469956434,224359610717258,-145732556118915,137838988137524,-64080494391609,-19011974364882,-5761389144404,14611726750635,-4587520904427,1894488609167,-842921889140,386229266701,-177567753634,81886289310,-37229794691,15383762581,-5631987223,1446186927,28023316,-205372870,90726136,-41838548,19383848,-8985314,4136023,-1878463,833674,-356461,147322,-59677,22911,-8112,2777,-935,281,-62,-1,14,-12,8,-4,2,-1],[98823739252575,60163350917467,18686445045699,-5981213397334,2403358169873,-1102949978238,569519066898,-280026721098,164757535242,-86504725590,49407684375,-31131654604,10614847942,192300023,-434455606,208036289,-99944029,48905993,-24188562,12108548,-6084942,3016039,-1406255,636433,-281197,114643,-42667,16283,-6376,2428,-861,261,-48,-14,23,-18,10,-5,2,-1],[-49198654808,14801392563,760527906,-206961483,102754420,-51105392,26259047,-14440713,7371901,-4396252,2621501,-1628913,826749,-431693,169555,-66311,27257,-11946,5312,-2342,998,-379,119,-13,-21,19,-10,4,-2,1],[398798,790417,-128287,80195,-30190,12753,-6237,3037,-1731,938,-509,290,-118,0,15,-8,4,-2,1],[250,-87,11,4,-2,1,-1]],(2 : ℤ) ^ 29 * pk2 240 117 [[15885304135072116683,474673686437110391,-120012884798889611,40678605521604516,-17140928569262034,8057713630939779,-4198791211311056,2010433757150527,-1295025476561000,714551479881253,-391545016472948,174906533014615,-61713121595772,-999869534545,469193421177,-233647003501,116980147671,-59181750168,30660145359,-15565040069,7964724936,-3922239015,1706111109,-878716637,546645243,-257867706,98135679,-40997200,17295419,-7215839,2928406,-1131966,398765,-117333,22201,3166,-5671,3326,-1556,722,-333,151,-68,30,-13,5,-2,1],[1093865572502840,24036005978824,263412821058,295394944801,-198133089711,110204693201,-58825349926,31090708009,-20260939498,13823517182,-7765945630,1479799369,-1263550807,1348088944,-706423388,277184229,-121969993,55839145,-25829093,11940631,-5424310,2309068,-906416,273982,-30283,-17168,10877,-5411,2655,-1300,634,-307,146,-68,30,-13,5,-2,1],[4872348686,2449572943,860419160,-448407983,174190760,-78448319,39600198,-19797338,11264005,-6146384,3413837,-2032940,848461,-103584,-16248,9867,-5297,2753,-1438,758,-403,219,-116,59,-29,13,-5,2,-1],[-1802065,735437,-73220,-6393,2211,-1307,668,-427,179,-115,71,-51,40,-29,12,-5,2,-1],[68,18,-11,4,-1,1]],(2 : ℤ) ^ 29 * pk2 240 117 [[9946651452647785106,290248954441030102,-61896461694618508,21169618371964621,-8969340536676844,4218602130124406,-2213714948131821,1067713514332937,-672178139543395,354715132690881,-199610542980499,108550117439531,-36491201117182,-2052647212771,609759026923,-260102253134,118227312927,-55322896163,26009159408,-12380462728,5875005944,-2643814490,1106045754,-389993424,93907541,-17100131,6518253,-2535445,980493,-360146,118021,-28874,435,5627,-4881,3027,-1518,648,-261,106,-43,17,-6,2,-1],[518384876851568,-26726918713463,-2282018760168,768802001384,-311600246788,143952171315,-73995831604,37879071655,-20808727615,11109644173,-6495605869,4522839433,-1764193392,287760789,-52588499,20888041,-9037701,4024906,-1804874,780114,-315736,99190,-18579,-7563,10798,-6757,2799,-1180,512,-222,95,-40,16,-6,2,-1],[3260490182,-3020046564,54052789,-35354089,14352938,-6623923,3463134,-1586268,1091463,-584716,312759,-126706,34995,19286,-8606,3720,-1624,750,-353,167,-79,36,-16,6,-2],[-401047,-34117,3116,-3595,1491,-653,319,-166,87,-49,27,-17,9,-3,1],[-2,6,-1]],208016403,1106582865,1439739017⟩,⟨⟨-196,-1371,4096⟩,⟨-136,-4096,36⟩,⟨4096,-121,19⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_11 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[11499,100,-21,10,-5,2,-1,1],[0,-1]],⟨⟨-196,-1371,4096⟩,⟨-136,-4096,36⟩,⟨4096,-121,19⟩⟩,121063963,272565308,358779437,18⟩,
⟨2 ^ 16 * pk2 240 117 [[11599,-227,78,-29,13,-6,3,-2,1,-1],[-1]],⟨⟨-196,-1371,4096⟩,⟨-136,-4096,36⟩,⟨4096,-121,19⟩⟩,160740261,870123061,1131528800,15⟩]
set_option maxRecDepth 100000 in
def fsC2_13 : Sf := ⟨⟨(2 : ℤ) ^ 30 * pk2 240 117 [[3389528945443797944,3327572683181900,-40600171848880,18451173433667,-34466878346155,-8803835852791,-3612562744592,11648605356431,-3942286790728,-9843562107800,-14955407677116,13265889824908,12067703356741,4370577904811,-1313256273335,550181146681,-247141956159,114959231202,-54257912949,25013545942,-11746194595,4978706448,-2058104004,762946321,-194292470,28756444,-7594478,2092291,-395809,-80994,171415,-150186,100555,-61186,33619,-16587,7553,-3483,1396,-573,233,-92,36,-13,4,-1],[-502035525348,-21898245817856,2991406884230,-1171528320406,511884798338,-247925425487,128422337083,-63639750867,38365381051,-22980632697,10929450750,-4827275881,3807504599,-268649663,80783779,-29977920,11909343,-4838689,1895503,-615448,143341,52314,-118803,98285,-49738,31898,-12411,5401,-2366,1033,-444,185,-74,28,-10,3,-1],[-10657205552,480896291,-190994002,62318297,-24853692,11300443,-5931108,2468252,-1933777,985196,-489120,169649,-16818,-102034,31512,-14135,6497,-3075,1472,-698,329,-150,61,-23,9,-2,1],[987395,146413,-24894,10935,-4813,2327,-1208,618,-358,210,-115,58,-30,8,-2,1],[39,-11,2,-1]],(2 : ℤ) ^ 30 * pk2 240 117 [[7622074955372179471,209036729302904987,-53428511947406846,18042259706498312,-7597314794307908,3556698874983764,-1859220670021398,890130827840612,-573893646259058,309473831136789,-177807596349372,83225207500124,-21961868731763,40069471516,85513594507,-46719610541,24840762507,-12575538885,6426488077,-3646274941,1671563768,-786633936,395327743,-171996491,56655845,-63882427,24559747,-10661071,4691859,-2063488,896159,-380103,156431,-60557,22339,-7666,2330,-707,226,-69,16,-1,-3,3,-2,1],[492519335364710,2704678821326,-1028258759599,312225171607,-131486005084,59969269909,-31544145648,16220210552,-9631947984,4633745432,-3928002780,2270503996,223867732,415254639,-117261901,51703183,-23727266,11252665,-5407748,2560102,-1226996,562871,-241109,96791,-37350,9967,-3564,1387,-532,194,-63,15,0,-4,3,-2,1],[2930874465,-971047855,114426850,-52061943,23244061,-11365663,5884570,-3036776,1732723,-1049901,534557,-264641,182636,-40617,13249,-5426,2350,-1050,471,-202,85,-28,5,2,-2,2,-1],[-193225,70286,-14963,5500,-2308,1085,-566,262,-176,97,-49,20,-9,-3,1,-1],[44,3]],(2 : ℤ) ^ 30 * pk2 240 117 [[5407302697108107053,143969564911166398,-30317096482627636,10321408639315370,-4355934270963995,2059079963283400,-1069576921845939,514535784882931,-326104490190763,184010790324397,-95371896662626,42771426121025,-20968520481623,-554124877968,130147734742,-56194303515,25759760561,-12336235391,6015447937,-2850565390,1445027074,-686846756,331513602,-154319819,58658463,-16253185,6483705,-2714047,1143234,-474941,190694,-71940,24789,-7253,1555,-104,-109,96,-44,21,-10,5,-2,1,-1],[253387213486987,3479130732591,-79850901963,59722608365,-29166319480,15441087313,-7756838035,4419787916,-2064051441,1608970212,-520032512,249138643,-597715431,119464417,-43882706,18504270,-8317025,3842609,-1791910,824527,-368968,149514,-51528,13388,-2426,-402,166,-93,50,-26,14,-7,4,-2,1,-1],[-762629972,-275030188,78250348,-27700391,11802216,-5568096,2908370,-1400493,895686,-490444,273674,-128830,42996,136,221,-20,-8,12,-10,7,-5,3,-2,1,-1],[-244066,486,-971,228,-85,36,-19,6,-7,3,-2,0,1,-1,1],[5,1]],356703186,1694256083,2140501167⟩,⟨⟨-177,-1365,4096⟩,⟨-152,-4096,-27⟩,⟨4096,-72,38⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_12 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[11853,-355,114,-42,19,-9,5,-2,1,0,0,-1],[-1,1]],⟨⟨-177,-1365,4096⟩,⟨-152,-4096,-27⟩,⟨4096,-72,38⟩⟩,228216062,1136075384,1435417846,13⟩,
⟨2 ^ 16 * pk2 240 117 [[12115,-396,123,-46,20,-9,5,-3,2,-1,1],[-1]],⟨⟨-177,-1365,4096⟩,⟨-152,-4096,-27⟩,⟨4096,-72,38⟩⟩,287889221,1394183056,1761533844,12⟩]
set_option maxRecDepth 100000 in
def fsC2_14 : Sf := ⟨⟨(2 : ℤ) ^ 31 * pk2 240 117 [[1103680421792994560,-2189620806405863,774310813533393,-261068432572201,100616485236481,-57979012540904,26046726820220,-7862327989272,8081374122505,-2417049366439,-3378916680949,-5405159366143,7841999093639,1130941796684,-310193026997,130855902001,-59637327326,28378267539,-13782681684,6723650503,-3413903030,1699878264,-813084969,302606461,-91528209,33289112,-11953090,4861252,-2001427,811899,-314875,114092,-37367,9433,-1038,-1038,1175,-735,329,-150,69,-31,14,-6,3,-1],[-7957982499865,-5745968536136,481938380358,-215079269440,96877604529,-48106255970,24654157684,-12684695106,7216479670,-4095206685,1962265089,-1666998672,1305659836,-232215323,74209899,-31335593,13928357,-6369476,2920239,-1315727,576598,-211178,61993,-17734,1193,5092,-2156,1029,-492,236,-113,54,-25,12,-6,2,-1],[-802766103,464158497,-129694275,47404824,-20009282,9404515,-4918276,2327533,-1525423,830641,-456670,204692,-61841,-12716,3938,-2034,1010,-509,259,-133,67,-34,17,-9,5,-2,1],[466340,13401,-2645,1366,-633,313,-163,94,-45,29,-19,9,-4,4,-1,1],[-4,-5,1]],(2 : ℤ) ^ 31 * pk2 240 117 [[3512543149547659013,93086627455314670,-24248828259619794,8175585734662441,-3441497588979618,1606993122890145,-841738540655920,403788348078339,-259489314956296,143117547391957,-81903147336151,32400936552627,-6776258118914,-6945658084,73099089533,-34975298406,16530105838,-7491782930,3452379968,-1500917688,410301552,-44078701,-72947595,73929270,-20834536,-11176589,4231297,-1971478,942653,-456722,222154,-107363,50948,-23303,10010,-3931,1498,-591,232,-93,37,-14,5,-2],[225209210182044,1729030407324,-775949638546,233661799238,-96708328045,43921054359,-23218731295,11342236957,-7138763986,4059674182,-2639556624,557303302,362339065,60564513,-9810355,4948009,-2476877,1299976,-689076,374085,-216312,125614,-70308,36855,-16457,5996,-2350,1003,-431,184,-77,31,-12,4,-1],[3223315012,-127040779,-16225197,1733133,-335898,13294,-31918,-66823,-37965,3256,-8307,-31258,44390,-20488,6997,-3016,1365,-637,300,-140,65,-28,11,-3,1],[123485,32647,-6853,2643,-1144,547,-285,140,-87,48,-26,13,-6,1],[15,-1]],(2 : ℤ) ^ 31 * pk2 240 117 [[2914178531340686925,70923300673662769,-14824153959967072,5030547448585792,-2120548270527374,1002133225280277,-520073086500911,249507035982038,-159103516439243,87009432597331,-46224934357163,24505636916244,-11278523998675,-120284731130,6449119838,-2855388344,1565465237,-1021758802,646295022,-423217941,329434565,-234208753,151182041,-76340175,29389836,-9698925,3899118,-1657992,709808,-300524,123728,-48794,18167,-6242,1997,-595,156,-36,12,-4,1],[124799859103547,899996562014,174360148174,-47131532259,18428198179,-7905643261,4321633666,-1794122804,1453092960,-757712681,521352171,27321800,-251398426,70095503,-25566374,10951273,-4967646,2311449,-1085795,504266,-226967,92570,-33556,10863,-3005,588,-237,93,-36,14,-5,1],[-1336015985,-167629971,45598816,-16282150,6967402,-3293717,1720687,-839542,526903,-292889,165092,-74664,24436,-2415,938,-376,165,-74,33,-15,6,-3,1],[-132019,4034,-1082,379,-161,76,-40,18,-13,7,-4,2],[3]],770439345,2360836510,2832354250⟩,⟨⟨-171,-1331,4096⟩,⟨-194,-4096,-65⟩,⟨4096,-101,65⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_13 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[12547,-411,125,-46,20,-10,5,-2,1,-1],[-1]],⟨⟨-171,-1331,4096⟩,⟨-194,-4096,-65⟩,⟨4096,-101,65⟩⟩,515542789,1792872724,2149077914,9⟩,
⟨2 ^ 16 * pk2 240 117 [[13055,-415,126,-46,20,-9,5,-3,2,-1,1],[-1]],⟨⟨-171,-1331,4096⟩,⟨-194,-4096,-65⟩,⟨4096,-101,65⟩⟩,664358975,2065876769,2476321981,8⟩]
set_option maxRecDepth 100000 in
def fsC2_15 : Sf := ⟨⟨(2 : ℤ) ^ 32 * pk2 240 117 [[338856116674463072,-1409987828056148,427302894281564,-146935829214991,60577097217599,-26226863821493,15152817592706,-5349850600941,4983003493184,-212815483878,-605970293342,1159126989544,-2141076808193,23437525719,7337672284,675858050,-986076390,609033126,-306584185,145437606,-40103926,8529012,-8591377,11376551,-9938869,12719425,-5219192,2180117,-928716,393719,-163248,64866,-24224,8031,-2172,348,72,-105,47,-21,10,-5,2,-1,1],[-4918102328538,-1265923788484,-9166012983,-11240031144,6609549808,-3459344552,1824343081,-1164585783,460960877,-182308112,71786866,-41703256,-42332714,-81134167,32766791,-13744551,6177034,-2865025,1344494,-625639,285785,-120623,45103,-13793,3156,396,-212,101,-53,29,-15,8,-4,2,-1],[531032369,201184317,-52004919,19453626,-8301730,3935339,-2051374,1000185,-627328,353006,-196697,94087,-37426,1020,-13,18,1,-9,10,-8,7,-5,3,-2,1],[159846,-5087,615,-245,106,-48,27,-10,9,-3,1,0,-1],[-4,-1]],(2 : ℤ) ^ 32 * pk2 240 117 [[1563545501009234448,41470676332868540,-11079207917146541,3732054965311798,-1569227260773004,738659938232783,-383753863428850,184739416154930,-118044161923927,67462676361938,-37887200056383,18216363610861,-8111646416534,-541399594008,186094281652,-72746890737,32142090124,-14939906440,7138282568,-3381489777,1643134990,-714607952,276035499,-80986067,10535122,7526179,-2793522,1109754,-453397,182921,-70655,24813,-7153,959,599,-669,411,-194,79,-32,13,-5,2,-1],[102865262530397,1382514364746,-564711439138,175549562578,-72686057023,34123651668,-17591345332,8496544285,-5407536698,3272006054,-1885233859,955124256,-538439537,-50667611,18462163,-7077142,3058676,-1379467,634689,-286045,128698,-48557,14161,-1019,-2162,2054,-841,363,-158,69,-29,12,-5,2,-1],[2546595852,51457355,-32431164,9979503,-4097313,1903965,-995172,452586,-315053,175883,-98184,43557,-17627,-7204,2620,-1130,517,-243,116,-54,25,-11,4,-1,1],[126118,12341,-2725,1030,-448,214,-112,56,-34,19,-10,5,-2,1],[5,-1]],(2 : ℤ) ^ 32 * pk2 240 117 [[1557383732260427683,35189713424798780,-7351486152075299,2491989841640578,-1050881201967168,493055331797840,-257531062492331,123291393666668,-78987910975125,42160903130626,-22910545901732,10240911140442,-2728518299903,114926851386,-52198262931,19964614224,-8632259269,3927198897,-1835661095,845763167,-399076773,162679337,-54361686,9305763,3947843,-6358426,2574972,-1092772,472520,-203556,86040,-35072,13552,-4801,1531,-426,105,-25,10,-4,2,-1],[62571099573721,119836572685,163908109308,-51168365108,20957638353,-9762558897,5078747170,-2328228671,1607378757,-943612845,537897215,-252247098,130502663,42531631,-15745504,6582726,-2973758,1388656,-658138,309675,-144313,62190,-24353,8129,-2204,336,-137,59,-25,11,-4,1,-1],[-995510372,-93429155,25097024,-8900469,3801777,-1802735,937910,-459997,286137,-162278,91116,-44578,19099,-1425,490,-216,99,-46,21,-10,4,-2,1],[-69877,2698,-565,219,-96,46,-24,11,-8,4,-2,1],[1]],1955100931,3817702154,3395077167⟩,⟨⟨-251,-1299,4096⟩,⟨-165,-4096,-89⟩,⟨4096,-81,23⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_14 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[13786,-424,127,-46,20,-10,5,-2,2,-1],[-1]],⟨⟨-251,-1299,4096⟩,⟨-165,-4096,-89⟩,⟨4096,-81,23⟩⟩,1587482819,3230318301,2864041471,5⟩,
⟨2 ^ 16 * pk2 240 117 [[14527,-429,130,-47,20,-10,5,-3,1,-1,1,-1,1],[-1]],⟨⟨-251,-1299,4096⟩,⟨-165,-4096,-89⟩,⟨4096,-81,23⟩⟩,1777033515,3494962911,3098678763,5⟩]
set_option maxRecDepth 100000 in
def fsC2_16 : Sf := ⟨⟨(2 : ℤ) ^ 33 * pk2 240 117 [[100561329655253063,-639426222537790,189107101045092,-64271578326725,26465912613222,-12581807697393,6085068674120,-3027738443712,2533390227844,-1746734176281,45931937931,-543159312458,-276201819289,-12376020098,10490493305,-3368705397,1274459610,-467146232,179408152,-42393403,10257137,15544365,-9921009,12976894,-6243539,4229217,-1748743,741727,-319451,136321,-57210,22941,-8803,3052,-993,267,-76,19,-7,3,-1],[-2468695802879,-236115499822,-43295131070,11222414597,-4279911221,1870841202,-1028905139,364824724,-315949610,122158054,-108998530,1275813,-4750107,-28382305,10895544,-4622152,2092709,-973743,461527,-214717,99999,-41942,17025,-5272,1633,-295,121,-54,23,-9,4,-1],[346884802,69789617,-16876433,6360749,-2724090,1292600,-675454,331840,-202893,112558,-66339,29849,-13491,1414,-450,216,-101,48,-22,11,-4,2],[45950,-3465,477,-225,102,-50,26,-13,8,-5,2,-2],[-2]],(2 : ℤ) ^ 33 * pk2 240 117 [[673537179201935389,18235159601167914,-5021864344913191,1693954313368171,-712808317092061,333963070869181,-175384511751730,83021027014619,-52782280580706,28052523336128,-17355596322903,6731847371551,-3194434069274,-286662143385,103225171234,-40715138802,17867697910,-8049215119,3745426039,-1670080268,760404478,-299383332,105004625,-20663566,33575,5094582,-1962325,788628,-322008,128867,-49403,17247,-5102,917,176,-294,183,-89,36,-15,6,-2,1],[46044000473973,941434039604,-355861655237,113288766365,-47155997293,21951636472,-11575236575,5394028536,-3438297519,1775413174,-1183613280,399965283,-227048830,-36709642,13625672,-5415955,2373772,-1068285,491233,-217718,96032,-35650,11144,-1254,-776,927,-377,161,-70,30,-13,5,-2,1],[1614786078,63457703,-24436451,7963261,-3323476,1550769,-816891,378311,-249419,130677,-79316,29736,-12379,-3241,1171,-495,225,-105,50,-23,11,-5,2],[83348,5134,-1256,448,-193,91,-48,24,-14,8,-4,2,-1],[2]],(2 : ℤ) ^ 33 * pk2 240 117 [[824641031352935230,17624861455445479,-3705661629385814,1254954501619436,-528960423829965,248893701447191,-129212929894394,62446482215329,-40092787523704,22392792936859,-11633654100476,5867365742099,-1726861385454,66146005814,-29478715904,11504473774,-4974572552,2200381194,-1003569195,431891566,-189426721,65227453,-18912969,-1387538,3428787,-3201806,1293853,-546189,234285,-99720,41615,-16650,6314,-2185,689,-190,52,-15,6,-3,1,-1],[32012945728129,-51099857728,103762637388,-33623664245,13928785696,-6457514322,3424433114,-1546937994,1036632487,-524189126,344159044,-108005253,54010305,22276544,-8174396,3406800,-1534326,710597,-335355,155414,-71784,30095,-11764,3650,-1011,161,-69,31,-14,7,-3,1,-1],[-580571907,-50083694,13416578,-4704564,2003074,-946036,494438,-240347,148903,-81486,48176,-21180,9439,-612,210,-98,46,-22,11,-5,2,-1,1],[-36466,1271,-205,89,-40,20,-10,5,-3,2,-1,1]],3667954510,4331786273,3871607664⟩,⟨⟨-251,-1299,4096⟩,⟨-165,-4096,-89⟩,⟨4096,-81,23⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_15 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[15343,-439,132,-49,21,-10,5,-2,2],[-1]],⟨⟨-251,-1299,4096⟩,⟨-165,-4096,-89⟩,⟨4096,-81,23⟩⟩,2433922951,3817703303,3395078189,4⟩,
⟨2 ^ 16 * pk2 240 117 [[16507,-457,140,-50,22,-10,6,-3,1,-1,1],[-1]],⟨⟨-251,-1299,4096⟩,⟨-165,-4096,-89⟩,⟨4096,-81,23⟩⟩,3436692526,4065930984,3615826717,3⟩]
set_option maxRecDepth 100000 in
def fsC2_17 : Sf := ⟨⟨(2 : ℤ) ^ 33 * pk2 240 117 [[58596179776963778,-535537496218569,159689029128809,-54277793869788,23095730023618,-10442472552935,5237177470386,-2472537264646,1691526429208,-1287303466668,337584981875,-6221723993,68227920830,-23455663101,12509191162,-4767191984,2022038622,-876462595,380928495,-156534258,59414350,-16094751,-107540,5574676,-4921858,2669538,-1093248,467713,-202436,87062,-36708,14936,-5763,2060,-669,201,-64,25,-11,5,-2,1],[-1505631068648,-52126244089,-48706220783,15069653264,-6128789963,2840703109,-1513334902,658308745,-482342695,226359040,-141477363,62414168,-6179446,-18271401,6685929,-2848904,1293837,-604609,286310,-134746,62342,-27110,10794,-3547,939,-253,114,-54,25,-11,5,-2,1],[325745080,42885941,-10350454,3857298,-1644041,783065,-408753,202052,-123183,66724,-40046,20412,-7401,937,-319,163,-79,39,-19,10,-4,2,-1],[26865,-2306,223,-138,67,-33,17,-9,5,-3,2,-1],[-1]],(2 : ℤ) ^ 33 * pk2 240 117 [[558430648675029529,15578515723930440,-4450272616636749,1504113261152351,-631160915459432,297555344750913,-156152892028771,74183950589389,-47953287364419,24806216865299,-15027097480225,7314780953572,-2144532665549,-329862385280,121796079309,-48934585785,21621757310,-9822693011,4514223704,-2051761082,906220278,-352033596,114068423,-17705284,-7561975,6857218,-2688876,1096349,-451940,182795,-70812,25249,-7682,1580,96,-325,207,-94,37,-15,6,-2,1],[42405554072208,1243126307000,-433190483335,140060688649,-58193158488,27344961979,-14374501980,6753396804,-4427255054,2242198916,-1385134524,673305002,-179200972,-50104535,18455277,-7457328,3296216,-1498357,688333,-311561,136716,-52382,16550,-2488,-1111,1023,-408,171,-73,30,-13,5,-2,1],[2092805060,101106512,-33222117,10937398,-4563130,2143378,-1125774,528446,-348302,180688,-106764,50173,-13928,-3696,1326,-547,245,-113,53,-24,11,-5,2],[110616,5591,-1529,514,-217,102,-54,26,-16,9,-5,2,-1],[3]],(2 : ℤ) ^ 33 * pk2 240 117 [[865080815426739196,17824197045611114,-3798537280211112,1286755381055118,-543166767230366,254976445200503,-132554139161717,63886001518310,-40695522155483,22844789862620,-12189607588522,5521708687632,-2058895395928,75694167614,-32693640827,13027760658,-5687613302,2548385437,-1152269033,510137888,-217005987,77468430,-20130120,-1643730,5507328,-3473799,1397225,-587997,250653,-105849,43585,-17142,6273,-2054,575,-128,24,-6,3,-2,1,-1],[32456450497984,-133528043574,117746604511,-38766911640,16033074839,-7507173045,3964119309,-1817920158,1236352296,-614938488,377916874,-176378087,38310976,24609732,-8945147,3717344,-1670675,772797,-361956,168140,-76481,31887,-11909,3450,-638,46,-25,13,-7,4,-2,1,-1],[-668295666,-55081668,15078586,-5195617,2195590,-1037787,542205,-262627,165174,-88346,52006,-25596,8693,-160,44,-31,17,-9,5,-2,1,-1,1],[-42477,668,12,19,-11,6,-3,2,-1,1,0,1],[-1]],6387038621,4995225465,4441522229⟩,⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_16 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[17736,-476,146,-53,23,-11,5,-3,2,-1],[-2]],⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩,4196542955,4557921891,4031965142,3⟩,
⟨2 ^ 16 * pk2 240 117 [[19299,-500,156,-57,24,-12,7,-3,2,-1,1,-1],[-1]],⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩,6131320174,4778430598,4227028472,2⟩]
set_option maxRecDepth 100000 in
def fsC2_18 : Sf := ⟨⟨(2 : ℤ) ^ 33 * pk2 240 117 [[34364996459562988,-448632657071422,137353871829992,-46676222434642,19608441376540,-9320237772007,4791638228208,-2419701695320,1503533001615,-703940438595,468605040995,-325059866527,148814249948,-18311476702,9197283116,-3636155404,1559174907,-683407535,299864916,-124224098,45980557,-10582071,-1186424,3559718,-2676896,1419930,-582445,251893,-109778,47544,-20219,8360,-3344,1296,-495,192,-78,33,-14,6,-3,1],[-1240892721940,3204857882,-37421120239,12226874506,-5088500482,2358746517,-1246337125,553141410,-394465257,214042037,-110862528,38188508,-4984457,-10162467,3606462,-1558045,709492,-332773,158014,-74195,33976,-14531,5758,-2117,756,-281,124,-58,27,-12,6,-2,1],[234599447,25357619,-5753491,2154793,-920547,436159,-227234,112199,-68368,39678,-21377,9719,-3863,831,-291,143,-70,35,-17,9,-4,2,-1],[13748,-1576,152,-98,48,-24,12,-7,4,-2,2,-1]],(2 : ℤ) ^ 33 * pk2 240 117 [[442326848533563874,12672051190354969,-3784700480219687,1284980033665089,-540840047372749,253055471541572,-132688489157907,62103141241304,-40875536870230,23022440761040,-12107037908012,4769214178499,-1329812667985,-313092346092,118725024149,-48120724025,21144195030,-9548205219,4341808370,-1912115406,795671527,-271669237,64256329,1081479,-10792310,6995905,-2747456,1110800,-450010,177092,-65550,21614,-5650,660,410,-389,207,-88,33,-13,5,-1,1],[36664648393182,1361424829642,-460444169085,150336809747,-62693715448,29203337674,-15321087676,7086218684,-4738207494,2655295317,-1386533129,527010043,-130896211,-54820714,20290828,-8242176,3628567,-1642887,749616,-332481,140295,-49434,12891,-762,-1497,1088,-428,175,-72,28,-11,4,-1,1],[2266314823,124540261,-38894630,12809197,-5346700,2494758,-1308078,607734,-405134,224972,-118941,47289,-12654,-4269,1545,-629,278,-126,58,-26,11,-4,1],[128757,6809,-1967,643,-269,125,-66,31,-20,11,-6,2,-1],[4]],(2 : ℤ) ^ 33 * pk2 240 117 [[897251167553165919,18189003706830513,-3959135005313824,1342422390532665,-566483754267181,266621590661085,-138793782676950,67073961737096,-42578906758432,23270636020835,-12984521523646,6216828326024,-2265867330079,62194681040,-27377734707,10940984501,-4721733226,2089627510,-927621857,392331571,-151798242,41441165,-1982131,-7404615,6076906,-3234449,1294154,-539168,226192,-93390,37209,-13961,4795,-1446,368,-76,14,-5,3,-2,1,-1],[34024293789925,-135749612638,109125487150,-36141807353,14950330910,-6921339317,3646603466,-1636729631,1142412906,-631878511,324315696,-111793613,17788552,24391752,-8871876,3681559,-1643820,755575,-350874,159884,-70310,27457,-9189,2336,-351,-23,1,3,-4,3,-2,1,-1],[-633982846,-57638170,16006138,-5449341,2295160,-1076507,562010,-268158,171771,-96770,51859,-22140,7277,222,-102,29,-9,2,0,0,0,-1,1],[-46246,-69,243,-58,21,-9,5,-1,1,-1,1,1],[-2]],7473388311,5393499139,4809688004⟩,⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_17 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[20872,-517,163,-60,27,-12,6,-3,2,-2],[-1]],⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩,6664579187,4995226967,4441523565,2⟩,
⟨2 ^ 16 * pk2 240 117 [[22864,-536,171,-63,27,-13,7,-3,2,-1,1],[-2]],⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩,7181274460,5155065712,4583644746,2⟩]
set_option maxRecDepth 100000 in
def fsC2_19 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 240 117 [[10417297362323158,-193446001777402,61644891536346,-21080767668897,8935944212538,-4213416698123,2196522173986,-1072118450714,708711404466,-380344262513,238132575945,-90790139441,72903450779,-6967410512,3321559603,-1339984737,582610226,-259062015,114692690,-49338186,19751556,-5812686,832081,805863,-673805,392691,-161529,70982,-31403,13845,-6032,2574,-1071,437,-176,73,-31,13,-6,2,-1],[-563918022371,6889677469,-12786085036,4319986595,-1819340304,850622305,-448036363,203962681,-140220020,74802365,-39406212,17164361,-2560987,-2795253,952936,-419609,192870,-91268,43407,-20802,9677,-4308,1811,-700,273,-117,51,-24,11,-5,2,-1],[77898491,7287517,-1446672,559906,-240844,114855,-59535,30116,-17504,10143,-5469,3025,-970,350,-125,60,-29,14,-7,4,-2,1],[2817,-625,82,-43,20,-10,5,-3,2,-1,1]],(2 : ℤ) ^ 34 * pk2 240 117 [[165819152936351422,4742113075704074,-1497081859929502,512720954732695,-215775041350942,101218178188078,-52933332306417,24903761200514,-16036337087556,8831262908065,-4548426030973,2264904044290,-296401675937,-144451427640,55208914681,-22495961341,9866379533,-4442653220,1987158878,-880117528,359969163,-121822922,27625716,2805788,-6809666,3495818,-1369120,551081,-221318,86011,-31269,9987,-2374,107,308,-234,114,-45,16,-6,2],[14608702307056,635161518360,-214608564313,70668786904,-29430797257,13738902408,-7185760617,3343162574,-2188503324,1195985698,-614882949,297901299,-33971922,-27678886,10217434,-4157662,1824957,-823376,370359,-164665,68314,-23706,5863,101,-1060,593,-230,93,-37,14,-5,2],[1064135210,64246670,-19808300,6521600,-2712773,1266251,-662205,308428,-202551,110471,-57517,27317,-4133,-2393,867,-351,154,-69,31,-14,6,-2],[65605,3853,-1144,369,-153,71,-37,17,-11,6,-3,1],[3]],(2 : ℤ) ^ 34 * pk2 240 117 [[458905298577618205,9330898030105214,-2089099296976490,709727296494270,-299782567297246,141065408932142,-73518398168234,35429175520726,-22594425799077,12423357529531,-6902413576361,3184848737824,-1188026925721,20567593788,-9312798186,3678503785,-1557482565,674223571,-285004938,116936819,-40733631,7390308,3092272,-5013071,3262302,-1511343,600373,-248320,103076,-41964,16414,-5990,1950,-530,104,-7,-3,1,0,-1],[18146499510432,-28861381282,38695138702,-12812890357,5233107447,-2412083715,1267461267,-560624114,391558226,-208652965,102843605,-46652848,-3860090,11591757,-4191611,1736329,-771777,352986,-161594,73574,-31803,12179,-3901,800,3,-53,17,-5,1,0,-1],[-241640889,-27537444,7707925,-2608536,1093477,-512491,266951,-127269,80716,-44694,23587,-11649,2507,280,-113,40,-16,6,-2,1],[-22553,-310,201,-56,22,-10,5,-2,1,-1,1],[-1]],11903946145,5782338643,5185798956⟩,⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_18 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[24936,-539,174,-65,28,-14,7,-4,2,-1,1,-1],[-1]],⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩,7793576552,5393500761,4809689450,2⟩,
⟨2 ^ 16 * pk2 240 117 [[27345,-524,171,-64,28,-13,7,-3,2,-1],[-2]],⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩,11593009771,5566083588,4963591311,1⟩]
set_option maxRecDepth 100000 in
def fsC2_20 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 240 117 [[6690071525613436,-171154609247905,57703314745993,-20070418660318,8492852654606,-3993687766901,2108313336517,-1020055762142,651456842968,-363122620296,179151198208,-73025093502,20319030107,-5274922082,2472622730,-1017974429,449928617,-203413873,92562694,-41137832,17670269,-6382454,1801646,-77540,-314884,257635,-108976,48422,-21841,9871,-4428,1951,-837,344,-135,52,-20,8,-4,1,-1],[-549091505338,6503786859,-8653166742,2989046023,-1274372080,599612649,-315685809,145703613,-99504672,53076225,-29163504,12536058,-3440503,-1519233,535557,-238791,111543,-53694,26287,-12937,6376,-3042,1385,-579,223,-83,37,-17,8,-4,1,-1],[52121734,4237475,-617142,261915,-115884,56141,-28788,15295,-8398,4946,-2991,1705,-866,288,-106,50,-24,12,-6,3,-1,1],[443,-565,97,-43,19,-10,5,-3,2,-1,1]],(2 : ℤ) ^ 34 * pk2 240 117 [[116329827952112494,3067037793250272,-1036667517091448,360206712768678,-153125307578615,72204139819322,-37358646054722,17672574504903,-11524874606584,6197461407984,-3773310371236,1869876046390,-705074370131,-147194853172,53657238008,-21461697753,9425835560,-4277022748,1973006448,-899923534,406704961,-159715370,52559709,-8469283,-3834065,4212618,-1620208,655324,-269905,109565,-42767,15402,-4734,939,113,-251,161,-73,27,-10,4,-1],[9854566303016,463500434165,-161228200971,53571749018,-22457209426,10519098183,-5447874283,2544984868,-1688134795,902332298,-539689599,258614774,-90558870,-27513743,9864817,-3934431,1725537,-781954,359889,-163479,73271,-28369,9090,-1327,-754,763,-289,117,-47,19,-7,3,-1],[783456984,50130475,-15585056,5149416,-2149216,1004893,-521016,243219,-161545,86487,-50913,23971,-8124,-2547,895,-353,154,-69,32,-15,7,-2],[50616,3158,-965,309,-128,60,-31,14,-9,5,-3,1],[3]],(2 : ℤ) ^ 34 * pk2 240 117 [[461622841706072062,9524479554295058,-2200807894253811,749928585267393,-317018897462754,149228911428884,-77801078562957,37437589499835,-23882172345901,13133910448107,-7267937355569,3384873796701,-1202402186361,5442279774,-3975139754,1430252895,-563111407,225452080,-89795219,32558472,-10684662,-310172,3266585,-3829221,2886013,-1674436,659150,-272085,114437,-47718,19353,-7423,2582,-739,136,16,-28,15,-5,1,-1],[19317085024917,43104678480,12066827717,-3875022137,1492697721,-660396493,341174161,-126426792,113939891,-52916733,33743828,-12055001,-465285,10730257,-3865031,1571244,-697137,319665,-148998,68898,-31568,12955,-4676,1168,-44,-140,50,-19,7,-3],[-108507613,-21669178,5922507,-2008437,844755,-396527,204839,-98048,62632,-34144,20120,-9845,3706,403,-150,53,-22,9,-4,2,-1],[-16676,-191,155,-43,17,-8,4,-1,1,-1,1],[-1]],7556546179,7163550752,16344084126⟩,⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_19 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[30286,-489,157,-59,27,-13,7,-4,2,-1,1,0,1],[-1]],⟨⟨-90,-1239,4096⟩,⟨-219,-4096,-292⟩,⟨4096,-74,97⟩⟩,12514074666,5782340381,5185800515,1⟩,
⟨2 ^ 16 * pk2 240 117 [[33064,-418,128,-49,22,-11,5,-2,2,-1,1,-1],[-1]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,7324314047,6929392535,15965479498,1⟩]
set_option maxRecDepth 100000 in
def fsC2_21 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 240 117 [[4661349556741466,-150645338277932,54176096400944,-19254008351340,8245182275545,-3911308338479,2042405910248,-990024612934,626898185393,-349698780495,193956801154,-86652065541,29201314882,-3874461888,1810567512,-754062275,335802780,-152812667,69976912,-31272128,13398781,-4821608,1339619,-110866,-164274,137039,-59785,27795,-13030,6124,-2867,1329,-607,270,-117,50,-21,9,-4,1,-1],[-508017344804,-11020663156,-6454667752,2276077969,-986470928,468013827,-247110798,115216374,-77905574,41875976,-22885992,9804026,-2813517,-777776,275920,-130873,62834,-31043,15550,-7858,3977,-2003,975,-456,201,-85,36,-16,8,-4,1,-1],[39474981,3227853,-156946,139704,-62076,30316,-15455,8751,-4315,2693,-1578,992,-574,284,-98,45,-22,11,-5,3,-1,1],[-476,-587,82,-37,16,-8,4,-2,2,-1,1]],(2 : ℤ) ^ 34 * pk2 240 117 [[75819142307529767,1573662573525936,-576364191985275,205296641919004,-87962909869445,41385295336078,-21728087964533,10324695095299,-6754056731544,3584346760370,-1976375976955,1009122581229,-394414431250,-83840882025,31199041620,-12546186792,5507334395,-2495477976,1142273594,-513361236,226645326,-85713552,26762886,-4057662,-2296851,2405575,-928685,374640,-153293,61590,-23657,8332,-2476,453,81,-139,87,-39,14,-5,2],[5445682141078,-158890502229,-111681141580,36767772583,-15053828993,6948898342,-3600377905,1705003942,-1099700848,593173004,-323942059,158908851,-58261530,-12975325,6454808,-2552799,1109237,-500747,228825,-102882,45327,-17296,5442,-890,-395,443,-179,71,-28,11,-4,2,-1],[456417118,-19242057,-10440798,3908063,-1552765,708721,-363987,173262,-109659,59953,-32691,15917,-5816,-1000,634,-250,106,-47,22,-10,5,-1],[29246,-2102,-632,265,-102,46,-23,11,-6,4,-2,1],[2]],(2 : ℤ) ^ 34 * pk2 240 117 [[455250552012949984,9503050601538800,-2250775127082486,769518775812299,-325650981959948,153288692656201,-79978701502202,38454077673285,-24579075300814,13481054455706,-7445846601402,3490354247794,-1248737819486,-17522077758,4781748096,-2095914437,989668750,-480288854,236018832,-116299834,56858785,-27292287,12474871,-5411808,2297494,-976126,386179,-160204,67532,-28199,11451,-4417,1566,-479,114,-12,-5,4,-1],[19864896604172,-20969245855,-16934282701,5034310356,-2222189762,1079115256,-559987861,295882989,-165566507,96673060,-55805795,30588151,-15121094,6272498,-2513266,1023651,-452044,207215,-96320,44365,-20157,8296,-3038,865,-116,-45,18,-6,2,-1,-1],[19130777,-13944456,3639821,-1489474,603656,-277739,142238,-69457,42322,-23565,12996,-6580,2664,-56,-82,28,-10,4,-1,1],[-9199,1410,63,-38,13,-5,2,-1,1,-1,1],[-1]],7918354369,7510034870,18340075309⟩,⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_20 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[36407,-335,87,-34,15,-7,4,-2,1,-1],[-1]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,7556548449,7163552905,17062402305,1⟩,
⟨2 ^ 16 * pk2 240 117 [[40373,-261,43,-16,7,-3,2,-1,1],[0,1]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,7676495969,7277262281,17932984311,1⟩]
set_option maxRecDepth 100000 in
def fsC2_22 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 240 117 [[3547158518024327,-128968432332451,49236533933990,-17895067893002,7751780443936,-3689616492975,1930422145332,-939746336207,596452494551,-327147931232,181786672685,-84163785709,30303855092,-3383333533,1560569844,-654328463,293002264,-133998501,61670358,-27733643,11985835,-4433445,1314052,-183614,-89852,88434,-39411,18998,-9188,4453,-2152,1032,-488,226,-102,45,-19,8,-4,1,-1],[-455054480060,-1218983357,-5510698376,1957453946,-853421541,406310609,-214854070,100855484,-67953615,36346152,-19985091,8646512,-2558891,-530186,157551,-79135,39311,-20008,10302,-5369,2805,-1482,758,-375,175,-78,33,-15,7,-4,1,-1],[33224343,2552539,-66511,70981,-33001,16651,-8447,5178,-2242,1529,-920,637,-411,248,-89,41,-20,10,-5,3,-1,1],[-749,-463,73,-33,14,-7,4,-2,2,-1,1]],(2 : ℤ) ^ 34 * pk2 240 117 [[45207214631498950,558142264339474,-224951431554334,82190947121789,-35586811312848,16954858929910,-8967498335051,4280638969977,-2705736566339,1557955937836,-859196335059,458537686779,-191640519947,-37375740173,13999211139,-5659160798,2494662511,-1138050773,524763890,-238290986,106814449,-41733116,13416285,-2390419,-844040,1040493,-405272,165460,-68638,28086,-11064,4056,-1302,305,-12,-41,30,-14,5,-2,1],[2210936519441,-127517697185,-49953896782,16457946017,-6753199980,3134662136,-1628630731,773417056,-488874066,276162136,-151423867,74641142,-27933970,-5236926,2753911,-1098300,480149,-218542,100788,-45905,20597,-8182,2721,-569,-86,157,-64,25,-10,4,-1,1,-1],[207080151,-9673623,-4166261,1659576,-660902,303277,-156031,74818,-46254,26292,-14442,7120,-2701,-292,227,-89,38,-17,8,-4,2],[12074,-1100,-210,95,-36,16,-8,4,-2,2,-1],[1]],(2 : ℤ) ^ 34 * pk2 240 117 [[438657158531151166,9170882474285663,-2185000313435553,747700349112146,-316436256831416,149039848836436,-77812108397417,37389387639239,-23848818501663,13173734100120,-7273583958245,3427197056610,-1234254291114,-31017338585,9959477227,-4163018084,1890611244,-887040290,421724940,-199687025,93657604,-40950636,16501734,-5804194,1734642,-473064,189419,-80488,34799,-14986,6334,-2585,1000,-358,117,-34,10,-3,1,-1],[19408753459129,-55120361314,-35244230058,11206764905,-4722691727,2229549371,-1155229329,575597417,-343859496,197268486,-110306462,57227010,-24721853,3616988,-1173735,488004,-218757,101834,-48121,22657,-10576,4609,-1832,629,-169,33,-14,7,-3,1,-2],[99001085,-16965380,1610503,-682939,280696,-130480,66850,-33347,19526,-11316,6316,-3290,1426,-205,31,-17,9,-4,3,-1,1],[-3532,885,-41,10,-5,3,-2,1,0,0,1],[-1]],8284385309,7863880859,20437441076⟩,⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_21 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[45718,-239,8]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,7918356748,7510037127,19243233042,1⟩,
⟨2 ^ 16 * pk2 240 117 [[49420,-211,-31,17,-9,4,-2,1,-1]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,8044047368,7629246358,20011768001,1⟩]
set_option maxRecDepth 100000 in
def fsC2_23 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 240 117 [[1482607416155252,-55221719751341,22001984955600,-8106741770820,3538355658552,-1691767610193,887338987477,-432462107280,273637120766,-150689655361,84571184172,-40723045815,14588414633,-1584684533,727432288,-306669369,137909778,-63339694,29279619,-13292241,5807188,-2203094,684957,-118026,-25809,32920,-14826,7311,-3605,1780,-877,429,-207,98,-45,20,-9,4,-2],[-203944484803,2923264035,-2549500685,914675116,-398587708,189972238,-100352127,47334464,-31561855,16978261,-9425926,4250822,-1256914,-195091,52231,-27428,13993,-7283,3828,-2034,1086,-592,313,-161,78,-35,15,-7,3,-2],[14807161,841193,-20196,19683,-9781,5109,-2577,1724,-655,481,-294,218,-163,109,-40,18,-9,4,-2,1],[-400,-183,34,-15,6,-3,2,-1,1]],(2 : ℤ) ^ 35 * pk2 240 117 [[12453700706295855,36861597438846,-19792944944072,7474625901124,-3275899357734,1564599034176,-845694434698,434168727676,-257863057029,168037805216,-65720131218,15184325178,-38180745148,-6665477066,2459755094,-988318338,434668318,-197820796,91308817,-40739545,17972832,-6955022,2175083,-393447,-15119,152214,-59494,24605,-10370,4333,-1762,679,-244,77,-20,3],[216104318843,22062371213,-8019926193,2663591665,-1117769639,523485435,-275016318,131240274,-84937353,47711030,-24450164,9956570,-5109239,-1034288,364677,-149040,66338,-30575,14300,-6514,2956,-1210,433,-122,28,6,-2],[39511324,2260168,-571372,197301,-83423,39305,-20591,10039,-6288,3579,-1858,807,-431,-25,7,-2,1],[1678,21,-10,2]],(2 : ℤ) ^ 35 * pk2 240 117 [[206132614770336865,4308014524415242,-1007752482201262,343493197851530,-145102818770831,68260589116783,-35638398769237,17174794953025,-10937336392920,6062806768646,-3293153381978,1495836762960,-589065272929,-16475373529,5291017437,-2172419936,974927212,-453237033,213866197,-99013938,45792242,-19387171,7549603,-2564668,703435,-107242,43603,-19198,8599,-3855,1714,-747,318,-132,53,-20,8,-3,1,-1],[8958191422312,80982285366,-16744365346,5582405727,-2368985394,1117977889,-582711031,288933478,-176324810,101043639,-53589036,24405947,-12837262,793509,-245744,105474,-48645,23191,-11233,5426,-2617,1219,-539,225,-89,33,-14,6,-3,1,-1],[60354397,-2663350,377738,-132310,56866,-27021,13881,-7229,4047,-2384,1324,-698,371,-115,40,-18,9,-4,2,-1,1],[-421,217,-42,16,-7,3,-2,1]],8764552281,8307648024,22728632423⟩,⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_22 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[54620,-77,-118,53,-25,12,-7,3,-2,1,-1,1],[2,-1]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,8284387798,7863883222,21216505089,1⟩,
⟨2 ^ 16 * pk2 240 117 [[60664,-529,36,-4,0,1],[-1]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,8415888546,7988709166,22174076675,1⟩]
set_option maxRecDepth 100000 in
def fsC2_24 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 240 117 [[1337807861504668,-47951626594185,19571339301675,-7234210870877,3164340427626,-1514730050755,795416223121,-388374662956,245802581335,-135858987954,75413334955,-36065104221,13585880253,-1381707006,642024254,-270681226,121765765,-55963485,25879442,-11726435,5129615,-1940466,605526,-107254,-22929,30035,-13451,6631,-3269,1614,-795,389,-188,89,-41,18,-8,4,-2],[-183123762318,1696578827,-2197832551,790408474,-346108511,165366428,-87572447,41322189,-27673878,14911632,-8178204,3653665,-1138990,-187064,48700,-25411,12907,-6694,3510,-1864,992,-540,284,-145,70,-32,14,-6,3,-2],[13114736,866779,-21335,19905,-9580,4934,-2479,1628,-629,454,-284,207,-145,99,-36,16,-8,4,-2,1],[-356,-173,30,-14,5,-3,2,-1,1]],(2 : ℤ) ^ 35 * pk2 240 117 [[6196342978500069,-8802692959326,48527910951,133962292223,-79440776766,42752582042,-34449472960,19902546008,5594015916,2651142100,-14494969048,775785002,-4465284201,-3668197448,1352623721,-551205728,244340073,-111571694,51630533,-23449867,10430405,-4084307,1352636,-263443,-23808,60058,-23470,9808,-4173,1763,-728,286,-105,35,-10,2],[3642745886,-14664749967,-5081453494,1653599204,-685035575,319236297,-166190335,79523742,-50053841,27705043,-15851486,7028012,-2536109,-305147,155909,-62822,27770,-12766,5984,-2772,1274,-536,201,-58,12],[21345682,-328035,-204243,95238,-37425,17166,-8790,4351,-2526,1458,-858,398,-170,9,3,-1],[531,-111,-4,2]],(2 : ℤ) ^ 35 * pk2 240 117 [[187867975056150437,4121332492203452,-950793742409149,323243879888353,-136402283667383,64140754267073,-33486430697528,16097184093343,-10208950435059,5635831798338,-3168184286893,1440264245736,-523237723500,-20596475001,6822445004,-2811122945,1260448992,-583162599,274113466,-127260441,58335353,-24448404,9171866,-2770666,616718,-56256,22959,-10358,4742,-2175,993,-447,197,-86,36,-14,6,-2,1,-1],[8403230560024,-24114402134,-25204628274,8093287963,-3361399381,1571000023,-813391455,399193138,-240966521,136169762,-78517742,36505434,-14974541,839402,-122861,54726,-25666,12406,-6089,3004,-1475,712,-330,147,-61,26,-11,4,-2,1,-1],[83438236,-8185142,171765,-66262,29142,-13954,7119,-3812,2037,-1222,700,-394,203,-89,30,-14,7,-3,1,-1,1],[-59,170,-30,12,-5,2,-2,1]],9254219219,8782360234,25482199064⟩,⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_23 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[68004,-923,165,-53,22,-10,5,-2,1,0,1,-1],[-1]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,8764554914,8307650520,23743378161,1⟩,
⟨2 ^ 16 * pk2 240 117 [[77953,-1304,282,-96,40,-19,10,-5,3,-2,1],[-2,1]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,8903677509,8439520524,24870591253,1⟩]
set_option maxRecDepth 100000 in
def fsC2_25 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 240 117 [[1287410253560624,-44805231054669,18502141276012,-6849999043190,2999848405665,-1436969396921,755107531596,-368887015795,233175046561,-129004425079,71896973697,-34314378441,13042738260,-1291306560,605773971,-255650874,115102775,-52931506,24502391,-11109338,4870104,-1846680,578063,-102934,-21626,28805,-12873,6355,-3138,1552,-766,375,-182,86,-40,18,-8,4,-2],[-173681885280,1787753309,-2058528297,742736047,-325673905,155736124,-82547179,38979887,-26060331,14066888,-7754491,3454179,-1094720,-180160,46478,-24248,12323,-6397,3356,-1785,951,-519,273,-140,68,-31,14,-6,3,-2],[12348792,798647,-22798,18971,-9125,4696,-2354,1549,-599,431,-267,198,-138,96,-35,16,-8,4,-2,1],[-343,-164,29,-13,5,-3,2,-1,1]],(2 : ℤ) ^ 35 * pk2 240 117 [[2875408866468691,-11513972034512,2488429139469,-836916985751,350413232530,-158651645150,80564429940,-39656525575,24794789286,-17943732026,13542861377,-8287511224,5770732626,-2122440041,791640466,-326776584,145441642,-66468392,30575460,-13808475,6017244,-2306421,747276,-162052,-134,18244,-6916,2830,-1164,470,-183,67,-23,7,-2,1],[-17584119396,-2494141223,-3014182194,1001878377,-419470913,196774815,-102485856,49106023,-31384328,17071840,-9237109,4169147,-1314807,-135020,53221,-21223,9249,-4174,1890,-840,356,-134,43,-10,1],[13011757,-57635,-89528,37047,-14092,6396,-3237,1596,-937,518,-267,123,-36,-1,3,-1],[187,-47,-6,2]],(2 : ℤ) ^ 35 * pk2 240 117 [[165868779861855459,3998482092048264,-915658537504666,310764763512531,-131078789328120,61680750864979,-32173612639065,15441363497076,-9878446749928,5383789189931,-2933962917769,1337963636622,-439348715823,-25715364725,8785167940,-3642174023,1630761460,-750806010,348383673,-159373394,70691759,-28284593,9949720,-2751993,479183,-11280,4742,-2582,1394,-747,397,-207,105,-52,24,-10,5,-1,1,-1],[8127170236134,17140931357,-33505028279,10959748000,-4576372694,2146370055,-1112338309,541762924,-336533227,185134803,-100607529,46937015,-16141070,465208,-1043,3628,-2635,1703,-1070,671,-417,265,-157,87,-42,20,-8,3,-1,1,-1],[122121724,-6987874,-35394,10284,-2299,723,-396,-37,-173,26,24,-63,75,-64,23,-11,5,-2,1,-1,1],[317,75,-24,10,-4,1,-2,1]],9746267469,9251969774,27913997792⟩,⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_24 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[85395,-1620,378,-131,55,-26,13,-6,5,-2,1,-1],[-3]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,9254221999,8782362872,26367863898,1⟩,
⟨2 ^ 16 * pk2 240 117 [[93856,-1947,473,-165,71,-34,18,-9,5,-3,1],[-4]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,9401117236,8921768138,27264988906,1⟩]
set_option maxRecDepth 100000 in
def fsC2_26 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 240 117 [[1297080848305686,-44689743757746,18527741257313,-6875470252465,3015482994142,-1445824989075,760065552206,-371641756970,234705079988,-129964700117,72350183549,-34624753397,13194569084,-1328625577,625559102,-264998905,119609654,-55121853,25566771,-11621776,5112900,-1955149,623665,-120787,-15236,26506,-11890,5952,-2975,1488,-743,368,-181,86,-41,18,-8,4,-2],[-173760744851,2006051759,-2102006640,762782828,-335397820,160677641,-85213126,40351677,-26893300,14540759,-8014080,3590621,-1153439,-165797,39982,-21459,11061,-5817,3090,-1666,900,-501,268,-140,69,-32,14,-6,3,-2],[12561778,773109,-13589,15203,-7426,3871,-1913,1340,-460,355,-226,179,-132,98,-36,16,-8,4,-2,1],[-387,-166,29,-13,5,-3,2,-1,1]],(2 : ℤ) ^ 35 * pk2 240 117 [[1276742143815656,-15937074898793,3897859331473,-1343519830281,568864811703,-267040367250,139537049544,-68816249861,44675895445,-21989801454,15079764713,-5442405777,2054566589,-1268708932,474118424,-197709101,88692815,-40969437,19107180,-8796692,3964695,-1606258,570163,-160273,24245,3481,-1020,385,-155,65,-27,11,-4,1],[-34696731564,723079660,-1620630376,558381823,-237155969,111909734,-58370248,28154266,-17847192,9920657,-5408573,2573900,-927400,-8624,4355,-1016,281,-101,34,-14,9,-6,2,-1],[7060924,-41027,1419,845,354,-291,208,-86,100,-32,32,-3,-2,-1,2],[-62,-19,-3,1]],(2 : ℤ) ^ 35 * pk2 240 117 [[141391389131662263,3720148703824080,-848856536547781,288078633105760,-121535706255836,57168051332937,-29794265617496,14276946326361,-9103887116442,5066852372486,-2725653365057,1301698692763,-453890033878,-32270966547,10899913772,-4494956127,2008481617,-927125151,431967736,-199333101,90115620,-36859688,13281671,-3807066,623604,55864,-21182,8383,-3348,1302,-473,150,-34,-2,8,-5,4,-1,1,-1],[7471954996932,49488587719,-37914055871,12527969864,-5248276280,2462864342,-1276624523,619204053,-384846441,217448055,-116604651,57573603,-21344369,29426,142031,-54594,23354,-10410,4656,-2039,863,-298,68,8,-22,16,-7,2,-1,1,-1],[142016547,-5548142,-239052,79552,-31006,14129,-7265,3357,-2173,1235,-614,296,-86,-48,20,-10,4,-2,1,-1,1],[701,21,-23,9,-3,1,-2,1]],27566135474,9875609531,30394925235⟩,⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_25 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[103993,-2332,582,-206,88,-41,21,-11,6,-4,3,-1,1],[-4]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,26113858966,9251972553,28776477564,1⟩,
⟨2 ^ 16 * pk2 240 117 [[115517,-1051,254,-90,39,-19,10,-4,3,-2,0,-1],[-2]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,26528372626,9398832084,29233255824,2⟩]
set_option maxRecDepth 100000 in
def fsC2_27 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 240 117 [[1351043979044577,-43029190617843,18374942494282,-6837935129134,3003157429985,-1440760899967,757580440319,-370822200285,234012507586,-129529814250,72151361767,-34635165073,13319160295,-1330227046,631995324,-267278904,120523402,-55482637,25702684,-11662472,5119703,-1946232,612910,-111827,-21131,29833,-13339,6634,-3295,1638,-813,400,-196,93,-44,19,-9,4,-2],[-172540101954,2173920432,-2126526948,770854221,-338813054,162240634,-86048366,40696772,-27175266,14671694,-8083134,3615517,-1157177,-185435,46832,-24768,12673,-6618,3491,-1868,1000,-550,291,-151,74,-34,15,-6,3,-2],[12802613,812772,-21330,18679,-9075,4703,-2352,1577,-591,434,-271,204,-145,105,-39,17,-9,4,-2,1],[-382,-174,31,-14,5,-3,2,-1,1]],(2 : ℤ) ^ 35 * pk2 240 117 [[557321613417744,-36043383667149,9601725282548,-3394042977543,1453176334493,-688966751771,359700672019,-174698077222,110158709123,-61127374028,34410109636,-15691134883,5382096183,-1031249345,403117461,-173060964,78946926,-36897227,17434795,-8152589,3704642,-1548479,587345,-194649,57366,-16846,6860,-2841,1179,-477,184,-65,20,-4,0,1],[-81403369541,2018556262,-1350759322,498846990,-218065947,104276895,-54808839,26537572,-16974836,9343600,-5243420,2396226,-835823,117653,-49379,20778,-9345,4294,-1989,903,-394,149,-47,9,1,-2,1],[6585509,47343,96868,-31283,13668,-6518,3449,-1621,1088,-585,325,-140,41,4,-1,1],[-345,-25,-1]],(2 : ℤ) ^ 35 * pk2 240 117 [[115419543096214819,2073437312953921,-472229868250185,162849325359944,-68889857790286,32401497703714,-16828295497801,8228023470945,-5114350233103,2837661502156,-1548213939312,777632943011,-318208944754,-9561302364,3099472149,-1271117802,569106226,-264902514,125100825,-58911588,27817571,-12314629,5045302,-1801259,471347,-52426,21304,-9258,4069,-1778,765,-320,129,-50,18,-6,3,-1,1,-1],[3790858929362,-140342574829,-10434796134,3178949155,-1292194853,596710944,-301675186,155195623,-86749350,50313220,-27376883,15800401,-8101936,961577,-133335,57616,-26437,12467,-5947,2825,-1325,585,-241,89,-29,11,-5,1,-1,1,-1],[16957379,-7703704,350349,-78172,34250,-16302,8437,-4259,2510,-1439,805,-412,175,-37,13,-7,3,-1,1,-1,1],[-441,95,-11,6,-2,1,-1,1]],14683335827,30532465494,50297052575⟩,⟨⟨146,-4096,-5⟩,⟨3382,-107,-36⟩,⟨-4096,-337,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_26 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[128670,2387,-626,215,-92,44,-23,11,-7,4,-2,1],[6]],⟨⟨146,-4096,-5⟩,⟨3382,-107,-36⟩,⟨-4096,-337,4096⟩⟩,13335936641,28037048860,46033372803,2⟩,
⟨2 ^ 16 * pk2 240 117 [[144023,8417,-2098,715,-303,143,-75,35,-23,13,-7,3,-1],[20,1]],⟨⟨146,-4096,-5⟩,⟨3382,-107,-36⟩,⟨-4096,-337,4096⟩⟩,13762663866,28934186596,47506362202,3⟩]
set_option maxRecDepth 100000 in
def fsC2_28 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 240 117 [[1446336053704068,-38024171926804,17376572810775,-6474251357230,2846175760280,-1366003237603,718830143465,-351130662295,222152065354,-122810182737,68513683742,-32654832762,12401690773,-1173692900,575773759,-241662570,108433795,-49632490,22841881,-10263350,4440358,-1627624,470291,-51599,-44807,38818,-17088,8260,-4001,1942,-940,451,-215,100,-46,19,-9,4,-2],[-165734381036,1161421683,-1986572564,710323002,-311514505,148895225,-79078137,37035054,-25072452,13446599,-7395667,3235294,-971258,-247132,69211,-34714,17253,-8778,4518,-2353,1225,-647,329,-164,78,-35,15,-6,3,-2],[12431735,972949,-52131,31717,-14854,7497,-3817,2314,-1038,688,-412,276,-175,110,-41,18,-9,4,-2,1],[-291,-186,33,-15,5,-3,2,-1,1]],(2 : ℤ) ^ 35 * pk2 240 117 [[254828226045876,-30639806729998,9530229379326,-3607092599526,1588955454891,-764184477429,399351459107,-200461000435,121729069182,-68613379249,38515841091,-19368107931,8211647272,-2006497964,799467517,-349306253,161296482,-76397941,36594857,-17433873,8175212,-3607880,1489805,-561811,196836,-69628,29326,-12694,5539,-2398,1018,-418,164,-60,21,-7,3,-1],[-70756368268,7473336787,-2458805434,931293075,-410913328,197720178,-103514626,51709985,-31692298,17797679,-9969928,4965646,-2062430,456537,-183746,79664,-36575,17217,-8190,3866,-1790,770,-306,108,-34,10,-4,2,-1],[9766734,-800666,290631,-108855,47931,-23016,12070,-5964,3719,-2073,1155,-564,223,-37,15,-6,3,-1,1],[-851,37,-18,6,-3,1,-1]],(2 : ℤ) ^ 35 * pk2 240 117 [[89285625286428929,113448494314008,27044105053955,-9044217912492,3922584066913,-1845680984679,991021035397,-426896813840,383227548874,-190368624368,86104551004,-32697267695,-804754276,6469717799,-2400283508,1026433205,-466012227,217323022,-102455181,47794639,-21837788,9131716,-3456867,1109120,-292287,69944,-30576,13341,-5835,2527,-1070,437,-170,62,-22,8,-2,1],[-633542635680,-98125212955,7636406692,-2885773220,1246266133,-593471257,310751471,-151544793,95254453,-52912608,29461712,-13989672,5271378,-422855,191840,-85734,39757,-18805,8964,-4225,1946,-822,319,-109,35,-11,5,-3,1,0,-1],[-35350517,897901,-250067,116833,-52950,25846,-13772,6713,-4384,2404,-1329,630,-232,23,-16,6,-3,2,0,0,1],[1189,39,13,-6,3,-1]],58309073138,23364999179,62763256952⟩,⟨⟨4096,136,-3⟩,⟨139,2465,-22⟩,⟨409,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_27 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[162365,12319,-3203,1097,-465,219,-114,55,-35,19,-10,5,-2],[29]],⟨⟨4096,142,-4⟩,⟨121,2927,-28⟩,⟨366,-4096,4096⟩⟩,30608311808,17278817740,52838545851,3⟩,
⟨2 ^ 16 * pk2 240 117 [[178779,9376,-2738,978,-419,198,-103,51,-32,18,-10,5,-2],[23,-1]],⟨⟨4096,136,-3⟩,⟨139,2465,-22⟩,⟨409,-4096,4096⟩⟩,55423628863,21920794491,59276840023,3⟩]
set_option maxRecDepth 100000 in
def fsC2_29 : Sf := ⟨⟨(2 : ℤ) ^ 36 * pk2 240 117 [[791895090593281,-18946050973523,8901392963929,-3309794753328,1454340419892,-697684511753,367160084809,-179043288118,113781306731,-62769779665,34909084887,-16546859563,6221653289,-562787191,282914784,-117778440,52554402,-23900137,10913921,-4845476,2057169,-717798,181466,2602,-36255,25679,-11279,5382,-2576,1236,-591,280,-131,60,-27,11,-5,2,-1],[-86240844715,183079982,-1009456194,355935861,-155804535,74328449,-39526827,18328517,-12614254,6712857,-3671721,1568838,-437087,-162381,48251,-23738,11667,-5874,2992,-1540,792,-410,205,-100,46,-21,9,-4,2,-1],[6593443,603961,-40624,23019,-10665,5343,-2738,1604,-760,490,-291,186,-112,65,-24,11,-5,2,-1,1],[-136,-112,20,-9,3,-2,1,-1,1]],(2 : ℤ) ^ 36 * pk2 240 117 [[70422819481260,-8270303451043,2733307910535,-1055547707741,470414355142,-227846121226,119531123347,-60352365928,36414103059,-20579769445,11640584020,-5922080049,2573196351,-663334676,271390625,-119920857,55787797,-26582740,12807882,-6144065,2909897,-1305520,551837,-215058,78696,-29044,12447,-5461,2416,-1063,460,-194,79,-31,11,-4,2,-1],[-20039709844,2302333465,-785094292,302645936,-134959445,65372901,-34329661,17281901,-10478850,5910484,-3341297,1691295,-726540,176580,-72433,31792,-14725,6985,-3350,1597,-751,332,-137,52,-18,6,-3,1,-1],[2992597,-299228,106869,-40693,18093,-8744,4594,-2296,1406,-789,445,-223,93,-19,8,-3,2,-1],[-288,21,-8,3,-1,1]],(2 : ℤ) ^ 36 * pk2 240 117 [[32729865432760748,-150564788436051,75069118687682,-27756070015773,12178555093341,-5835384730401,3077409040621,-1492453096525,941233476914,-523905676901,298156779995,-145841161537,53975154865,714193493,-200054328,89565374,-41647564,19879306,-9588144,4581123,-2130853,942341,-404491,174479,-79017,36584,-16071,7142,-3188,1416,-619,264,-109,43,-17,7,-2,1],[-751862353867,-5658048568,723754017,-286515441,123533611,-59148719,30851204,-15409425,9696635,-5332829,2838775,-1298866,539455,-200902,88878,-40225,18845,-9010,4348,-2084,986,-438,183,-70,25,-9,4,-2,1],[-2923414,245707,-114420,48997,-22349,10977,-5843,2916,-1818,1017,-576,287,-118,22,-11,5,-2,1],[401,-11,8,-4,2,-1]],66629995834,27213988575,72382601111⟩,⟨⟨4096,136,-3⟩,⟨139,2465,-22⟩,⟨409,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_28 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[195097,4897,-1601,594,-259,124,-65,32,-19,11,-6,3,-1],[13,-1]],⟨⟨4096,136,-3⟩,⟨139,2465,-22⟩,⟨409,-4096,4096⟩⟩,58309090634,23365006192,62763275785,4⟩,
⟨2 ^ 16 * pk2 240 117 [[215424,2427,-889,332,-146,70,-37,18,-11,6,-4,2,-1],[7]],⟨⟨4096,136,-3⟩,⟨139,2465,-22⟩,⟨409,-4096,4096⟩⟩,62100356998,24884202620,66844153977,4⟩]
set_option maxRecDepth 100000 in
def fsC2_30 : Sf := ⟨⟨(2 : ℤ) ^ 36 * pk2 240 117 [[890878807920799,-20641683774021,9803189101627,-3649775787462,1605552876030,-770688887869,405817409303,-197784599106,125707162480,-69303877938,38545499081,-18346073556,6847753295,-639263142,322924980,-134237344,59830314,-27158875,12368673,-5471849,2308587,-792649,190364,12910,-46847,31911,-14115,6760,-3246,1563,-750,356,-167,77,-35,14,-7,3,-1],[-95347188421,160586014,-1163264635,409198796,-179321470,85564801,-45542898,21055605,-14542874,7720920,-4219702,1802326,-487084,-196545,59037,-29259,14436,-7294,3728,-1925,994,-517,260,-127,59,-27,12,-5,3,-1],[7693499,725360,-46557,27603,-12849,6466,-3313,1961,-918,597,-356,229,-141,82,-31,14,-6,3,-1,1],[-185,-141,25,-11,4,-3,1,-1,1]],(2 : ℤ) ^ 36 * pk2 240 117 [[53874020305087,-4959219905290,1744515303126,-671434145214,299191722931,-144858188994,76076275163,-38227395686,23276256656,-13101882717,7387553422,-3712784729,1583866490,-380870779,158808340,-69937389,32462785,-15423192,7405898,-3534375,1662214,-735557,305028,-115460,40710,-14468,6173,-2676,1169,-506,214,-88,34,-13,4,-1,1],[-13547953709,1229486311,-468239671,179274652,-80004176,38745529,-20383676,10191684,-6262638,3512047,-1978418,983904,-412293,88236,-37359,16221,-7467,3517,-1674,789,-366,157,-62,22,-7,2,-1],[1933543,-128591,57511,-21346,9480,-4571,2407,-1186,744,-413,232,-112,44,-6,3,-1,1],[-175,3,-3,1]],(2 : ℤ) ^ 36 * pk2 240 117 [[22291390431801761,-156884771311409,74638233705391,-27781571772027,12220221346257,-5862816014878,3082758989361,-1513190762260,955158066970,-534041299888,302047213686,-140924725482,57385597070,-927993856,456590671,-194383994,88464037,-41279836,19530281,-9099261,4193311,-1748638,647459,-184186,31221,7303,-3505,1676,-794,375,-175,81,-37,16,-8,4,-1],[-731384593129,349666105,-1250359089,455639854,-202198802,97136164,-51014849,25212453,-15798277,8919049,-5118100,2356938,-1029284,-28323,14835,-7819,3906,-1962,988,-495,246,-118,56,-25,11,-5,2,-1],[6010084,6345,-6204,7198,-3754,1993,-1105,578,-359,205,-118,62,-29,10,-5,3,-1],[62,-3,3,-2,1]],79681399621,33075636983,87231150453⟩,⟨⟨4096,136,-3⟩,⟨139,2465,-22⟩,⟨409,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_29 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[238998,1485,-625,232,-102,49,-25,12,-8,4,-2,1],[6]],⟨⟨4096,136,-3⟩,⟨139,2465,-22⟩,⟨409,-4096,4096⟩⟩,66630015827,27213996743,72382622829,5⟩,
⟨2 ^ 16 * pk2 240 117 [[268564,1324,-618,228,-99,47,-25,13,-8,5,-3,1,-1],[6]],⟨⟨4096,136,-3⟩,⟨139,2465,-22⟩,⟨409,-4096,4096⟩⟩,72088695946,29443509994,78312586664,6⟩]
set_option maxRecDepth 100000 in
def fsC2_31 : Sf := ⟨⟨(2 : ℤ) ^ 37 * pk2 240 117 [[519098350364377,-12261425759074,5868815137025,-2195793302969,969103354462,-466047898435,245603227894,-120052430199,76070763374,-42017188985,23480302699,-11151105788,4248497775,-447041021,222876107,-93510998,41966805,-19177953,8804538,-3936820,1689493,-606287,165889,-9945,-22722,17727,-7955,3901,-1913,940,-461,224,-108,51,-24,10,-5,2,-1],[-57055616106,234128778,-783103405,278678020,-123000264,58932620,-31387756,14652720,-9999451,5340701,-2941986,1270545,-373056,-106219,29307,-15222,7678,-3963,2066,-1092,578,-311,162,-82,40,-18,8,-4,2,-1],[5085318,438424,-14309,12363,-5854,3006,-1519,973,-398,280,-170,123,-83,55,-21,9,-4,2,-1,1],[-183,-96,15,-7,3,-2,1,-1,1]],(2 : ℤ) ^ 37 * pk2 240 117 [[31098289441293,-2067705636127,808079046537,-309249203656,137779557451,-66665205926,35083811708,-17488385126,10783657808,-6032335369,3396145624,-1674938570,693255113,-143987638,62426312,-27232176,12558904,-5918604,2815304,-1325665,612283,-261290,102527,-35218,10633,-3112,1275,-507,200,-75,25,-7,0,1,-1,1],[-6848526592,392584312,-193135450,72686807,-32452713,15697424,-8291760,4078011,-2572999,1424507,-798422,384002,-150222,20437,-9761,4004,-1778,803,-364,160,-67,22,-5,-1,2,-1,1],[926910,-9846,18160,-6095,2678,-1274,676,-312,215,-114,63,-26,7,3,-1,1],[-76,-8]],(2 : ℤ) ^ 37 * pk2 240 117 [[6914636053951044,-55187485200046,26293953185466,-9842158486927,4344114644882,-2088672148781,1099253538278,-536147470655,342679548724,-189863112554,103778265775,-51395411907,18905441115,-608648008,278255818,-120063361,54966582,-25764539,12164059,-5693160,2609105,-1091222,411831,-129665,29498,-4276,1651,-627,236,-83,24,-4,-2,2,-2,2],[-255642146584,1032863762,-807879174,300413437,-133616236,64412929,-33903568,16602290,-10565883,5862120,-3206787,1607175,-601560,32260,-13618,5274,-2272,1001,-444,190,-77,24,-3,-3,3,-2,1,-1],[3809139,-40669,28653,-8566,3592,-1656,858,-394,265,-141,77,-33,9,4,-2,1],[-90,-6,0,-1,1]],178076690298,37493413497,109154142556⟩,⟨⟨2,-802,4096⟩,⟨20,-4096,501⟩,⟨4096,0,1319⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_30 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[303478,427,-229,87,-39,19,-10,4,-3,1],[2]],⟨⟨4096,136,-3⟩,⟨139,2465,-22⟩,⟨409,-4096,4096⟩⟩,79681423529,33075646909,87231176626,8⟩,
⟨2 ^ 16 * pk2 240 117 [[329907,291,-177,69,-31,15,-8,4,-3,2,-1,1],[2]],⟨⟨2,-802,4096⟩,⟨20,-4096,501⟩,⟨4096,0,1319⟩⟩,155973661516,32261944909,95322783837,8⟩]
set_option maxRecDepth 100000 in
def fsC2_32 : Sf := ⟨⟨(2 : ℤ) ^ 37 * pk2 240 117 [[631255941153125,-15749595089586,7593201197379,-2862118431392,1269171156388,-611946542701,322891888371,-158309127638,100132112869,-55394132606,30972004052,-14867267462,5644170498,-712900219,349514262,-148742002,67426871,-31113545,14429784,-6550070,2867429,-1083174,336615,-58078,-13927,17312,-8013,4156,-2136,1097,-562,285,-143,71,-34,15,-8,3,-2],[-73517336839,620047942,-1022085404,424903944,-189126233,91421840,-48835815,23077336,-15562173,8379379,-4630316,2059985,-635314,-104475,21740,-12380,6670,-3648,2007,-1124,632,-368,206,-111,57,-26,12,-6,3,-2],[7481380,547002,-11352,4792,-2836,1544,-685,671,-93,139,-99,107,-97,79,-30,13,-6,3,-1,1],[-398,-141,23,-9,4,-3,1,-1,1]],(2 : ℤ) ^ 37 * pk2 240 117 [[49424027449028,-2642071196916,1152136316412,-442337972848,197971726440,-95989376198,50673323882,-25160049040,15664404430,-8730979511,4909231807,-2412164238,962911395,-188101937,85497918,-37263447,17173717,-8067795,3818435,-1784343,813675,-337898,126703,-39736,9964,-2117,783,-226,44,10,-21,18,-13,8,-4,2,-1],[-10403561178,396244715,-236795994,100057354,-44932832,21879735,-11649250,5671947,-3663062,2012032,-1124038,530495,-192712,14362,-9266,3643,-1525,637,-259,93,-24,-6,12,-11,7,-4,2,-1],[1459125,32918,15512,-6800,2897,-1380,752,-317,252,-126,68,-23,0,10,-4,2,-1],[-127,-22,2,-1]],(2 : ℤ) ^ 37 * pk2 240 117 [[3918923252547576,-37911894209472,18170411902709,-6854480438849,3041252363545,-1468326080796,773299195647,-379354143216,239905110688,-133114344588,73771865490,-35179509614,14948826333,-723796963,326609031,-141212498,64754545,-30363154,14371328,-6712204,3087199,-1296945,494912,-158822,40322,-6372,2477,-891,305,-87,11,9,-13,9,-6,4,-1],[-176521242856,1461755894,-3810669604,380929683,-171109885,81610490,-42735057,20919208,-13192998,7267512,-4057439,1943663,-809268,65494,-31440,8879,-3813,1657,-717,293,-108,22,6,-12,10,-5,3,-1],[4753727,800,153310,-14827,7515,-3001,1590,-705,510,-264,143,-55,10,13,-5,3,-1],[-211,-28,2,-1,1]],252888594992,54049657937,155430508759⟩,⟨⟨2,-802,4096⟩,⟨20,-4096,501⟩,⟨4096,0,1319⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_31 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[363360,445,-259,101,-46,22,-12,6,-3,2,-1],[3,0,1]],⟨⟨2,-802,4096⟩,⟨20,-4096,501⟩,⟨4096,0,1319⟩⟩,178076743725,37493424749,109154175306,10⟩,
⟨2 ^ 16 * pk2 240 117 [[402989,731,-407,156,-70,35,-18,9,-6,3,-2,1,-1],[4]],⟨⟨2,-802,4096⟩,⟨20,-4096,501⟩,⟨4096,0,1319⟩⟩,208449847264,43888373627,127771716255,12⟩]
set_option maxRecDepth 100000 in
def fsC2_33 : Sf := ⟨⟨(2 : ℤ) ^ 38 * pk2 240 117 [[411039088142811,-11128020828578,5400083888815,-2052645381602,915022455927,-442646566865,233741954800,-115077764729,72546743176,-40275983806,22553610867,-10810818346,4276385648,-634400636,307904760,-132689813,60705256,-28261863,13240656,-6086048,2716628,-1071326,365695,-90098,8059,5995,-3065,1902,-1104,626,-349,191,-102,54,-27,12,-7,3,-2],[-52069064868,716689081,-892470856,368836806,-165891335,80696773,-43138644,20636422,-13727697,7455256,-4139269,1867175,-638292,-33776,-4753,-214,853,-814,611,-439,297,-210,134,-80,44,-21,10,-5,3,-2],[6210920,372874,25254,-9284,3772,-1737,1041,-238,431,-167,77,15,-49,61,-23,10,-5,2,-1,1],[-457,-117,15,-6,3,-2,1,-1,1]],(2 : ℤ) ^ 38 * pk2 240 117 [[48476208398569,-2351227292784,1096757767823,-423541861473,190473222689,-92625828587,48971206330,-24324674489,15188576547,-8477858199,4767358784,-2315199750,952092942,-186249439,87382610,-38266976,17702907,-8334664,3953164,-1847814,843980,-350248,131461,-41343,10543,-2220,827,-223,31,23,-30,24,-17,10,-5,3,-1],[-10214256463,323590669,-240409146,102201863,-46392615,22725734,-12148075,5914475,-3845945,2113163,-1181225,549805,-205504,14638,-10639,4206,-1776,744,-302,107,-27,-8,16,-14,9,-5,2,-1],[1564711,50476,18218,-7819,3429,-1658,912,-385,311,-156,84,-28,1,12,-5,2,-1],[-159,-28,2,-1]],(2 : ℤ) ^ 38 * pk2 240 117 [[1021088224194740,-15631525775710,7535739000885,-2871770397781,1282227719432,-620513328227,328108349014,-161388306065,101756279022,-56155739636,31348238345,-15562880029,5844802632,-535800978,243060168,-105578644,48521411,-22749754,10744160,-5011669,2284026,-946546,353123,-108372,24698,-3814,1382,-369,52,36,-49,39,-27,16,-9,5,-2],[-72249941906,1080078900,-1382002003,283001570,-127320879,61410249,-32494775,15825204,-10143016,5556898,-3103834,1488484,-549587,34451,-20325,6801,-2815,1158,-462,159,-37,-17,26,-22,14,-8,4,-2],[3908354,68350,70220,-12943,5822,-2622,1420,-594,475,-237,127,-41,0,20,-8,4,-2],[-244,-43,4,-2,1]],296807060496,811958337000,1281486306773⟩,⟨⟨-4096,-334,14⟩,⟨-1139,-772,54⟩,⟨-2807,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_32 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[448004,1332,-706,270,-121,58,-31,15,-10,5,-3,2],[7]],⟨⟨-4096,-267,13⟩,⟨-1022,-687,52⟩,⟨-2544,-4096,4096⟩⟩,176473500947,517902791771,711236852316,14⟩,
⟨2 ^ 16 * pk2 240 117 [[499052,3068,-1551,583,-258,124,-66,32,-20,11,-6,3,-1],[15]],⟨⟨-4096,-334,14⟩,⟨-1139,-772,54⟩,⟨-2807,-4096,4096⟩⟩,228411599065,619298070067,984458012770,16⟩]
set_option maxRecDepth 100000 in
def fsC2_34 : Sf := ⟨⟨(2 : ℤ) ^ 40 * pk2 240 117 [[146140499396894,-2581619026300,1259437834005,-478849804095,213381749055,-103138378027,54426392714,-26737598767,16871267710,-9349925990,5253998042,-2540448768,959110137,-116689468,42032811,-16411484,6873799,-2912134,1216828,-469023,152086,-9908,-31894,34786,-24114,13192,-6071,2869,-1362,646,-305,143,-65,30,-13,5,-3,1,-1],[-12144499446,165826295,-214792218,56134411,-23929968,11094213,-5880964,2538046,-1902704,971436,-522308,191836,-15576,-69262,27633,-13455,6606,-3303,1667,-845,427,-214,104,-49,22,-10,5,-2,1,-1],[1305936,179205,-22714,13969,-6519,3309,-1743,963,-518,313,-181,105,-58,28,-12,5,-2,1],[2,-39,9,-4,2,-1,1,-1,1]],(2 : ℤ) ^ 40 * pk2 240 117 [[26760498109853,-576577693296,269787435734,-103161497725,46094662796,-22317108004,11773259512,-5805091011,3643472826,-2024654398,1143689119,-558715795,210098648,-29260463,8346118,-3094183,1220443,-479926,179694,-55058,7002,12501,-15093,12005,-7558,4005,-1857,875,-414,196,-92,43,-20,9,-4,2,-1],[-2532310324,61477743,-53602012,11640565,-4849278,2193872,-1157286,471178,-377472,186702,-98985,31458,4487,-20291,8566,-4157,2038,-1016,512,-258,130,-65,31,-15,7,-3,1,-1],[303919,47972,-6944,4387,-2042,1037,-548,300,-164,98,-57,32,-18,8,-4,2,-1],[5,-11,2,-1]],(2 : ℤ) ^ 40 * pk2 240 117 [[151565806387930,-5598628154527,2690788334512,-1025110504742,457182673407,-221079774114,116704825810,-57477541681,36176094413,-20064295939,11209007965,-5409285685,2143252243,-303049038,152736421,-65934203,30323860,-14209044,6707693,-3118094,1416575,-580038,213810,-64975,15533,-3103,1577,-604,232,-82,25,-4,-2,2,-1,1],[-25780331882,428484004,-465206726,182764649,-81713232,39654097,-21109317,10186218,-6659370,3633671,-2013705,931333,-338256,4962,-13205,5483,-2443,1107,-499,215,-87,25,-3,-4,3,-2,1],[2815809,122903,17891,-8993,3922,-1905,1043,-465,349,-180,97,-38,8,8,-2,1],[-149,-24,2]],1983868444949,2155821369394,3624985297389⟩,⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_33 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[557035,10560,-5052,1834,-794,378,-198,96,-61,34,-19,8,-3],[50,1]],⟨⟨-4096,-490,19⟩,⟨-1404,-924,67⟩,⟨-3376,-4096,4096⟩⟩,327976751039,824996940934,1489208495815,20⟩,
⟨2 ^ 16 * pk2 240 117 [[538313,34331,-15516,5272,-2189,1018,-531,248,-165,89,-48,21,-7,-1],[161,8,-2]],⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩,1388827369599,1481905026568,2530387043361,22⟩]
set_option maxRecDepth 100000 in
def fsC2_35 : Sf := ⟨⟨(2 : ℤ) ^ 41 * pk2 240 117 [[104315714421093,-178684802908,88298510372,-25768721293,9165498253,-3690185365,1755751090,-633553227,510244465,-240510179,123487343,-13022323,-48321262,35553599,-23052764,11917964,-6068579,3117558,-1612183,840951,-438346,231134,-118243,58338,-27115,11836,-4916,2119,-918,393,-165,67,-24,9,-2,0,-1,0,-1],[-1029030771,-141924805,28200744,-18808897,9897455,-5199577,2698829,-1652967,750299,-490730,299270,-201946,130335,-81095,30448,-13230,6061,-2844,1347,-635,293,-127,50,-17,5,-1,1,0,0,-1],[322707,188377,-46505,17768,-7828,3746,-1948,973,-587,331,-185,92,-38,7,-3],[115,-14,5,-1,1,0,1,-1,1]],(2 : ℤ) ^ 41 * pk2 240 117 [[26371542381894,214791450710,-109124149112,43997924161,-20337938537,10055631863,-5368312292,2703993548,-1674314852,939632517,-526965306,268640873,-122711731,21681404,-13172929,6258055,-3031598,1493981,-743700,372069,-185276,91468,-43465,19702,-8383,3359,-1298,521,-208,80,-29,9,-2,0,1,-1],[1019356714,-59794609,28258376,-13090070,6247993,-3114120,1610338,-892232,462867,-280562,164474,-97337,53761,-26810,9564,-3926,1724,-776,352,-157,67,-25,7,-1,-1,1],[25078,66242,-17057,6017,-2546,1184,-609,291,-183,101,-55,25,-9,-1],[50,-1]],(2 : ℤ) ^ 41 * pk2 240 117 [[74653363401527,-1482904260725,756671591336,-317711857692,150521173882,-75518986828,40534544694,-20799441890,12726411612,-7202755723,4115298107,-2117321077,948633292,-295791985,134872620,-61370179,29252659,-14159708,6903882,-3337763,1592559,-714499,304612,-121215,46909,-19096,9093,-4218,1963,-908,416,-188,83,-36,16,-7,3,-2,1],[-6740967090,575825765,-368332728,147035204,-69084989,34515524,-18630064,9331568,-5939128,3301581,-1867096,924356,-388668,79732,-45659,21597,-10582,5234,-2603,1288,-631,296,-135,58,-25,11,-5,2,-1],[2016374,19063,53905,-22921,11370,-5835,3180,-1642,1018,-574,329,-172,79,-26,12,-6,3,-2,1],[-180,7,-11,5,-3,1,-1]],5441677388984,4224090173576,7000132062059⟩,⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_34 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[482866,40821,-18934,6757,-2891,1365,-713,340,-220,120,-67,31,-10,-1,1],[189,4,0,1]],⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩,2832792148506,2155822016146,3624986384892,21⟩,
⟨2 ^ 16 * pk2 240 117 [[437187,9294,-4691,1872,-860,424,-227,114,-71,40,-22,11,-5,1,-1],[44,-2,1,-1]],⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩,3943145071995,3000826927436,5045851036818,20⟩]
set_option maxRecDepth 100000 in
def fsC2_36 : Sf := ⟨⟨(2 : ℤ) ^ 42 * pk2 240 117 [[73977205243327,32,-44,181,-234,-60,101,-76,-130,-129,53,176,167,176,99,-213,35,70,-273,76,56,192506,-99243,49289,-22956,10006,-4128,1780,-774,335,-143,60,-22,9,-2,0,-1,0,-1],[37,48,38,31,256,-171,-110,-159,-285,260,199,73,-248,-143,-109,-132,150,96,-118,96,224,-100,38,-12,3,-1,1,0,0,-1],[-46,12,-160,-241,-54,154,154,200,98,273,-153,74,-28,3,-1,-1],[116,-6,4,0,1,0,1,-1,1]],(2 : ℤ) ^ 42 * pk2 240 117 [[23598811607513,195758105378,-98395018653,37089122670,-16422343549,7899097216,-4160408639,2030994540,-1288228437,711141627,-396436843,188713767,-71295965,6485377,-3119003,1204708,-505900,215952,-91650,36314,-12631,98686,-48049,22439,-9870,4098,-1640,686,-288,119,-48,18,-6,2],[970135006,-3727987,13052060,-4268260,1780489,-820354,430591,-188042,136873,-70550,37791,-14064,1689,4380,-1742,738,-314,240,-154,95,90,-37,13,-3],[-89796,-10848,1701,-986,385,-129,186,42,82,118,-65,30,-11],[57,0,1]],(2 : ℤ) ^ 42 * pk2 240 117 [[50482933683295,-72461657860,44367566163,-29998678667,17228485781,-9493330023,5280165242,-2964231192,1690232408,-1000320842,593999968,-345109906,189990342,-94849493,43255765,-19929632,9514228,-4605312,2244293,-1086657,519028,-94928,32436,-8175,1126,-55,297,-192,112,-66,38,-22,13,-6,4,-2],[-162017869,225436259,-110885764,46402451,-22096222,11062785,-5927161,3022672,-1854925,1045323,-595411,304187,-134678,37387,-16889,7031,-3107,1545,-761,370,36,-5,1,-1,0,0,1],[513903,-40181,28114,-10388,4565,-2102,1287,-409,442,1,3,-1,-1,2,-1],[-27,-8,-1]],10615120901271,10497249022108,13733677533658⟩,⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_35 : List SF := [
⟨2 ^ 16 * pk2 240 117 [[392876,1871,-943,319,-131,60,-31,14,-10,5,-3,1],[10,1]],⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩,5441679021496,4805556838939,7000134162109,20⟩,
⟨pk2 240 117 [[22812267154,377663359,-184676298,58961227,-22992981,10103403,-5079962,2191887,-1505289,798785,-412643,151236,1667,-52595,33133,-17093,8660,-4432,2285,-1190,619],[2041890,172824,-40632,27285,-14300,7463,-3844,2365,-1053,695,-425,289,-187,118,-43,18,-8,4,-2,1],[-496,-286,70,-26,11,-5,3,-1,1]],⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩,7456268561647,7270271162188,9591686697076,22⟩]
set_option maxRecDepth 100000 in
def fsC2_37 : Sf := ⟨⟨(2 : ℤ) ^ 43 * pk2 240 117 [[51317891277417,245,-198,18,39,-90,-178,11,-4,-149,-4,-75,78,-178,-187,-231,-193,-231,-115,-94,163,163228,-85063,42710,-20083,8818,-3651,1579,-689,299,-128,54,-20,8,-2,0,-1,0,-1],[-30,-229,-216,23,-130,191,157,156,-90,57,-8,125,-18,-108,-135,-51,-164,-17,-51,57,199,-89,34,-11,3,-1,1,0,0,-1],[-97,137,170,-183,211,245,68,200,63,240,-135,66,-25,3,-1,-1],[99,-6,4,0,1,0,1,-1,1]],(2 : ℤ) ^ 43 * pk2 240 117 [[19366338148398,120983720484,-60927455215,23236855476,-10365274645,5007557530,-2641903650,1296913745,-818604012,453153272,-253287820,121749725,-47114356,5736998,-2686435,1084237,-471551,208740,-92721,39492,-15712,94538,-47103,22571,-10180,4321,-1754,743,-317,134,-55,22,-7,3],[594818387,-7020591,10201211,-3492536,1495408,-700716,368929,-167416,116397,-61385,33299,-13610,3171,2271,-942,404,-304,98,-82,59,96,-41,15,-4,1],[-65568,-6101,801,-512,320,31,93,79,51,122,-68,32,-12,1],[56,-1,1]],(2 : ℤ) ^ 43 * pk2 240 117 [[36560248028542,168624964062,-81420968443,26091687698,-10172551098,4467540156,-2252395797,964354189,-676635780,350067719,-182402080,65077996,-3765341,-26755050,12122643,-5839935,2864460,-1418774,706323,-350833,172700,52695,-30758,16937,-8357,3615,-1339,532,-210,79,-27,7,0,-1,2,-1],[895117388,73446939,-25591652,11993611,-5992855,3080836,-1661969,881567,-518809,299186,-173258,94014,-46237,18056,-7969,3394,-1717,723,-389,207,94,-34,11,-3],[89498,-25172,12113,-4734,2271,-814,596,-98,222,106,-57,26,-10,1],[41,-3,1]],22039420973999,25160346726093,28691348905694⟩,⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_36 : List SF := [
⟨pk2 240 117 [[19793573199,101401727,-50466108,18755589,-8225842,3933987,-2067015,1002158,-639167,351680,-195393,91899,-33660,1687,-869,291,-107,38,-12,2,1],[501424,2208,4634,-1364,529,-232,121,-46,40,-19,9,-3,-1,3,-1,1],[-36,-6,2]],⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩,10615124085821,11633354393606,13733681653778,22⟩,
⟨pk2 240 117 [[17598910816,91115327,-45385868,16965836,-7467929,3578868,-1881744,914826,-581944,320631,-178375,84311,-31276,2097,-1028,368,-145,57,-22,7,-1],[448781,244,4929,-1516,606,-271,142,-58,45,-23,12,-3,0,2,-1,0,-1],[-36,-5,1,-1,1]],⟨⟨-3856,-813,45⟩,⟨-1817,-1145,128⟩,⟨-4096,-4096,4096⟩⟩,15010409664655,16937623875437,19420233448096,24⟩]
set_option maxRecDepth 100000 in
def fsC2_38 : Sf := ⟨⟨(2 : ℤ) ^ 45 * pk2 240 117 [[17553280380995,-16,94,-62,-24,36,88,73,-101,-3,71,-2,31,34,-91,-86,-68,-98,96,13,66,66599,-35092,17813,-8455,3738,-1553,673,-295,128,-55,23,-9,3,-1,0,-1,0,-1],[-11,34,2,49,12,-13,10,67,-73,1,-5,76,18,-2,39,41,0,-40,-4,15,85,-38,15,-5,1,-1,1,0,0,-1],[52,3,-51,80,12,-65,9,92,20,-101,-56,28,-10,1,0,-1],[41,-3,2,0,1,0,1,-1,1]],(2 : ℤ) ^ 45 * pk2 240 117 [[7562262219021,35820037534,-18097742965,6983959869,-3138514598,1522910307,-804863620,397248155,-249596807,138538969,-77634711,37663090,-14900192,2227156,-1029375,426239,-188940,85257,-38631,17065,-7136,42411,-21564,10560,-4859,2097,-859,367,-158,68,-28,12,-4,2],[175021722,-3471656,3669117,-1295983,564589,-267446,141008,-65487,44280,-23685,12967,-5552,1600,550,-176,131,-54,4,-17,17,47,-21,8,-2,1],[-22427,-1655,51,-33,51,-62,18,48,16,-63,-32,16,-6,1],[25,-1,1]],(2 : ℤ) ^ 45 * pk2 240 117 [[13132720318509,83428190525,-41259117269,14809031858,-6328893495,2972224264,-1547678738,732995682,-475181803,258419824,-141923741,63954128,-20699281,-2625654,1172461,-660310,351570,-185475,97585,-51331,26970,42889,-22325,11163,-5187,2214,-870,360,-149,61,-24,8,-2,1],[420967283,10524204,-426396,779669,-504211,290681,-161498,98272,-50122,31399,-19208,12416,-7645,4599,-1908,911,-410,161,-98,58,53,-21,7,-2],[-11326,-7561,2612,-1018,517,-304,139,13,58,-109,-36,17,-6,1],[27,-1,1]],48861625358856,85703419940575,66845452128629⟩,⟨⟨-4096,-780,-148⟩,⟨-2110,-1070,-140⟩,⟨-3587,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_37 : List SF := [
⟨pk2 240 117 [[15819167352,82022025,-40910026,15383341,-6796365,3263855,-1717365,837189,-531192,293066,-163251,77539,-29122,2425,-1153,431,-175,73,-29,11,-4],[402611,-1358,5145,-1636,668,-303,158,-68,51,-26,14,-5,0,2,-1],[-36,-5,1,0,0,-1]],⟨⟨-4096,-797,-123⟩,⟨-2047,-1081,-50⟩,⟨-3739,-4096,4096⟩⟩,22264966903582,35269222239811,32128936120544,23⟩,
⟨pk2 240 117 [[13934372419,71920090,-35932092,13594105,-6028731,2901469,-1527861,746869,-472672,261136,-145657,69522,-26431,2620,-1224,470,-197,83,-35,14,-4],[351937,-2613,5157,-1682,697,-320,167,-72,52,-27,14,-5,1,2,0,1],[-34,-4,0,0,0,0,0,0,0,-1]],⟨⟨-4096,-780,-148⟩,⟨-2110,-1070,-140⟩,⟨-3587,-4096,4096⟩⟩,33598846523613,58428880398559,45559481715395,23⟩]
set_option maxRecDepth 100000 in
def fsC2_39 : Sf := ⟨⟨(2 : ℤ) ^ 46 * pk2 240 117 [[11780690506208,-54,-47,-9,-34,61,-2,-58,-65,3,-59,-36,-32,-31,-61,-14,-47,18,-62,27,-61,51538,-27461,14091,-6750,3004,-1252,544,-239,104,-45,18,-8,2,-1,0,-1,0,-1],[51,5,-53,-55,69,-2,-64,51,43,-22,46,-3,-62,35,43,-52,42,-52,7,6,69,-31,12,-4,0,-1,1,0,0,-1],[-38,-66,-32,-13,-32,-30,-4,78,12,-77,-45,23,-8,1,0,-1],[32,-3,2,0,1,0,1,-1,1]],(2 : ℤ) ^ 46 * pk2 240 117 [[5668563791642,20557713930,-10433712449,4079166654,-1848119711,901098370,-477168356,236873233,-148127316,82452259,-46331410,22694712,-9182111,1625088,-745516,314571,-141309,64657,-29779,13396,-5839,35995,-18629,9290,-4345,1899,-783,337,-146,63,-26,11,-4,1],[99877726,-2881308,2527928,-915902,404523,-193204,101978,-48176,32006,-17266,9544,-4249,1308,240,-45,11,3,-21,-2,8,43,-19,7,-2,1],[-14905,-873,-64,-26,-8,-27,2,48,9,-51,-29,14,-5,1],[22,-1,1]],(2 : ℤ) ^ 46 * pk2 240 117 [[9161367010511,60531062375,-30192827615,11213885073,-4909427744,2342303924,-1228305241,593867443,-378805915,208125117,-115467981,54061655,-19546505,632353,-297321,48415,3919,-13205,11711,-8742,5908,40776,-21001,10405,-4816,2067,-828,347,-146,61,-24,9,-3,1],[300400731,1371873,2657141,-672887,222300,-82757,39776,-8644,12710,-4832,1817,950,-2086,2402,-945,413,-182,61,-46,31,48,-20,7,-2],[-21911,-4441,1152,-535,222,-150,62,34,31,-79,-33,16,-6,1],[25,-1,1]],108476094408710,191750232515352,149613444443157⟩,⟨⟨-4096,-780,-148⟩,⟨-2110,-1070,-140⟩,⟨-3587,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_38 : List SF := [
⟨pk2 240 117 [[12398963512,63511976,-31795230,12105488,-5389743,2599765,-1370106,671646,-423970,234557,-131008,62840,-24183,2773,-1278,502,-213,93,-40,16,-6],[309897,-3615,5154,-1719,721,-333,174,-78,55,-29,15,-6,1,1,-1],[-34,-4,1,-1]],⟨⟨-4096,-780,-148⟩,⟨-2110,-1070,-140⟩,⟨-3587,-4096,4096⟩⟩,48861640017396,85703445651690,66845472182335,23⟩,
⟨pk2 240 117 [[11252375449,57202937,-28704328,11002893,-4919394,2378561,-1254629,616862,-388350,215164,-120346,58022,-22609,2948,-1346,537,-231,101,-45,19,-8],[278323,-4518,5227,-1775,753,-350,183,-82,58,-30,17,-7,1,2],[-33,-3]],⟨⟨-4096,-780,-148⟩,⟨-2110,-1070,-140⟩,⟨-3587,-4096,4096⟩⟩,70189950195775,123113358040308,96023800298571,27⟩]
set_option maxRecDepth 100000 in
def fsC2_40 : Sf := ⟨⟨(2 : ℤ) ^ 48 * pk2 240 117 [[3852363491250,-17,20,-18,-26,-8,-7,-8,16,16,26,14,5,0,-11,13,-29,10,6,-15,-9,18480,-9963,5170,-2499,1120,-469,204,-90,39,-17,7,-3,1,-1,0,-1,0,-1],[-4,3,-18,11,11,19,5,-7,22,0,-4,25,-5,14,3,15,27,-25,5,1,26,-12,5,-2,0,-1,1,0,0,-1],[-2,27,20,15,-22,-5,-5,-27,4,-28,-17,9,-3,0,0,-1],[12,-1,1,0,1,0,1,-1,1]],(2 : ℤ) ^ 48 * pk2 240 117 [[2045171232305,5773643650,-2948464824,1170895681,-535635161,262652560,-139412644,69667415,-43334764,24200250,-13641232,6754969,-2800669,577807,-263831,113063,-51337,23726,-11024,5024,-2234,14351,-7544,3821,-1811,800,-332,143,-63,27,-11,5,-2],[27881242,-1113602,856522,-317432,141893,-68245,36099,-17295,11305,-6137,3402,-1542,531,34,-3,18,15,-16,3,1,18,-8,3,-1],[-4869,-168,-30,17,-17,-4,-3,-20,3,-20,-12,6,-2],[9,-1]],(2 : ℤ) ^ 48 * pk2 240 117 [[3093994916197,19823397027,-9945427444,3768422070,-1672025794,804443825,-423374059,206861692,-130845241,72264929,-40297391,19221146,-7293196,702934,-320160,117455,-46813,18773,-7311,2478,-590,16501,-8534,4248,-1978,855,-346,146,-62,26,-10,4,-1],[97462193,-797711,1460886,-464144,187712,-84160,43471,-18250,13633,-6889,3596,-1190,-11,622,-247,135,-34,7,-9,8,20,-8,3,-1],[-9913,-1215,267,-111,42,-36,13,-34,8,-28,-14,7,-2],[10,-1]],320185534819673,547407400321736,438887377680928⟩,⟨⟨-4096,-736,-145⟩,⟨-2133,-1075,-155⟩,⟨-3817,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_39 : List SF := [
⟨pk2 240 117 [[9920215860,50222435,-25269714,9757182,-4382028,2124147,-1121494,553129,-347254,192691,-107935,52319,-20647,3021,-1369,554,-240,106,-47,20,-8],[243655,-5168,5150,-1777,760,-355,187,-85,58,-31,16,-7,2,1,-1,1],[-31,-2,0,0,0,0,0,-1]],⟨⟨-4096,-780,-148⟩,⟨-2110,-1070,-140⟩,⟨-3587,-4096,4096⟩⟩,108476126951650,191750290040617,149613489327343,31⟩,
⟨pk2 240 117 [[8970251299,45562908,-22995832,8949753,-4038838,1963144,-1037542,513416,-321376,178620,-100210,48848,-19532,3174,-1430,585,-257,115,-51,22,-9],[220382,-5885,5231,-1832,790,-371,194,-90,61,-32,18,-7,2,1],[-32,-2,1]],⟨⟨-4096,-736,-145⟩,⟨-2133,-1075,-155⟩,⟨-3817,-4096,4096⟩⟩,184745688040074,312324987983746,250606297098292,34⟩]
set_option maxRecDepth 100000 in
def fsC2_41 : Sf := ⟨⟨(2 : ℤ) ^ 49 * pk2 240 117 [[2199023255566,-1,4,10,12,6,2,-2,8,-1,7,12,-15,1,-9,-16,-14,5,3,15,-7,10764,-5844,3053,-1484,668,-280,122,-54,23,-10,4,-2,1,-1,0,-1,0,-1],[8,-13,11,7,-11,-3,5,-14,-13,-7,-7,5,15,14,13,2,-15,-16,4,0,16,-7,3,-1,0,-1,1,0,0,-1],[6,-13,10,13,-15,-1,-4,-15,2,-16,-10,6,-2,0,0,-1],[7,-1,1,0,1,0,1,-1,1]],(2 : ℤ) ^ 49 * pk2 240 117 [[1228394998113,3060316536,-1569638996,629782617,-289907012,142679304,-75847483,38061675,-23596834,13204678,-7457910,3718016,-1564438,349884,-159463,68825,-31413,14585,-6810,3142,-1403,8956,-4745,2422,-1155,513,-214,92,-41,17,-7,3,-1],[14722711,-698490,506481,-189905,85390,-41231,21821,-10529,6806,-3724,2063,-956,352,10,13,3,-13,-12,3,0,12,-5,2,-1],[-2821,-93,-28,17,-14,-1,-3,-12,2,-13,-8,4,-1],[6,-1]],(2 : ℤ) ^ 49 * pk2 240 117 [[1798701905445,11256890846,-5664151591,2165763811,-966611157,466728947,-246006053,120731858,-76092273,42117001,-23535758,11312213,-4374192,527623,-239182,92654,-38808,16501,-6962,2770,-966,10299,-5348,2673,-1250,543,-220,93,-40,17,-7,3,-1],[55122615,-781130,985117,-327171,136368,-62525,32512,-14311,10144,-5277,2807,-1069,174,321,-113,65,-45,0,-4,4,13,-5,2,-1],[-6352,-670,117,-47,16,-17,5,-19,4,-17,-9,4,-1],[6,-1]],599733769076149,1036323666111036,830392686950003⟩,⟨⟨-4096,-736,-145⟩,⟨-2133,-1075,-155⟩,⟨-3817,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC2_40 : List SF := [
⟨pk2 240 117 [[4784309847,24560583,-12430036,4871029,-2207318,1075404,-568851,282276,-176254,98095,-55107,26988,-10908,1916,-860,354,-155,70,-32,14,-6],[118490,-3739,3086,-1092,473,-223,117,-54,36,-19,11,-5,1,0,0,0,-1],[-18,-2]],⟨⟨-4096,-736,-145⟩,⟨-2133,-1075,-155⟩,⟨-3817,-4096,4096⟩⟩,320185630875657,547407564544507,438887509347584,20⟩,
⟨pk2 240 117 [[3914436772,20363639,-10327280,4067523,-1848767,902231,-477542,237440,-147991,82446,-46358,22780,-9278,1714,-767,317,-141,63,-28,13,-5],[98057,-3450,2723,-969,421,-199,104,-49,32,-18,9,-4,2,1],[-16,-1]],⟨⟨-4096,-736,-145⟩,⟨-2133,-1075,-155⟩,⟨-3817,-4096,4096⟩⟩,438723056607579,750065889185206,601370114833901,19⟩]
set_option maxRecDepth 100000 in
def stC2_41 : St := fsC2_41.out
def runC2_0 : runF fd cfgC2 dtC2_0 fsC2_0 fsC2_1 = true := by decide +kernel
def runC2_1 : runF fd cfgC2 dtC2_1 fsC2_1 fsC2_2 = true := by decide +kernel
def runC2_2 : runF fd cfgC2 dtC2_2 fsC2_2 fsC2_3 = true := by decide +kernel
def runC2_3 : runF fd cfgC2 dtC2_3 fsC2_3 fsC2_4 = true := by decide +kernel
def runC2_4 : runF fd cfgC2 dtC2_4 fsC2_4 fsC2_5 = true := by decide +kernel
def runC2_5 : runF fd cfgC2 dtC2_5 fsC2_5 fsC2_6 = true := by decide +kernel
def runC2_6 : runF fd cfgC2 dtC2_6 fsC2_6 fsC2_7 = true := by decide +kernel
def runC2_7 : runF fd cfgC2 dtC2_7 fsC2_7 fsC2_8 = true := by decide +kernel
def runC2_8 : runF fd cfgC2 dtC2_8 fsC2_8 fsC2_9 = true := by decide +kernel
def runC2_9 : runF fd cfgC2 dtC2_9 fsC2_9 fsC2_10 = true := by decide +kernel
def runC2_10 : runF fd cfgC2 dtC2_10 fsC2_10 fsC2_11 = true := by decide +kernel
def runC2_11 : runF fd cfgC2 dtC2_11 fsC2_11 fsC2_12 = true := by decide +kernel
def runC2_12 : runF fd cfgC2 dtC2_12 fsC2_12 fsC2_13 = true := by decide +kernel
def runC2_13 : runF fd cfgC2 dtC2_13 fsC2_13 fsC2_14 = true := by decide +kernel
def runC2_14 : runF fd cfgC2 dtC2_14 fsC2_14 fsC2_15 = true := by decide +kernel
def runC2_15 : runF fd cfgC2 dtC2_15 fsC2_15 fsC2_16 = true := by decide +kernel
def runC2_16 : runF fd cfgC2 dtC2_16 fsC2_16 fsC2_17 = true := by decide +kernel
def runC2_17 : runF fd cfgC2 dtC2_17 fsC2_17 fsC2_18 = true := by decide +kernel
def runC2_18 : runF fd cfgC2 dtC2_18 fsC2_18 fsC2_19 = true := by decide +kernel
def runC2_19 : runF fd cfgC2 dtC2_19 fsC2_19 fsC2_20 = true := by decide +kernel
def runC2_20 : runF fd cfgC2 dtC2_20 fsC2_20 fsC2_21 = true := by decide +kernel
def runC2_21 : runF fd cfgC2 dtC2_21 fsC2_21 fsC2_22 = true := by decide +kernel
def runC2_22 : runF fd cfgC2 dtC2_22 fsC2_22 fsC2_23 = true := by decide +kernel
def runC2_23 : runF fd cfgC2 dtC2_23 fsC2_23 fsC2_24 = true := by decide +kernel
def runC2_24 : runF fd cfgC2 dtC2_24 fsC2_24 fsC2_25 = true := by decide +kernel
def runC2_25 : runF fd cfgC2 dtC2_25 fsC2_25 fsC2_26 = true := by decide +kernel
def runC2_26 : runF fd cfgC2 dtC2_26 fsC2_26 fsC2_27 = true := by decide +kernel
def runC2_27 : runF fd cfgC2 dtC2_27 fsC2_27 fsC2_28 = true := by decide +kernel
def runC2_28 : runF fd cfgC2 dtC2_28 fsC2_28 fsC2_29 = true := by decide +kernel
def runC2_29 : runF fd cfgC2 dtC2_29 fsC2_29 fsC2_30 = true := by decide +kernel
def runC2_30 : runF fd cfgC2 dtC2_30 fsC2_30 fsC2_31 = true := by decide +kernel
def runC2_31 : runF fd cfgC2 dtC2_31 fsC2_31 fsC2_32 = true := by decide +kernel
def runC2_32 : runF fd cfgC2 dtC2_32 fsC2_32 fsC2_33 = true := by decide +kernel
def runC2_33 : runF fd cfgC2 dtC2_33 fsC2_33 fsC2_34 = true := by decide +kernel
def runC2_34 : runF fd cfgC2 dtC2_34 fsC2_34 fsC2_35 = true := by decide +kernel
def runC2_35 : runF fd cfgC2 dtC2_35 fsC2_35 fsC2_36 = true := by decide +kernel
def runC2_36 : runF fd cfgC2 dtC2_36 fsC2_36 fsC2_37 = true := by decide +kernel
def runC2_37 : runF fd cfgC2 dtC2_37 fsC2_37 fsC2_38 = true := by decide +kernel
def runC2_38 : runF fd cfgC2 dtC2_38 fsC2_38 fsC2_39 = true := by decide +kernel
def runC2_39 : runF fd cfgC2 dtC2_39 fsC2_39 fsC2_40 = true := by decide +kernel
def runC2_40 : runF fd cfgC2 dtC2_40 fsC2_40 fsC2_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
def kC2 : cfgOk cfgC2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def iC2 : iniOk fd cfgC2 bxC2 stC2_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goC2 : Goes fd cfgC2 stC2_0 stC2_41 :=
  GoesF.goes (((((((((((((((((((((((((((((((((((((((((goesF_of kC2 (by simp [dtC2_0]) runC2_0).trans
    (goesF_of kC2 (by simp [dtC2_1]) runC2_1)).trans
    (goesF_of kC2 (by simp [dtC2_2]) runC2_2)).trans
    (goesF_of kC2 (by simp [dtC2_3]) runC2_3)).trans
    (goesF_of kC2 (by simp [dtC2_4]) runC2_4)).trans
    (goesF_of kC2 (by simp [dtC2_5]) runC2_5)).trans
    (goesF_of kC2 (by simp [dtC2_6]) runC2_6)).trans
    (goesF_of kC2 (by simp [dtC2_7]) runC2_7)).trans
    (goesF_of kC2 (by simp [dtC2_8]) runC2_8)).trans
    (goesF_of kC2 (by simp [dtC2_9]) runC2_9)).trans
    (goesF_of kC2 (by simp [dtC2_10]) runC2_10)).trans
    (goesF_of kC2 (by simp [dtC2_11]) runC2_11)).trans
    (goesF_of kC2 (by simp [dtC2_12]) runC2_12)).trans
    (goesF_of kC2 (by simp [dtC2_13]) runC2_13)).trans
    (goesF_of kC2 (by simp [dtC2_14]) runC2_14)).trans
    (goesF_of kC2 (by simp [dtC2_15]) runC2_15)).trans
    (goesF_of kC2 (by simp [dtC2_16]) runC2_16)).trans
    (goesF_of kC2 (by simp [dtC2_17]) runC2_17)).trans
    (goesF_of kC2 (by simp [dtC2_18]) runC2_18)).trans
    (goesF_of kC2 (by simp [dtC2_19]) runC2_19)).trans
    (goesF_of kC2 (by simp [dtC2_20]) runC2_20)).trans
    (goesF_of kC2 (by simp [dtC2_21]) runC2_21)).trans
    (goesF_of kC2 (by simp [dtC2_22]) runC2_22)).trans
    (goesF_of kC2 (by simp [dtC2_23]) runC2_23)).trans
    (goesF_of kC2 (by simp [dtC2_24]) runC2_24)).trans
    (goesF_of kC2 (by simp [dtC2_25]) runC2_25)).trans
    (goesF_of kC2 (by simp [dtC2_26]) runC2_26)).trans
    (goesF_of kC2 (by simp [dtC2_27]) runC2_27)).trans
    (goesF_of kC2 (by simp [dtC2_28]) runC2_28)).trans
    (goesF_of kC2 (by simp [dtC2_29]) runC2_29)).trans
    (goesF_of kC2 (by simp [dtC2_30]) runC2_30)).trans
    (goesF_of kC2 (by simp [dtC2_31]) runC2_31)).trans
    (goesF_of kC2 (by simp [dtC2_32]) runC2_32)).trans
    (goesF_of kC2 (by simp [dtC2_33]) runC2_33)).trans
    (goesF_of kC2 (by simp [dtC2_34]) runC2_34)).trans
    (goesF_of kC2 (by simp [dtC2_35]) runC2_35)).trans
    (goesF_of kC2 (by simp [dtC2_36]) runC2_36)).trans
    (goesF_of kC2 (by simp [dtC2_37]) runC2_37)).trans
    (goesF_of kC2 (by simp [dtC2_38]) runC2_38)).trans
    (goesF_of kC2 (by simp [dtC2_39]) runC2_39)).trans
    (goesF_of kC2 (by simp [dtC2_40]) runC2_40))
set_option maxRecDepth 100000 in
theorem okC2 : RunOk fd cfgC2 bxC2 stC2_0 stC2_41 := ⟨kC2, iC2, by decide +kernel, goC2⟩
set_option maxRecDepth 100000 in
def cfgC3 : Cfg := ⟨240,61,12,216,90,34,30,20,4,20,3⟩
set_option maxRecDepth 100000 in
def bxC3 : Bx := ⟨690471422952009194528571392,2102538224675100481814528,61897001964268639223808⟩
set_option maxRecDepth 100000 in
def stC3_0 : St := ⟨pk2 240 61 [[1237940039285380274899124224]],pk2 240 61 [[690471422952009194528571392,2102538224675100481814528]],pk2 240 61 [[1008730201554659586305936503,7625346165516170251865189,118120361014871901194767,-7083196399467340952063,-5540797032185120062870,-4337232364273381753982,-1960194478457560464645],[61897001964268639223808]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsC3_0 : Sf := ⟨stC3_0, idF⟩
set_option maxRecDepth 100000 in
def fsC3_1 : Sf := ⟨⟨(2 : ℤ) ^ 13 * pk2 240 61 [[219915151038079778806048,-545040457165338335068,2019165542262733654,-51715857314801711,-11908184738538415,31418247418089791,-70613752312535069,226694676496998,3561004538485,-2985005586328,-1559694191067,-450756203102,7471071090,-23258916,-10480615,-3041880,-430195,120126,-641,11,15],[708000959720799081,5881663159439530,-558344821419731,32070921454809,26374021027293,24206240079554,3390886392986,-16276441440,183263163,129250168,65363713,5344380,-978713,6981,-588,-345,-107,-11],[-121811381167829,612963763994,8347282295,-645746501,-535518959,-530865932,-5811240,46412,-11318,6157,3172,925,40],[1479236680,-14506786,441966,-22605,-17887,-16017,-2862,24],[42506,-238,-14,1,1,1]],(2 : ℤ) ^ 13 * pk2 240 61 [[147501871482273408350660,-274863744783485320308,-4393152827513007956,315434695348939113,262796283398422342,251155833418792493,17198494026630618,77549817682285,453613711324,-420593176893,-219933902941,-85552752059,9419620320,-5243314,-8496209,-2696419,-474614,72705,548,-14,1],[-2291832593566929716,15412782960684501,-125482561183101,4633072917277,3809282287129,3511082613742,442211126160,-7779655964,95635054,110832936,56190765,6701763,-646184,3453,149,-3,-23,-6],[-17267267322814,82709313635,9115469230,-559864966,-463435050,-451317961,-16802332,202084,-7296,-401,-178,223,22],[1308742513,-10932803,44692,1083,786,1314,-843,7],[7,104,-9]],(2 : ℤ) ^ 13 * pk2 240 61 [[199199962707023261891769,712966809195870332527,4898031207594920001,-298866499448819929,-195726731906877796,-96193914736561096,-163895060340622113,-7709595262878,-1516407342738,1516514666576,795746306504,189082140325,3071324834,2043775,-2105114,-617161,-114118,24998,269,-11,-2],[3015029619218369685,10087077988249740,248817551675587,-15136193072693,-13283947771837,-12302986065669,-1575611255217,-1993530706,22025685,25110178,12707611,1545306,-221262,398,193,56,4,-2],[60490657874625,-120734300774,2458748388,-119036668,-104810203,-102406726,-3129158,78467,-2235,-1268,-634,-18,7],[291107936,-1461486,-62742,4095,3436,3443,-32,-1],[-6948,67,-1]],847,623,746⟩,⟨⟨-4023,-3975,1755⟩,⟨-3452,4096,1958⟩,⟨-4096,1848,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_0 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[141876,-1828,-33,1,1,1],[-11]],⟨⟨-4023,-3975,1755⟩,⟨-3452,4096,1958⟩,⟨-4096,1848,-4096⟩⟩,24,20,24,112⟩,
⟨2 ^ 16 * pk2 240 61 [[126319,965,10],[3]],⟨⟨-4023,-3975,1755⟩,⟨-3452,4096,1958⟩,⟨-4096,1848,-4096⟩⟩,168,121,145,51⟩,
⟨2 ^ 16 * pk2 240 61 [[114029,804,4]],⟨⟨-4023,-3975,1755⟩,⟨-3452,4096,1958⟩,⟨-4096,1848,-4096⟩⟩,380,275,328,48⟩]
set_option maxRecDepth 100000 in
def fsC3_2 : Sf := ⟨⟨(2 : ℤ) ^ 15 * pk2 240 61 [[63883151132829950375722,-113154044186729407558,4808185199360794614,-257585712028126667,-193333517701539061,-153157719557182808,-66997380010929630,340658006095072,18558721643964,-2874212410189,-1560457550144,-693458244350,-275986957694,2230217785,-46948619,14435345,5790310,1904630,373132,-4164,-62],[2183269940455257688,-4099348734327518,-377743575177235,26821581955147,22945551232283,12078103537756,11183997542281,-79265946310,2847944221,-391797153,-203942295,-90441901,-28643292,260449,6516,-2285,-966,-332,-99,1],[-101643641866739,768716491830,-35489990912,2035788693,1610951793,1014224772,692326375,-5079947,-149443,26182,14039,5795,2774,-39,1],[-5267632689,32313690,950767,-84362,-64925,-31887,-33036,493,-24,3,2,1],[140616,-2359,138,-8,-6,-3,-3]],(2 : ℤ) ^ 15 * pk2 240 61 [[51953822865456919328805,-158432237419543420357,703219064395140813,-5387442933610871,660672073653882,-22182971732067318,12140523747249091,-387341431061670,19639795887238,-2646427767487,-1422676068215,-636485947967,-239367041557,1803880648,-1826972,896141,243402,21090,-97129,2362,-89],[194413170199697614,7638417344192172,-411757110610578,25235075256592,21319929694351,11673256809882,10116666320727,-67476763524,515018176,-54799367,-26761109,-14852205,1323374,-121503,9255,-2667,-1112,-380,-99,1],[-96415410925392,663671112847,-9634413889,336711770,297079322,274587530,79840117,2221702,-229772,32474,17328,7376,3046,-33],[-1212527682,-13708078,1634238,-107622,-84377,-45995,-40182,440,-8,1,1],[191733,-2200,53,-2,-2,-1,-1]],(2 : ℤ) ^ 15 * pk2 240 61 [[73078349570620748673030,146225887074185290922,-868512035418269218,60481999291264820,72255542812956763,4875206226170354,52070337044265703,-545663402434019,2787446849836,-259885880870,-146224577136,-76423969032,-18826250371,-331387172,22165006,-5768603,-2501296,-877744,-251611,2001,-8],[-333535132113308910,9182462716360311,-57834202282770,2211603893373,2432263313258,1438291141672,1089876865553,12499236434,-968105156,129469808,73210057,30312551,14399163,-113861,1445,-450,-187,-63,-11],[-11191579627765,-105776346714,9164556113,-597332268,-507843419,-248534094,-256529035,2217184,-45748,6056,3360,1522,458,2],[1444763808,-14551345,384894,-19881,-17833,-11338,-7597,-15,4],[43470,47,-19,1,1,1]],15834,19491,10264⟩,⟨⟨-3345,-4096,1455⟩,⟨-3380,589,3195⟩,⟨-4096,1069,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_1 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[104144,646,-1],[-2]],⟨⟨-4023,-3975,1755⟩,⟨-3452,4096,1958⟩,⟨-4096,1848,-4096⟩⟩,851,627,750,47⟩,
⟨2 ^ 16 * pk2 240 61 [[96472,450,-5],[-4]],⟨⟨-4028,-4025,1754⟩,⟨-3387,4096,1859⟩,⟨-4096,1877,-4096⟩⟩,1966,1346,1621,43⟩,
⟨2 ^ 16 * pk2 240 61 [[90836,164,-6,1,1,0,1],[-3]],⟨⟨-3345,-4096,1455⟩,⟨-3380,589,3195⟩,⟨-4096,1069,-4096⟩⟩,5807,7127,3739,63⟩]
set_option maxRecDepth 100000 in
def fsC3_3 : Sf := ⟨⟨(2 : ℤ) ^ 19 * pk2 240 61 [[3603970993363750629301,6145363675637547018,251017514692556681,-11925604416611057,-11316202953715250,-7731548589622930,-3335328555342206,-106016900849171,-39155597893,-19274869989,-4937326777,-4046725708,-885382383,176275359,-2471908,1874480,823440,251234,40434,427,-3],[116831777425823614,73621393548762,73744278362641,3132939124,-16284852787,72494637403,48697688606,-3682576364,132070631,-48046262,-32866731,-14935547,-3649394,-75375,-2194,677,320,99,17,1],[-236225290384,-38714456917,-2290471925,102682613,247543398,215121056,104419996,3420613,101534,-7163,-6413,-2905,-730,-29,-1],[-933114564,-46115722,-1238795,-7644,32293,27892,13574,661,20],[-90321,-5592,-175,-3,2,2,1]],(2 : ℤ) ^ 19 * pk2 240 61 [[3448957348702112338212,-7900824558152939158,269904377597292890,-11825952694593494,-10663534795688922,-7919809851971934,-3527773378986278,-57862731071169,-766791871021,104518133059,65423229870,25683410312,5973052326,262782713,-700864,603646,261002,83956,13044,-224,-4],[115222091603732269,382720488014118,65089308844288,-1176737850659,-1177614326367,-858864619500,-377787691908,-7105285503,-246775037,-12388510,-9543681,-4754154,-1201309,-13216,-783,516,246,77,13],[6254082999939,38812236857,705556368,78952670,60364565,62074750,32338786,1360336,44830,-5342,-4769,-2228,-569,-22,-1],[-245321130,-21664706,-718220,-4337,22788,20665,10312,562,18,-1,-1],[-64975,-4935,-176,-3,2,2,1]],(2 : ℤ) ^ 19 * pk2 240 61 [[6019027131373091123186,3943987339730049828,568008011749339774,-21157156765849292,-22081952213545863,-19536790897881584,-9308176476666777,12791252807774,-1231499742816,154859196094,97010329310,42180239648,9966813784,151020541,2214420,-808209,-362942,-108853,-17822,-374,-1],[260836004236388312,4825501195008002,16444618706575,-938567787123,-1544643529764,-1276011059569,-598459249758,-10868407272,-364990760,20170329,14842134,6564192,1593465,40552,646,39,21,7,1],[8657147343759,230797407631,4166322307,42422559,-115988692,-96981952,-46283680,-1505670,-23688,-599,-333,-189,-54,-3],[428188289,19138962,221921,2438,1100,1422,830,83,4],[-3625,-719,-46,-1,1,1]],271004,376142,141598⟩,⟨⟨-2521,-4096,-102⟩,⟨-2859,-828,4028⟩,⟨-4096,642,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_2 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[87042,-153,7,-1,-1,0,-1],[4]],⟨⟨-2481,-4096,-30⟩,⟨-3035,-866,4096⟩,⟨-4096,639,-3687⟩⟩,23460,33828,12470,61⟩,
⟨2 ^ 16 * pk2 240 61 [[85140,-4,35,-1,-1,-1],[18]],⟨⟨-2453,-4096,80⟩,⟨-2989,-849,4096⟩,⟨-4096,676,-3795⟩⟩,62910,89376,32875,43⟩,
⟨2 ^ 16 * pk2 240 61 [[84992,746,52,-1,-2,-2,-1],[20,1]],⟨⟨-2521,-4096,-102⟩,⟨-2859,-828,4028⟩,⟨-4096,642,-4096⟩⟩,129990,180379,67322,46⟩]
set_option maxRecDepth 100000 in
def fsC3_4 : Sf := ⟨⟨(2 : ℤ) ^ 21 * pk2 240 61 [[723349974682169920771,3741105080135909509,63903523671660503,495427132445971,-998733176190192,-967415596461976,-638197479962610,-27865563166876,-57310678459,-34633513332,-17674216209,-7954666213,-1945347814,-41174514,-2117524,524391,254998,76606,12647,389,8],[13248230770845132,584694229448279,23557678252973,948864927333,290880621632,218488009707,110984889537,1608866223,133234507,-14622569,-10533529,-4609205,-1123228,-37330,-909,27,21,7,1],[-1578133152498,7802154730,-705346368,85900601,87125860,68160435,32517352,1080042,26429,-187,-371,-180,-52,-2],[-312415593,-9393208,-175961,1801,1913,1405,833,25,-3,1,1],[-4992,-75,27,1,-1,-1]],(2 : ℤ) ^ 21 * pk2 240 61 [[697176979838498298592,-1755884354428418719,-7761119912165517,-1421353904092278,78300857178316,-111165377120985,-346972678703317,-19477977701037,31241974436,-25075382943,-14186378698,-5311737924,-949999073,-11403311,-2136237,553378,262656,75991,11866,340,7],[2004476562721801,-37205608465792,10392657554679,316301957749,276611241074,203133213176,75838135480,1417174068,137639638,-14222437,-11332190,-4846092,-1124859,-37468,-1136,122,66,20,3],[-1390612393916,-34985868089,-1455556467,51272451,95172481,75298243,34291112,1245272,41728,-1241,-1362,-600,-148,-6],[-341393377,-12550204,-392404,-1952,7365,5891,2824,115,1],[-19979,-822,-3,0,-1]],(2 : ℤ) ^ 21 * pk2 240 61 [[1766812799930052903343,2999763507843109880,225351693394203571,-5223872476420606,-7203548610747721,-5545793203246296,-2291201927587533,-9026591078776,-443822175707,21531424310,17570373714,8346212350,2140025406,43381979,-362965,150444,73868,20100,2998,157,5],[77788005602689307,811741859581548,5537971912042,-313351007936,-255927874988,-210991862218,-116679461057,-2507298029,-10297330,-3196952,-3558685,-1456588,-312641,-17980,-968,158,83,24,4],[1511227002113,8729650730,-93301703,-3339308,31212568,25593069,10410259,664932,40517,-1430,-1853,-786,-180,-8],[-110105254,-8030986,-471242,-9555,10303,8508,3729,201,8],[-27942,-1744,-67,-1,1,1]],1269519,1736452,706619⟩,⟨⟨-2516,-4096,-64⟩,⟨-2798,-882,3915⟩,⟨-4096,722,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_3 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[86308,1222,46,-1,-1,-1],[10]],⟨⟨-2516,-4096,-64⟩,⟨-2798,-882,3915⟩,⟨-4096,722,-4096⟩⟩,277250,379205,153162,34⟩,
⟨2 ^ 16 * pk2 240 61 [[89079,1335,39,1,-1],[4]],⟨⟨-2516,-4096,-64⟩,⟨-2798,-882,3915⟩,⟨-4096,722,-4096⟩⟩,473605,647765,261637,32⟩,
⟨2 ^ 16 * pk2 240 61 [[93529,1375,45,2],[2]],⟨⟨-2516,-4096,-64⟩,⟨-2798,-882,3915⟩,⟨-4096,722,-4096⟩⟩,783936,1072213,433077,30⟩]
set_option maxRecDepth 100000 in
def fsC3_5 : Sf := ⟨⟨(2 : ℤ) ^ 24 * pk2 240 61 [[87091395368279345918,1251539327444861102,19624742480663439,-56723439919821,-349487009336066,-287352633137967,-112362423820393,-1657542469174,38442920848,-5250213066,-3868879733,-1798944192,-459707167,-15280969,-436554,63016,30832,8941,1358,37,1],[3895101650259714,83925719726615,-577266970671,38818013836,60895860501,47219058506,25650858792,865624502,32476448,-1466798,-1318014,-570592,-130560,-4015,-51,-3,-2,-1],[-330859582117,-11376293600,-512928110,-1438885,10853381,8777999,4022502,136597,2064,31,25,15,5,1],[-39710620,-1478361,-26182,-178,-98,-89,-72,-8,-1],[290,44,5]],(2 : ℤ) ^ 24 * pk2 240 61 [[61668464928759871296,604068802897036293,9448242741981994,868645507073,-175317658423204,-130420995606783,-82687914325799,-1746665642929,12054176484,-3218477307,-2300844764,-1022027829,-227219534,-8655588,-310225,50772,25131,7265,1111,38,1],[1875865060061364,73998110052686,-57659323755,26646948065,37841864050,30434966426,14253051812,488860060,23441895,-1170251,-1086644,-468552,-106438,-3839,-83,2,1],[-208641013279,-6524839082,-371411969,-1787804,8954603,7340585,3293677,126993,3032,8,-26,-10,-1],[-32902920,-1360500,-34639,-545,157,127,47],[-421,-16,3]],(2 : ℤ) ^ 24 * pk2 240 61 [[231312836395095279771,377853096569745565,20543594152046567,-606354686152898,-692660709274458,-545387343198789,-250442799852252,-2344587780767,-30514585321,1507647472,951520404,409309420,83136990,-1436752,-129340,37204,16920,4667,682,22],[7675571889719889,88522375440187,1131195241627,-6440221281,-16109898659,-12251997248,-5842034185,28329599,11660420,-988347,-772393,-320609,-67761,-2244,-61,9,4,1],[87245804077,848915176,-201964230,1022355,6534405,5427725,2235158,73261,2596,-107,-98,-40,-8],[-24313065,-776268,-31249,-200,561,467,185,6],[-1556,-54]],7935768,10037230,4659110⟩,⟨⟨-1906,-4096,71⟩,⟨-2396,-868,3417⟩,⟨-4096,1042,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_4 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[99915,1324,59,3,1]],⟨⟨-2516,-4096,-64⟩,⟨-2798,-882,3915⟩,⟨-4096,722,-4096⟩⟩,1269523,1736456,706623,32⟩,
⟨2 ^ 16 * pk2 240 61 [[107936,411,28,3],[-5]],⟨⟨-1906,-4096,71⟩,⟨-2396,-868,3417⟩,⟨-4096,1042,-4096⟩⟩,2485835,3141975,1444875,33⟩,
⟨2 ^ 16 * pk2 240 61 [[117077,-5461,-208,-7,2,2,1],[-24,-1]],⟨⟨-1906,-4096,71⟩,⟨-2396,-868,3417⟩,⟨-4096,1042,-4096⟩⟩,4179977,5283287,2429585,40⟩]
set_option maxRecDepth 100000 in
def fsC3_6 : Sf := ⟨⟨(2 : ℤ) ^ 27 * pk2 240 61 [[15007053934085212011,-67616331846075401,-1325787703699156,-35596159402797,17467368462936,-787284658348,2669361160265,24324776625,-9525554784,-3095026298,-1222692099,-506926698,-106599708,3071538,41468,-5525,-2507,-708,-125,0,1],[-117687338924715,55298379642,180077516522,51696875096,20531287923,16341617967,7074126048,-190382217,-2983473,166894,123150,47004,12380,3,-22,-6,-2,-1],[-116942737792,2938626722,49029599,-298378,-1305832,-780385,-406889,-480,429,112,44,19,3],[4463920,4593,-2796,-627,-244,-204,-86,4],[740,-33]],(2 : ℤ) ^ 27 * pk2 240 61 [[7692702325081686790,63176764830828747,1244393253219246,21666058781604,-8141073565956,-12014983961127,-4826073621150,-339447743302,-12460561849,-1608028365,-535555384,-221690493,-44439142,1882677,41469,-2070,-1195,-337,-60,1],[121161120932455,10736612586576,327535698931,30492151635,8735855085,7142032630,2987769268,-114884594,-2715971,48515,61253,23165,6183,-57,-10,-4,-1],[-49895901620,1747464316,42743677,380040,-678675,-396664,-210551,1661,153,65,27,12,2],[2384773,-18842,-642,-339,-149,-126,-53,2],[453,-18]],(2 : ℤ) ^ 27 * pk2 240 61 [[28626479057601643163,120808227556939219,343660080142882,-135571282917469,-91683911921641,-70651448044511,-32118517904081,-178895062350,4038680541,-222362334,-154634146,-68279314,-13486008,645573,5512,110,106,41,4,1],[1001028202483738,5798785417567,-139194373641,1226786911,2382004953,2235805728,930833382,-38641564,-276941,8310,239,-1607,-69,-70,-4,-1,-1],[-15819041397,578922975,3677684,-133952,-80916,9153,-7087,2270,58,27,11,5,1],[178308,-25429,-253,-152,-60,-49,-21,1],[178,-7]],47149719,63228104,27712601⟩,⟨⟨-2356,-4096,44⟩,⟨-2350,-961,3736⟩,⟨-4096,1065,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_5 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[104780,-11999,-143,1,3,3,1],[-39]],⟨⟨-2356,-4096,44⟩,⟨-2350,-961,3736⟩,⟨-4096,1065,-4096⟩⟩,8356775,11190304,4857919,39⟩,
⟨2 ^ 16 * pk2 240 61 [[91022,-3270,-154,-7,1,1],[-10,-1]],⟨⟨-2356,-4096,44⟩,⟨-2350,-961,3736⟩,⟨-4096,1065,-4096⟩⟩,15444594,20681387,8978177,35⟩,
⟨2 ^ 16 * pk2 240 61 [[76680,1350,78,4,0,-1],[4,1]],⟨⟨-2356,-4096,44⟩,⟨-2350,-961,3736⟩,⟨-4096,1065,-4096⟩⟩,26801343,35888863,15580029,35⟩]
set_option maxRecDepth 100000 in
def fsC3_7 : Sf := ⟨⟨(2 : ℤ) ^ 29 * pk2 240 61 [[5893034099166440700,-18647548993220630,-191599306246653,-2770430022699,-6343444784600,3870447777952,3809148857360,223866782176,2767538529,-1548301063,-752440848,-306493938,-65522983,1276939,14630,-3286,-1783,-654,-123,-4,1],[-12432444226417,-8070044623574,-160543878859,20555623471,12782426165,9970722491,4421064669,-70831887,-1070853,51316,51764,31318,9132,413,-8,-5,-2,-1],[-72266436688,940440329,15599592,106209,-189931,-328798,-200120,-14828,21,88,39,16,3],[1115954,168908,1228,-432,-229,-177,-77,3],[655,-18]],(2 : ℤ) ^ 29 * pk2 240 61 [[2821333894060984929,7178983581022917,72359042455803,275949539895,-3571628252753,1713892426884,1785200619218,75366029112,1160486999,-903161885,-441120540,-176498982,-37266492,716120,9613,-2649,-1379,-496,-91,-2],[-3875785659851,-3017589723020,-80379120603,11788885860,7608560323,5827238784,2561753187,-38584353,-728788,47161,41192,24274,6892,253,-6,-4,-1,-1],[-42332971314,488184245,10651704,-23246,-165366,-264616,-156319,-9228,-10,69,31,13,2],[951381,105432,1242,-329,-185,-141,-61,2],[520,-13]],(2 : ℤ) ^ 29 * pk2 240 61 [[7312533911135688638,33952144687361820,250219983949842,-24529796673183,-21553514123313,-15790794146592,-6932649396927,-25597512364,1009621271,-323886585,-163964994,-65342158,-13907378,186124,2644,-400,-260,-109,-21],[228042761596882,869975821962,-44704161360,4020057197,2865974524,2164633995,949613050,-10297631,-167248,1644,4982,4493,1450,59,-1,-1,-1],[-15738265049,136317613,2078871,40543,20993,-31724,-26365,-2084,-30,22,11,4,1],[62719,22706,672,-100,-62,-47,-21],[174,-3]],260956710,350258288,154641792⟩,⟨⟨-2356,-4096,44⟩,⟨-2350,-961,3736⟩,⟨-4096,1065,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_6 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[66553,1551,71,3],[3]],⟨⟨-2356,-4096,44⟩,⟨-2350,-961,3736⟩,⟨-4096,1065,-4096⟩⟩,47149737,63228126,27712613,36⟩,
⟨2 ^ 16 * pk2 240 61 [[58080,1144,39,2,-1],[2]],⟨⟨-2356,-4096,44⟩,⟨-2350,-961,3736⟩,⟨-4096,1065,-4096⟩⟩,83118693,111462746,48853640,36⟩,
⟨2 ^ 16 * pk2 240 61 [[49943,789,21],[1]],⟨⟨-2356,-4096,44⟩,⟨-2350,-961,3736⟩,⟨-4096,1065,-4096⟩⟩,146527159,196493939,86122447,36⟩]
set_option maxRecDepth 100000 in
def fsC3_8 : Sf := ⟨⟨(2 : ℤ) ^ 32 * pk2 240 61 [[1166026188463606410,-2679392857789752,-19311450318282,1838347291596,-2100954551757,779177541299,919387045427,70703327930,1035306731,-377492176,-187608807,-77698294,-16829666,295005,4384,-391,-272,-118,-25,-1],[551893793102,-2389486433842,-49365607957,4999887557,3114539789,2487245837,1115096893,-15928802,-281535,-179,5344,4729,1636,128,-2,-1,-1],[-17896224523,203822493,3926287,95894,15512,-32166,-27773,-4404,12,19,8,4,1],[34695,49256,168,-102,-46,-38,-17,1],[139,-4]],(2 : ℤ) ^ 32 * pk2 240 61 [[614746647234725903,557023784731298,4843221112831,2015422113294,-1021617638772,924413120461,819148176628,47914291858,875449318,-279846467,-143080718,-57789221,-12250648,233507,4699,-856,-483,-184,-36,-1],[-5030008753949,-1602465014324,-39898422085,3547042824,2410534677,1887505409,836918189,-11769250,-321049,12034,13022,8496,2577,142,-2,-2,-1],[-13613807042,134351981,4496397,30601,-33659,-82973,-53485,-4907,-18,26,12,5,1],[256688,54055,640,-127,-68,-53,-23,1],[196,-5]],(2 : ℤ) ^ 32 * pk2 240 61 [[981337778612873189,4797533284460259,42395606880209,-2075900362862,-2661556458964,-1637803331351,-639012672137,7388567742,389489849,-88955675,-47746283,-19229510,-4134466,41370,1015,-227,-128,-49,-10],[25205264776296,-210997069750,-15781315815,1030746786,817100483,628888596,278660596,-1867355,-65509,3297,3355,2257,687,36],[-4523894151,17458129,813908,-7,-6754,-21560,-14140,-1185,-17,7,4,1],[67385,12479,297,-32,-20,-16,-7],[57,-1]],1311194452,2271115440,762421825⟩,⟨⟨-2346,-4096,73⟩,⟨-2359,-964,3779⟩,⟨-4096,1116,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_7 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[43876,562,13]],⟨⟨-2356,-4096,44⟩,⟨-2350,-961,3736⟩,⟨-4096,1065,-4096⟩⟩,260956792,415426955,154641842,34⟩,
⟨2 ^ 16 * pk2 240 61 [[38134,409,7],[1]],⟨⟨-2346,-4096,73⟩,⟨-2359,-964,3779⟩,⟨-4096,1116,-4096⟩⟩,452051982,752128019,266549532,33⟩,
⟨2 ^ 16 * pk2 240 61 [[33565,313,6,1],[-1]],⟨⟨-2346,-4096,73⟩,⟨-2359,-964,3779⟩,⟨-4096,1116,-4096⟩⟩,780147006,1355288232,448207447,32⟩]
set_option maxRecDepth 100000 in
def fsC3_9 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 240 61 [[419820447875820755,-1070021867072183,-8134047734441,-194638671969,-1107776503726,-78828317792,146392624671,21891452136,150201299,-118779241,-54678380,-24225563,-5568419,61804,-1022,490,247,80,14],[3231233689910,-760612902809,-10247374269,1752617201,885123836,744367898,344227560,-4408989,74490,-11598,-8957,-4501,-1161,-33,0,1],[-5380442523,75437788,-955637,42718,57709,60931,31355,1027,51,-9,-5,-1],[-271407,-9366,-734,30,27,18,7],[-65,1]],(2 : ℤ) ^ 34 * pk2 240 61 [[267791765012381326,18281677435715,-309349548043,480233132037,-756687506295,325416625215,362095646071,26772766787,400408118,-142034154,-70496761,-29250074,-6345372,109328,1938,-82,-80,-41,-9],[-2255364417600,-878539665366,-18855209109,1886050822,1168321200,933076146,418454333,-5967721,-124093,-1819,1129,1569,602,52,-1],[-6723528460,77313665,1816960,44232,13169,-9143,-9940,-1817,19,8,3,2],[6291,20665,-83,-49,-19,-17,-8],[62,-2]],(2 : ℤ) ^ 34 * pk2 240 61 [[275412320813928717,1386057272332893,13310410884603,-381396663462,-725040288176,-320987321495,-86844449777,6463955074,201994280,-42475259,-22781894,-9264086,-2004173,20254,645,-92,-58,-23,-5],[5141760910072,-191359398282,-8033819917,492275611,385021296,298508693,132716461,-932909,-40803,1085,1601,1100,342,20],[-2136892284,9258404,546513,6085,-4287,-11386,-7389,-662,-7,3,2,1],[41344,6990,124,-17,-9,-7,-3],[27,-1]],6821037991,11543740406,4899309737⟩,⟨⟨-2349,-4096,68⟩,⟨-2229,-1001,3757⟩,⟨-4096,1128,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_8 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[29650,250,4]],⟨⟨-2346,-4096,73⟩,⟨-2359,-964,3779⟩,⟨-4096,1116,-4096⟩⟩,1311194849,2271116125,789963267,33⟩,
⟨2 ^ 16 * pk2 240 61 [[26322,211,3]],⟨⟨-2349,-4096,68⟩,⟨-2229,-1001,3757⟩,⟨-4096,1128,-4096⟩⟩,2273911781,3860071017,1447403328,35⟩,
⟨2 ^ 16 * pk2 240 61 [[23579,187,3],[-1]],⟨⟨-2349,-4096,68⟩,⟨-2229,-1001,3757⟩,⟨-4096,1128,-4096⟩⟩,3945968381,6698464868,2821390812,34⟩]
set_option maxRecDepth 100000 in
def fsC3_10 : Sf := ⟨⟨(2 : ℤ) ^ 37 * pk2 240 61 [[60354320783075527,-288768479580131,-2069916960265,-197343534986,-161173946177,-121556315774,-56625066635,-648686498,-69657819,423175,912098,575087,48043,-9300,-664,266,117,36,7],[1734349014667,11423320284,2142876311,26386171,-12569840,-21381254,-6528113,331218,59360,-6844,-4770,-1929,-583,-29],[133561740,-896911,-977438,9067,43795,25067,14923,941,9,-6,-3,-1],[-120210,-9789,-180,28,16,13,6],[-47,1]],(2 : ℤ) ^ 37 * pk2 240 61 [[50426999083059710,-129531970983787,-1289657483498,-44578243428,107729784115,-13598031816,26052875866,3505973256,7188231,-21234968,-9656006,-3924277,-903455,11672,-182,125,56,17,3],[-93733935454,-116797388586,-1179921108,305147838,168871173,123411924,57329176,-810372,18710,-3322,-2299,-963,-261,-10],[-915459258,13935223,-306072,7410,20278,13570,7181,288,11,-2,-1],[-64822,-2757,-144,9,5,4,2],[-16]],(2 : ℤ) ^ 37 * pk2 240 61 [[39712618691912136,183520636932258,1765762399006,-44333327296,3136099053,-35105997603,-3656054246,1410334545,33351458,-8284293,-4210459,-1769331,-390625,3901,64,-15,-7,-2],[391811040374,-42537607466,-1386557564,102487717,71883921,56296227,25267833,-222181,-5073,353,268,104,36,2],[-406010978,3100310,81357,360,-2575,-1197,-843,-79],[5758,846,3,-2,-1,-1],[3]],32468000600,55321234977,26570095012⟩,⟨⟨-2344,-4096,7⟩,⟨-2269,-940,3777⟩,⟨-4096,1077,-4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_9 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[21275,168,3,0,1],[-1]],⟨⟨-2349,-4096,68⟩,⟨-2229,-1001,3757⟩,⟨-4096,1128,-4096⟩⟩,6821040041,11543743873,5336554299,33⟩,
⟨2 ^ 16 * pk2 240 61 [[19469,131,2],[-1]],⟨⟨-2344,-4096,7⟩,⟨-2269,-940,3777⟩,⟨-4096,1077,-4096⟩⟩,11467307148,19592235804,9289309831,33⟩,
⟨2 ^ 16 * pk2 240 61 [[18089,0,-1]],⟨⟨-2344,-4096,7⟩,⟨-2269,-940,3777⟩,⟨-4096,1077,-4096⟩⟩,19282466475,32944668279,15702609971,32⟩]
set_option maxRecDepth 100000 in
def fsC3_11 : Sf := ⟨⟨(2 : ℤ) ^ 39 * pk2 240 61 [[12346942590479032,-2100522254229,-60154536547,14778665207,661956007,-44234169620,-30459701269,-1255935742,-7170031,7802122,3763519,1560625,333650,-8218,-275,-17,1,2,1],[203104503563,-48850900298,2534161536,-90048330,-57481657,-48314225,-22364572,250495,-12257,854,294,51,-1,-2],[340141991,-9646392,15396,-322,-5101,-2638,-931,-9,4],[15977,1075,-53,2,1,1,1],[-4]],(2 : ℤ) ^ 39 * pk2 240 61 [[14947573900974582,-92745826481286,-575198148469,-55823208043,-40969797197,-25998668611,-10008050970,398790348,5537649,289606,107559,-53911,-36190,-4249,-234,15,15,6,1],[432507874069,3481241583,126977439,3349559,-321765,-826087,-819670,-247089,-7041,411,-55,-146,-52,-1],[3774641,571521,-127552,11156,-4029,-642,60,-106,7,-1,-1],[8136,2626,-136,6,3,2,1],[-9]],(2 : ℤ) ^ 39 * pk2 240 61 [[11481328090542590,17085490559870,116435935958,-43873241846,-32168685095,-10208363375,-1042381988,436314730,7528877,-2366975,-1188832,-506012,-113462,1093,6,3,1],[284906680799,18557468348,-619068150,28582799,19371906,15611736,7065738,-90786,664,-64,-35,-17,-4],[-111437349,1943658,-11127,819,230,223,103,-7],[-1047,112,-2]],159516580296,268386390847,125298530142⟩,⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_10 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[17028,-296,-6],[1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,34657265583,58510208054,27087312622,31⟩,
⟨2 ^ 16 * pk2 240 61 [[16347,-296,-7,-1,-1],[3]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,56469843635,95335342940,44135516248,34⟩,
⟨2 ^ 16 * pk2 240 61 [[15975,35,1],[1,1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,96462197095,162852525324,75392609456,31⟩]
set_option maxRecDepth 100000 in
def fsC3_12 : Sf := ⟨⟨(2 : ℤ) ^ 41 * pk2 240 61 [[1768877267708478,2909565556433,10417810321,-8516470875,6747674604,-5884024203,-5308906113,-361097900,-4762722,1638050,797376,356852,84214,-35,24,-6,-3,-1],[4390748841,12305960670,227939585,-21843965,-13081421,-10628144,-4899194,18835,-1875,80,78,55,17,1],[75594954,-655906,28035,182,-75,-440,-310,-33],[913,343,6,-1,-1],[2]],(2 : ℤ) ^ 41 * pk2 240 61 [[3501412964870566,-20993208338908,-113503103278,-13030971746,-4049921828,-8288913478,-4927608222,-137010536,-3568358,927789,508639,213605,47420,-238,-21,-2],[83365275539,4582296206,150150637,-10718657,-7939568,-6640364,-3065591,-1786,885,147,47,8,-1,-1],[45797838,296303,-6376,-1449,-720,-360,-102,21],[2409,-233,-1],[-1]],(2 : ℤ) ^ 41 * pk2 240 61 [[3263133111385092,5281003026382,58572108771,-5056667159,-8803764623,-3534994530,-809754623,94599860,1409067,-508165,-243464,-105269,-23950,219,-4,1],[73798447021,-3211939973,-67676190,6924672,4069992,3250940,1472739,-16964,228,-1,-8,-7,-2],[-23407158,317103,-2031,-114,-32,44,39,6],[-13,-53,-2]],459047944475,821216225991,498626623911⟩,⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_11 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[15901,166,3]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,159516628155,286426302413,166812966838,23⟩,
⟨2 ^ 16 * pk2 240 61 [[16152,178,4,1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,229146303354,411452581088,239921048074,22⟩,
⟨2 ^ 16 * pk2 240 61 [[16713,172,3],[-1,-1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,324026347570,581818144547,352331260696,21⟩]
set_option maxRecDepth 100000 in
def fsC3_13 : Sf := ⟨⟨(2 : ℤ) ^ 42 * pk2 240 61 [[395313398496687,1206651344756,5869118080,50972582,2493465581,-603949813,-883991172,-85028455,-1016654,343041,158175,70903,16819,-44,10],[-4017232163,2809382828,49338532,-4870077,-2743548,-2165353,-986773,9655,-586,-24,3,8,3],[15840342,-272527,7114,385,153,-10,-42,-12],[-272,125,1],[1]],(2 : ℤ) ^ 42 * pk2 240 61 [[1375292722321692,-11119334261567,-72451349588,-3928422343,294253516,-2995527101,-2106156472,-90343877,-1967171,527850,275009,119315,27523,-2,2,-1],[27627945235,2940836097,84562977,-6487155,-4483880,-3658859,-1684339,943,-222,39,25,12,3],[25887216,-26418,3516,-189,-172,-165,-83,-2],[735,16,2]],(2 : ℤ) ^ 42 * pk2 240 61 [[1805030672333212,2464620856171,29005318953,-3632547213,-4334315499,-2252241040,-755776910,28767245,166431,-168666,-73008,-31565,-7074,148,-2],[37569850659,-1038212481,-13790456,2586426,1254574,993613,445012,-10827,71,7,0,-2,-1],[-7325588,193226,-285,-96,-42,4,12,3],[64,-29,-1]],904268211119,1610443240895,1414855388722⟩,⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_12 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[17426,168,3]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,459048082193,821216472360,722313471636,15⟩,
⟨2 ^ 16 * pk2 240 61 [[18449,172,2],[-1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,581366061889,1040037863163,914781162896,14⟩,
⟨2 ^ 16 * pk2 240 61 [[19729,182,4]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,724772571310,1296585689734,1140431716056,13⟩]
set_option maxRecDepth 100000 in
def fsC3_14 : Sf := ⟨⟨(2 : ℤ) ^ 43 * pk2 240 61 [[81415282234579,527937676782,4411607995,479905945,-315356462,47058626,-77443926,-13598922,-113602,49546,21975,8788,1943,-47],[-798705551,436600798,6198380,-768464,-369906,-284727,-125092,3487,-22,-2],[2098256,-63913,189,55,-5,12,0,-2],[-67,15]],(2 : ℤ) ^ 43 * pk2 240 61 [[464111899738016,-5466670822114,-41451719264,-362083625,-2101926525,-727502130,-630228103,-32578285,-523732,209850,104662,43228,9860,-58,1],[10413993001,1060911178,25748940,-2692103,-1780164,-1355334,-618564,4186,-76,15,10,4,1],[9778446,-74473,1193,-18,-90,-53,-31,-2],[236,17,1]],(2 : ℤ) ^ 43 * pk2 240 61 [[965685208235936,646554403231,6963274744,-2220314294,-1394724713,-1294457984,-520904178,4743696,-167583,-38380,-12498,-4816,-950,89],[18375243610,-199459760,2987970,756199,218492,164427,69477,-5846,-9,0,-1],[-1290787,95759,278,-36,9,-2,3,1],[20,-10]],1367425444516,2422097171427,3121987314181⟩,⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_13 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[21349,197,3],[-1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,904268482404,1610443724033,1414855813184,12⟩,
⟨2 ^ 16 * pk2 240 61 [[23291,214,5,0,1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,1092372148667,1945444196452,2108611670027,8⟩,
⟨2 ^ 16 * pk2 240 61 [[25706,230,5],[-1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,1239042334689,2206654318419,2859661722798,5⟩]
set_option maxRecDepth 100000 in
def fsC3_15 : Sf := ⟨⟨(2 : ℤ) ^ 43 * pk2 240 61 [[36492444283626,546653053076,6291950303,178642028,-5465316,68085218,5283384,-3760065,-22315,9949,2936,1065,181,-31,-1],[-789448483,117590002,1344926,-203442,-53534,-39096,-15507,1914,42,-1,-1],[314731,-29773,-674,-2,7,9,3],[-40,2]],(2 : ℤ) ^ 43 * pk2 240 61 [[259465326640043,-3940592016164,-43995577502,-793470112,-905387505,-193476769,-263801678,-18165050,-153391,123860,57595,23640,5285,-77],[4407914009,594421388,10542766,-1748174,-991574,-754549,-341036,4981,0,7,4,1],[5522923,-81035,43,-20,-40,-19,-13,-1],[94,11]],(2 : ℤ) ^ 43 * pk2 240 61 [[989436031414637,-491804882261,-7724458608,-2355956673,-1686908533,-1314224380,-595246998,-2520057,-293419,4714,9318,4203,1106,78],[18674844397,42839795,8852413,204255,-149600,-119382,-59148,-4914,-37,1,1,1],[756719,77466,634,-17,-5,-8,-2],[39,-5]],1507035943033,2655087452637,3616589606890⟩,⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_14 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[28499,234,7,1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,1367425854749,2422097898062,3272523036026,3⟩,
⟨2 ^ 16 * pk2 240 61 [[31918,214,8],[-1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,1433580850030,2539277103396,3477475246293,1⟩,
⟨2 ^ 16 * pk2 240 61 [[35809,147,7]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,1456336538524,2579583863046,3532674325885,1⟩]
set_option maxRecDepth 100000 in
def fsC3_16 : Sf := ⟨⟨(2 : ℤ) ^ 44 * pk2 240 61 [[10316365076743,281375095503,5530493490,112405071,20352521,23342436,7628134,-458900,-1679,-63,-632,-312,-92,-11],[-259846563,14408295,77978,-20904,9094,8291,4368,610,23],[-48041,-8789,-350,-9,2,2,1],[-9]],(2 : ℤ) ^ 44 * pk2 240 61 [[56476361862020,-664329855156,-13167345414,-399900414,-109994266,18433216,-29052293,-4334445,-39441,25601,11623,4759,1052,-18],[730721694,130314379,2301850,-375392,-202436,-153465,-69180,1081,8,1],[1134485,-16603,-98,-8,-5,-2,-2],[14,2]],(2 : ℤ) ^ 44 * pk2 240 61 [[477622490439752,-617527221422,-9499365395,-1336975167,-852940678,-600223514,-293750661,-3514310,-145726,17187,11083,4722,1125,24],[9135648867,100729601,5165421,-127152,-186371,-145594,-67705,-1460,-19,1,1],[1018661,22289,316,-4,-5,-4,-2],[19,-1]],1982543443399,2842828317821,3839574098243⟩,⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_15 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[40223,28,7],[-1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,1507036395149,2655088249169,3616590691874,1⟩,
⟨2 ^ 16 * pk2 240 61 [[45556,-132,2,1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,1659676173397,2697233316269,3673997995539,1⟩,
⟨2 ^ 16 * pk2 240 61 [[51821,-281,-3],[-1]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,1903749670658,2740047365532,3732316543742,1⟩]
set_option maxRecDepth 100000 in
def fsC3_17 : Sf := ⟨⟨(2 : ℤ) ^ 44 * pk2 240 61 [[7791530648562,265572636359,6883654764,179263062,21981888,16539327,6963368,-60664,6906,-1106,-1121,-510,-135,-10],[-212959286,2543629,-238690,-6287,17452,14707,7196,574,24],[-94348,-8192,-362,-12,1,1,1],[-5]],(2 : ℤ) ^ 44 * pk2 240 61 [[18147507099277,-67880549378,-1787610612,-16945228,-249760,30891896,3379669,-1380714,-22892,6579,3164,1302,285,-5],[26262072,40290102,963706,-90831,-54694,-41789,-18779,259,2],[308729,-3688,-32],[0,1]],(2 : ℤ) ^ 44 * pk2 240 61 [[426654861981345,-422145591391,-4172001870,-972324437,-750321866,-498642606,-255939347,-4574447,-143317,21887,12846,5419,1265,15],[8435675908,133022111,5302155,-211782,-218901,-170054,-78300,-897,-15,1,1],[1213040,13605,255,-3,-5,-3,-2],[17]],2566964013312,3109833068027,4157475558788⟩,⟨⟨-2139,-4096,-45⟩,⟨-2372,-966,4096⟩,⟨-4096,1116,-3838⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_16 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[58579,-369,-9]],⟨⟨-2149,-4096,-60⟩,⟨-2364,-983,4096⟩,⟨-4096,1152,-3838⟩⟩,2180389179732,2842829170676,3839575250123,1⟩,
⟨2 ^ 16 * pk2 240 61 [[67498,-383,-10,-1],[-1]],⟨⟨-2139,-4096,-45⟩,⟨-2372,-966,4096⟩,⟨-4096,1116,-3838⟩⟩,2408380063184,2913452409695,3924639859465,1⟩,
⟨2 ^ 16 * pk2 240 61 [[76629,-328,-10],[-1]],⟨⟨-2139,-4096,-45⟩,⟨-2372,-966,4096⟩,⟨-4096,1116,-3838⟩⟩,2446609052144,2959698573956,3986936926339,2⟩]
set_option maxRecDepth 100000 in
def fsC3_18 : Sf := ⟨⟨(2 : ℤ) ^ 45 * pk2 240 61 [[3740819251552,140602264534,4192418980,123849299,12645584,7886559,3395474,28995,6352,-657,-689,-314,-83,-6],[-108509110,-857448,-232450,-5259,10628,9041,4421,341,16],[-58300,-4818,-233,-9],[-2]],(2 : ℤ) ^ 45 * pk2 240 61 [[2207442295975,3109171474,87243247,5653252,-2915766,-1515049,2421853,-119796,-1635,618,262,103,22,-1],[-7928953,3416271,68041,-9618,-4717,-3569,-1492,51,2],[25969,-674,-24,-1]],(2 : ℤ) ^ 45 * pk2 240 61 [[172942085583553,-143809508199,-1644522063,-506633198,-419714849,-315210567,-99599775,-2076277,-60324,10382,5923,2457,551,5],[4065971216,59848208,2272681,-105020,-100766,-78770,-34780,-306,-5,1],[551300,4785,95,-2,-3,-2,-1],[8]],8062002828448,7899745030787,6607469274868⟩,⟨⟨356,-4096,-22⟩,⟨4096,-214,-66⟩,⟨-3330,-517,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_17 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[86878,-236,-7],[-1]],⟨⟨-2139,-4096,-45⟩,⟨-2372,-966,4096⟩,⟨-4096,1116,-3838⟩⟩,2566964783407,4816012217275,4157476806038,3⟩,
⟨2 ^ 16 * pk2 240 61 [[99441,-110,-2,1,0,1],[-2]],⟨⟨-2139,-4096,-45⟩,⟨-2372,-966,4096⟩,⟨-4096,1116,-3838⟩⟩,2691152535553,5049007128396,4358612288095,5⟩,
⟨2 ^ 16 * pk2 240 61 [[115592,91,7,0,1],[-3]],⟨⟨356,-4096,-22⟩,⟨4096,-214,-66⟩,⟨-3330,-517,4096⟩⟩,7396776375043,7232035970890,5978234151351,5⟩]
set_option maxRecDepth 100000 in
def fsC3_19 : Sf := ⟨⟨(2 : ℤ) ^ 46 * pk2 240 61 [[2120873422774,82441624379,2485036605,68669524,6130488,3444859,1943098,23731,4089,-456,-467,-213,-56,-4],[-53802442,14476,-110867,-1600,7268,6147,2983,234,11],[-39424,-3318,-163,-6],[-1]],(2 : ℤ) ^ 46 * pk2 240 61 [[271146628750,11819304900,447280577,16086360,2466906,1955417,617817,11752,386,21,-5,-5,-2],[-23584013,-524732,-16275,-967,42,52,68,19,1],[-198,-257,-18,-1]],(2 : ℤ) ^ 46 * pk2 240 61 [[61563868756260,480119455952,9350279211,19509635,-55237425,-18879958,-34567300,-1075014,-34789,3051,1984,840,203,3],[542487271,28068040,1133764,-22830,-33094,-25902,-12118,-180,-4],[183032,2605,53,1]],11739345437594,31293101062332,10861952370082⟩,⟨⟨422,-4096,-11⟩,⟨4096,-233,-51⟩,⟨-3696,-527,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_18 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[134036,-76,10,1],[-2]],⟨⟨356,-4096,-22⟩,⟨4096,-214,-66⟩,⟨-3330,-517,4096⟩⟩,8062005247060,7899747400722,6607471257119,6⟩,
⟨2 ^ 16 * pk2 240 61 [[151211,-2702,-54,-1,-1],[5]],⟨⟨356,-4096,-22⟩,⟨4096,-214,-66⟩,⟨-3330,-517,4096⟩⟩,8860939145327,24054535499355,7262262789421,7⟩,
⟨2 ^ 16 * pk2 240 61 [[172340,-8617,-132,-3,-1,-2],[16]],⟨⟨422,-4096,-11⟩,⟨4096,-233,-51⟩,⟨-3696,-527,4096⟩⟩,10070666966268,27048534262743,9190340564895,9⟩]
set_option maxRecDepth 100000 in
def fsC3_20 : Sf := ⟨⟨(2 : ℤ) ^ 47 * pk2 240 61 [[1410590817810,51941240731,1274960362,19627393,2089311,1189259,781590,-35522,621,-489,-406,-183,-48,-3],[-23084677,814625,-62968,-894,6290,5302,2569,195,8],[-34113,-2783,-121,-3],[-1]],(2 : ℤ) ^ 47 * pk2 240 61 [[104056173156,5570723848,196347605,6125321,657689,344010,188987,4990,504,-27,-41,-19,-5],[-5164374,-166343,-18953,-746,632,552,273,24,1],[-3512,-335,-16]],(2 : ℤ) ^ 47 * pk2 240 61 [[18565193420058,500421807687,12864978449,237484112,15941971,23412353,4529463,-135403,-11084,640,575,247,58,2],[-251773381,14696530,658211,8822,-9131,-7687,-3472,-93,-3],[52522,1256,42,2],[-1]],65793346553266,40870758952823,43911649263335⟩,⟨⟨4096,450,-49⟩,⟨343,2648,52⟩,⟨765,-4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_19 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[195911,-10437,-152,-2,-1,-1,-1],[17]],⟨⟨422,-4096,-11⟩,⟨4096,-233,-51⟩,⟨-3696,-527,4096⟩⟩,11739348959413,31293110450297,10861955628682,12⟩,
⟨2 ^ 16 * pk2 240 61 [[223462,-7569,-101,-1,-1],[8]],⟨⟨459,-4096,-61⟩,⟨3864,-278,-16⟩,⟨-4096,-538,4096⟩⟩,15633539966301,38209077385327,15804250792498,15⟩,
⟨2 ^ 16 * pk2 240 61 [[254075,-7104,-27,1,0,-1],[4,-1]],⟨⟨4096,450,-49⟩,⟨343,2648,52⟩,⟨765,-4096,4096⟩⟩,49315052269912,30445485180938,32510318008427,18⟩]
set_option maxRecDepth 100000 in
def fsC3_21 : Sf := ⟨⟨(2 : ℤ) ^ 50 * pk2 240 61 [[302961949921,1,0,1,0,0,1,1,0,-1,1,-1,2],[-1,2,-1,-1,-1,-2,-1,-1],[-1,-1],[-1]],(2 : ℤ) ^ 50 * pk2 240 61 [[39752665705,-1504475105,24785408,1030182,-12547,-29886,-11394,2980,-55,14,7,2,1],[575121,-98561,2361,-190,-125,-89,-39,1],[640,-10,-1]],(2 : ℤ) ^ 50 * pk2 240 61 [[1209223347703,98812421455,4006217819,81551343,4019378,3077452,1388350,-21042,-1974,-587,-497,-222,-66,-5],[-45213603,553550,49331,828,7564,6416,3167,292,12],[-40281,-4146,-167,-4],[2]],440706707076514,182454083015225,341481027311752⟩,⟨⟨-74,-1512,4096⟩,⟨-155,-4096,944⟩,⟨4096,0,1409⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_20 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[288163,-9758,61,3,-1],[4]],⟨⟨4096,562,21⟩,⟨351,2686,107⟩,⟨752,-4096,4096⟩⟩,67516759959702,41428769737124,43480618506951,24⟩,
⟨2 ^ 16 * pk2 240 61 [[329026,-15361,259],[7,-1]],⟨⟨4096,581,-19⟩,⟨371,2646,54⟩,⟨802,-4096,4096⟩⟩,99487653788336,63310445730189,67516585265470,35⟩,
⟨pk2 240 61 [[18781771853,-3554949537,42020486,359294,-143989,-102348,-67061,8885,-479,61,37,15,4],[1525665,-186055,17256,-561,-619,-481,-219,-2],[3396,26]],⟨⟨-74,-1512,4096⟩,⟨-155,-4096,944⟩,⟨4096,0,1409⟩⟩,252003045257288,103361804803941,195024684670950,35⟩]
set_option maxRecDepth 100000 in
def fsC3_22 : Sf := ⟨⟨(2 : ℤ) ^ 53 * pk2 240 61 [[69663816189,0,1,0,0,1,0,-1,0,0,-1,0,1],[1,0,1,0,-1,0,0,1]],(2 : ℤ) ^ 53 * pk2 240 61 [[15671585006,-485037363,2249564,184590,-16044,-12777,-5093,690,-21,3,2,1],[210546,-23442,773,-18,-38,-29,-13],[203,2]],(2 : ℤ) ^ 53 * pk2 240 61 [[105360675042,7309689553,339764493,7029127,293650,230211,105289,-510,-224,-44,-37,-17,-5],[-3349104,2456,6124,50,560,480,239,24,1],[-2971,-344,-14]],1961358078389668,907374381770698,1538016386460647⟩,⟨⟨-109,-1825,4096⟩,⟨-104,-4096,758⟩,⟨4096,191,1410⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_21 : List SF := [
⟨pk2 240 61 [[16554275635,-128804170,2705600,37652,-2999,-2786,-1053,248,-10,2,0,1],[51371,-8565,360,-18,-10,-7,-3],[55,-1]],⟨⟨-109,-1825,4096⟩,⟨-104,-4096,758⟩,⟨4096,191,1410⟩⟩,455161282072329,209346137614402,355695955664229,29⟩,
⟨pk2 240 61 [[14246932142,-132374493,2388299,24725,-4398,-3174,-1220,232,-10,1,1],[55514,-8131,384,-15,-10,-8,-3,1],[56,-1]],⟨⟨-109,-1825,4096⟩,⟨-104,-4096,758⟩,⟨4096,191,1410⟩⟩,718635643180423,330528105481427,561593883187145,30⟩,
⟨pk2 240 61 [[12384163684,-133532350,2218031,20092,-4950,-3349,-1301,223,-11,1],[57460,-7887,391,-14,-11,-7,-4],[56,-1]],⟨⟨-109,-1825,4096⟩,⟨-104,-4096,758⟩,⟨4096,191,1410⟩⟩,1152634514380650,530140838359575,900751999945044,33⟩]
set_option maxRecDepth 100000 in
def fsC3_23 : Sf := ⟨⟨(2 : ℤ) ^ 55 * pk2 240 61 [[30008828051,0,0,0,0,0,0,-1,-1,0,0,0,1],[0,0,0,0,0,0,0,1],[0,-1]],(2 : ℤ) ^ 55 * pk2 240 61 [[9510228178,-246109461,229644,86231,-8532,-6758,-2733,320,-10,2,1,1],[109359,-10855,340,-5,-19,-15,-7],[103,1]],(2 : ℤ) ^ 55 * pk2 240 61 [[25586102612,1195899133,70997729,1507925,48758,38860,18222,304,-62,-7,-6,-3,-1],[-550721,-13646,1829,-3,91,80,41,5],[-483,-70,-3]],8572778126207595,4167624210361427,7122366724056967⟩,⟨⟨-175,-2067,4096⟩,⟨-105,-4096,842⟩,⟨4096,140,1298⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_22 : List SF := [
⟨pk2 240 61 [[10407175250,-127923563,2048521,16753,-4988,-3284,-1282,210,-11,1,1],[55871,-7418,376,-12,-9,-8,-3],[54,-1]],⟨⟨-109,-1825,4096⟩,⟨-104,-4096,758⟩,⟨4096,191,1410⟩⟩,1961358666799056,907374653983923,1538016847867104,33⟩,
⟨pk2 240 61 [[8928554387,-123802575,1988887,13531,-4973,-3216,-1259,201,-10,1],[54579,-7150,371,-12,-10,-7,-3],[52,-1]],⟨⟨-109,-1825,4096⟩,⟨-104,-4096,758⟩,⟨4096,191,1410⟩⟩,3298057010547618,1525765475444015,2586200746101547,34⟩,
⟨pk2 240 61 [[6144778929,-94708472,1577600,7412,-3868,-2474,-970,155,-9,1,1,1],[41997,-5505,294,-10,-7,-5,-3],[40,-1]],⟨⟨-175,-2067,4096⟩,⟨-105,-4096,842⟩,⟨4096,140,1298⟩⟩,5724733732163343,2761166721275768,4742595541355190,25⟩]
set_option maxRecDepth 100000 in
def fsC3_24 : Sf := ⟨⟨(2 : ℤ) ^ 56 * pk2 240 61 [[17179869183,0,0,0,0,0,0,-1,0,0,0,0,1],[0,0,0,0,0,0,0,1]],(2 : ℤ) ^ 56 * pk2 240 61 [[5858616795,-146534259,92922,50073,-5135,-4041,-1638,189,-6,1,1],[65315,-6409,201,-3,-11,-9,-4],[61,1]],(2 : ℤ) ^ 56 * pk2 240 61 [[13178975569,529289351,34634191,736383,21672,17450,8271,215,-33,-3,-3,-1],[-244276,-8969,989,-4,40,36,19,2],[-213,-34,-1]],13298115815464252,6567645217519105,10832839707281422⟩,⟨⟨-206,-2185,4096⟩,⟨-99,-4096,1002⟩,⟨4096,-434,1162⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC3_23 : List SF := [
⟨pk2 240 61 [[5027550797,-84865570,1497869,2990,-3485,-2218,-870,140,-7,1],[37771,-5002,276,-9,-7,-5,-2],[35]],⟨⟨-206,-2185,4096⟩,⟨-99,-4096,1002⟩,⟨4096,-434,1162⟩⟩,9313194099152406,4543968959767699,7545311173320417,22⟩]
set_option maxRecDepth 100000 in
def stC3_24 : St := fsC3_24.out
def runC3_0 : runF fd cfgC3 dtC3_0 fsC3_0 fsC3_1 = true := by decide +kernel
def runC3_1 : runF fd cfgC3 dtC3_1 fsC3_1 fsC3_2 = true := by decide +kernel
def runC3_2 : runF fd cfgC3 dtC3_2 fsC3_2 fsC3_3 = true := by decide +kernel
def runC3_3 : runF fd cfgC3 dtC3_3 fsC3_3 fsC3_4 = true := by decide +kernel
def runC3_4 : runF fd cfgC3 dtC3_4 fsC3_4 fsC3_5 = true := by decide +kernel
def runC3_5 : runF fd cfgC3 dtC3_5 fsC3_5 fsC3_6 = true := by decide +kernel
def runC3_6 : runF fd cfgC3 dtC3_6 fsC3_6 fsC3_7 = true := by decide +kernel
def runC3_7 : runF fd cfgC3 dtC3_7 fsC3_7 fsC3_8 = true := by decide +kernel
def runC3_8 : runF fd cfgC3 dtC3_8 fsC3_8 fsC3_9 = true := by decide +kernel
def runC3_9 : runF fd cfgC3 dtC3_9 fsC3_9 fsC3_10 = true := by decide +kernel
def runC3_10 : runF fd cfgC3 dtC3_10 fsC3_10 fsC3_11 = true := by decide +kernel
def runC3_11 : runF fd cfgC3 dtC3_11 fsC3_11 fsC3_12 = true := by decide +kernel
def runC3_12 : runF fd cfgC3 dtC3_12 fsC3_12 fsC3_13 = true := by decide +kernel
def runC3_13 : runF fd cfgC3 dtC3_13 fsC3_13 fsC3_14 = true := by decide +kernel
def runC3_14 : runF fd cfgC3 dtC3_14 fsC3_14 fsC3_15 = true := by decide +kernel
def runC3_15 : runF fd cfgC3 dtC3_15 fsC3_15 fsC3_16 = true := by decide +kernel
def runC3_16 : runF fd cfgC3 dtC3_16 fsC3_16 fsC3_17 = true := by decide +kernel
def runC3_17 : runF fd cfgC3 dtC3_17 fsC3_17 fsC3_18 = true := by decide +kernel
def runC3_18 : runF fd cfgC3 dtC3_18 fsC3_18 fsC3_19 = true := by decide +kernel
def runC3_19 : runF fd cfgC3 dtC3_19 fsC3_19 fsC3_20 = true := by decide +kernel
def runC3_20 : runF fd cfgC3 dtC3_20 fsC3_20 fsC3_21 = true := by decide +kernel
def runC3_21 : runF fd cfgC3 dtC3_21 fsC3_21 fsC3_22 = true := by decide +kernel
def runC3_22 : runF fd cfgC3 dtC3_22 fsC3_22 fsC3_23 = true := by decide +kernel
def runC3_23 : runF fd cfgC3 dtC3_23 fsC3_23 fsC3_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
def kC3 : cfgOk cfgC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def iC3 : iniOk fd cfgC3 bxC3 stC3_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goC3 : Goes fd cfgC3 stC3_0 stC3_24 :=
  GoesF.goes ((((((((((((((((((((((((goesF_of kC3 (by simp [dtC3_0]) runC3_0).trans
    (goesF_of kC3 (by simp [dtC3_1]) runC3_1)).trans
    (goesF_of kC3 (by simp [dtC3_2]) runC3_2)).trans
    (goesF_of kC3 (by simp [dtC3_3]) runC3_3)).trans
    (goesF_of kC3 (by simp [dtC3_4]) runC3_4)).trans
    (goesF_of kC3 (by simp [dtC3_5]) runC3_5)).trans
    (goesF_of kC3 (by simp [dtC3_6]) runC3_6)).trans
    (goesF_of kC3 (by simp [dtC3_7]) runC3_7)).trans
    (goesF_of kC3 (by simp [dtC3_8]) runC3_8)).trans
    (goesF_of kC3 (by simp [dtC3_9]) runC3_9)).trans
    (goesF_of kC3 (by simp [dtC3_10]) runC3_10)).trans
    (goesF_of kC3 (by simp [dtC3_11]) runC3_11)).trans
    (goesF_of kC3 (by simp [dtC3_12]) runC3_12)).trans
    (goesF_of kC3 (by simp [dtC3_13]) runC3_13)).trans
    (goesF_of kC3 (by simp [dtC3_14]) runC3_14)).trans
    (goesF_of kC3 (by simp [dtC3_15]) runC3_15)).trans
    (goesF_of kC3 (by simp [dtC3_16]) runC3_16)).trans
    (goesF_of kC3 (by simp [dtC3_17]) runC3_17)).trans
    (goesF_of kC3 (by simp [dtC3_18]) runC3_18)).trans
    (goesF_of kC3 (by simp [dtC3_19]) runC3_19)).trans
    (goesF_of kC3 (by simp [dtC3_20]) runC3_20)).trans
    (goesF_of kC3 (by simp [dtC3_21]) runC3_21)).trans
    (goesF_of kC3 (by simp [dtC3_22]) runC3_22)).trans
    (goesF_of kC3 (by simp [dtC3_23]) runC3_23))
set_option maxRecDepth 100000 in
theorem okC3 : RunOk fd cfgC3 bxC3 stC3_0 stC3_24 := ⟨kC3, iC3, by decide +kernel, goC3⟩
set_option maxRecDepth 100000 in
def cfgC4 : Cfg := ⟨240,61,12,216,90,34,30,20,4,20,3⟩
set_option maxRecDepth 100000 in
def bxC4 : Bx := ⟨421879034718757359292776448,10113156975443656707145728,74276402357123011313664⟩
set_option maxRecDepth 100000 in
def stC4_0 : St := ⟨pk2 240 61 [[1237940039285380274899124224]],pk2 240 61 [[421879034718757359292776448,10113156975443656707145728]],pk2 240 61 [[950654054671767468156250717,-36656836511045724518030599,2316622091953252507774099,-61074232652721927044287,1764597163278934334343,-86400474279122833371,14243955180433945143],[74276402357123011313664]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsC4_0 : Sf := ⟨stC4_0, idF⟩
set_option maxRecDepth 100000 in
def fsC4_1 : Sf := ⟨⟨(2 : ℤ) ^ 31 * pk2 240 61 [[1146727190618453257,-9826117714373944,-237115065160077,13650364284834,-267860493307,-4405860694,1253463579,43944528,-489867,4081,1001,-22],[-2025416137896,647383789411,-5685745288,-227280341,16742900,-195075,-42565,-268,52,-1],[-188920098,-7821831,437329,-4492,-292,16],[2720,-86,-8]],(2 : ℤ) ^ 31 * pk2 240 61 [[555181561463354670,5903738897916192,-270699902051449,6347014042972,-34419795248,-2964796450,-241312843,-6825455,114854,-1227,302,-4],[-8796812089929,116022016683,4706647469,-247240146,7047345,15202,-5389,125,13],[32978954,-4459381,94652,2764,-250,6],[853,17,-5]],(2 : ℤ) ^ 31 * pk2 240 61 [[616865537854346476,-6931622580879744,848478866789692,-24173961084225,800088131166,-36471556194,5206283091,-25560032,172088,-8895,-6],[22744924677045,-190392504893,4935974250,-157779436,2120470,-58576,15603,125,1],[108513217,-410516,-11943,920,-32],[-58,9]],4633725,5253114,5034734⟩,⟨⟨-4096,-2164,-3051⟩,⟨-2518,-2229,4096⟩,⟨-3535,4096,617⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_0 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[122648,-889,-113,1],[-3]],⟨⟨-3113,-4022,-2404⟩,⟨-1733,-2454,4096⟩,⟨-4096,4096,94⟩⟩,117,112,97,105⟩,
⟨2 ^ 16 * pk2 240 61 [[102200,2489,38,1]],⟨⟨-4096,-2673,-2798⟩,⟨-2414,-2222,4096⟩,⟨-3982,4096,396⟩⟩,1041,832,552,52⟩,
⟨2 ^ 16 * pk2 240 61 [[86074,2141,46]],⟨⟨-4096,-2164,-3051⟩,⟨-2518,-2229,4096⟩,⟨-3535,4096,617⟩⟩,2571,2222,1339,53⟩]
set_option maxRecDepth 100000 in
def fsC4_2 : Sf := ⟨⟨(2 : ℤ) ^ 29 * pk2 240 61 [[7273992042240204726,-157112689532688176,-2294989398813969,74727219362310,-5430065559314,204478956024,27923812974,889046293,-11850802,-595784,-39304,-1135,116,7],[89550101090026,4537422381821,1633957914998,-52925059202,-823904080,4019411,-2593299,48208,12147,458,-10,-1],[-6807459723,-1397469433,-3335041,5409070,399276,-16107,-230,-21,-2],[-47344,-14142,-4220,-655,-5,3],[6,3]],(2 : ℤ) ^ 29 * pk2 240 61 [[4921915551034218411,15105879094127925,-2989251575317806,32901610993204,-5280247687032,24007710087,13990039368,699066670,15805038,83363,-21517,-1652,27,5],[-55964314561744,-8068619650795,1372623819535,2778837065,-894062375,16031663,-2952910,-91054,4752,409,7],[-3646375590,-848484070,-43359938,-1290622,372987,446,-191,-2,-1],[52925,22518,680,-400,-23],[3,1]],(2 : ℤ) ^ 29 * pk2 240 61 [[3841269443582165340,34243454656368437,4068133102604219,-60466883122501,1604301908563,-183162726595,19456293250,-24762452,8255058,303507,10750,-21,-4],[31406961660065,-10918964080544,96021415148,12456023314,18676186,14554188,-336579,-28880,-1604,-5,2],[445868476,73213168,-8790055,-1871186,12549,1522,17,4],[23377,9956,1148,19,-3]],91099415,71828332,60637838⟩,⟨⟨-4096,-2173,-3035⟩,⟨-2703,-2381,4096⟩,⟨-3629,4096,740⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_1 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[72925,2062,56],[-1]],⟨⟨-4096,-2159,-3115⟩,⟨-2559,-2278,4096⟩,⟨-3582,4096,636⟩⟩,7691213,5859300,5071495,53⟩,
⟨2 ^ 16 * pk2 240 61 [[62546,2138,70,2],[-1]],⟨⟨-4096,-2177,-3161⟩,⟨-2619,-2287,4096⟩,⟨-3619,4096,625⟩⟩,17688940,13729049,11810402,52⟩,
⟨2 ^ 16 * pk2 240 61 [[54429,2241,90,3],[-1,-1]],⟨⟨-4096,-2173,-3035⟩,⟨-2703,-2381,4096⟩,⟨-3629,4096,740⟩⟩,42652865,33362445,28092936,47⟩]
set_option maxRecDepth 100000 in
def fsC4_3 : Sf := ⟨⟨(2 : ℤ) ^ 32 * pk2 240 61 [[913386773769412554,-37218003055987558,1321276351762829,-37749475357213,1091953206119,-44615320186,5822941893,-40318761,116675,10843,809,-38,0,1],[34595893649840,-683046959502,21837426994,-625489906,21953870,-856903,117833,2264,278,-17,1],[371420656,7502825,67599,14305,-1923,134,-6],[-2044,158,-14,3]],(2 : ℤ) ^ 32 * pk2 240 61 [[926972822422888487,-37159051428713372,1158810085954696,-31003939195950,823830842060,-36971728352,6014979077,-178148544,3500454,-29545,810,-146,22],[23774123584828,-397369827531,-13029112820,1345517859,-58294499,1595569,104254,6870,-284,7],[273732979,29897129,-1660472,65627,-2187,78,-3,1],[-5105,873,-20]],(2 : ℤ) ^ 32 * pk2 240 61 [[714849314556064980,-8045512179561962,350424609657761,-9856908321516,295668805847,-17791044908,3384616114,-23240054,-413064,18364,5,-36,5],[11326977914845,151058355892,-10529342084,333517144,-6580301,62995,18050,3113,-52],[-277993,9727912,-104559,-3784,260,-7,-1],[-1958,16,8,-1]],884858393,721236444,663688531⟩,⟨⟨-4096,-2226,-3074⟩,⟨-2694,-2304,4096⟩,⟨-3591,4096,714⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_2 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[48328,1933,81,4],[-1]],⟨⟨-4096,-2088,-3048⟩,⟨-2668,-2535,4096⟩,⟨-3669,4096,807⟩⟩,91286308,72834491,64144783,47⟩,
⟨2 ^ 16 * pk2 240 61 [[43858,-387,-84,-6]],⟨⟨-4096,-2229,-3030⟩,⟨-2736,-2360,4096⟩,⟨-3623,4096,734⟩⟩,192755464,157413527,144014421,44⟩,
⟨2 ^ 16 * pk2 240 61 [[41008,-4846,-196,-5],[4,1]],⟨⟨-4096,-2226,-3074⟩,⟨-2694,-2304,4096⟩,⟨-3591,4096,714⟩⟩,391036384,316956234,291867064,51⟩]
set_option maxRecDepth 100000 in
def fsC4_4 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 240 61 [[66264484533509986,182667462852056,-11243915291860,152414498016,-32054325570,1316190721,-100492890,43871857,61439,-43100,-141,14,-2],[34841183399,-144750409364,28409936386,-1092502773,20230367,-232795,-37768,-2432,169,26,-1],[-129360799,-16716214,1270041,-34457,7713,-584,23,-1],[-2915,-686,-51,-5,1]],(2 : ℤ) ^ 35 * pk2 240 61 [[113768568825039309,-4307584921264763,139010347823549,-4210694479676,97597491142,-3642376539,562741785,5793247,-492561,-8793,-359,20,-1],[2889627659340,-146021777836,17322761420,-927999449,30304752,-1087765,40201,-1763,378,-6],[-3705805,-7621602,906007,26514,-2032,-1,1],[-3690,-870,-6,4]],(2 : ℤ) ^ 35 * pk2 240 61 [[119756673570782310,-2782442917367896,58492448637599,-1720746694866,55357553876,-3389773576,628490426,-7703340,-298374,2147,77,-4,1],[3388365671191,170810960543,-11223311401,350919109,-9945749,200960,5576,1876,-2,-3],[46365672,7499237,-278386,19857,-1465,47,-2],[-146,48,3,2]],5245056537,5085494713,4990563496⟩,⟨⟨-4096,-2226,-3074⟩,⟨-2694,-2304,4096⟩,⟨-3591,4096,714⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_3 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[39618,-3441,-235,-5],[4]],⟨⟨-4096,-2226,-3074⟩,⟨-2694,-2304,4096⟩,⟨-3591,4096,714⟩⟩,884858662,721236664,663688734,47⟩,
⟨2 ^ 16 * pk2 240 61 [[39330,479,-34,-2],[1,1]],⟨⟨-4096,-2226,-3074⟩,⟨-2694,-2304,4096⟩,⟨-3591,4096,714⟩⟩,1854927717,1511927200,1535343335,34⟩,
⟨2 ^ 16 * pk2 240 61 [[40224,1869,73,3],[-1]],⟨⟨-4096,-2226,-3074⟩,⟨-2694,-2304,4096⟩,⟨-3591,4096,714⟩⟩,3168601004,3064803699,3012230977,31⟩]
set_option maxRecDepth 100000 in
def fsC4_5 : Sf := ⟨⟨(2 : ℤ) ^ 38 * pk2 240 61 [[3378963683603207,63173753082046,-1903793304159,53409709792,1155254154,27637718,-20243927,1415727,69329,-2238,3,3],[-27721394911,6515138993,337011782,-10030225,-4892,20032,-1917,-232,2],[-5873366,-548373,8485,1037,-33,-1],[73,-18,-2]],(2 : ℤ) ^ 38 * pk2 240 61 [[9981455642535296,-405131389027373,12200473353084,-296932577794,8170846690,-257748363,23848941,719687,-10097,335,5,2],[217947846995,-2464317272,212496520,-7082422,329838,-2984,-1012,-4,5],[-989700,-39372,14007,-131,-6],[-118,-19,-1]],(2 : ℤ) ^ 38 * pk2 240 61 [[17962602199254254,-346704416954216,10254544532814,-243701754243,6671865911,-406771994,83464869,-160754,-12348,876,3],[401893103610,1133974875,-120067373,6659002,-40803,-1530,829,105,2],[2886919,313472,3189,-53,2],[-88,-4]],32095425030,29554659758,28710681035⟩,⟨⟨-2695,-244,4096⟩,⟨-2948,-2747,-2296⟩,⟨4096,-4096,1643⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_4 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[42413,2163,79,2],[-1,-1]],⟨⟨-4096,-2226,-3074⟩,⟨-2694,-2304,4096⟩,⟨-3591,4096,714⟩⟩,5245058114,5957268654,5645567168,27⟩,
⟨2 ^ 16 * pk2 240 61 [[45471,2225,73,2],[-2]],⟨⟨-4096,-2226,-3074⟩,⟨-2694,-2304,4096⟩,⟨-3591,4096,714⟩⟩,8024443015,9179344736,8637184001,24⟩,
⟨2 ^ 16 * pk2 240 61 [[49699,2264,79,1],[-1]],⟨⟨-2695,-244,4096⟩,⟨-2948,-2747,-2296⟩,⟨4096,-4096,1643⟩⟩,23967692041,21984992959,21389688645,17⟩]
set_option maxRecDepth 100000 in
def fsC4_6 : Sf := ⟨⟨(2 : ℤ) ^ 39 * pk2 240 61 [[688560708522987,33274429663009,-347845160804,-175022517,416536939,110661399,531167,-98693,29471,72,-11,1],[-14178287991,196353093,97612854,513407,-111042,3932,95,-44,-3],[-1004583,-181526,-7207,110,1,-1],[44,3]],(2 : ℤ) ^ 39 * pk2 240 61 [[2569873335950208,-115425194815506,1201875882940,-4654058170,-5933749573,571032805,-19939321,725101,-11527,-577,28,-1],[40900331313,-2593345782,63086396,-2904966,-141054,18250,-716,-8,-1],[-251168,-136733,817,-95,-4],[5,-3]],(2 : ℤ) ^ 39 * pk2 240 61 [[9590421646506635,-209085934993298,5344158248814,-169014132172,2456927191,-321369552,38148827,106303,-17445,1178,-49,2],[199579297567,480343979,-49317636,1116433,-32621,-6617,452,18],[922856,89116,-836,-138,-6,-1],[-42,-4]],61625855453,57356978687,65241698125⟩,⟨⟨-1569,-163,4096⟩,⟨-4083,-2203,-1154⟩,⟨4096,-4096,534⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_5 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[55440,2281,95,3],[-1]],⟨⟨-2695,-244,4096⟩,⟨-2948,-2747,-2296⟩,⟨4096,-4096,1643⟩⟩,32616867618,29554668628,28710689652,12⟩,
⟨2 ^ 16 * pk2 240 61 [[62849,2172,117,3],[-1]],⟨⟨-1740,-324,4096⟩,⟨-3880,-2791,-1313⟩,⟨4096,-4096,623⟩⟩,44910612942,40030050385,49204098828,8⟩,
⟨2 ^ 16 * pk2 240 61 [[71796,1792,133,6,1],[-1]],⟨⟨-1569,-163,4096⟩,⟨-4083,-2203,-1154⟩,⟨4096,-4096,534⟩⟩,55816851066,51598420833,59073160815,5⟩]
set_option maxRecDepth 100000 in
def fsC4_7 : Sf := ⟨⟨(2 : ℤ) ^ 39 * pk2 240 61 [[384942666476259,33302034662206,909248478126,12809639817,1461402658,155360565,5702866,153763,20617,1423,50,2],[-10344646439,-375081368,50191057,3257037,37668,1471,315,-7,-3],[-509463,-129803,-10938,-394,-10,-1],[33,5]],(2 : ℤ) ^ 39 * pk2 240 61 [[910248750379444,-19953226025476,-684502169732,-6540002368,638754380,179779111,-3502521,131899,3222,151,23,1],[6105243330,-1010889094,14024717,-1007245,36973,4599,-74,-6,-1],[-19689,-73217,-2499,-137,-2],[14,1]],(2 : ℤ) ^ 39 * pk2 240 61 [[8823999223450657,-211786309500208,3865118530298,-183583953627,673518456,-85753220,26258865,278967,-4283,87,-11,1],[182899649457,-982672312,-14710995,-2668800,-82113,-587,287,7,-1],[993528,7920,-2609,-221,-11,-1],[-21,-2]],76959478526,70008193442,92548243496⟩,⟨⟨-1416,-163,4096⟩,⟨-4096,-2226,-1224⟩,⟨4087,-4096,557⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_6 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[82810,1118,112,7],[-1]],⟨⟨-1569,-163,4096⟩,⟨-4083,-2203,-1154⟩,⟨4096,-4096,534⟩⟩,62228278551,57356995898,70711671010,3⟩,
⟨2 ^ 16 * pk2 240 61 [[97541,418,40,6],[-1]],⟨⟨-1416,-163,4096⟩,⟨-4096,-2226,-1224⟩,⟨4087,-4096,557⟩⟩,66794083669,60449226103,80451891626,3⟩,
⟨2 ^ 16 * pk2 240 61 [[113097,137,-41,4],[-2]],⟨⟨-1416,-163,4096⟩,⟨-4096,-2226,-1224⟩,⟨4087,-4096,557⟩⟩,70025529293,63373712472,84344091337,5⟩]
set_option maxRecDepth 100000 in
def fsC4_8 : Sf := ⟨⟨(2 : ℤ) ^ 40 * pk2 240 61 [[166914680709987,18334376702596,1039392915030,56471487154,4085613869,369466854,36429822,3349050,269359,20441,1599,125,10,1],[-5258010886,-419447058,-9464581,-463855,-92618,-11871,-1310,-111,-8,-1],[-231523,-69383,-8356,-668,-50,-4],[19,4]],(2 : ℤ) ^ 40 * pk2 240 61 [[115807749461879,1429891463256,20130333212,3242267993,205285598,-100029460,20213770,1375582,111438,7941,677,18,3],[-1005538354,-8393521,-18265114,-1203890,-88177,-10393,-645,-2,-2],[15812,-7765,-1685,-194,-16,-1],[5,1]],(2 : ℤ) ^ 40 * pk2 240 61 [[3321881069507048,-86803239339700,1207270086643,-152944389731,-6789045276,-1827407114,81976627,85117,164560,8009,797,18,3],[77057225559,763103122,-76467872,-3469797,-441864,-66063,-672,0,-2],[729971,38734,-2802,-261,-19,-2],[2,1]],148845642929,136325065366,168544038849⟩,⟨⟨-854,-198,4096⟩,⟨-3707,-2222,-1054⟩,⟨4096,-4096,-52⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_7 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[133233,557,-65,3,1],[-1]],⟨⟨-854,-198,4096⟩,⟨-3707,-2222,-1054⟩,⟨4096,-4096,-52⟩⟩,91122542640,82937424116,103286367196,7⟩,
⟨2 ^ 16 * pk2 240 61 [[157062,1648,0,8],[-3,-1]],⟨⟨-854,-198,4096⟩,⟨-3707,-2222,-1054⟩,⟨4096,-4096,-52⟩⟩,101742389135,92603338689,115323842587,10⟩,
⟨2 ^ 16 * pk2 240 61 [[188118,3547,218,34,4,1],[-3]],⟨⟨-854,-198,4096⟩,⟨-3707,-2222,-1054⟩,⟨4096,-4096,-52⟩⟩,119095761928,108397937891,134993693564,13⟩]
set_option maxRecDepth 100000 in
def fsC4_9 : Sf := ⟨⟨(2 : ℤ) ^ 43 * pk2 240 61 [[27397334434539,2856240724242,112859989981,456561854,-49643847,8392405,562199,-4947,-444,106,8],[-631672184,-14357485,7097406,527973,-3320,-1576,-3,3],[-69897,-17560,-1524,-30,3],[4]],(2 : ℤ) ^ 43 * pk2 240 61 [[5083276070162,866256540042,66163022432,2726221326,36566832,-2652579,-262044,-16038,-330,49,5],[-349401794,-47128526,-1498187,137330,16196,733,16,-1],[568,-2234,-437,-34,-1],[1]],(2 : ℤ) ^ 43 * pk2 240 61 [[236974737146448,10692334696180,172440768205,-18454176744,-606134699,1688020,1632315,57588,1486,15,-1],[-1047535223,393247844,24255015,757577,-33210,-2621,-77,2],[-32288,-9193,-364,8,3],[1]],608344714401,701330664053,873103168801⟩,⟨⟨-771,-198,4096⟩,⟨-3623,-2168,-1039⟩,⟨4096,-4096,-21⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_8 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[219981,6468,858,134,19,2],[-5,-1]],⟨⟨-854,-198,4096⟩,⟨-3707,-2222,-1054⟩,⟨4096,-4096,-52⟩⟩,148845687586,136325106267,171626360550,17⟩,
⟨2 ^ 16 * pk2 240 61 [[261711,-3085,986,188,37,8,2],[0,-1]],⟨⟨-771,-198,4096⟩,⟨-3623,-2168,-1039⟩,⟨4096,-4096,-21⟩⟩,199579298948,220751613428,287872856815,22⟩,
⟨2 ^ 16 * pk2 240 61 [[325033,-97687,-1983,-302,-63,-11,-2],[40,1]],⟨⟨-771,-198,4096⟩,⟨-3623,-2168,-1039⟩,⟨4096,-4096,-21⟩⟩,282216864694,325044886715,407069147495,47⟩]
set_option maxRecDepth 100000 in
def fsC4_10 : Sf := ⟨⟨(2 : ℤ) ^ 47 * pk2 240 61 [[3512144654661,-2,-16,-2,-24,-4,16,11,-1,20,1],[-12,0,-11,-22,4,7,14],[-4,13,-13,-7]],(2 : ℤ) ^ 47 * pk2 240 61 [[722668199410,-30390739256,5307361635,251862585,14608816,2091590,55967,3591,545,31,3],[509883,-4008968,-188418,-3314,-1310,122,14,-1],[1327,-32,-35,-5]],(2 : ℤ) ^ 47 * pk2 240 61 [[7632424036069,1251335663376,67725332765,-2745327343,-118926020,14411908,86017,-22151,2968,104,-9],[-231258369,3129236,6810357,200882,-33489,63,100,-10],[-25128,-7292,-269,51,2],[1]],9795922033829,15569142339402,15734729185694⟩,⟨⟨-1455,-696,4096⟩,⟨-3597,-2205,-765⟩,⟨4096,-4096,-47⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_9 : List SF := [
⟨2 ^ 16 * pk2 240 61 [[374735,-102984,2884,-546,-42,-7,-1],[31,0,1]],⟨⟨-1068,-320,4096⟩,⟨-3433,-2269,-977⟩,⟨4096,-4096,-58⟩⟩,647720305046,801202633147,940564777184,60⟩,
⟨pk2 240 61 [[23361575943,-6108581029,563398728,-2406057,2363800,442756,57597,-508,-65,-7,-1],[560543,-472110,-38552,1063,-59,11],[389,0,-1]],⟨⟨-1455,-708,4096⟩,⟨-3619,-2236,-747⟩,⟨4096,-4096,-21⟩⟩,1691080457403,2698939679951,2776122548500,59⟩,
⟨pk2 240 61 [[20001732543,-186439013,60079400,2651588,439414,48795,4241,540,59,7,1],[-20507,-41606,-2162,-394,-47,-3],[11]],⟨⟨-1455,-696,4096⟩,⟨-3597,-2205,-765⟩,⟨4096,-4096,-47⟩⟩,4337914004077,6934614486183,7029445918987,50⟩]
set_option maxRecDepth 100000 in
def fsC4_11 : Sf := ⟨⟨(2 : ℤ) ^ 50 * pk2 240 61 [[908147041252,-1,-9,-8,-4,-8,-2,-6,-11,6,-1],[10,-9,-7,-2,4,6,10],[5,-5,-2,-3]],(2 : ℤ) ^ 50 * pk2 240 61 [[286492221187,-14225754138,857247109,20111045,-2269952,227546,-4946,-554,50],[1938809,-766771,-15982,3977,-319,18,6],[399,6,-6,-1]],(2 : ℤ) ^ 50 * pk2 240 61 [[836095235509,89797177051,7364870744,-287551279,-16356775,1442448,-22239,-2656,245,2,-1],[-17283930,-739959,652720,24548,-3543,35,10,-2],[-1678,-661,-28,4]],103414652520990,157940990637708,152867477786617⟩,⟨⟨-2211,-1042,4096⟩,⟨-3128,-1793,-903⟩,⟨4096,-4096,-190⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_10 : List SF := [
⟨pk2 240 61 [[16532491439,-284657668,41074395,83327,111498,12828,86,68,3],[18269,-28956,13,-88,-13,1],[11,-1]],⟨⟨-1836,-640,4096⟩,⟨-3157,-1594,-927⟩,⟨4096,-4096,-323⟩⟩,12472679549998,19861244175784,17841957356782,44⟩,
⟨pk2 240 61 [[13263354911,-308975166,32662395,-632949,36543,6962,-419,32],[34216,-22940,634,-25,-9,1],[9]],⟨⟨-1836,-640,4096⟩,⟨-3157,-1594,-927⟩,⟨4096,-4096,-323⟩⟩,24939892325950,39713783170474,35676094585656,49⟩,
⟨pk2 240 61 [[8975376764,-254836001,23841883,-741899,16849,4589,-437,28,-1],[33216,-16485,713,-12,-6,1],[8,-1]],⟨⟨-2211,-1042,4096⟩,⟨-3128,-1793,-903⟩,⟨4096,-4096,-190⟩⟩,58384126652653,89496689748085,86861993210738,35⟩]
set_option maxRecDepth 100000 in
def fsC4_12 : Sf := ⟨⟨(2 : ℤ) ^ 51 * pk2 240 61 [[549755813885,-6,-7,-2,5,1,-4,-5,0,5,-1],[6,1,4,-3,-4,5,-7,-1],[6,3,-1,-2]],(2 : ℤ) ^ 51 * pk2 240 61 [[191349927468,-9319416829,508016473,10667575,-1614120,143223,-3925,-289,35],[1345963,-463076,-8604,2617,-217,12,-3],[254,8,-4,-1]],(2 : ℤ) ^ 51 * pk2 240 61 [[434189772821,38221725873,3763708436,-142931797,-8156754,748466,-15912,-1002,113],[-7511663,-559883,315994,12222,-1790,28,2],[-682,-314,-14,2]],180553635525504,274616784067129,265505811501203⟩,⟨⟨-2211,-1042,4096⟩,⟨-3128,-1793,-903⟩,⟨4096,-4096,-190⟩⟩⟩
set_option maxRecDepth 100000 in
def dtC4_11 : List SF := [
⟨pk2 240 61 [[7343495318,-242897130,21917545,-874911,19520,3761,-464,34,-1],[34152,-14803,824,-19,-6,1,-1],[7]],⟨⟨-2211,-1042,4096⟩,⟨-3128,-1793,-903⟩,⟨4096,-4096,-190⟩⟩,103414683545493,157941038020167,152867523647017,34⟩]
set_option maxRecDepth 100000 in
def stC4_12 : St := fsC4_12.out
def runC4_0 : runF fd cfgC4 dtC4_0 fsC4_0 fsC4_1 = true := by decide +kernel
def runC4_1 : runF fd cfgC4 dtC4_1 fsC4_1 fsC4_2 = true := by decide +kernel
def runC4_2 : runF fd cfgC4 dtC4_2 fsC4_2 fsC4_3 = true := by decide +kernel
def runC4_3 : runF fd cfgC4 dtC4_3 fsC4_3 fsC4_4 = true := by decide +kernel
def runC4_4 : runF fd cfgC4 dtC4_4 fsC4_4 fsC4_5 = true := by decide +kernel
def runC4_5 : runF fd cfgC4 dtC4_5 fsC4_5 fsC4_6 = true := by decide +kernel
def runC4_6 : runF fd cfgC4 dtC4_6 fsC4_6 fsC4_7 = true := by decide +kernel
def runC4_7 : runF fd cfgC4 dtC4_7 fsC4_7 fsC4_8 = true := by decide +kernel
def runC4_8 : runF fd cfgC4 dtC4_8 fsC4_8 fsC4_9 = true := by decide +kernel
def runC4_9 : runF fd cfgC4 dtC4_9 fsC4_9 fsC4_10 = true := by decide +kernel
def runC4_10 : runF fd cfgC4 dtC4_10 fsC4_10 fsC4_11 = true := by decide +kernel
def runC4_11 : runF fd cfgC4 dtC4_11 fsC4_11 fsC4_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def kC4 : cfgOk cfgC4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def iC4 : iniOk fd cfgC4 bxC4 stC4_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goC4 : Goes fd cfgC4 stC4_0 stC4_12 :=
  GoesF.goes ((((((((((((goesF_of kC4 (by simp [dtC4_0]) runC4_0).trans
    (goesF_of kC4 (by simp [dtC4_1]) runC4_1)).trans
    (goesF_of kC4 (by simp [dtC4_2]) runC4_2)).trans
    (goesF_of kC4 (by simp [dtC4_3]) runC4_3)).trans
    (goesF_of kC4 (by simp [dtC4_4]) runC4_4)).trans
    (goesF_of kC4 (by simp [dtC4_5]) runC4_5)).trans
    (goesF_of kC4 (by simp [dtC4_6]) runC4_6)).trans
    (goesF_of kC4 (by simp [dtC4_7]) runC4_7)).trans
    (goesF_of kC4 (by simp [dtC4_8]) runC4_8)).trans
    (goesF_of kC4 (by simp [dtC4_9]) runC4_9)).trans
    (goesF_of kC4 (by simp [dtC4_10]) runC4_10)).trans
    (goesF_of kC4 (by simp [dtC4_11]) runC4_11))
set_option maxRecDepth 100000 in
theorem okC4 : RunOk fd cfgC4 bxC4 stC4_0 stC4_12 := ⟨kC4, iC4, by decide +kernel, goC4⟩
set_option maxRecDepth 100000 in
def cfgD : Cfg := ⟨240,81,11,216,90,34,30,32,4,16,2⟩
set_option maxRecDepth 100000 in
def bxD : Bx := ⟨432337043042517535388860416,20195376650330208313802752,17494285455777691860992⟩
set_option maxRecDepth 100000 in
def stD_0 : St := ⟨pk2 240 81 [[1237940039285380274899124224]],pk2 240 81 [[432337043042517535388860416,20195376650330208313802752]],pk2 240 81 [[971802699598379659629809939,-81086489958718972867120001,11964574188302181679498040,-1042786262277468551478594,126851708444512328344058,-18502154112358409835049,3332287907050096520229],[17494285455777691860992]],0,0,4096⟩
set_option maxRecDepth 100000 in
def fsD_0 : Sf := ⟨stD_0, idF⟩
set_option maxRecDepth 100000 in
def fsD_1 : Sf := ⟨⟨(2 : ℤ) ^ 20 * pk2 240 81 [[2204354524750161952626,-35515323009691221649,-2080618492901636595,288979588062105306,-35596695843321321,6518064062671368,-198415888516835,42163729903570,387851320742,-144204887315,16268746454,-1821634348,620664629,-33127222,853945,90213,-24432,4738,-395,24],[-2848733065803428,667858747688453,-15596756840198,-726965140806,77353336753,-4996092706,3142312580,-794695496,47590585,-1528840,32261,25139,-8334,892,-57,1],[-21696599395,-2914798417,296774915,-12320242,867387,-210108,-6964,5060,-668,43,-2],[131535,-1875,-1620,149,-10,1]],(2 : ℤ) ^ 20 * pk2 240 81 [[1047086263104551250488,24781592714908005874,-2573356947001345046,200059301418955690,-26675337575996798,4965300071137244,-212108230920548,-31955685784008,2828533622870,-259479574388,25723415006,-1537464538,46163937,17965446,-1584429,163745,-15735,1600,-4,-7,1],[-5104125463558467,110845394313745,13373552512374,-1779998132831,206265119871,-33238855153,3277965640,-32045014,-12597515,2049700,-229904,28479,-3494,113,6,-2],[8873693978,-1515999995,52256165,4093041,-589532,49506,-20910,2340,-157,0,1],[34081,4520,-858,40,-1]],(2 : ℤ) ^ 20 * pk2 240 81 [[1240689177287996600528,-37470791141083464679,8857980997132021255,-804997403877504028,95646550436317530,-13467170816610576,2779754482721358,-47447227372563,2798592074383,-291087968378,30822400141,-2361029546,-51815882,6420086,-308052,25049,-936,-54,38,-3],[10793801291955868,-211039156761588,17233308475481,-1593397220656,214933621717,-37570384622,2771812087,80557250,-5925991,568529,-56296,3819,-10,-52,5,-1],[18445928211,-157796132,-12702121,2022954,-227595,34435,-4655,-4,14,-3],[-4793,1239,-70,-3]],5553,5975,5178⟩,⟨⟨-4096,-2294,-2953⟩,⟨-2490,-2177,4096⟩,⟨-3618,4096,524⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_0 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[113385,-1901,-566,31,-6,1],[-1]],⟨⟨-3166,-3963,-2391⟩,⟨-1769,-2393,4096⟩,⟨-4096,4096,79⟩⟩,31,29,24,103⟩,
⟨2 ^ 16 * pk2 240 81 [[95757,4647,141,1,1]],⟨⟨-4096,-2759,-2737⟩,⟨-2402,-2184,4096⟩,⟨-4039,4096,341⟩⟩,250,207,135,50⟩,
⟨2 ^ 16 * pk2 240 81 [[82026,4069,172]],⟨⟨-4096,-2294,-2953⟩,⟨-2490,-2177,4096⟩,⟨-3618,4096,524⟩⟩,599,530,319,51⟩]
set_option maxRecDepth 100000 in
def fsD_2 : Sf := ⟨⟨(2 : ℤ) ^ 18 * pk2 240 81 [[13848740307791611230719,-504721855732461584078,-13806759529971533179,1322457052125460367,-141294970293814727,24970217668385167,-524629517044900,1318961744921539,-21414277325777,1086196561530,-124455605736,-5420129296,8924522061,-840629167,105399708,-1525232,152851,16307,-5784,1226,-101,8,-1],[35612699614328323,11752678767110802,-437361419246407,8299707982036,-1642521612971,468788296499,-1072527692,-7417436554,2362952322,-63576112,7134457,-645232,31686,14694,-2542,252,-13,2],[-416395726874,30564122149,10413662284,-385841516,27018589,-4502573,862960,-75665,-10927,2633,-90,12,-3],[-548820,-635666,26793,7819,-222,8,-3,1],[12,-2,-1]],(2 : ℤ) ^ 18 * pk2 240 81 [[8809636987566867532166,103400743364118941629,-23664154741845629441,1411753479327680841,-203702211621454956,38226019445196454,-1925762816440635,385273400090975,33674343294130,-776056644981,212420352391,-19456064202,6409959687,-105578927,35977214,3222510,-67685,47636,-3672,725,-13,3],[-17049843955648132,6956407951670149,149227457239629,-6825464564242,1143861964821,-3796749822,46272600178,-5309513869,1074265989,31960694,2450933,274700,-42726,15044,-1110,107,1,1],[-194744737327,-15704742929,6586962675,64134630,12985889,-1547248,209015,22878,-12052,1407,6,8,-1],[390392,-366705,-24121,5203,7,14,-3,1],[7,1]],(2 : ℤ) ^ 18 * pk2 240 81 [[7331957394033070018024,77239685403014857378,36712064597052018114,-2401618579414004722,320697574399123604,-37768054356037728,9847306655629663,-209407457291010,16254540733305,-731713465814,176816902887,-8663543577,1123558660,114733634,7019815,1228610,31764,12541,306,90,7,1],[26461888726650717,-475229373429639,144167915322690,-3045413686914,1279065428854,-134004523899,23425301360,-111695441,64418497,14345457,672008,155988,-6637,1876,8,3,1],[41169289421,-10271589494,259507145,47894038,2980722,85311,-34650,9449,-1632,19,2,1],[189738,-18240,-9355,-10,-3,2],[1]],95922,87309,75327⟩,⟨⟨-4096,-2295,-2986⟩,⟨-2496,-2177,4096⟩,⟨-3626,4096,531⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_1 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[70002,3883,195,3,1]],⟨⟨-4096,-2294,-2953⟩,⟨-2490,-2177,4096⟩,⟨-3618,4096,524⟩⟩,6372,5979,5182,58⟩,
⟨2 ^ 16 * pk2 240 81 [[60637,3983,233,8,1]],⟨⟨-4096,-2294,-2953⟩,⟨-2490,-2177,4096⟩,⟨-3618,4096,524⟩⟩,16470,14909,12922,56⟩,
⟨2 ^ 16 * pk2 240 81 [[53090,4213,297,19,1]],⟨⟨-4096,-2295,-2986⟩,⟨-2496,-2177,4096⟩,⟨-3626,4096,531⟩⟩,39838,36164,31144,55⟩]
set_option maxRecDepth 100000 in
def fsD_3 : Sf := ⟨⟨(2 : ℤ) ^ 21 * pk2 240 81 [[1949617782180616353584,-184994072296580611345,8166185050676285563,-183322388858594383,18264807420446204,-4263758370552051,665987607240362,279442301329067,-40479256532312,3597099227187,-305779892477,27860363046,-2041926001,8046363,37341233,-7134570,856678,-101028,10477,-1005,41,2,-1],[17908702673924918,1038656567231798,-413405421308140,45888528772964,-4008971397426,499131536948,-66632156170,8014803791,-36760033,-113666495,17527346,-2170138,294322,-39416,3786,-247,-6,4,-1],[-94808867999,60800135170,-5923327603,-164665908,78089725,-9281559,1307917,-272595,50121,-5777,308,1,-3,1],[-2103038,255370,107254,-26108,2374,-125,10,-1],[-2,-9,2]],(2 : ℤ) ^ 21 * pk2 240 81 [[1728703839313253601388,-79451122400817411564,-2025194058679747174,338324100904783098,-38305479763878740,5914457816609548,-358106185319058,242614666496656,-20886868313294,1221306830681,-71524274675,3038282685,1281600788,-191715589,49278019,-5402949,472298,-42479,3170,5,-43,9,-1],[2618676482572526,2781881745635875,-315328839221748,18852746759302,-1178931643884,186153286403,-15425151308,504389616,873272950,-134334251,13342450,-1303117,149321,-12701,354,163,-36,5,-1],[-143176396755,32430308983,1852725346,-675654954,80025774,-7991371,1118640,-187149,22528,-341,-234,42,-6,1],[-861172,-305682,114264,-9645,-92,87,-12,2,-1],[10,-7]],(2 : ℤ) ^ 21 * pk2 240 81 [[1320593084443250625455,16840494545652721473,2814169715172622963,-251599791909880854,25828260798156048,-2703089384617876,1099640349118252,15255686400975,2527576295858,-105092424792,25204451534,-2234164595,586547287,-7431487,7285303,14053,13818,1714,-170,81,-6,1],[-341398674782864,660290828880585,20757494545266,-1617493622268,253368720009,-23951938561,6345681704,-766967274,187641149,-5812919,696343,-27737,-234,1273,-223,36,-3],[-19043823708,-4707343242,1217346099,-57727669,4798725,-637667,75265,-6650,-1678,416,-38,4,-1],[183507,-97301,867,1304,-151,14,-2],[2]],953008,781105,654005⟩,⟨⟨-4096,-2274,-3022⟩,⟨-2580,-2223,4096⟩,⟨-3720,4096,586⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_2 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[46947,4272,359,33,3],[-1]],⟨⟨-4096,-2274,-3022⟩,⟨-2580,-2223,4096⟩,⟨-3720,4096,586⟩⟩,121751,99391,77204,45⟩,
⟨2 ^ 16 * pk2 240 81 [[42185,3111,209,20,2]],⟨⟨-4096,-2274,-3022⟩,⟨-2580,-2223,4096⟩,⟨-3720,4096,586⟩⟩,247317,201897,158347,43⟩,
⟨2 ^ 16 * pk2 240 81 [[38714,-1978,-471,-54,-6]],⟨⟨-4096,-2274,-3022⟩,⟨-2580,-2223,4096⟩,⟨-3720,4096,586⟩⟩,486803,397402,331833,42⟩]
set_option maxRecDepth 100000 in
def fsD_4 : Sf := ⟨⟨(2 : ℤ) ^ 25 * pk2 240 81 [[89413351956227921839,-1598236553688660908,53072424715801372,-8615942385118608,682216469534491,-90344393992700,-33456417439612,27827951294256,-1314480061783,-16242295134,-9806373180,1193128319,-172726327,-16822904,9096343,-571786,-394,-3990,737,-100,-2,3],[438268907356757,129357781264187,-9541672694311,-83162644921,-63820420846,9366250524,-2809090761,269930501,70878282,-7057751,-82894,-28531,7392,-2054,186,29,-3],[-4325278596,1594588691,98591319,-21407316,-442867,-7409,-803,-7832,1807,54,-18,-1],[-59328,-1211,3777,-91,-35,-1]],(2 : ℤ) ^ 25 * pk2 240 81 [[120524814035894158520,-10514998992936884503,762355825157870958,-76339023747058464,8157383775960786,-1249290854371323,201825306159459,-3500306919763,-657849055071,-20392712699,-3164936286,598730066,-174395815,35108785,489827,-306083,-2501,-298,255,-70,11],[891848395328210,-30195339354752,-4798639430272,-118265662868,-13039851690,834322777,-464372216,426184925,-15416528,-3016476,-91417,15321,-715,-446,195,-7,-1],[3368625775,965535407,-92142556,-8103719,-253194,76732,-16493,1928,888,-82,-7],[-21365,9976,889,-213,-11,1]],(2 : ℤ) ^ 25 * pk2 240 81 [[110332967986319410497,-6103902524383980196,280756122692861437,-35998435178469378,3666407713036948,-676941707576698,142081042827343,-4148349571421,-329989497707,5402587866,163879102,-24183400,1212357,10049787,-689349,-42766,-584,230,0,-1,2],[677538958451402,-35562045211602,-1228482468101,-15311421068,7355944553,-1326922053,511279583,70775920,-10242175,-402928,-4561,4365,-315,88,17,-3],[2181493310,48457653,-33769631,-939707,21893,13785,-924,883,22,-17],[2830,1749,-109,-33]],9471322,7939718,7306889⟩,⟨⟨-4096,-2316,-3180⟩,⟨-2612,-2240,4096⟩,⟨-3658,4096,681⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_3 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[36726,-9707,-686,-48,1,-1],[1]],⟨⟨-4096,-2274,-3022⟩,⟨-2580,-2223,4096⟩,⟨-3720,4096,586⟩⟩,953012,781109,654009,65⟩,
⟨2 ^ 16 * pk2 240 81 [[35606,-7476,-900,-33,-2],[1]],⟨⟨-4096,-2316,-3180⟩,⟨-2612,-2240,4096⟩,⟨-3658,4096,681⟩⟩,2690250,2244996,1897951,47⟩,
⟨2 ^ 16 * pk2 240 81 [[35393,-236,-314,-29,-3]],⟨⟨-4096,-2316,-3180⟩,⟨-2612,-2240,4096⟩,⟨-3658,4096,681⟩⟩,5639570,4706185,4329025,32⟩]
set_option maxRecDepth 100000 in
def fsD_5 : Sf := ⟨⟨(2 : ℤ) ^ 27 * pk2 240 81 [[11345637926679134817,247159432818677523,-20269238547080567,1718312053307415,-151407945255904,-327683359055,-9946252834413,2531980102453,159788076713,-16616142564,805616390,-83606484,8615292,-7233329,473491,65603,-5836,253,-35,7,-2],[-26816950585503,20543770146948,252224836521,-54976199092,-428432277,266610458,-213363937,-70390352,9584129,364324,-48747,414,42,-9,-46,3],[-1378381992,-116533780,35331427,-57883,-79525,-7980,2442,-1168,-214,27,1],[-55,-4130,-207,61]],(2 : ℤ) ^ 27 * pk2 240 81 [[24954437008782244047,-1941661054051608011,151715107715678896,-12874063683116305,1488889261887296,-236466051163698,33631264772599,-185522823266,70138803223,-10197271065,991510938,-109894475,-1305042,-587940,585007,-23790,797,-203,18,-5],[123678121500317,5697461299693,-350177703175,19657834791,-3388817638,294550694,-191453264,29673699,4744431,-185558,-4550,-1216,104,-125,-1,2],[-409879802,148969993,10187008,-519573,-37971,780,-1724,-844,47,12],[-9269,-1440,192,18,-1]],(2 : ℤ) ^ 27 * pk2 240 81 [[33891852359063631929,-1491762424236322814,102598523577391586,-8994417501046596,1140083554501456,-156015941694714,35484369655616,43233866852,-83689021305,6195200365,-565822943,69751282,-6936456,2645226,25689,-5550,-48,-43,10,-1],[209842428597742,-3842272141651,-141340975535,4976588181,710967118,-67357703,69381806,29433596,-6851,-61905,-2650,80,38,-21,5],[543638658,81886455,-1221268,-143063,-14184,2660,-643,-18,35],[-2166,237,70]],35428313,37897585,35288327⟩,⟨⟨-4096,-2182,-3288⟩,⟨-2630,-2466,4096⟩,⟨-3766,4096,715⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_4 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[36096,3082,212,22,1]],⟨⟨-4096,-2316,-3180⟩,⟨-2612,-2240,4096⟩,⟨-3658,4096,681⟩⟩,9471328,8800566,8427757,30⟩,
⟨2 ^ 16 * pk2 240 81 [[37606,3985,290,24,2,1]],⟨⟨-4096,-2182,-3288⟩,⟨-2630,-2466,4096⟩,⟨-3766,4096,715⟩⟩,15138350,15632395,15057537,28⟩,
⟨2 ^ 16 * pk2 240 81 [[39866,4197,270,17]],⟨⟨-4096,-2182,-3288⟩,⟨-2630,-2466,4096⟩,⟨-3766,4096,715⟩⟩,23527872,25140653,23402273,25⟩]
set_option maxRecDepth 100000 in
def fsD_6 : Sf := ⟨⟨(2 : ℤ) ^ 29 * pk2 240 81 [[1236250300327850561,71178165197305220,-4279358466765905,324255654905935,-26110313620353,4811608859065,-1655327045234,73952052502,36943301926,-1963889016,73102601,-9528041,2353406,-605143,-87052,11609,-498,12,-6,1],[-3970676226306,887697951809,137908951128,-7067234625,-48419049,6335471,-4419471,-9787154,-416947,85939,-3583,-165,-34,18,-2,-1],[-117975182,-31200430,-192295,154239,-8370,-1336,192,51,-23,-2],[706,-73,-53,-2]],(2 : ℤ) ^ 29 * pk2 240 81 [[4030662916542364940,-358538896542814628,21851309926119251,-1688910277823257,163062677584970,-24968700425595,2666384949560,10029492544,4134834130,-513247534,34846396,-4344560,-138171,-483039,43391,-2102,125,-28,1],[19256122897998,-1050042798890,115331943643,-11551021303,958156392,-141972535,612924,-4905941,433516,-26186,1172,-405,31,-7,-2],[-29093956,-12007683,1044305,-86400,1885,-1396,84,-81,-9],[-361,-215,-17]],(2 : ℤ) ^ 29 * pk2 240 81 [[9534415644288470558,-401585555169308692,29746393643456088,-2574125535258243,323565641681321,-48158043412760,9274939344361,38907042762,-11205948072,1500952582,-83981695,13453467,-2035382,406059,18588,-1052,76,-19,3],[49180133583089,387955743772,-44077689982,7621351580,-197519880,43372602,-1329090,5430521,109003,-3179,-458,-43,12,-10],[67782992,17078917,94012,6525,-3873,482,-155,-57,-1],[-663,-102,-3]],93223706,121644241,97522545⟩,⟨⟨-3731,-2008,-3782⟩,⟨-2481,-2776,4096⟩,⟨-4096,4096,1103⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_5 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[42874,4273,264,15,1]],⟨⟨-4096,-2182,-3288⟩,⟨-2630,-2466,4096⟩,⟨-3766,4096,715⟩⟩,35428327,37897600,35288341,24⟩,
⟨2 ^ 16 * pk2 240 81 [[46840,4332,293,16,1],[-1]],⟨⟨-3731,-2008,-3782⟩,⟨-2481,-2776,4096⟩,⟨-4096,4096,1103⟩⟩,53467658,69997990,56041582,17⟩,
⟨2 ^ 16 * pk2 240 81 [[51897,4308,356,21,1]],⟨⟨-3731,-2008,-3782⟩,⟨-2481,-2776,4096⟩,⟨-4096,4096,1103⟩⟩,69881389,91486273,73245467,17⟩]
set_option maxRecDepth 100000 in
def fsD_7 : Sf := ⟨⟨(2 : ℤ) ^ 30 * pk2 240 81 [[300532364847226616,37721731646262025,-243081611787160,25721478586120,6034744527331,1519058961122,-59630947383,-4624358741,11411632519,430303840,-11574675,2240402,484456,1155,-27386,561,189,-8,-1],[-1450144807496,6590701865,42085446036,1058867894,-131180625,4826311,1759892,-1847564,-336007,3144,739,-167,-28,1],[-23971662,-10388408,-1029440,-3691,-1281,-895,-65,20,-2,-1],[279,54,-7,-2]],(2 : ℤ) ^ 30 * pk2 240 81 [[993224946716357109,-82729465278124451,403423709268455,-40870929765421,-15565147864422,-1884092979996,396481720185,19555830002,1649628233,-258846637,32049387,-7584647,816734,-115960,4218,-106,31,-2,-1],[4307597597285,-655619107570,30152962716,-3947446635,122841649,-54326381,8512242,-1829093,9048,-5532,291,-132,1],[4089926,-8925519,50896,-39544,1083,-673,71,-8,-1],[117,-30,-1]],(2 : ℤ) ^ 30 * pk2 240 81 [[4844490193158441612,-234120977510159277,13911226185346001,-1466918452425852,133000750764114,-25903229159121,3961314678551,11468396147,-5960146096,357193742,-33143003,667728,-630739,79729,7165,-1135,-7,-13],[24204193395461,6571994050,-14469931280,-775253032,-87380338,-43332849,-769790,1120889,-6880,-11546,-1024,-142,-9,-4],[27437146,4405726,-257613,-37285,-5789,-446,-117,-27,-2],[-248,-47,-6]],164348736,271881124,168315246⟩,⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_6 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[58181,4044,437,30,4]],⟨⟨-3731,-2008,-3782⟩,⟨-2481,-2776,4096⟩,⟨-4096,4096,1103⟩⟩,93223737,136471676,97522578,12⟩,
⟨2 ^ 16 * pk2 240 81 [[65689,3353,486,43,5,1],[-1]],⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩,124448670,207916633,127953261,8⟩,
⟨2 ^ 16 * pk2 240 81 [[74857,2242,418,55,5,1]],⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩,141158098,235833104,145133242,8⟩]
set_option maxRecDepth 100000 in
def fsD_8 : Sf := ⟨⟨(2 : ℤ) ^ 30 * pk2 240 81 [[198601377546837122,37602576721804739,2383499722267320,144736486912493,14766990505835,3166756736668,318609160136,34294815940,11214881147,1462300249,130744109,11992093,1689335,207456,7775,1471,378,50,4],[-1312182748372,-105766781094,24438545748,3263327535,160701677,4762493,2306535,-871620,-308772,-25971,-939,-120,-44,-5,-1],[-15191133,-8595531,-1550058,-137356,-10548,-1638,-270,-16,-3,-1],[250,82,4,-1]],(2 : ℤ) ^ 30 * pk2 240 81 [[353017126991883919,-9737555225220589,-956411113787919,-28781847595663,-6760001111453,-1087634394671,253596503754,22777220107,6058255980,122318835,60042155,-1607235,620469,29885,8548,746,166,16,2],[674459238274,-238486302038,6574499332,-1341082453,71867113,-29799560,4704926,-554807,-44642,-11068,-175,-114,-7,-2],[2232056,-4138291,-366188,-56609,-2485,-615,-23,-9],[106,17,4]],(2 : ℤ) ^ 30 * pk2 240 81 [[4302007249223115361,-217010735440791971,10801312766552706,-1440743039417755,96439240541014,-27869846497487,3665358431436,-21389712161,2992317068,-232452784,41828271,-6606570,150398,91928,6701,-246,23,-1],[22327874134417,-387329298674,10999318763,-4614736128,-112905291,-114200566,3418801,188274,-66719,-12396,-1212,-166,-23,-4],[34916863,-448866,-445713,-60271,-7442,-936,-155,-23,-2],[-91,-20,-3]],314729947,439197333,227063210⟩,⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_7 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[87304,1079,192,57,4,1]],⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩,164348789,296980255,168315300,5⟩,
⟨2 ^ 16 * pk2 240 81 [[99817,481,-95,42,2,1]],⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩,232461813,354432358,182104575,5⟩,
⟨2 ^ 16 * pk2 240 81 [[116780,959,-237,34,2,1],[-1]],⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩,273782782,383469319,197023541,8⟩]
set_option maxRecDepth 100000 in
def fsD_9 : Sf := ⟨⟨(2 : ℤ) ^ 31 * pk2 240 81 [[94844931367042790,22635203135562563,2882735680732757,417963579975401,76213559725708,17371764280786,4074326105315,1025956985792,277637811455,70346377251,15421417611,3115250221,640689209,137679073,30495462,6847705,1530908,335571,73240,15945,3468,758,167,37,8,2],[-788997535782,-163638562972,-22609664703,-5269146247,-1257417342,-298061928,-71428652,-19022005,-5210562,-1268661,-266155,-56291,-12793,-2986,-701,-165,-39,-9,-2],[-7238423,-4715873,-1185098,-219878,-42318,-9160,-2140,-513,-133,-36,-9,-2],[171,87,21,5,1]],(2 : ℤ) ^ 31 * pk2 240 81 [[49960988822576190,2192532815216682,133885276159363,36063855480548,5319511422995,1480154612362,338785818697,27540438714,21366374525,33963561044,6631312293,1341167233,267232014,55622797,11808578,2516156,472957,87707,24906,5928,1402,322,74,17,4,1],[-101277163843,17535909193,-18800335796,-3496266720,-691227978,-153204359,-35524526,-9366063,-2565135,-438789,-46953,-17619,-4527,-1189,-299,-75,-19,-5,-1],[845989,-137232,-182259,-73435,-12900,-2631,-582,-140,-36,-8,-2],[39,25,7,2]],(2 : ℤ) ^ 31 * pk2 240 81 [[1595707509550409620,-92509621021118973,2343826977097030,-1274330573216760,-106275168292824,-48234831526690,-7977606921463,-3121855292846,-702257443001,94512639591,6120957404,2155368172,355117538,83688808,15839572,3499505,592866,83877,19986,3722,771,158,34,7,2],[9715042899780,590372898216,-86165272513,-8478666071,-2542147685,-542997036,-133058751,-36808798,-9786960,-501777,-25908,-9424,-1522,-386,-95,-26,-7,-2],[26384638,5805622,-339262,-99211,-17200,-3886,-907,-230,-59,-11,-2],[41,34,8,1]],889146624,976083423,608202131⟩,⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_8 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[135145,2543,-102,66,8,2,1]],⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩,314730045,439197468,227387178,12⟩,
⟨2 ^ 16 * pk2 240 81 [[160834,5423,459,193,35,7,1],[-1]],⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩,380199406,530558230,274687694,18⟩,
⟨2 ^ 16 * pk2 240 81 [[184762,9750,1999,629,158,42,11,4,1],[-1,-1]],⟨⟨-3219,-1871,-4096⟩,⟨-2089,-2902,3918⟩,⟨-4096,4096,1603⟩⟩,641169402,704438089,437320155,20⟩]
set_option maxRecDepth 100000 in
def fsD_10 : Sf := ⟨⟨(2 : ℤ) ^ 39 * pk2 240 81 [[513363596299850,81778479425810,25653808000,-758620846604,-48446665149,45251339,-1150380379,-168325220,82474249,28997614,5063181,697574,101132,15837,2355,361,66,14,3],[-1640920818,586709442,153142069,-19561215,-6891057,-449016,-2377,-17509,-4384,-112,72,6,-1],[-91525,-31799,664,1168,54,-21,-1,1],[1]],(2 : ℤ) ^ 39 * pk2 240 81 [[91341010145269,30982295609997,5633401145888,934851745998,156821397614,28137068577,5588840523,1207732107,272411115,55263741,9777170,1623595,274948,48480,8585,1491,254,43,7,1],[-1377307586,-524546789,-119755434,-24012062,-3447637,-399938,-77847,-21878,-4643,-642,-64,-7,-1],[906,1434,1092,185,-25,-10,-1]],(2 : ℤ) ^ 39 * pk2 240 81 [[3634700927778348,616574567176811,23876438113454,-571297716248,370579992178,117661149383,16267238753,3080354438,254636215,-19828195,-5983860,-774436,-136480,-33267,-7102,-1448,-267,-44,-7,-1],[-16005014772,1227263751,738098158,73333021,3344151,623954,213139,39003,9047,1664,217,26,4,1],[-15085,-35425,-5763,-119,48,5]],116227422299,245279768301,382091393539⟩,⟨⟨-4096,-444,-146⟩,⟨-605,-1956,-99⟩,⟨-1018,4096,4096⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_9 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[215079,14571,6065,2302,853,326,129,51,21,9,4,2,1],[-1]],⟨⟨4096,0,0⟩,⟨0,4096,0⟩,⟨0,0,4096⟩⟩,1752835245,1726796747,2103255099,79⟩,
⟨2 ^ 16 * pk2 240 81 [[254890,-50279,-2794,-1513,-508,-216,-87,-37,-16,-7,-3,-2,-1],[3]],⟨⟨-4096,-385,-200⟩,⟨-331,-2419,-66⟩,⟨-1249,4096,4096⟩⟩,6844548420,11553555131,20728745934,50⟩,
⟨2 ^ 16 * pk2 240 81 [[307247,-274653,2419,-2845,-717,-197,-58,-19,-6,-2,-1],[12]],⟨⟨-4096,-444,-146⟩,⟨-605,-1956,-99⟩,⟨-1018,4096,4096⟩⟩,16743504668,35282772052,55021681930,122⟩]
set_option maxRecDepth 100000 in
def fsD_11 : Sf := ⟨⟨(2 : ℤ) ^ 46 * pk2 240 81 [[7645297770106,546744394310,-43701462178,-12417346608,-1070183436,-137227350,-29456628,-9077217,29426,270052,72116,7636,583,31,3,-1,-1],[-2729585,7458897,5647463,610108,-59314,-29452,-3896,-525,-60,-11,0,1],[-2646,-411,57,24,6,1]],(2 : ℤ) ^ 46 * pk2 240 81 [[1590777349862,63506994725,13789758553,883525717,239400799,45898181,7771602,617430,837930,232424,47786,6239,852,121,22,3],[-997668,-1334782,1205926,33678,-49328,-13780,-2087,-330,-45,-10,-1],[-719,-41,24,7,2]],(2 : ℤ) ^ 46 * pk2 240 81 [[16856996307939,4734122666049,284894052016,-25793734056,3478238598,945778681,75092349,24592867,6423646,341599,-28177,2184,870,-11,0,-1,-1],[-115710322,9889453,4478136,-2240018,-262942,26206,792,-525,23,4,-1],[-330,-315,42,6,-3]],31345124823482,14549433723118,15266398524481⟩,⟨⟨-39,2147,4096⟩,⟨-175,4096,1340⟩,⟨-4096,0,1668⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_10 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[314223,-148777,8149,-8115,-1758,-933,-403,-191,-91,-45,-22,-11,-6,-3,-2,-1],[4,0,1]],⟨⟨-141,-1392,4096⟩,⟨-338,-4096,868⟩,⟨4096,0,1323⟩⟩,634546890857,133853875157,143438321331,107⟩,
⟨2 ^ 16 * pk2 240 81 [[281396,-24276,16484,3147,1749,785,369,178,87,44,22,11,6,3,2,1],[0,-2]],⟨⟨-65,-1754,4096⟩,⟨-69,-4096,1094⟩,⟨4096,0,1508⟩⟩,3477264130606,1306262084415,1253096522037,96⟩,
⟨2 ^ 16 * pk2 240 81 [[235750,-20039,9256,871,399,119,38,12,4,1],[0,-1]],⟨⟨-39,2147,4096⟩,⟨-175,4096,1340⟩,⟨-4096,0,1668⟩⟩,16310317680995,7505974322212,7855768570246,41⟩]
set_option maxRecDepth 100000 in
def fsD_12 : Sf := ⟨⟨(2 : ℤ) ^ 49 * pk2 240 81 [[1855901417107,73876439028,-8754567044,-857465864,43636998,-9937524,-941258,-1101302,-29752,-27641,3794,287,4,-4,1],[-1769933,1160112,-1366246,-172370,28606,1784,-224,-53,5,2],[-1104,-129,26,-2]],(2 : ℤ) ^ 49 * pk2 240 81 [[566019531171,-19987519565,1220505846,228162324,-7726291,380556,-84608,-548404,12132,-11760,2833,-14,8],[31492,-172213,-727992,-13075,15212,-351,20,-16,3,1],[-471,-17,11,-2,1]],(2 : ℤ) ^ 49 * pk2 240 81 [[1846034330123,423767077997,42388877154,-4660888330,-153231402,67704953,-2797773,-583645,300656,18516,445,-580,70,-2],[-9768128,570035,1124317,210696,-11599,-2171,360,-34,1,1],[-306,-17,-2,1,1]],213171077161084,103271423911693,208308334927423⟩,⟨⟨62,2275,4096⟩,⟨-118,4096,1358⟩,⟨-4096,41,1704⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_11 : List SF := [
⟨2 ^ 16 * pk2 240 81 [[199578,-24099,5700,56,87,16,3,1],[0,0,-1]],⟨⟨-39,2147,4096⟩,⟨-175,4096,1340⟩,⟨-4096,0,1668⟩⟩,31345134227054,14549438087966,19938119118463,41⟩,
⟨2 ^ 16 * pk2 240 81 [[167975,-22930,3856,-89,34,3,1],[0,-1]],⟨⟨-39,2147,4096⟩,⟨-175,4096,1340⟩,⟨-4096,0,1668⟩⟩,59784234116467,27749985264485,45945367079813,41⟩,
⟨2 ^ 16 * pk2 240 81 [[140579,-19029,2688,-119,20,1]],⟨⟨62,2275,4096⟩,⟨-118,4096,1358⟩,⟨-4096,41,1704⟩⟩,114212007913086,54866021255687,111522260099323,39⟩]
set_option maxRecDepth 100000 in
def fsD_13 : Sf := ⟨⟨(2 : ℤ) ^ 50 * pk2 240 81 [[1099511627774,11,-5,-7,6,14,-1,13,2,-13,-9,-15,-17,-5,-1],[-7,8,8,8,-13,10,-6,4,13],[10,13,5,-2]],(2 : ℤ) ^ 50 * pk2 240 81 [[366140049949,-34925735425,4797127358,2017572,-22825925,7638917,-868107,51204,-13161,1445,-3,-44,5,-4],[587756,-497942,-927,7928,-1702,311,-15,2,7,-1],[33,6,1,-1]],(2 : ℤ) ^ 50 * pk2 240 81 [[942195750470,185613073611,27583756429,-3168632318,-92292114,39288974,-2892780,-133319,44434,17025,-2562,-18,39,-4,1],[-4338378,-173313,729496,16701,-13816,1075,18,-14,-2,-1],[-99,-79,-5,1]],391804146029484,191197526553130,383539767185898⟩,⟨⟨62,2275,4096⟩,⟨-118,4096,1358⟩,⟨-4096,41,1704⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_12 : List SF := [
⟨pk2 240 81 [[6281995518,-1939370904,402728442,-34241544,3906773,89524,-30608,36161,-4094,1416,-228,27,-3],[43563,-36875,35343,-1104,-230,67,-11,3],[24]],⟨⟨62,2275,4096⟩,⟨-118,4096,1358⟩,⟨-4096,41,1704⟩⟩,213171141112624,103271454893227,208308397420135,38⟩]
set_option maxRecDepth 100000 in
def stD_13 : St := fsD_13.out
def runD_0 : runF fd cfgD dtD_0 fsD_0 fsD_1 = true := by decide +kernel
def runD_1 : runF fd cfgD dtD_1 fsD_1 fsD_2 = true := by decide +kernel
def runD_2 : runF fd cfgD dtD_2 fsD_2 fsD_3 = true := by decide +kernel
def runD_3 : runF fd cfgD dtD_3 fsD_3 fsD_4 = true := by decide +kernel
def runD_4 : runF fd cfgD dtD_4 fsD_4 fsD_5 = true := by decide +kernel
def runD_5 : runF fd cfgD dtD_5 fsD_5 fsD_6 = true := by decide +kernel
def runD_6 : runF fd cfgD dtD_6 fsD_6 fsD_7 = true := by decide +kernel
def runD_7 : runF fd cfgD dtD_7 fsD_7 fsD_8 = true := by decide +kernel
def runD_8 : runF fd cfgD dtD_8 fsD_8 fsD_9 = true := by decide +kernel
def runD_9 : runF fd cfgD dtD_9 fsD_9 fsD_10 = true := by decide +kernel
def runD_10 : runF fd cfgD dtD_10 fsD_10 fsD_11 = true := by decide +kernel
def runD_11 : runF fd cfgD dtD_11 fsD_11 fsD_12 = true := by decide +kernel
def runD_12 : runF fd cfgD dtD_12 fsD_12 fsD_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def kD : cfgOk cfgD = true := by decide +kernel
set_option maxRecDepth 100000 in
def iD : iniOk fd cfgD bxD stD_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goD : Goes fd cfgD stD_0 stD_13 :=
  GoesF.goes (((((((((((((goesF_of kD (by simp [dtD_0]) runD_0).trans
    (goesF_of kD (by simp [dtD_1]) runD_1)).trans
    (goesF_of kD (by simp [dtD_2]) runD_2)).trans
    (goesF_of kD (by simp [dtD_3]) runD_3)).trans
    (goesF_of kD (by simp [dtD_4]) runD_4)).trans
    (goesF_of kD (by simp [dtD_5]) runD_5)).trans
    (goesF_of kD (by simp [dtD_6]) runD_6)).trans
    (goesF_of kD (by simp [dtD_7]) runD_7)).trans
    (goesF_of kD (by simp [dtD_8]) runD_8)).trans
    (goesF_of kD (by simp [dtD_9]) runD_9)).trans
    (goesF_of kD (by simp [dtD_10]) runD_10)).trans
    (goesF_of kD (by simp [dtD_11]) runD_11)).trans
    (goesF_of kD (by simp [dtD_12]) runD_12))
set_option maxRecDepth 100000 in
theorem okD : RunOk fd cfgD bxD stD_0 stD_13 := ⟨kD, iD, by decide +kernel, goD⟩
def f0 : finOk fd cfgA stA_13 ggH (2 ^ 40) bxA.dI = true := by decide +kernel
def m0 : cmpt cfgA bxA stA_0 ggH (2 ^ 40) = true := by decide +kernel
def v0 : cov cfgA stA_13 bxA = true := by decide +kernel
theorem ar0 : ArOk fd cfgA stA_13 cfgA bxA stA_0 ggH (2 ^ 40) := ⟨rfl, f0, m0, v0⟩
def f1 : finOk fd cfgA stA_13 ggH (2 ^ 40) bxB.dI = true := by decide +kernel
def m1 : cmpt cfgB bxB stB_0 ggH (2 ^ 40) = true := by decide +kernel
def v1 : cov cfgA stA_13 bxB = true := by decide +kernel
theorem ar1 : ArOk fd cfgA stA_13 cfgB bxB stB_0 ggH (2 ^ 40) := ⟨rfl, f1, m1, v1⟩
def f2 : finOk fd cfgB stB_13 ggC1 (2 ^ 40) bxC1.dI = true := by decide +kernel
def m2 : cmpt cfgC1 bxC1 stC1_0 ggC1 (2 ^ 40) = true := by decide +kernel
def v2 : cov cfgB stB_13 bxC1 = true := by decide +kernel
theorem ar2 : ArOk fd cfgB stB_13 cfgC1 bxC1 stC1_0 ggC1 (2 ^ 40) := ⟨rfl, f2, m2, v2⟩
def f3 : finOk fd cfgC1 stC1_8 ggC2 (2 ^ 40) bxC2.dI = true := by decide +kernel
def m3 : cmpt cfgC2 bxC2 stC2_0 ggC2 (2 ^ 40) = true := by decide +kernel
def v3 : cov cfgC1 stC1_8 bxC2 = true := by decide +kernel
theorem ar3 : ArOk fd cfgC1 stC1_8 cfgC2 bxC2 stC2_0 ggC2 (2 ^ 40) := ⟨rfl, f3, m3, v3⟩
def f4 : finOk fd cfgC2 stC2_41 ggC3 (2 ^ 40) bxC3.dI = true := by decide +kernel
def m4 : cmpt cfgC3 bxC3 stC3_0 ggC3 (2 ^ 40) = true := by decide +kernel
def v4 : cov cfgC2 stC2_41 bxC3 = true := by decide +kernel
theorem ar4 : ArOk fd cfgC2 stC2_41 cfgC3 bxC3 stC3_0 ggC3 (2 ^ 40) := ⟨rfl, f4, m4, v4⟩
def f5 : finOk fd cfgC3 stC3_24 ggC4 (2 ^ 40) bxC4.dI = true := by decide +kernel
def m5 : cmpt cfgC4 bxC4 stC4_0 ggC4 (2 ^ 40) = true := by decide +kernel
def v5 : cov cfgC3 stC3_24 bxC4 = true := by decide +kernel
theorem ar5 : ArOk fd cfgC3 stC3_24 cfgC4 bxC4 stC4_0 ggC4 (2 ^ 40) := ⟨rfl, f5, m5, v5⟩
def f6 : finOk fd cfgC4 stC4_12 ggD (2 ^ 40) bxD.dI = true := by decide +kernel
def m6 : cmpt cfgD bxD stD_0 ggD (2 ^ 40) = true := by decide +kernel
def v6 : cov cfgC4 stC4_12 bxD = true := by decide +kernel
theorem ar6 : ArOk fd cfgC4 stC4_12 cfgD bxD stD_0 ggD (2 ^ 40) := ⟨rfl, f6, m6, v6⟩
def f7 : finOk fd cfgD stD_13 ggH (2 ^ 40) bxA.dI = true := by decide +kernel
def m7 : cmpt cfgA bxA stA_0 ggH (2 ^ 40) = true := by decide +kernel
def v7 : cov cfgD stD_13 bxA = true := by decide +kernel
theorem ar7 : ArOk fd cfgD stD_13 cfgA bxA stA_0 ggH (2 ^ 40) := ⟨rfl, f7, m7, v7⟩
def f8 : finOk fd cfgD stD_13 ggH (2 ^ 40) bxB.dI = true := by decide +kernel
def m8 : cmpt cfgB bxB stB_0 ggH (2 ^ 40) = true := by decide +kernel
def v8 : cov cfgD stD_13 bxB = true := by decide +kernel
theorem ar8 : ArOk fd cfgD stD_13 cfgB bxB stB_0 ggH (2 ^ 40) := ⟨rfl, f8, m8, v8⟩
set_option maxRecDepth 100000 in
theorem fd_ok : FdOk fd := Fd.ok_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem chaotic : OMA.S_chem_chaos_needs_unstable_equilibrium.Chaotic (OMA.S_chem_chaos_needs_unstable_equilibrium.field (sysP fd)) := by
  obtain ⟨Φ, C⟩ := exists_CF fd_ok
  obtain ⟨h1, h2, h3⟩ := chaos_data C
  exact ⟨_, Φ, h1, h2, h3, ent7_of C okA okB okC1 okC2 okC3 okC4 okD ar0 ar1 ar2 ar3 ar4 ar5 ar6 ar7 ar8 rfl
    (by decide +kernel)⟩
end Chem

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_chem_chaos_needs_unstable_equilibrium.main) := fun H => by
  obtain ⟨p, -, hp, -⟩ := H (Chem.sysP Chem.fd) (Chem.sysP_cds (by decide +kernel))
    (fun i d hd => Chem.sysP_deg (F := Chem.fd) i d hd)
    (by
      show ∑ i, (Chem.sysP Chem.fd i).support.card ≤ 7
      simp only [Chem.sysP_card (F := Chem.fd) (by decide)]
      decide +kernel) Chem.chaotic
  exact Chem.no_eq p fun i => congrFun hp i
