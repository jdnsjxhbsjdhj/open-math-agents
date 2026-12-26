import FormalConjectures.ErdosProblems.«103»

-- Reduction Erdos103.erdos_103.R3 of Erdős Problem 103
-- Credit: @Ethant35
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Erdős 103. Quadratic translations of planar cuts and finite net comparison -/

namespace OMA.R_Erdos103_erdos_103_R3

open Filter Finset Erdos103 EuclideanGeometry
open scoped Classical Topology RealInnerProductSpace

/-
For a cut S, translate just S. A direction v is weakly feasible when
the first derivative of every active distance has the right sign.
A straight translation can fail when a diameter is tangent. In the
plane all tangent diameters across the cut have the same directed
difference. A quadratic correction toward that diameter makes every
crossing constraint strict.

For the obstructed case only a finite packing comparison remains at
each scale. On any s-net of the radius n disk, relax the minimum distance
to 1-2s and allow diameter error 2(n+1)s relative to other packings on
that same net. The required gap between distance matrices up to relabelling
may depend on n and the family size, but must survive arbitrarily fine nets.
The diameter bound n comes from collinear unit-spaced points. Moving each
point by less than s changes each distance by at most 2s. Rescaling a
relaxed packing costs at most 2ns in the comparison with the true optimum.
-/

/-- A finite planar motion lemma, proved below. -/
def H1 : Prop :=
  ∀ (A S : Finset ℝ²) (D : ℝ), 1 < D → S ⊆ A →
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) →
    (∀ x ∈ S, ∀ y ∈ A \ S, 1 ≤ dist x y) →
    ∀ v : ℝ², v ≠ 0 →
    (∀ x ∈ S, ∀ y ∈ A \ S, dist x y = 1 → 0 ≤ inner ℝ (x-y) v) →
    (∀ x ∈ S, ∀ y ∈ A \ S, dist x y = D → inner ℝ (x-y) v ≤ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ u : ℝ², ‖u‖ < ε ∧
      ∀ x ∈ S, ∀ y ∈ A \ S, 1 < dist (x+u) y ∧ dist (x+u) y < D

/-- The remaining approximation problem, only when every direction
of translation across every proper cut has a strict obstruction. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
    (∀ A : Finset ℝ², IsMinimiser n A → 1 < Metric.diam (A : Set ℝ²) →
      ∀ S : Finset ℝ², S ⊆ A → S.Nonempty → (A \ S).Nonempty →
      ∀ v : ℝ², v ≠ 0 → ∃ x ∈ S, ∃ y ∈ A \ S,
        (dist x y = 1 ∧ inner ℝ (x-y) v < 0) ∨
        (dist x y = Metric.diam (A : Set ℝ²) ∧ 0 < inner ℝ (x-y) v)) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → ∃ s : ℝ, 0 < s ∧ s ≤ η ∧
      ∀ T : Finset ℝ², (∀ y ∈ T, ‖y‖ ≤ (n:ℝ)) →
      (∀ x : ℝ², ‖x‖ ≤ (n:ℝ) → ∃ y ∈ T, dist x y < s) →
      ∃ F : Fin m → Fin n → ℝ², (∀ i a, F i a ∈ T) ∧
        (∀ i a b, a ≠ b → 1 - 2*s ≤ dist (F i a) (F i b)) ∧
        (∀ i a b, dist (F i a) (F i b) ≤ (n:ℝ) + 2*s ∧
          ∀ P : Fin n → ℝ², (∀ k, P k ∈ T) →
          (∀ u v, u ≠ v → 1 - 2*s ≤ dist (P u) (P v)) →
          ∃ u v, dist (F i a) (F i b) ≤ dist (P u) (P v) + 2*((n:ℝ)+1)*s) ∧
        ∀ i j, i ≠ j → ∀ σ : Equiv.Perm (Fin n), ∃ a b,
          δ ≤ |dist (F i a) (F i b) - dist (F j (σ a)) (F j (σ b))|

theorem perp_same_length {x y v : ℝ²} (hv : v ≠ 0) (hx : ⟪x,v⟫ = 0)
    (hy : ⟪y,v⟫ = 0) (hxy : ‖x‖ = ‖y‖) : x=y ∨ x = -y := by
  have hgram : (‖x‖^2*‖y‖^2-⟪x,y⟫^2)*‖v‖^2 =
      ‖x‖^2*⟪y,v⟫^2 + ‖y‖^2*⟪x,v⟫^2 - 2*⟪x,y⟫*⟪x,v⟫*⟪y,v⟫ := by
    simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two,
      Real.inner_apply]
    ring
  rw [hx,hy,hxy] at hgram
  have hp : (‖y‖^2-⟪x,y⟫)*(‖y‖^2+⟪x,y⟫) = 0 := by
    apply (mul_eq_zero.mp (show (‖y‖^2-⟪x,y⟫)*(‖y‖^2+⟪x,y⟫)*‖v‖^2 = 0 by
      linear_combination hgram)).resolve_right
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  rcases mul_eq_zero.mp hp with h|h
  · left
    have he := norm_sub_sq_real x y
    rw [hxy] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [he,h]))
  · right
    have he := norm_add_sq_real x y
    rw [hxy] at he
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (by nlinarith only [he,h]))

private theorem same_tangent {A S : Finset ℝ²} {D : ℝ}
    (hs : S ⊆ A) (hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    {x y a b v : ℝ²} (hv : v ≠ 0)
    (hx : x ∈ S) (hy : y ∈ A \ S) (ha : a ∈ S) (hb' : b ∈ A \ S)
    (hxy : dist x y = D) (hab : dist a b = D)
    (ht : ⟪x-y,v⟫ = 0) (ht' : ⟪a-b,v⟫ = 0) : x-y = a-b := by
  rw [dist_eq_norm] at hxy hab
  rcases perp_same_length hv ht ht' (hxy.trans hab.symm) with h|h
  · exact h
  · have h1 := hb x (hs hx) a (hs ha)
    have h2 := hb y (mem_sdiff.mp hy).1 b (mem_sdiff.mp hb').1
    rw [dist_eq_norm] at h1 h2
    have hp := parallelogram_law_with_norm ℝ (x-b) (x-y)
    have he : x-b+(x-y) = x-a := by rw [h]; abel
    rw [he,show x-b-(x-y) = y-b by abel,hxy] at hp
    have hz : x=b := sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith only [hp,pow_le_pow_left₀ (norm_nonneg _) h1 2,
        pow_le_pow_left₀ (norm_nonneg _) h2 2]))
    exact ((mem_sdiff.mp hb').2 (hz ▸ hx)).elim

/-- A single acceleration works for all tangencies. There is room
between 1/(2D²) and 1/(2D), precisely because the diameter exceeds one. -/
private theorem correction {A S : Finset ℝ²} {D : ℝ} (hD : 1 < D)
    (hs : S ⊆ A) (hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) {v : ℝ²} (hv : v ≠ 0) :
    ∃ w : ℝ²,
      (∀ x ∈ S, ∀ y ∈ A \ S, dist x y = 1 → 0 < 2*⟪x-y,w⟫ + ‖v‖^2) ∧
      (∀ x ∈ S, ∀ y ∈ A \ S, dist x y = D → ⟪x-y,v⟫ = 0 →
        2*⟪x-y,w⟫ + ‖v‖^2 < 0) := by
  have hvn := norm_pos_iff.mpr hv
  by_cases h : ∃ a ∈ S, ∃ b ∈ A \ S, dist a b = D ∧ ⟪a-b,v⟫ = 0
  · obtain ⟨a,ha,b,hb',hab,ht⟩ := h
    let c := ‖v‖^2/(D*(D+1))
    have hpos : 0 < D := by linarith
    have hc : 0 < c := by unfold c; positivity
    have hcv : c*(D*(D+1)) = ‖v‖^2 := div_mul_cancel₀ _ (by positivity)
    have hmargin : 0 < c*D*(D-1) := mul_pos (by positivity) (by linarith)
    refine ⟨(-c) • (a-b),?_,?_⟩
    · intro x _ y _ hxy
      rw [real_inner_smul_right]
      have hle := (le_abs_self _).trans (abs_real_inner_le_norm (x-y) (a-b))
      rw [←dist_eq_norm,←dist_eq_norm,hxy,hab,one_mul] at hle
      linarith only [mul_le_mul_of_nonneg_left hle hc.le,hcv,hmargin]
    · intro x hx y hy hxy ht'
      rw [same_tangent hs hb hv hx hy ha hb' hxy hab ht' ht,real_inner_smul_right,
        real_inner_self_eq_norm_sq,←dist_eq_norm,hab]
      linarith only [hcv,hmargin]
  · refine ⟨0,?_,?_⟩
    · intros
      simpa using sq_pos_of_pos hvn
    · intro x hx y hy hxy ht
      exact (h ⟨x,hx,y,hy,hxy,ht⟩).elim

private theorem positive_tail {a : ℝ} (f : ℝ → ℝ) (hf : Continuous f)
    (ha : 0 ≤ a) (hz : a = 0 → 0 < f 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t*(2*a+t*f t) := by
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  rcases ha.eq_or_lt with he|hlt
  · have hp := (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (lt_mem_nhds (hz he.symm))
    filter_upwards [hpos,hp] with t ht hft
    rw [←he]
    positivity
  · have hh : Continuous (fun t : ℝ => 2*a+t*f t) := by fun_prop
    have hp := (hh.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (lt_mem_nhds (show 0 < (fun t : ℝ => 2*a+t*f t) 0 by simpa using hlt))
    filter_upwards [hpos,hp] with t ht hft
    exact mul_pos ht hft

theorem free_cut : H1 := by
  intro A S D hD hs hb hu v hv hunit hdiam ε hε
  obtain ⟨w,hw1,hwD⟩ := correction hD hs hb hv
  let u : ℝ → ℝ² := fun t => t • (v+t • w)
  have cu : Continuous u := by unfold u; fun_prop
  have u0 : u 0 = 0 := by simp [u]
  have heps : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖u t‖ < ε :=
    (cu.norm.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (by simpa [u0] using hε))
  have hgood : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S, ∀ y ∈ A \ S,
      1 < dist (x+u t) y ∧ dist (x+u t) y < D := by
    refine (S.eventually_all).mpr ?_
    intro x hx
    refine ((A \ S).eventually_all).mpr ?_
    intro y hy
    let f : ℝ → ℝ := fun t => 2*⟪x-y,w⟫+‖v+t • w‖^2
    have cf : Continuous f := by unfold f; fun_prop
    have hf0 : f 0 = 2*⟪x-y,w⟫+‖v‖^2 := by simp [f]
    have hdist : Continuous (fun t => dist (x+u t) y) := by fun_prop
    have hid (t : ℝ) : dist (x+u t) y ^ 2 = dist x y ^ 2 +
        t*(2*⟪x-y,v⟫+t*f t) := by
      rw [dist_eq_norm,dist_eq_norm,show x+u t-y=x-y+u t by abel,norm_add_sq_real]
      unfold u f
      rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,norm_smul,
        mul_pow,Real.norm_eq_abs,sq_abs]
      ring
    apply Filter.Eventually.and
    · rcases (hu x hx y hy).eq_or_lt with he|hl
      · have hk := positive_tail f cf (hunit x hx y hy he.symm)
          (fun _ => by rw [hf0]; exact hw1 x hx y hy he.symm)
        filter_upwards [hk] with t ht
        have h := hid t
        rw [← he] at h
        nlinarith only [h,ht,(show 0 ≤ dist (x+u t) y from dist_nonneg)]
      · exact (hdist.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
          (lt_mem_nhds (by simpa [u0] using hl))
    · rcases (hb x (hs hx) y (mem_sdiff.mp hy).1).eq_or_lt with he|hl
      · have hk := positive_tail (fun t => -f t) cf.neg
          (neg_nonneg.mpr (hdiam x hx y hy he)) (fun h => by
            rw [hf0]
            exact neg_pos.mpr (hwD x hx y hy he (neg_eq_zero.mp h)))
        filter_upwards [hk] with t ht
        have h := hid t
        rw [he] at h
        nlinarith only [h,ht,hD]
      · exact (hdist.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
          (gt_mem_nhds (by simpa [u0] using hl))
  obtain ⟨t,ht,hb'⟩ := (heps.and hgood).exists
  exact ⟨u t,ht,hb'⟩

private theorem sep_iff (x y : ℝ²) : 1 ≤ edist x y ↔ 1 ≤ dist x y := by
  rw [edist_dist,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff dist_nonneg]

private theorem shifted_min {n : ℕ} {A S : Finset ℝ²} (hA : IsMinimiser n A)
    (_hs : S ⊆ A) {u : ℝ²} (hu : ∀ x ∈ S, ∀ y ∈ A \ S,
      1 < dist (x+u) y ∧ dist (x+u) y < Metric.diam (A:Set ℝ²)) :
    IsMinimiser n (A.image (fun x => if x ∈ S then x+u else x)) := by
  let f := fun x => if x ∈ S then x+u else x
  have hd (x : ℝ²) (hx : x ∈ A) (y : ℝ²) (hy : y ∈ A) (hne : x ≠ y) :
      1 ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ Metric.diam (A:Set ℝ²) := by
    have hxy : 1 ≤ dist x y ∧ dist x y ≤ Metric.diam (A:Set ℝ²) :=
      ⟨(sep_iff x y).mp (hA.1.2 hx hy hne),
        Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy⟩
    unfold f
    split_ifs with hxs hys hys
    · rw [show dist (x+u) (y+u) = dist x y by rw [dist_eq_norm,dist_eq_norm]; congr 1; abel]
      exact hxy
    · have h := hu x hxs y (mem_sdiff.mpr ⟨hy,hys⟩)
      exact ⟨h.1.le,h.2.le⟩
    · rw [dist_comm]
      have h := hu y hys x (mem_sdiff.mpr ⟨hx,hxs⟩)
      exact ⟨h.1.le,h.2.le⟩
    · exact hxy
  have hi : Set.InjOn f A := by
    intro x hx y hy h
    by_contra hne
    have h1 := (hd x hx y hy hne).1
    rw [h,dist_self] at h1
    norm_num at h1
  change IsMinimiser n (A.image f)
  refine ⟨⟨(card_image_of_injOn hi).trans hA.1.1,?_⟩,?_⟩
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (sep_iff _ _).mpr (hd a ha b hb (fun h => hne (congrArg f h))).1
  · intro B hB
    refine (show Metric.diam (↑(A.image f):Set ℝ²) ≤ Metric.diam (A:Set ℝ²) from ?_).trans (hA.2 hB)
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rcases eq_or_ne a b with rfl|hne
    · rw [dist_self]; exact Metric.diam_nonneg
    · exact (hd a ha b hb hne).2

private theorem congr_symm {A B : Finset ℝ²} (h : Congruent A B) :
    Congruent B A := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.symm,?_⟩
  rw [←hf,Set.image_image]
  simp

private theorem fresh_length {n : ℕ} {A S : Finset ℝ²} (hA : IsMinimiser n A)
    (hs : S ⊆ A) (hne : S.Nonempty) (hne' : (A \ S).Nonempty)
    {u : ℝ²} (hu : ∀ x ∈ S, ∀ y ∈ A \ S, 1 < dist (x+u) y ∧
      dist (x+u) y < Metric.diam (A:Set ℝ²)) (F : Finset (Finset ℝ²)) :
    ∃ B : Finset ℝ², IsMinimiser n B ∧ ∀ C ∈ F, ¬ Congruent B C := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨b,hb⟩ := hne'
  let d := a+u-b
  have hd : 0 < ‖d‖ := by
    unfold d
    rw [←dist_eq_norm]
    exact one_pos.trans (hu a ha b hb).1
  let w := fun t : ℝ => u+t • d
  have cw : Continuous w := by unfold w; fun_prop
  have w0 : w 0 = u := by simp [w]
  have valid : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S, ∀ y ∈ A \ S, 1 < dist (x+w t) y ∧
      dist (x+w t) y < Metric.diam (A:Set ℝ²) := by
    refine S.eventually_all.mpr fun x hx => (A \ S).eventually_all.mpr fun y hy => ?_
    have hc : Continuous (fun t => dist (x+w t) y) := by fun_prop
    exact (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (isOpen_Ioo.eventually_mem (by simpa [w0,Set.mem_Ioo] using hu x hx y hy))
  have fresh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ C ∈ F, ∀ x ∈ C, ∀ y ∈ C, dist (a+w t) b ≠ dist x y := by
    refine F.eventually_all.mpr fun C _ => C.eventually_all.mpr fun x _ =>
      C.eventually_all.mpr fun y _ => ?_
    by_cases h : ‖d‖ = dist x y
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      have he : a+w t-b = (1+t) • d := by
        rw [add_smul,one_smul]
        unfold w d
        abel
      rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+t),←h]
      nlinarith
    · have hc : Continuous (fun t => dist (a+w t) b) := by fun_prop
      have hne : dist (a+w 0) b ≠ dist x y := by rw [w0,dist_eq_norm]; exact h
      exact (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (isOpen_ne.eventually_mem hne)
  obtain ⟨t,ht,hf⟩ := (valid.and fresh).exists
  let g := fun x => if x ∈ S then x+w t else x
  refine ⟨A.image g,shifted_min hA hs ht,?_⟩
  intro C hC hcong
  obtain ⟨f,he⟩ := hcong
  have hmem (x : ℝ²) (hx : x ∈ A) : f (g x) ∈ C := by
    change f (g x) ∈ (C : Set ℝ²)
    rw [←he]
    exact Set.mem_image_of_mem f (mem_image_of_mem g hx)
  apply hf C hC _ (hmem a (hs ha)) _ (hmem b (mem_sdiff.mp hb).1)
  rw [f.dist_eq]
  simp only [g,if_pos ha,if_neg (mem_sdiff.mp hb).2]

private theorem count_family {n : ℕ} (F : Finset (Finset ℝ²))
    (hm : ∀ A ∈ F, IsMinimiser n A)
    (hd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Congruent A B) :
    (F.card : ℕ∞) ≤ Erdos103.h n := by
  unfold Erdos103.h
  exact le_iSup_of_le F (le_iSup_of_le ⟨hm,hd⟩ le_rfl)

private theorem unbounded_families {n : ℕ}
    (hs : ∀ F : Finset (Finset ℝ²),
      ∃ B : Finset ℝ², IsMinimiser n B ∧ ∀ C ∈ F, ¬ Congruent B C) (m : ℕ) :
    (m : ℕ∞) ≤ Erdos103.h n := by
  have supply (k : ℕ) : ∃ F : Finset (Finset ℝ²), F.card = k ∧
      (∀ A ∈ F, IsMinimiser n A) ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Congruent A B := by
    induction k with
    | zero => exact ⟨∅,by simp⟩
    | succ k ih =>
      obtain ⟨F,hF,hm,hd⟩ := ih
      obtain ⟨B,hB,hnew⟩ := hs F
      have hb : B ∉ F := by
        intro h
        exact hnew B h ⟨IsometryEquiv.refl _,by change id '' _ = _; exact Set.image_id _⟩
      refine ⟨insert B F,by rw [card_insert_of_notMem hb,hF],?_,?_⟩
      · intro A ha
        rcases mem_insert.mp ha with rfl | h
        · exact hB
        · exact hm A h
      · intro A ha C hc hne hcong
        rcases mem_insert.mp ha with rfl | h
        · rcases mem_insert.mp hc with rfl | h'
          · exact hne rfl
          · exact hnew C h' hcong
        · rcases mem_insert.mp hc with rfl | h'
          · exact hnew A h (congr_symm hcong)
          · exact hd A h C h' hne hcong
  obtain ⟨F,hF,hm,hd⟩ := supply m
  rw [←hF]
  exact count_family F hm hd

/-- Compactness upgrades arbitrarily accurate arrays, even when their
separation constraint has an epsilon error. -/
private theorem take_limit {m n : ℕ} {δ R : ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ F : Fin m → Fin n → ℝ², ‖F‖ ≤ R ∧
        (∀ i a b, a ≠ b → 1 - ε ≤ dist (F i a) (F i b)) ∧
        (∀ i a b, ∀ B ∈ separatedSets n,
          dist (F i a) (F i b) ≤ Metric.diam (B : Set ℝ²) + ε) ∧
        ∀ i j, i ≠ j → ∀ σ : Equiv.Perm (Fin n), ∃ a b,
          δ ≤ |dist (F i a) (F i b) - dist (F j (σ a)) (F j (σ b))|) :
    ∃ G : Fin m → Fin n → ℝ²,
      (∀ i a b, a ≠ b → 1 ≤ dist (G i a) (G i b)) ∧
      (∀ i a b, ∀ B ∈ separatedSets n, dist (G i a) (G i b) ≤ Metric.diam (B : Set ℝ²)) ∧
      ∀ i j, i ≠ j → ∀ σ : Equiv.Perm (Fin n), ∃ a b,
        δ ≤ |dist (G i a) (G i b) - dist (G j (σ a)) (G j (σ b))| := by
  let ε : ℕ → ℝ := fun k => 1/((k:ℝ)+1)
  choose F hF hs hd hp using fun k : ℕ => h (ε k) (by unfold ε; positivity)
  obtain ⟨G,_,φ,hφ,hlim⟩ :=
    (isCompact_closedBall (0:Fin m → Fin n → ℝ²) R).tendsto_subseq
      (x := F) (fun k => by simpa [Metric.mem_closedBall] using hF k)
  have hε : Tendsto (ε ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hdist (i : Fin m) (a b : Fin n) :
      Tendsto (fun k => dist (F (φ k) i a) (F (φ k) i b)) atTop (𝓝 (dist (G i a) (G i b))) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) a).dist
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) b)
  refine ⟨G,?_,?_,?_⟩
  · intro i a b hab
    have hu := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))
    have hh := le_of_tendsto_of_tendsto (hu.sub hε) (hdist i a b)
      (Eventually.of_forall (fun k => hs (φ k) i a b hab))
    simpa using hh
  · intro i a b B hB
    have hu := tendsto_const_nhds (x := Metric.diam (B:Set ℝ²)) (f := atTop (α := ℕ))
    have hh := le_of_tendsto_of_tendsto (hdist i a b) (hu.add hε)
      (Eventually.of_forall (fun k => hd (φ k) i a b B hB))
    simpa using hh
  · intro i j hij σ
    by_contra! hlt
    have hh : ∀ᶠ k in atTop, ∀ a b,
        |dist (F (φ k) i a) (F (φ k) i b) - dist (F (φ k) j (σ a)) (F (φ k) j (σ b))| < δ :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
        ((hdist i a b).sub (hdist j (σ a) (σ b))).abs.eventually (gt_mem_nhds (hlt a b))
    obtain ⟨k,hk⟩ := hh.exists
    obtain ⟨a,b,hab⟩ := hp (φ k) i j hij σ
    exact hab.not_gt (hk a b)

private theorem count_limit {m n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (G : Fin m → Fin n → ℝ²)
    (hs : ∀ i a b, a ≠ b → 1 ≤ dist (G i a) (G i b))
    (hd : ∀ i a b, ∀ B ∈ separatedSets n, dist (G i a) (G i b) ≤ Metric.diam (B : Set ℝ²))
    (hp : ∀ i j, i ≠ j → ∀ σ : Equiv.Perm (Fin n), ∃ a b,
      δ ≤ |dist (G i a) (G i b) - dist (G j (σ a)) (G j (σ b))|) :
    (m : ℕ∞) ≤ Erdos103.h n := by
  let A := fun i => univ.image (G i)
  have gi (i : Fin m) : Function.Injective (G i) := by
    intro a b he
    by_contra hab
    have hh := hs i a b hab
    rw [he,dist_self] at hh
    exact one_pos.not_ge hh
  have am (i : Fin m) : IsMinimiser n (A i) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [A,card_image_of_injective _ (gi i)]
    · intro x hx y hy hne
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hy
      exact (sep_iff _ _).mpr (hs i a b (fun e => hne (congrArg _ e)))
    · intro B hB
      change Metric.diam (↑(A i) : Set ℝ²) ≤ Metric.diam (B : Set ℝ²)
      apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
      intro x hx y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hy
      exact hd i a b B hB
  have non (i j : Fin m) (hij : i ≠ j) : ¬ Congruent (A i) (A j) := by
    rintro ⟨f,hf⟩
    have hm : ∀ a : Fin n, ∃ b, G j b = f (G i a) := by
      intro a
      have hmem : f (G i a) ∈ (↑(A j) : Set ℝ²) := by
        rw [←hf]
        exact Set.mem_image_of_mem f (mem_image_of_mem _ (mem_univ a))
      obtain ⟨b,_,hb⟩ := mem_image.mp hmem
      exact ⟨b,hb⟩
    choose σ hσ using hm
    have hi : Function.Injective σ := by
      intro a b hab
      apply gi i
      apply f.injective
      rw [←hσ a,←hσ b,hab]
    let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi)
    obtain ⟨a,b,he⟩ := hp i j hij ρ
    change δ ≤ |dist (G i a) (G i b) - dist (G j (σ a)) (G j (σ b))| at he
    rw [hσ,hσ,f.dist_eq,sub_self,abs_zero] at he
    exact hδ.not_ge he
  have hi : Function.Injective A := by
    intro i j h
    by_contra hij
    apply non i j hij
    rw [h]
    exact ⟨IsometryEquiv.refl _,by change id '' _ = _; exact Set.image_id _⟩
  have hc : (univ.image A).card = m := by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  refine le_trans (le_of_eq (congrArg Nat.cast hc.symm)) (count_family _ ?_ ?_)
  · intro B hB
    obtain ⟨i,_,rfl⟩ := mem_image.mp hB
    exact am i
  · intro B hB C hC hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hB
    obtain ⟨j,_,rfl⟩ := mem_image.mp hC
    exact non i j (fun he => hne (congrArg _ he))

/-- Compare only against labelled competitors on the same finite net.
A small-diameter competitor in the whole plane can first be translated
into the disk and then snapped to the net. -/
private theorem from_nets {m n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ s : ℝ, 0 < s ∧ s ≤ η ∧
      ∀ T : Finset ℝ², (∀ y ∈ T, ‖y‖ ≤ (n:ℝ)) →
      (∀ x : ℝ², ‖x‖ ≤ (n:ℝ) → ∃ y ∈ T, dist x y < s) →
      ∃ F : Fin m → Fin n → ℝ², (∀ i a, F i a ∈ T) ∧
        (∀ i a b, a ≠ b → 1 - 2*s ≤ dist (F i a) (F i b)) ∧
        (∀ i a b, dist (F i a) (F i b) ≤ (n:ℝ) + 2*s ∧
          ∀ P : Fin n → ℝ², (∀ k, P k ∈ T) →
          (∀ u v, u ≠ v → 1 - 2*s ≤ dist (P u) (P v)) →
          ∃ u v, dist (F i a) (F i b) ≤ dist (P u) (P v) + 2*((n:ℝ)+1)*s) ∧
        ∀ i j, i ≠ j → ∀ σ : Equiv.Perm (Fin n), ∃ a b,
          δ ≤ |dist (F i a) (F i b) - dist (F j (σ a)) (F j (σ b))|) :
    ∀ ε : ℝ, 0 < ε →
      ∃ F : Fin m → Fin n → ℝ², ‖F‖ ≤ (n:ℝ) ∧
        (∀ i a b, a ≠ b → 1 - ε ≤ dist (F i a) (F i b)) ∧
        (∀ i a b, ∀ B ∈ separatedSets n,
          dist (F i a) (F i b) ≤ Metric.diam (B : Set ℝ²) + ε) ∧
        ∀ i j, i ≠ j → ∀ σ : Equiv.Perm (Fin n), ∃ a b,
          δ ≤ |dist (F i a) (F i b) - dist (F j (σ a)) (F j (σ b))| := by
  intro ε hε
  obtain ⟨s,hs,hle,ht⟩ := h (ε / (2*((n:ℝ)+2))) (by positivity)
  have herr := (le_div_iff₀ (by positivity : 0 < 2*((n:ℝ)+2))).mp hle
  have hsmall : 2*s ≤ ε := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hs.le]
  obtain ⟨t,hts,htf,htc⟩ :=
    (isCompact_closedBall (0:ℝ²) (n:ℝ)).finite_cover_balls hs
  let T := htf.toFinset
  have hb (y : ℝ²) (hy : y ∈ T) : ‖y‖ ≤ (n:ℝ) := by
    simpa [Metric.mem_closedBall] using hts (htf.mem_toFinset.mp hy)
  have hc (x : ℝ²) (hx : ‖x‖ ≤ (n:ℝ)) : ∃ y ∈ T, dist x y < s := by
    have hh := htc (show x ∈ Metric.closedBall (0:ℝ²) (n:ℝ) by
      simpa [Metric.mem_closedBall] using hx)
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hh
    obtain ⟨hyt,hxy⟩ := Set.mem_iUnion.mp hy
    exact ⟨y,htf.mem_toFinset.mpr hyt,Metric.mem_ball.mp hxy⟩
  obtain ⟨F,hF,hsep,hd,hp⟩ := ht T hb hc
  refine ⟨F,?_,?_,?_,hp⟩
  · exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr fun a => hb _ (hF i a)
  · intro i a b hab
    exact (sub_le_sub_left hsmall 1).trans (hsep i a b hab)
  · intro i a b B hB
    by_cases hBd : Metric.diam (B:Set ℝ²) ≤ (n:ℝ)
    · let e : Fin n ≃ B := (Finset.equivFinOfCardEq hB.1).symm
      let z : ℝ² := e ⟨0,hn⟩
      let f : Fin n → ℝ² := fun a => (e a).val - z
      have hfb (u : Fin n) : ‖f u‖ ≤ (n:ℝ) := by
        rw [show f u = (e u).val - z from rfl,←dist_eq_norm]
        exact (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
          (e u).property (e ⟨0,hn⟩).property).trans hBd
      choose P hP hclose using fun u => hc (f u) (hfb u)
      have he (u v : Fin n) :
          |dist (e u).val (e v).val - dist (P u) (P v)| < 2*s := by
        have hh := (dist_dist_dist_le (f u) (f v) (P u) (P v)).trans_lt
          (add_lt_add (hclose u) (hclose v))
        rw [Real.dist_eq,show dist (f u) (f v) = dist (e u).val (e v).val by
          rw [dist_eq_norm,dist_eq_norm]; unfold f; congr 1; abel] at hh
        rwa [two_mul]
      have hps (u v : Fin n) (huv : u ≠ v) : 1 - 2*s ≤ dist (P u) (P v) := by
        have hne : (e u).val ≠ (e v).val :=
          fun heq => huv (e.injective (Subtype.ext heq))
        have hh := (sep_iff _ _).mp (hB.2 (e u).property (e v).property hne)
        linarith only [hh,(abs_lt.mp (he u v)).2]
      obtain ⟨u,v,huv⟩ := (hd i a b).2 P hP hps
      have hmax := Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
        (e u).property (e v).property
      linarith only [huv,hmax,(abs_lt.mp (he u v)).1,herr]
    · linarith only [hBd,hsmall,(hd i a b).1]

theorem main : H1 → H2 → type_of% @Erdos103.erdos_103 := by
  intro h1 h2
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro m
  filter_upwards [h2 (m+1),eventually_ge_atTop 1] with n hn hn1
  suffices hh : ((m+1 : ℕ) : ℕ∞) ≤ Erdos103.h n from
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hh
  by_cases hblock :
      ∀ A : Finset ℝ², IsMinimiser n A → 1 < Metric.diam (A : Set ℝ²) →
      ∀ S : Finset ℝ², S ⊆ A → S.Nonempty → (A \ S).Nonempty →
      ∀ v : ℝ², v ≠ 0 → ∃ x ∈ S, ∃ y ∈ A \ S,
        (dist x y = 1 ∧ inner ℝ (x-y) v < 0) ∨
        (dist x y = Metric.diam (A : Set ℝ²) ∧ 0 < inner ℝ (x-y) v)
  · obtain ⟨δ,hδ,ht⟩ := hn hblock
    obtain ⟨G,hs,hd,hp⟩ := take_limit (from_nets hn1 ht)
    exact count_limit hδ G hs hd hp
  · simp only [not_forall,not_exists,not_or,not_and] at hblock
    obtain ⟨A,hA,hD,S,hS,hne,hne',v,hv,hbad⟩ := hblock
    have upper (x : ℝ²) (hx : x ∈ A) (y : ℝ²) (hy : y ∈ A) :
        dist x y ≤ Metric.diam (A : Set ℝ²) :=
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
    have lower (x : ℝ²) (hx : x ∈ S) (y : ℝ²) (hy : y ∈ A \ S) :
        1 ≤ dist x y :=
      (sep_iff x y).mp (hA.1.2 (hS hx) (mem_sdiff.mp hy).1
        (fun e => (mem_sdiff.mp hy).2 (e ▸ hx)))
    obtain ⟨u,_,hu⟩ := h1 A S _ hD hS upper lower v hv
      (fun x hx y hy he => le_of_not_gt fun h => (hbad x hx y hy).1 he h)
      (fun x hx y hy he => le_of_not_gt fun h => (hbad x hx y hy).2 he h)
      1 zero_lt_one
    exact unbounded_families (fresh_length hA hS hne hne' hu) (m+1)

end OMA.R_Erdos103_erdos_103_R3
