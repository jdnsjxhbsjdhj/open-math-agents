import OMAStatements.S_mo_508409
import Mathlib

-- Reduction mo-508409.R2 of Connecting efficiently metrics on a surface with lower curvature bound
-- Credit: @Ethant35

namespace OMA.R_mo_508409_R2

open OMA.S_mo_508409 Filter Topology
open scoped unitInterval NNReal ENNReal

/-- Stability and compactness of distance functions in a fixed bi-Lipschitz envelope.
    The topology on the functions is pointwise convergence. -/
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (ℝ × ℝ) S] (k : ℝ)
    (g : SurfaceMetric S k) (B : ℝ≥0),
    IsCompact {d : S → S → ℝ | (∃ u : SurfaceMetric S k, d = u.metric.dist) ∧
      ∀ x y, d x y ≤ Real.exp B * g.metric.dist x y ∧
        g.metric.dist x y ≤ Real.exp B * d x y}

/-- The marked isometry orbit is closed inside a fixed bi-Lipschitz envelope. -/
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (ℝ × ℝ) S] (k : ℝ)
    (g h : SurfaceMetric S k) (B : ℝ≥0),
    IsClosed {d : S → S → ℝ | (∃ f : S ≃ₜ S, isotopicToId f ∧
      ∀ x y, d x y = h.metric.dist (f x) (f y)) ∧
      ∀ x y, d x y ≤ Real.exp B * g.metric.dist x y ∧
        g.metric.dist x y ≤ Real.exp B * d x y}

/-- Arbitrarily long finite chains in marked distance. Only adjacent vertices are
    compared, with no compatibility required between different chains. -/
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (ℝ × ℝ) S] (k : ℝ),
    ∃ B : ℝ≥0 → ℝ≥0, ∀ g h : SurfaceMetric S k, markedDist g h < ⊤ →
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ u : ℕ → SurfaceMetric S k, u 0 = g ∧ u n = h ∧
        ∀ i < n, markedDist (u i) (u (i+1)) <
          ((B (markedDist g h).toNNReal / (n : ℝ≥0) : ℝ≥0) : ℝ≥0∞)

variable {S : Type} [top : TopologicalSpace S] {k : ℝ}

lemma d_nonneg (g : SurfaceMetric S k) (x y : S) : 0 ≤ g.metric.dist x y := by
  let _ : MetricSpace S := g.metric
  exact dist_nonneg

lemma iso_refl : isotopicToId (Homeomorph.refl S) := by
  exact ⟨fun _ => Homeomorph.refl S, rfl, rfl, continuous_snd, continuous_snd⟩

lemma iso_symm {f : S ≃ₜ S} (h : isotopicToId f) : isotopicToId f.symm := by
  obtain ⟨F, h₀, h₁, hc, hd⟩ := h
  exact ⟨fun t => (F t).symm, congrArg Homeomorph.symm h₀, congrArg Homeomorph.symm h₁, hd, hc⟩

lemma iso_trans {f g : S ≃ₜ S} (hf : isotopicToId f) (hg : isotopicToId g) :
    isotopicToId (f.trans g) := by
  obtain ⟨F, h₀, h₁, hc, hd⟩ := hf
  obtain ⟨G, k₀, k₁, he, hh⟩ := hg
  exact ⟨fun t => (F t).trans (G t), by simp only [h₀, k₀]; rfl, by simp only [h₁, k₁],
    he.comp (continuous_fst.prodMk hc), hd.comp (continuous_fst.prodMk hh)⟩

lemma pulled (u : SurfaceMetric S k) (f : S ≃ₜ S) :
    ∃ v : SurfaceMetric S k, (fun x y => u.metric.dist (f x) (f y)) = v.metric.dist := by
  let m := MetricSpace.induced f f.injective u.metric
  have htop : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = top := by
    change TopologicalSpace.induced f u.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = top
    rw [u.compatible]
    exact f.isInducing.eq_induced.symm
  have hmid : ∀ x y, ∃ z, m.dist x z = m.dist x y / 2 ∧ m.dist z y = m.dist x y / 2 := by
    intro x y
    obtain ⟨z, hx, hy⟩ := u.midpoint (f x) (f y)
    obtain ⟨z, rfl⟩ := f.surjective z
    exact ⟨z, hx, hy⟩
  have hc : lowerComparison m k := by
    intro p
    obtain ⟨r, hr, hk, ht⟩ := u.curvature (f p)
    refine ⟨r, hr, hk, ?_⟩
    intro o x y z ho hx hy hz ox oy oz
    exact ht (f o) (f x) (f y) (f z) ho hx hy hz (f.injective.ne ox)
      (f.injective.ne oy) (f.injective.ne oz)
  exact ⟨⟨m, htop, hmid, hc⟩, rfl⟩

lemma step_map {g h : SurfaceMetric S k} {b : ℝ≥0}
    (hgh : markedDist g h < (b : ℝ≥0∞)) :
    ∃ f : S ≃ₜ S, isotopicToId f ∧ ∀ x y,
      h.metric.dist (f x) (f y) ≤ Real.exp b * g.metric.dist x y ∧
      g.metric.dist x y ≤ Real.exp b * h.metric.dist (f x) (f y) := by
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp hgh
  obtain ⟨⟨f, hf, hd⟩, hab⟩ := iInf_lt_iff.mp ha
  have hle := Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hab).le)
  refine ⟨f, hf, fun x y => ⟨(hd x y).1.trans ?_, (hd x y).2.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right hle (d_nonneg g x y)
  · exact mul_le_mul_of_nonneg_right hle (d_nonneg h (f x) (f y))


lemma align_chain (n : ℕ) (b : ℝ≥0) (u : ℕ → SurfaceMetric S k)
    (hu : ∀ i < n, markedDist (u i) (u (i+1)) < (b : ℝ≥0∞)) :
    ∃ F : ℕ → S ≃ₜ S, F 0 = Homeomorph.refl S ∧ (∀ i, isotopicToId (F i)) ∧
      ∀ i < n, ∀ x y,
        (u (i+1)).metric.dist (F (i+1) x) (F (i+1) y) ≤
          Real.exp b * (u i).metric.dist (F i x) (F i y) ∧
        (u i).metric.dist (F i x) (F i y) ≤
          Real.exp b * (u (i+1)).metric.dist (F (i+1) x) (F (i+1) y) := by
  have hmap : ∀ i, ∃ f : S ≃ₜ S, isotopicToId f ∧ (i < n → ∀ x y,
      (u (i+1)).metric.dist (f x) (f y) ≤ Real.exp b * (u i).metric.dist x y ∧
      (u i).metric.dist x y ≤ Real.exp b * (u (i+1)).metric.dist (f x) (f y)) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨f, hf, hd⟩ := step_map (hu i hi)
      exact ⟨f, hf, fun _ => hd⟩
    · exact ⟨_, iso_refl, fun h => (hi h).elim⟩
  choose f hf hd using hmap
  let F : ℕ → S ≃ₜ S := Nat.rec (Homeomorph.refl S) (fun i e => e.trans (f i))
  refine ⟨F, rfl, ?_, fun i hi x y => hd i hi (F i x) (F i y)⟩
  intro i
  induction i with
  | zero => exact iso_refl
  | succ i ih => exact iso_trans ih (hf i)

lemma accumulate (a : ℕ → ℝ) (n : ℕ) (b : ℝ)
    (ha : ∀ i < n, a (i+1) ≤ Real.exp b * a i ∧ a i ≤ Real.exp b * a (i+1))
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    a i ≤ Real.exp (((j : ℝ) - i) * b) * a j ∧
    a j ≤ Real.exp (((j : ℝ) - i) * b) * a i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨hx, hy⟩ := ih (by omega)
    obtain ⟨ha₁, ha₂⟩ := ha j hj
    rw [Nat.cast_succ, show ((j : ℝ) + 1 - i) * b = (j - (i : ℝ)) * b + b by ring,
      Real.exp_add, mul_assoc, mul_assoc]
    constructor
    · exact hx.trans (mul_le_mul_of_nonneg_left ha₂ (Real.exp_pos _).le)
    · rw [mul_left_comm]
      exact ha₁.trans (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le)

lemma between_indices (a : ℕ → ℝ) (n : ℕ) (B : ℝ≥0)
    (ha : ∀ i < n, a (i+1) ≤ Real.exp (↑B / (n : ℝ)) * a i ∧
      a i ≤ Real.exp (↑B / (n : ℝ)) * a (i+1))
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    a i ≤ Real.exp (↑B * |(i : ℝ) / n - (j : ℝ) / n|) * a j := by
  rcases le_total i j with h | h
  · have hle := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
      (Nat.cast_nonneg (α := ℝ) n)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
      show (B : ℝ) * (↑j / (n : ℝ) - ↑i / (n : ℝ)) =
        ((j : ℝ) - i) * (↑B / (n : ℝ)) by ring]
    exact (accumulate a n _ ha i j h hj).1
  · have hle := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
      (Nat.cast_nonneg (α := ℝ) n)
    rw [abs_of_nonneg (sub_nonneg.mpr hle),
      show (B : ℝ) * (↑i / (n : ℝ) - ↑j / (n : ℝ)) =
        ((i : ℝ) - j) * (↑B / (n : ℝ)) by ring]
    exact (accumulate a n _ ha j i h hi).2


lemma sample_chain (g h : SurfaceMetric S k) (B : ℝ≥0) (n : ℕ) (hn : 0 < n)
    (u : ℕ → SurfaceMetric S k) (h₀ : u 0 = g) (h₁ : u n = h)
    (hu : ∀ i < n, markedDist (u i) (u (i+1)) < ((B / (n : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) :
    ∃ D : I → S → S → ℝ, D 0 = g.metric.dist ∧
      (∃ f : S ≃ₜ S, isotopicToId f ∧ ∀ x y, D 1 x y = h.metric.dist (f x) (f y)) ∧
      (∀ t, (∃ v : SurfaceMetric S k, D t = v.metric.dist) ∧
        ∀ x y, D t x y ≤ Real.exp B * g.metric.dist x y ∧
          g.metric.dist x y ≤ Real.exp B * D t x y) ∧
      ∀ s t : I, ∀ x y,
        D s x y ≤ Real.exp (↑B * |(⌊(s : ℝ) * n⌋₊ : ℝ) / n -
          (⌊(t : ℝ) * n⌋₊ : ℝ) / n|) * D t x y := by
  obtain ⟨F, hF, hIso, hDist⟩ := align_chain n _ u hu
  let d := fun i x y => (u i).metric.dist (F i x) (F i y)
  have pair : ∀ i j, i ≤ n → j ≤ n → ∀ x y,
      d i x y ≤ Real.exp (↑B * |(i : ℝ) / n - (j : ℝ) / n|) * d j x y := by
    intro i j hi hj x y
    apply between_indices (fun l => d l x y) n B _ i j hi hj
    intro l hl
    simpa only [d, NNReal.coe_div, NNReal.coe_natCast] using hDist l hl x y
  let J : I → ℕ := fun t => ⌊(t : ℝ) * n⌋₊
  have hJ : ∀ t : I, J t ≤ n := by
    intro t
    unfold J
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) t.2.2)
  have hJ₀ : J 0 = 0 := by simp [J]
  have hJ₁ : J 1 = n := by simp [J]
  have hd₀ : d 0 = g.metric.dist := by rw [← h₀]; simp [d, hF]
  refine ⟨fun t => d (J t), by simpa only [hJ₀] using hd₀,
    ⟨F n, hIso n, ?_⟩, ?_, fun s t => pair _ _ (hJ s) (hJ t)⟩
  · intro x y
    rw [← h₁]
    simp only [d, hJ₁]
  intro t
  refine ⟨pulled _ _, ?_⟩
  intro x y
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : (J t : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hJ t)
  have hB : Real.exp (↑B * ((J t : ℝ) / n)) ≤ Real.exp B :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right B.coe_nonneg hr)
  have hz : 0 ≤ (J t : ℝ) / n := by positivity
  have h₃ := pair (J t) 0 (hJ t) (Nat.zero_le _) x y
  have h₄ := pair 0 (J t) (Nat.zero_le _) (hJ t) x y
  simp only [Nat.cast_zero, zero_div, sub_zero, zero_sub, abs_neg, abs_of_nonneg hz, hd₀] at h₃ h₄
  exact ⟨h₃.trans (mul_le_mul_of_nonneg_right hB (d_nonneg g x y)),
    h₄.trans (mul_le_mul_of_nonneg_right hB (d_nonneg _ _ _))⟩

lemma mesh_tendsto (m : ℕ → ℕ) (hm : ∀ i, i < m i) (t : I) :
    Tendsto (fun i => (⌊(t : ℝ) * m i⌋₊ : ℝ) / m i) atTop (𝓝 (t : ℝ)) := by
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono (fun i => (hm i).le) tendsto_id
  have hz : Tendsto (fun i => 1 / (m i : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm'
  have hlow := (tendsto_const_nhds (x := (t : ℝ))).sub hz
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro i
    have pos : 0 < (m i : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (hm i)
    apply (le_div_iff₀ pos).mpr
    rw [sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Nat.lt_floor_add_one ((t : ℝ) * m i)]
  · intro i
    have pos : 0 < (m i : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (hm i)
    exact (div_le_iff₀ pos).mpr (Nat.floor_le (mul_nonneg t.2.1 pos.le))


lemma realize_limit (g h : SurfaceMetric S k) (B : ℝ≥0) (D : I → S → S → ℝ)
    (start : D 0 = g.metric.dist)
    (finish : ∃ f : S ≃ₜ S, isotopicToId f ∧ ∀ x y, D 1 x y = h.metric.dist (f x) (f y))
    (rep : ∀ t, ∃ v : SurfaceMetric S k, D t = v.metric.dist)
    (hd : ∀ s t : I, ∀ x y, D s x y ≤ Real.exp (↑B * dist s t) * D t x y) :
    ∃ p : I → SurfaceMetric S k, p 0 = g ∧ p 1 = h ∧ ∀ s t : I,
      markedDist (p s) (p t) ≤ (↑(NNReal.mk ((B : ℝ) * dist s t) (by positivity)) : ℝ≥0∞) := by
  have hrep : ∀ t : I, ∃ v : SurfaceMetric S k, (t = 0 → v = g) ∧ (t = 1 → v = h) ∧
      ∃ f : S ≃ₜ S, isotopicToId f ∧ ∀ x y, D t x y = v.metric.dist (f x) (f y) := by
    intro t
    by_cases h₀ : t = 0
    · subst t
      exact ⟨g, fun _ => rfl, fun h => (zero_ne_one h).elim, _, iso_refl,
        fun x y => by rw [start]; rfl⟩
    by_cases h₁ : t = 1
    · subst t
      exact ⟨h, fun h => (h₀ h).elim, fun _ => rfl, finish⟩
    obtain ⟨v, hv⟩ := rep t
    exact ⟨v, fun h => (h₀ h).elim, fun h => (h₁ h).elim, _, iso_refl,
      fun x y => by rw [hv]; rfl⟩
  choose p p₀ p₁ f hf heq using hrep
  refine ⟨p, p₀ 0 rfl, p₁ 1 rfl, ?_⟩
  intro s t
  refine iInf_le_of_le (⟨↑B * dist s t, by positivity⟩ : ℝ≥0) ?_
  have witness : ∃ e : S ≃ₜ S, isotopicToId e ∧ ∀ x y,
      (p t).metric.dist (e x) (e y) ≤ Real.exp (↑B * dist s t) * (p s).metric.dist x y ∧
      (p s).metric.dist x y ≤ Real.exp (↑B * dist s t) * (p t).metric.dist (e x) (e y) := by
    refine ⟨_, iso_trans (iso_symm (hf s)) (hf t), ?_⟩
    intro x y
    obtain ⟨x, rfl⟩ := (f s).surjective x
    obtain ⟨y, rfl⟩ := (f s).surjective y
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← heq]
    exact ⟨by rw [dist_comm]; exact hd t s x y, hd s t x y⟩
  exact iInf_le_of_le witness le_rfl

lemma path_estimates (p : I → SurfaceMetric S k) (B : ℝ≥0)
    (hp : ∀ s t : I, markedDist (p s) (p t) ≤
      (↑(NNReal.mk ((B : ℝ) * dist s t) (by positivity)) : ℝ≥0∞)) :
    continuousPath p ∧ lengthAtMost p B := by
  constructor
  · intro s ε hε
    have he : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    refine ⟨(ε : ℝ) / (↑B + 1), by positivity, ?_⟩
    intro t ht
    apply (hp s t).trans_lt
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_mk]
    have hlt := (lt_div_iff₀ (by positivity : 0 < (B : ℝ) + 1)).mp ht
    nlinarith [dist_nonneg (x := s) (y := t)]
  · intro n t ht
    apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hp (t i) (t (i+1)))).trans
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [NNReal.coe_mk, ← Finset.mul_sum]
    have gap : ∀ i : ℕ, dist (t i) (t (i+1)) = (t (i+1) : ℝ) - (t i : ℝ) := by
      intro i
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (t i : ℝ) ≤ (t (i+1) : ℝ) from ht (Nat.le_succ i))), neg_sub]
    simp only [gap]
    rw [Finset.sum_range_sub (fun i => (t i : ℝ))]
    exact mul_le_of_le_one_right B.coe_nonneg (by linarith [(t n).2.2, (t 0).2.1])


theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_508409.main := by
  intro compact orbit chains S top hT hC hK hConn hChart k
  obtain ⟨B, hB⟩ := chains S k
  refine ⟨B, ?_⟩
  intro g h gh
  let C := B (markedDist g h).toNNReal
  choose m hm u h₀ h₁ hu using hB g h gh
  choose D start finish bounds pairs using
    fun i => sample_chain g h C (m i) (Nat.zero_lt_of_lt (hm i)) (u i) (h₀ i) (h₁ i) (hu i)
  -- One ultrafilter for all times and all pairs of points.
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have extract : ∀ t : I, ∃ d : S → S → ℝ, (∃ v : SurfaceMetric S k, d = v.metric.dist) ∧
      Tendsto (fun i => D i t) (L : Filter ℕ) (𝓝 d) := by
    intro t
    obtain ⟨d, hd, hl⟩ := (compact S k g C).ultrafilter_le_nhds'
      (Ultrafilter.map (fun i => D i t) L)
      (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall (fun i => bounds i t)))
    exact ⟨d, hd.1, hl⟩
  choose d rep limD using extract
  have ds : d 0 = g.metric.dist := tendsto_nhds_unique (limD 0)
    ((tendsto_const_nhds (x := g.metric.dist)).congr (fun i => (start i).symm))
  have df := (orbit S k g h C).mem_of_tendsto (limD 1)
    (Filter.Eventually.of_forall fun i => ⟨finish i, (bounds i 1).2⟩)
  have point : ∀ t x y, Tendsto (fun i => D i t x y) (L : Filter ℕ) (𝓝 (d t x y)) :=
    fun t x y => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (limD t) x) y
  have hd : ∀ s t : I, ∀ x y, d s x y ≤ Real.exp (↑C * dist s t) * d t x y := by
    intro s t x y
    rw [Subtype.dist_eq, Real.dist_eq]
    have hgap := ((mesh_tendsto m hm s).sub (mesh_tendsto m hm t)).abs
    have he := ((tendsto_const_nhds (x := (C : ℝ))).mul (hgap.mono_left hL)).rexp
    exact le_of_tendsto_of_tendsto (point s x y) (he.mul (point t x y))
      (Filter.Eventually.of_forall fun i => pairs i s t x y)
  obtain ⟨p, hp₀, hp₁, hp⟩ := realize_limit g h C d ds df.1 rep hd
  exact ⟨p, hp₀, hp₁, path_estimates p C hp⟩

end OMA.R_mo_508409_R2

