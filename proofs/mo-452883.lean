import OMAStatements.S_mo_452883
import Mathlib

namespace Aux452883
open OMA.S_mo_452883 Set Filter Topology
open scoped Manifold ContDiff

section euclid
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Whitney's condition (b) is carried over by local `C¹` diffeomorphisms -/
lemma W_transfer {S R S' R' : Set E} {Ψ χ : E → E} {p : E} (hΨ : ContDiffAt ℝ 1 Ψ p)
    (hχ : ContDiffAt ℝ 1 χ (Ψ p)) (hp : χ (Ψ p) = p) (hinv : ∀ᶠ w in 𝓝 (Ψ p), Ψ (χ w) = w)
    (hS : ∀ᶠ w in 𝓝 (Ψ p), w ∈ S' → χ w ∈ S) (hR : ∀ᶠ w in 𝓝 (Ψ p), w ∈ R' → χ w ∈ R)
    (hR2 : ∀ᶠ z in 𝓝 p, z ∈ R → Ψ z ∈ R') (h : WhitneyB S R p) : WhitneyB S' R' (Ψ p) := by
  intro ε hε
  obtain ⟨K, t, ht, hK⟩ := hχ.exists_lipschitzOnWith
  set c : ℝ := K + 1 with hc
  have hc0 : 0 < c := by positivity
  set D := fderiv ℝ Ψ p with hD
  set m : ℝ := ‖D‖ + 1 with hm
  have hm0 : 0 < m := by positivity
  set δ : ℝ := min 1 (ε / (4 * c)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  set η : ℝ := ε / (4 * c * m) with hη
  have hη0 : 0 < η := by positivity
  have hstr : HasStrictFDerivAt Ψ D p := hΨ.hasStrictFDerivAt one_ne_zero
  have e1 : ∀ᶠ z : E × E in 𝓝 (p, p), ‖Ψ z.1 - Ψ z.2 - D (z.1 - z.2)‖ ≤ δ * ‖z.1 - z.2‖ :=
    hstr.isLittleO.def hδ0
  have e2 : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ Ψ x - D‖ ≤ δ := by
    have hcont : ContinuousAt (fderiv ℝ Ψ) p := hΨ.continuousAt_fderiv one_ne_zero
    filter_upwards [hcont (Metric.closedBall_mem_nhds _ hδ0)] with x hx
    simpa [dist_eq_norm] using hx
  have e3 : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ Ψ x := by
    filter_upwards [hΨ.eventually (by simp)] with x hx using hx.differentiableAt one_ne_zero
  have hχc : Tendsto χ (𝓝 (Ψ p)) (𝓝 p) := by
    have := hχ.continuousAt.tendsto
    rwa [hp] at this
  have hχ2 : Tendsto (fun w : E × E => (χ w.1, χ w.2)) (𝓝 (Ψ p, Ψ p)) (𝓝 (p, p)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact hχc.prodMap hχc
  have f1 : Tendsto (Prod.fst : E × E → E) (𝓝 (Ψ p, Ψ p)) (𝓝 (Ψ p)) := continuousAt_fst
  have f2 : Tendsto (Prod.snd : E × E → E) (𝓝 (Ψ p, Ψ p)) (𝓝 (Ψ p)) := continuousAt_snd
  filter_upwards [hχ2.eventually e1, hχ2.eventually (h η hη0), f1.eventually (hχc.eventually e2),
    f1.eventually (hχc.eventually e3), f1.eventually (hχc.eventually hR2.eventually_nhds),
    f1.eventually hinv, f2.eventually hinv, f1.eventually hR, f2.eventually hS,
    f1.eventually ht, f2.eventually ht]
    with w g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 hwR hwS
  rw [g6, g7] at g1
  have hxR := g8 hwR
  have hsS := g9 hwS
  have g2' := g2 hxR hsS
  set x := χ w.1
  set s := χ w.2
  have hzero : (0 : E) ∈ tangentConeAt ℝ R x := zero_mem_tangentConeAt (subset_closure hxR)
  have hlip : ‖x - s‖ ≤ c * ‖w.1 - w.2‖ := by
    have := hK.dist_le_mul _ g10 _ g11
    rw [dist_eq_norm, dist_eq_norm] at this
    have h0 := norm_nonneg (w.1 - w.2)
    nlinarith
  have hmap : ∀ v ∈ tangentConeAt ℝ R x, fderiv ℝ Ψ x v ∈ tangentConeAt ℝ R' w.1 := by
    intro v hv
    rw [← tangentConeAt_inter_nhds (t := {z | z ∈ R → Ψ z ∈ R'}) g5] at hv
    have h1 := (g4.hasFDerivAt.hasFDerivWithinAt (s := R ∩ {z | z ∈ R → Ψ z ∈ R'})).mapsTo_tangent_cone hv
    rw [g6] at h1
    exact tangentConeAt_mono (by rintro _ ⟨z, hz, rfl⟩; exact hz.2 hz.1) h1
  by_cases hxs : x = s
  · have : w.1 - w.2 = 0 := by rw [← g6, ← g7]; exact sub_eq_zero.2 (congrArg Ψ hxs)
    have h0 : (0 : E) ∈ tangentConeAt ℝ R' w.1 := by simpa using hmap 0 hzero
    rw [this, Metric.infDist_zero_of_mem h0]
    simp
  · have hpos : 0 < ‖x - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hxs)
    obtain ⟨v, hv, hvd⟩ := (Metric.infDist_lt_iff ⟨0, hzero⟩).1
      (g2'.trans_lt (by nlinarith [mul_pos hη0 hpos] : η * ‖x - s‖ < 2 * η * ‖x - s‖))
    rw [dist_eq_norm] at hvd
    refine (Metric.infDist_le_dist_of_mem (hmap v hv)).trans ?_
    rw [dist_eq_norm]
    have hDx : ‖fderiv ℝ Ψ x‖ ≤ m := by
      have := norm_add_le (fderiv ℝ Ψ x - D) D
      rw [sub_add_cancel] at this
      have h1 : δ ≤ 1 := min_le_left _ _
      linarith
    have dec : w.1 - w.2 - fderiv ℝ Ψ x v = (w.1 - w.2 - D (x - s)) - (fderiv ℝ Ψ x - D) (x - s)
        + fderiv ℝ Ψ x (x - s - v) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
    have b1 : ‖(fderiv ℝ Ψ x - D) (x - s)‖ ≤ δ * ‖x - s‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right g3 hpos.le)
    have b2 : ‖fderiv ℝ Ψ x (x - s - v)‖ ≤ m * (2 * η * ‖x - s‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hDx hvd.le (norm_nonneg _) hm0.le)
    have b3 : δ ≤ ε / (4 * c) := min_le_right _ _
    have b4 : m * (2 * η * ‖x - s‖) = ε / (2 * c) * ‖x - s‖ := by
      rw [hη]; field_simp; ring
    calc ‖w.1 - w.2 - fderiv ℝ Ψ x v‖
        ≤ ‖w.1 - w.2 - D (x - s)‖ + ‖(fderiv ℝ Ψ x - D) (x - s)‖ + ‖fderiv ℝ Ψ x (x - s - v)‖ := by
          rw [dec]
          exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ ε / (4 * c) * ‖x - s‖ + ε / (4 * c) * ‖x - s‖ + ε / (2 * c) * ‖x - s‖ := by
          rw [b4] at b2
          have := mul_le_mul_of_nonneg_right b3 hpos.le
          linarith
      _ = ε / c * ‖x - s‖ := by field_simp; ring
      _ ≤ ε / c * (c * ‖w.1 - w.2‖) := by gcongr
      _ = ε * ‖w.1 - w.2‖ := by field_simp

lemma W_congr {S R S' R' : Set E} {p : E} (hS : ∀ᶠ z in 𝓝 p, (z ∈ S ↔ z ∈ S'))
    (hR : ∀ᶠ z in 𝓝 p, (z ∈ R ↔ z ∈ R')) (h : WhitneyB S R p) : WhitneyB S' R' p :=
  W_transfer (Ψ := id) (χ := id) contDiffAt_id contDiffAt_id rfl (Eventually.of_forall fun _ => rfl)
    (hS.mono fun _ h => h.2) (hR.mono fun _ h => h.2) (hR.mono fun _ h => h.1) h

end euclid

section semialg
variable {n : ℕ}

lemma sa_union {A B : Set (Eu n)} (hA : IsSemialgebraic A) (hB : IsSemialgebraic B) :
    IsSemialgebraic (A ∪ B) := by
  have := (hA.compl.inter hB.compl).compl
  rwa [compl_inter, compl_compl, compl_compl] at this

lemma sa_diff {A B : Set (Eu n)} (hA : IsSemialgebraic A) (hB : IsSemialgebraic B) :
    IsSemialgebraic (A \ B) := hA.inter hB.compl

lemma sa_empty : IsSemialgebraic (∅ : Set (Eu n)) := by
  have := IsSemialgebraic.pos (0 : MvPolynomial (Fin n) ℝ)
  simpa using this

lemma dim_mono {A B : Set (Eu n)} {d : ℕ} (h : A ⊆ B) (hB : DimLT B d) : DimLT A d := by
  rcases hB with rfl | hB
  · exact Or.inl (subset_empty_iff.1 h)
  · exact Or.inr ((add_le_add (dimH_mono h) le_rfl).trans hB)

lemma dim_union {A B : Set (Eu n)} {d : ℕ} (hA : DimLT A d) (hB : DimLT B d) : DimLT (A ∪ B) d := by
  rcases hA with rfl | hA
  · rwa [empty_union]
  rcases hB with rfl | hB
  · rw [union_empty]; exact Or.inr hA
  refine Or.inr ?_
  rw [dimH_union]
  rcases max_cases (dimH A) (dimH B) with h | h <;> rw [h.1] <;> assumption

lemma dim_zero {A : Set (Eu n)} (h : DimLT A 0) : A = ∅ := by
  rcases h with h | h
  · exact h
  · simp at h

lemma dim_all (A : Set (Eu n)) : DimLT A (n + 1) := by
  refine Or.inr ?_
  have h : dimH A ≤ n := by
    have := dimH_mono (subset_univ A)
    rwa [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at this
  push_cast
  gcongr

/-- a finite union of small semialgebraic sets is a small semialgebraic set -/
lemma fin_union {d : ℕ} (T : ℕ → Set (Eu n)) (s : Finset ℕ)
    (h : ∀ e ∈ s, IsSemialgebraic (T e) ∧ DimLT (T e) d) :
    IsSemialgebraic (⋃ e ∈ s, T e) ∧ DimLT (⋃ e ∈ s, T e) d := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨sa_empty, Or.inl rfl⟩
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih fun e he => h e (Finset.mem_insert_of_mem he)
    exact ⟨sa_union h1.1 h2.1, dim_union h1.2 h2.2⟩

end semialg
end Aux452883
namespace Aux452883
open OMA.S_mo_452883 Set Filter Topology
open scoped Manifold ContDiff

section charts
variable {n : ℕ} {k : ℕ∞} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  {φ Φ : OpenPartialHomeomorph M (Eu n)}

lemma mem_coord {y : M} (hy : y ∈ φ.source) (A : Set M) : φ y ∈ coord φ A ↔ y ∈ A := by
  constructor
  · rintro ⟨x, ⟨hx, hxs⟩, h⟩
    rwa [← φ.injOn hxs hy h]
  · exact fun h => ⟨y, ⟨h, hy⟩, rfl⟩

lemma mem_coord' {z : Eu n} (hz : z ∈ φ.target) (A : Set M) :
    z ∈ coord φ A ↔ φ.symm z ∈ A := by
  have := mem_coord (φ.map_target hz) A
  rwa [φ.right_inv hz] at this

lemma coord_sub (A : Set M) : coord φ A ⊆ φ.target := by
  rintro _ ⟨x, hx, rfl⟩; exact φ.map_source hx.2

variable (k) in
/-- the maximal atlas -/
abbrev Mx (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] :=
  IsManifold.maximalAtlas 𝓘(ℝ, Eu n) (k : ℕ∞ω) M

variable [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M]

omit [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M] in
lemma grp (hφ : φ ∈ Mx k n M) (hΦ : Φ ∈ Mx k n M) :
    φ.symm.trans Φ ∈ contDiffGroupoid (k : ℕ∞ω) 𝓘(ℝ, Eu n) :=
  StructureGroupoid.compatible_of_mem_maximalAtlas hφ hΦ

omit [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M] in
lemma trans_cd (hφ : φ ∈ Mx k n M) (hΦ : Φ ∈ Mx k n M) {y : M} (hy : y ∈ φ.source)
    (hy' : y ∈ Φ.source) : ContDiffAt ℝ (k : ℕ∞ω) (fun z => Φ (φ.symm z)) (φ y) := by
  have h1 := (contMDiffOn_of_mem_contDiffGroupoid (grp hφ hΦ)).contDiffOn
  have hm : φ y ∈ (φ.symm.trans Φ).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨φ.map_source hy, ?_⟩
    change φ.symm (φ y) ∈ Φ.source
    rwa [φ.left_inv hy]
  exact h1.contDiffAt ((φ.symm.trans Φ).open_source.mem_nhds hm)

lemma ev_symm {y : M} (hy : y ∈ φ.source) {p : M → Prop} (h : ∀ᶠ x in 𝓝 y, p x) :
    ∀ᶠ z in 𝓝 (φ y), z ∈ φ.target ∧ p (φ.symm z) := by
  have h1 : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
    have := φ.continuousAt_symm (φ.map_source hy)
    rw [ContinuousAt, φ.left_inv hy] at this
    exact this
  have h2 : ∀ᶠ z in 𝓝 (φ y), z ∈ φ.target := φ.open_target.mem_nhds (φ.map_source hy)
  exact h2.and (h1.eventually h)

omit [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M] in
lemma whitney_one (hk : 1 ≤ k) (S R : Set M) (y : M) (hφ : φ ∈ Mx k n M) (hy : y ∈ φ.source)
    (h : WhitneyB (coord φ S) (coord φ R) (φ y)) : WhitneyAt n k S R y := by
  intro Φ hΦ hy'
  have hk' : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have e : Φ (φ.symm (φ y)) = Φ y := by rw [φ.left_inv hy]
  have s0 : ∀ᶠ x in 𝓝 y, x ∈ φ.source := φ.open_source.mem_nhds hy
  have s0' : ∀ᶠ x in 𝓝 y, x ∈ Φ.source := Φ.open_source.mem_nhds hy'
  have s1 := s0.and s0'
  have s2 := ev_symm hy s1
  have s3 := ev_symm hy' s1
  rw [← e]
  refine W_transfer (Ψ := fun z => Φ (φ.symm z)) (χ := fun w => φ (Φ.symm w)) ((trans_cd hφ hΦ hy hy').of_le hk') ?_ ?_ ?_ ?_ ?_
    ?_ h
  · rw [e]; exact (trans_cd hΦ hφ hy' hy).of_le hk'
  · simp only [φ.left_inv hy, Φ.left_inv hy']
  · rw [e]
    filter_upwards [s3] with w hw
    simp only [φ.left_inv hw.2.1, Φ.right_inv hw.1]
  · rw [e]
    filter_upwards [s3] with w hw hwS
    rw [mem_coord hw.2.1]; exact (mem_coord' hw.1 S).1 hwS
  · rw [e]
    filter_upwards [s3] with w hw hwS
    rw [mem_coord hw.2.1]; exact (mem_coord' hw.1 R).1 hwS
  · filter_upwards [s2] with w hw hwS
    rw [mem_coord hw.2.2]; exact (mem_coord' hw.1 R).1 hwS

omit [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M] in
lemma whitney_congr {S S' R : Set M} {y : M} (h : ∀ᶠ x in 𝓝 y, (x ∈ S ↔ x ∈ S'))
    (hW : WhitneyAt n k S R y) : WhitneyAt n k S' R y := by
  intro φ hφ hy
  refine W_congr ?_ (Eventually.of_forall fun _ => Iff.rfl) (hW φ hφ hy)
  filter_upwards [ev_symm hy h] with z hz
  rw [mem_coord' hz.1, mem_coord' hz.1]; exact hz.2

omit [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M] in
lemma sub_congr {d : ℕ} {A A' : Set M} {y : M} (h : ∀ᶠ x in 𝓝 y, (x ∈ A ↔ x ∈ A'))
    (hA : IsSubmanifoldAt n k d A y) : IsSubmanifoldAt n k d A' y := by
  obtain ⟨Φ, hΦ, hy, hz⟩ := hA
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 h
  have hs : (Φ.restr U).source = Φ.source ∩ U := by rw [Φ.restr_source, hUo.interior_eq]
  refine ⟨Φ.restr U, restr_mem_maximalAtlas _ hΦ hUo, ?_, ?_⟩
  · rw [hs]; exact ⟨hy, hyU⟩
  · intro z hz'
    rw [hs] at hz'
    rw [← hU z hz'.2]
    exact hz z hz'.1

omit [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M] in
lemma sub_open {d : ℕ} {A : Set M} {y : M} (hA : IsSubmanifoldAt n k d A y) :
    ∀ᶠ x in 𝓝 y, IsSubmanifoldAt n k d A x := by
  obtain ⟨Φ, hΦ, hy, hz⟩ := hA
  filter_upwards [Φ.open_source.mem_nhds hy] with x hx
  exact ⟨Φ, hΦ, hx, hz⟩

lemma refl_mem : OpenPartialHomeomorph.refl (Eu n) ∈ Mx k n (Eu n) :=
  StructureGroupoid.id_mem_maximalAtlas _

lemma trans_mem (hφ : φ ∈ Mx k n M) {Ψ : OpenPartialHomeomorph (Eu n) (Eu n)}
    (hΨ : Ψ ∈ Mx k n (Eu n)) : φ.trans Ψ ∈ Mx k n M := by
  have hG : Ψ ∈ contDiffGroupoid (k : ℕ∞ω) 𝓘(ℝ, Eu n) := by
    have := grp (k := k) refl_mem hΨ
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at this
  refine mem_maximalAtlas_iff.2 fun e he => ?_
  have he' : e ∈ Mx k n M := StructureGroupoid.subset_maximalAtlas _ he
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact StructureGroupoid.trans _ (StructureGroupoid.symm _ hG) (grp hφ he')
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact StructureGroupoid.trans _ (grp he' hφ) hG

lemma sub_chart {d : ℕ} {A : Set M} {y : M} (hφ : φ ∈ Mx k n M) (hy : y ∈ φ.source) :
    IsSubmanifoldAt n k d (coord φ A) (φ y) ↔ IsSubmanifoldAt n k d A y := by
  constructor
  · rintro ⟨Ψ, hΨ, hyΨ, hz⟩
    refine ⟨φ.trans Ψ, trans_mem hφ hΨ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]; exact ⟨hy, hyΨ⟩
    · intro z hz'
      rw [OpenPartialHomeomorph.trans_source] at hz'
      rw [← mem_coord hz'.1 A]
      exact hz _ hz'.2
  · rintro ⟨Φ, hΦ, hyΦ, hz⟩
    refine ⟨φ.symm.trans Φ, StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ (grp hφ hΦ), ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨φ.map_source hy, ?_⟩
      change φ.symm (φ y) ∈ Φ.source
      rwa [φ.left_inv hy]
    · intro z hz'
      rw [OpenPartialHomeomorph.trans_source] at hz'
      rw [mem_coord' hz'.1 A]
      exact hz _ hz'.2

omit [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M] in
lemma closure_chart (T : Set M) {y : M} (hy : y ∈ φ.source) :
    φ y ∈ closure (coord φ T) ↔ y ∈ closure T := by
  rw [mem_closure_iff_frequently, mem_closure_iff_frequently, ← φ.map_nhds_eq hy, frequently_map]
  refine Filter.frequently_congr ?_
  filter_upwards [φ.open_source.mem_nhds hy] with x hx using mem_coord hx T

omit [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M] in
lemma coord_inter_closure (A T : Set M) :
    coord φ (A ∩ closure T) = coord φ A ∩ closure (coord φ T) := by
  ext z
  constructor
  · rintro ⟨x, ⟨⟨hA, hT⟩, hx⟩, rfl⟩
    exact ⟨⟨x, ⟨hA, hx⟩, rfl⟩, (closure_chart T hx).2 hT⟩
  · rintro ⟨⟨x, ⟨hA, hx⟩, rfl⟩, hT⟩
    exact ⟨x, ⟨⟨hA, (closure_chart T hx).1 hT⟩, hx⟩, rfl⟩

omit [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M] in
lemma coord_diff_closure (A T : Set M) :
    coord φ (A \ closure T) = coord φ A \ closure (coord φ T) := by
  ext z
  constructor
  · rintro ⟨x, ⟨⟨hA, hT⟩, hx⟩, rfl⟩
    exact ⟨⟨x, ⟨hA, hx⟩, rfl⟩, fun h => hT ((closure_chart T hx).1 h)⟩
  · rintro ⟨⟨x, ⟨hA, hx⟩, rfl⟩, hT⟩
    exact ⟨x, ⟨⟨hA, fun h => hT ((closure_chart T hx).2 h)⟩, hx⟩, rfl⟩

/-- the points of `A` that are removed from the stratum of dimension `d` (before closure) -/
def Bad (n : ℕ) (k : ℕ∞) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] (d : ℕ)
    (A : Set M) (S : ℕ → Set M) : Set M :=
  {y ∈ A | ¬ IsSubmanifoldAt n k d A y ∨ ∃ e, d < e ∧ e ≤ n ∧ ¬ WhitneyAt n k A (S e) y}

lemma bad_chart (hk : 1 ≤ k) (h1 : SingularPointsTheorem n k) (h2 : WhitneyPointsTheorem n k)
    (hφ : φ ∈ Mx k n M) {d : ℕ} (hd : d ≤ n) {A : Set M} {S : ℕ → Set M}
    (hA : IsSemialgebraic (coord φ A)) (hAd : DimLT (coord φ A) (d + 1))
    (hS : ∀ e, d < e → e ≤ n → IsSemialgebraic (coord φ (S e)) ∧ Disjoint A (S e) ∧
      ∀ y ∈ S e, IsSubmanifoldAt n k e (S e) y) :
    IsSemialgebraic (coord φ (Bad n k d A S)) ∧ DimLT (coord φ (Bad n k d A S)) d := by
  set B := coord φ A with hB
  set N := {y ∈ B | ¬ IsSubmanifoldAt n k d B y} with hN
  obtain ⟨hN1, hN2⟩ := h1 d hd B hA hAd
  set G := B \ N with hG
  have hGs : IsSemialgebraic G := sa_diff hA hN1
  have hGr : ∀ y ∈ G, IsSubmanifoldAt n k d B y := fun y hy => by
    by_contra h; exact hy.2 ⟨hy.1, h⟩
  have hGB : ∀ y ∈ G, ∀ᶠ z in 𝓝 y, (z ∈ B ↔ z ∈ G) := by
    intro y hy
    filter_upwards [sub_open (hGr y hy)] with z hz
    exact ⟨fun h => ⟨h, fun h' => h'.2 hz⟩, fun h => h.1⟩
  have key : ∀ e ∈ Finset.Ioc d n, IsSemialgebraic {y ∈ G | ¬ WhitneyB G (coord φ (S e)) y} ∧
      DimLT {y ∈ G | ¬ WhitneyB G (coord φ (S e)) y} d := by
    intro e he
    rw [Finset.mem_Ioc] at he
    obtain ⟨g1, g2, g3⟩ := hS e he.1 he.2
    refine h2 d e he.1 he.2 G _ hGs g1 ?_ (fun y hy => sub_congr (hGB y hy) (hGr y hy)) ?_
    · rw [Set.disjoint_left]
      rintro _ ⟨⟨x, ⟨hx, hxs⟩, rfl⟩, -⟩ h
      exact Set.disjoint_left.1 g2 hx ((mem_coord hxs _).1 h)
    · rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩
      exact (sub_chart hφ hxs).2 (g3 x hx)
  have hU := fin_union _ _ key
  have e : coord φ (Bad n k d A S) =
      N ∪ ⋃ e ∈ Finset.Ioc d n, {y ∈ G | ¬ WhitneyB G (coord φ (S e)) y} := by
    ext z
    simp only [mem_union, mem_iUnion, Finset.mem_Ioc, exists_prop]
    constructor
    · rintro ⟨x, ⟨⟨hx, hx'⟩, hxs⟩, rfl⟩
      have hxB : φ x ∈ B := ⟨x, ⟨hx, hxs⟩, rfl⟩
      by_cases hs : IsSubmanifoldAt n k d B (φ x)
      · have hxG : φ x ∈ G := ⟨hxB, fun h => h.2 hs⟩
        rcases hx' with hx' | ⟨e, he, he', hx'⟩
        · exact absurd ((sub_chart hφ hxs).1 hs) hx'
        · refine Or.inr ⟨e, ⟨he, he'⟩, hxG, fun hW => hx' ?_⟩
          refine whitney_one hk A (S e) x hφ hxs ?_
          exact W_congr ((hGB _ hxG).mono fun _ h => h.symm)
            (Eventually.of_forall fun _ => Iff.rfl) hW
      · exact Or.inl ⟨hxB, hs⟩
    · rintro (⟨⟨x, ⟨hx, hxs⟩, rfl⟩, hs⟩ | ⟨e, ⟨he, he'⟩, hxG, hW⟩)
      · exact ⟨x, ⟨⟨hx, Or.inl fun h => hs ((sub_chart hφ hxs).2 h)⟩, hxs⟩, rfl⟩
      · obtain ⟨x, ⟨hx, hxs⟩, rfl⟩ := hxG.1
        refine ⟨x, ⟨⟨hx, Or.inr ⟨e, he, he', fun h => hW ?_⟩⟩, hxs⟩, rfl⟩
        exact W_congr (hGB _ hxG) (Eventually.of_forall fun _ => Iff.rfl) (h φ hφ hxs)
  rw [e]
  exact ⟨sa_union hN1 hU.1, dim_union hN2 hU.2⟩

end charts
end Aux452883
namespace Aux452883
open OMA.S_mo_452883 Set Filter Topology
open scoped Manifold ContDiff

section strat
variable {n : ℕ} {k : ℕ∞} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]

/-- the strata of dimension `≥ m` have been constructed and `A` is what is left of `X` -/
structure Stage (n : ℕ) (k : ℕ∞) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (X : Set M) (𝒜 : Set (OpenPartialHomeomorph M (Eu n))) (m : ℕ) (A : Set M) (S : ℕ → Set M) :
    Prop where
  cl : ∃ F, IsClosed F ∧ A = X ∩ F
  semA : ∀ φ ∈ 𝒜, IsSemialgebraic (coord φ A) ∧ DimLT (coord φ A) m
  dis : ∀ e, m ≤ e → e ≤ n → Disjoint A (S e)
  cov : ∀ x ∈ X, x ∈ A ∨ ∃ e, m ≤ e ∧ e ≤ n ∧ x ∈ S e
  subS : ∀ e, m ≤ e → e ≤ n → S e ⊆ X
  dis2 : ∀ d e, m ≤ d → d < e → e ≤ n → Disjoint (S d) (S e)
  semS : ∀ e, m ≤ e → e ≤ n → ∀ φ ∈ 𝒜, IsSemialgebraic (coord φ (S e))
  subm : ∀ e, m ≤ e → e ≤ n → ∀ y ∈ S e, IsSubmanifoldAt n k e (S e) y
  opn : ∀ e, m ≤ e → e ≤ n → ∃ O, IsOpen O ∧ ∀ x ∈ X, (x ∈ O ↔ ∃ i, e ≤ i ∧ i ≤ n ∧ x ∈ S i)
  wh : ∀ d e, m ≤ d → d < e → e ≤ n → ∀ y ∈ S d, WhitneyAt n k (S d) (S e) y

variable [IsManifold 𝓘(ℝ, Eu n) (k : ℕ∞ω) M]

lemma step (hk : 1 ≤ k) (h0 : ClosureTheorem n) (h1 : SingularPointsTheorem n k)
    (h2 : WhitneyPointsTheorem n k) {X : Set M} {𝒜 : Set (OpenPartialHomeomorph M (Eu n))}
    (h𝒜 : 𝒜 ⊆ Mx k n M) {d : ℕ} (hd : d ≤ n) {A : Set M} {S : ℕ → Set M}
    (h : Stage n k X 𝒜 (d + 1) A S) :
    ∃ A' S', Stage n k X 𝒜 d A' S' := by
  set T := Bad n k d A S with hT
  set N := A \ closure T with hN
  let S' : ℕ → Set M := Function.update S d N
  have eN : S' d = N := Function.update_self _ _ _
  have eS : ∀ e, d < e → S' e = S e := fun e he => Function.update_of_ne (by omega) _ _
  have hAX : A ⊆ X := by
    obtain ⟨F, -, hF⟩ := h.cl
    rw [hF]; exact inter_subset_left
  have hbad : ∀ φ ∈ 𝒜, IsSemialgebraic (coord φ T) ∧ DimLT (coord φ T) d := fun φ hφ =>
    bad_chart hk h1 h2 (h𝒜 hφ) hd (h.semA φ hφ).1 (h.semA φ hφ).2 fun e he he' =>
      ⟨h.semS e he he' φ hφ, h.dis e he he', h.subm e he he'⟩
  have hclT : ∀ φ ∈ 𝒜, IsSemialgebraic (closure (coord φ T)) ∧ DimLT (closure (coord φ T)) d := by
    intro φ hφ
    obtain ⟨g1, g2⟩ := hbad φ hφ
    refine ⟨(h0 _ g1).1, ?_⟩
    rcases g2 with g2 | g2
    · left; rw [g2, closure_empty]
    · right; exact (add_le_add (h0 _ g1).2 le_rfl).trans g2
  have hNA : ∀ y ∈ N, ∀ᶠ x in 𝓝 y, (x ∈ A ↔ x ∈ N) := by
    intro y hy
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy.2] with x hx
    exact ⟨fun hA => ⟨hA, hx⟩, fun hA => hA.1⟩
  have hgood : ∀ y ∈ N, IsSubmanifoldAt n k d A y ∧
      ∀ e, d < e → e ≤ n → WhitneyAt n k A (S e) y := by
    intro y hy
    have hyT : y ∉ T := fun h => hy.2 (subset_closure h)
    constructor
    · by_contra hc; exact hyT ⟨hy.1, Or.inl hc⟩
    · intro e he he'
      by_contra hc; exact hyT ⟨hy.1, Or.inr ⟨e, he, he', hc⟩⟩
  refine ⟨A ∩ closure T, S', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨F, hF, hAF⟩ := h.cl
    exact ⟨F ∩ closure T, hF.inter isClosed_closure, by rw [hAF, inter_assoc]⟩
  · intro φ hφ
    rw [coord_inter_closure]
    exact ⟨(h.semA φ hφ).1.inter (hclT φ hφ).1, dim_mono inter_subset_right (hclT φ hφ).2⟩
  · intro e he he'
    rcases he.eq_or_lt with rfl | he
    · rw [eN]; exact Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2
    · rw [eS e he]; exact (h.dis e he he').mono_left inter_subset_left
  · intro x hx
    rcases h.cov x hx with hA | ⟨e, he, he', hxe⟩
    · by_cases hc : x ∈ closure T
      · exact Or.inl ⟨hA, hc⟩
      · exact Or.inr ⟨d, le_rfl, hd, by rw [eN]; exact ⟨hA, hc⟩⟩
    · exact Or.inr ⟨e, by omega, he', by rw [eS e (by omega)]; exact hxe⟩
  · intro e he he'
    rcases he.eq_or_lt with rfl | he
    · rw [eN]; exact fun x hx => hAX hx.1
    · rw [eS e he]; exact h.subS e he he'
  · intro a b ha hab hb
    rw [eS b (by omega)]
    rcases ha.eq_or_lt with rfl | ha
    · rw [eN]; exact (h.dis b hab hb).mono_left sdiff_subset
    · rw [eS a ha]; exact h.dis2 a b ha hab hb
  · intro e he he' φ hφ
    rcases he.eq_or_lt with rfl | he
    · rw [eN, hN, coord_diff_closure]
      exact sa_diff (h.semA φ hφ).1 (hclT φ hφ).1
    · rw [eS e he]; exact h.semS e he he' φ hφ
  · intro e he he' y hy
    rcases he.eq_or_lt with rfl | he
    · rw [eN] at hy ⊢
      exact sub_congr (hNA y hy) (hgood y hy).1
    · rw [eS e he] at hy ⊢; exact h.subm e he he' y hy
  · intro e he he'
    rcases he.eq_or_lt with rfl | he
    · obtain ⟨F, hF, hAF⟩ := h.cl
      refine ⟨(F ∩ closure T)ᶜ, (hF.inter isClosed_closure).isOpen_compl, fun x hx => ?_⟩
      constructor
      · intro hxO
        rcases h.cov x hx with hA | ⟨i, hi, hi', hxi⟩
        · refine ⟨d, le_rfl, he', ?_⟩
          rw [eN]
          exact ⟨hA, fun hc => hxO ⟨by rw [hAF] at hA; exact hA.2, hc⟩⟩
        · exact ⟨i, by omega, hi', by rw [eS i (by omega)]; exact hxi⟩
      · rintro ⟨i, hi, hi', hxi⟩ ⟨hxF, hxT⟩
        have hxA : x ∈ A := by rw [hAF]; exact ⟨hx, hxF⟩
        rcases hi.eq_or_lt with rfl | hi
        · rw [eN] at hxi; exact hxi.2 hxT
        · rw [eS i hi] at hxi; exact Set.disjoint_left.1 (h.dis i hi hi') hxA hxi
    · obtain ⟨O, hO, hO'⟩ := h.opn e he he'
      refine ⟨O, hO, fun x hx => (hO' x hx).trans ?_⟩
      constructor
      · rintro ⟨i, hi, hi', hxi⟩; exact ⟨i, hi, hi', by rw [eS i (by omega)]; exact hxi⟩
      · rintro ⟨i, hi, hi', hxi⟩; exact ⟨i, hi, hi', by rwa [eS i (by omega)] at hxi⟩
  · intro a b ha hab hb y hy
    rw [eS b (by omega)]
    rcases ha.eq_or_lt with rfl | ha
    · rw [eN] at hy ⊢
      exact whitney_congr (hNA y hy) ((hgood y hy).2 b hab hb)
    · rw [eS a ha] at hy ⊢; exact h.wh a b ha hab hb y hy

lemma stages (hk : 1 ≤ k) (h0 : ClosureTheorem n) (h1 : SingularPointsTheorem n k)
    (h2 : WhitneyPointsTheorem n k) {X : Set M} {𝒜 : Set (OpenPartialHomeomorph M (Eu n))}
    (h𝒜 : 𝒜 ⊆ Mx k n M) (hX : ∀ φ ∈ 𝒜, IsSemialgebraic (coord φ X)) (j : ℕ) (hj : j ≤ n + 1) :
    ∃ A S, Stage n k X 𝒜 (n + 1 - j) A S := by
  induction j with
  | zero =>
    refine ⟨X, fun _ => ∅, ⟨univ, isClosed_univ, (inter_univ _).symm⟩,
      fun φ hφ => ⟨hX φ hφ, dim_all _⟩, ?_, fun x hx => Or.inl hx, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intros; omega
  | succ j ih =>
    obtain ⟨A, S, h⟩ := ih (by omega)
    have e : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
    rw [e] at h
    exact step hk h0 h1 h2 h𝒜 (by omega) h

end strat
end Aux452883

open Aux452883 OMA.S_mo_452883 Set in
theorem OMA.solution : type_of% @OMA.S_mo_452883.main := by
  intro n k hk M _ _ _
  refine ⟨fun S R y φ hφ hy h => whitney_one hk S R y hφ hy h, ?_⟩
  intro h0 h1 h2 X 𝒜 h𝒜 hcov hX
  obtain ⟨A, S, h⟩ := stages hk h0 h1 h2 h𝒜 hX (n + 1) le_rfl
  rw [Nat.sub_self] at h
  have hAX : A ⊆ X := by
    obtain ⟨F, -, hF⟩ := h.cl
    rw [hF]; exact inter_subset_left
  have hA : A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨φ, hφ, hxφ⟩ := hcov x (hAX hx)
    have := dim_zero (h.semA φ hφ).2
    exact (this ▸ (mem_coord hxφ A).2 hx : φ x ∈ (∅ : Set (Eu n)))
  have hc : ∀ x ∈ X, ∃ d ≤ n, x ∈ S d := by
    intro x hx
    rcases h.cov x hx with hx' | ⟨e, -, he, hxe⟩
    · rw [hA] at hx'; exact absurd hx' (notMem_empty x)
    · exact ⟨e, he, hxe⟩
  refine ⟨S, ⟨fun x => ⟨hc x, ?_⟩, ?_, fun d hd => h.subm d (Nat.zero_le _) hd, ?_,
    fun d e hde he => h.wh d e (Nat.zero_le _) hde he⟩, fun d hd => h.semS d (Nat.zero_le _) hd⟩
  · rintro ⟨d, hd, hx⟩; exact h.subS d (Nat.zero_le _) hd hx
  · intro d hd e he hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h.dis2 d e (Nat.zero_le _) hlt he
    · exact (h.dis2 e d (Nat.zero_le _) hlt hd).symm
  · intro d hd
    rcases hd.eq_or_lt with rfl | hd
    · refine ⟨univ, isClosed_univ, fun x hx => ⟨fun _ => ?_, fun _ => mem_univ x⟩⟩
      obtain ⟨e, he, hxe⟩ := hc x hx
      exact ⟨e, he, hxe⟩
    · obtain ⟨O, hO, hO'⟩ := h.opn (d + 1) (Nat.zero_le _) hd
      refine ⟨Oᶜ, hO.isClosed_compl, fun x hx => ?_⟩
      rw [mem_compl_iff, hO' x hx]
      constructor
      · intro hn
        obtain ⟨e, he, hxe⟩ := hc x hx
        refine ⟨e, ?_, hxe⟩
        by_contra hlt
        exact hn ⟨e, by omega, he, hxe⟩
      · rintro ⟨e, he, hxe⟩ ⟨i, hi, hi', hxi⟩
        exact Set.disjoint_left.1 (h.dis2 e i (Nat.zero_le _) (by omega) hi') hxe hxi
