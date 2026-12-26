import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1

open Manifold Set TopologicalSpace Filter
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def punctured {M : Type} [TopologicalSpace M] [T2Space M] (p : M) : Opens M :=
  ⟨{p}ᶜ, isOpen_compl_singleton⟩

@[simp] private theorem mem_punctured {M : Type} [TopologicalSpace M] [T2Space M] {p x : M} :
    x ∈ punctured p ↔ x ≠ p := Iff.rfl

/-- A smooth surface homeomorphic to the plane has a global smooth chart. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [IsManifold (𝓡 2) ∞ M],
    Nonempty (M ≃ₜ Plane) → Nonempty (Diffeomorph (𝓡 2) (𝓡 2) M Plane ∞)

/-- A smooth change of plane coordinates near infinity extends to a global
diffeomorphism near that end. The escape condition ensures it preserves the end
at infinity. -/
def H2 : Prop :=
  ∀ e : OpenPartialHomeomorph Plane Plane,
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source →
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target →
    IsCompact e.sourceᶜ → IsCompact e.targetᶜ →
    (∀ K : Set Plane, IsCompact K → ∃ L : Set Plane, IsCompact L ∧ ∀ x ∉ L, e x ∉ K) →
    ∃ d : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞,
      ∃ K : Set Plane, IsCompact K ∧ ∀ x ∉ K, d x = e x

/-- Stereographic projection gives a global smooth chart on the punctured sphere. -/
def H3 : Prop :=
  ∀ q : Sphere, Nonempty (Diffeomorph (𝓡 2) (𝓡 2) (punctured q) Plane ∞)

variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace Plane M] [ChartedSpace Plane N] [ChartedSpace Plane P]

private structure SmoothPartial (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Plane M] [ChartedSpace Plane N] where
  map : OpenPartialHomeomorph M N
  smooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ map map.source
  smooth_symm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ map.symm map.target

private def SmoothPartial.symm (e : SmoothPartial M N) : SmoothPartial N M :=
  ⟨e.map.symm, e.smooth_symm, by simpa using e.smooth⟩

private def SmoothPartial.trans (e : SmoothPartial M N) (f : SmoothPartial N P) :
    SmoothPartial M P where
  map := e.map.trans f.map
  smooth := f.smooth.comp (e.smooth.mono fun _ hx => hx.1) fun _ hx => hx.2
  smooth_symm := e.smooth_symm.comp (f.smooth_symm.mono fun _ hx => hx.1) fun _ hx => hx.2

private def SmoothPartial.ofDiffeomorph (d : Diffeomorph (𝓡 2) (𝓡 2) M N ∞) :
    SmoothPartial M N :=
  ⟨d.toHomeomorph.toOpenPartialHomeomorph, d.contMDiff.contMDiffOn,
    d.symm.contMDiff.contMDiffOn⟩

private theorem SmoothPartial.at_source (e : SmoothPartial M N) {x : M}
    (hx : x ∈ e.map.source) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.map x :=
  (e.smooth x hx).contMDiffAt (e.map.open_source.mem_nhds hx)

private def SmoothPartial.chart [IsManifold (𝓡 2) ∞ M] (p : M) :
    SmoothPartial M Plane :=
  ⟨chartAt Plane p, contMDiffOn_chart, contMDiffOn_chart_symm⟩

private def SmoothPartial.shift (a : Plane) : SmoothPartial Plane Plane where
  map := (Homeomorph.addRight a).toOpenPartialHomeomorph
  smooth := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  smooth_symm := (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn

private def localMatch [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ N]
    (p : M) (q : N) : SmoothPartial M N :=
  ((SmoothPartial.chart p).trans
    (SmoothPartial.shift (chartAt Plane q q - chartAt Plane p p))).trans
      (SmoothPartial.chart q).symm

private theorem localMatch_at [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ N]
    (p : M) (q : N) :
    p ∈ (localMatch p q).map.source ∧ (localMatch p q).map p = q := by
  have hp := mem_chart_source Plane p
  have hq := mem_chart_source Plane q
  have hsum : chartAt Plane p p + (chartAt Plane q q - chartAt Plane p p) =
      chartAt Plane q q := by abel
  constructor
  · change (p ∈ (chartAt Plane p).source ∧ p ∈ Set.univ) ∧
      chartAt Plane p p + (chartAt Plane q q - chartAt Plane p p) ∈ (chartAt Plane q).target
    refine ⟨⟨hp, trivial⟩, ?_⟩
    rw [hsum]
    exact (chartAt Plane q).map_source hq
  · change (chartAt Plane q).symm
      (chartAt Plane p p + (chartAt Plane q q - chartAt Plane p p)) = q
    rw [hsum, (chartAt Plane q).left_inv hq]

private def puncturedChart [T2Space M] (p : M)
    (d : Diffeomorph (𝓡 2) (𝓡 2) (punctured p) Plane ∞) : SmoothPartial M Plane := by
  haveI : Nonempty (punctured p) := ⟨d.symm 0⟩
  let i := (punctured p).openPartialHomeomorphSubtypeCoe inferInstance
  exact (SmoothPartial.mk i contMDiff_subtype_val.contMDiffOn
    (by
      intro x hx
      rw [Opens.openPartialHomeomorphSubtypeCoe_target] at hx
      apply ContMDiffAt.contMDiffWithinAt
      apply (ContMDiffAt.subtypeVal_comp_iff (punctured p) i.symm x).mp
      apply (contMDiffAt_subtype_iff (U := punctured p) (x := ⟨x, hx⟩)).mp
      have heq : (fun z : punctured p => (i.symm (z : M) : M)) = Subtype.val := by
        funext z
        change (i.symm (i z) : M) = (z : M)
        exact congrArg Subtype.val (i.left_inv (by simp [i]))
      change ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun z : punctured p => (i.symm (z : M) : M)) ⟨x, hx⟩
      rw [heq]
      exact (contMDiff_subtype_val (I := 𝓡 2)).contMDiffAt)).symm.trans
        (SmoothPartial.ofDiffeomorph d)

private theorem puncturedChart_source [T2Space M] (p : M)
    (d : Diffeomorph (𝓡 2) (𝓡 2) (punctured p) Plane ∞) :
    (puncturedChart p d).map.source = (punctured p : Set M) := by
  simp [puncturedChart, SmoothPartial.trans, SmoothPartial.symm, SmoothPartial.ofDiffeomorph,
    Opens.openPartialHomeomorphSubtypeCoe_target]

private theorem puncturedChart_target [T2Space M] (p : M)
    (d : Diffeomorph (𝓡 2) (𝓡 2) (punctured p) Plane ∞) :
    (puncturedChart p d).map.target = univ := by
  simp [puncturedChart, SmoothPartial.trans, SmoothPartial.symm, SmoothPartial.ofDiffeomorph,
    Opens.openPartialHomeomorphSubtypeCoe_source]


private theorem compact_compl_pullback [CompactSpace M] (a : SmoothPartial M Plane) (p : M)
    (hs : a.map.source = {p}ᶜ) (ht : a.map.target = univ) {U : Set M}
    (hU : IsOpen U) (hp : p ∈ U) : IsCompact (a.map.symm ⁻¹' U)ᶜ := by
  have hsub : Uᶜ ⊆ a.map.source := by
    rw [hs]
    intro x hx
    exact fun heq => hx (by simpa [Set.mem_singleton_iff.mp heq] using hp)
  have hK := hU.isClosed_compl.isCompact.image_of_continuousOn (a.map.continuousOn.mono hsub)
  convert hK using 1
  ext y
  constructor
  · intro hy
    refine ⟨a.map.symm y, hy, ?_⟩
    exact a.map.right_inv (by simp [ht])
  · rintro ⟨x, hx, rfl⟩
    change a.map.symm (a.map x) ∉ U
    rwa [a.map.left_inv (hsub hx)]

private theorem compact_pullback_avoids [T2Space M] (a : SmoothPartial M Plane) (p : M)
    (hs : a.map.source = {p}ᶜ) (ht : a.map.target = univ)
    {K : Set Plane} (hK : IsCompact K) :
    IsClosed (a.map.symm '' K) ∧ p ∉ a.map.symm '' K := by
  constructor
  · exact (hK.image_of_continuousOn
      (a.map.continuousOn_symm.mono (by simp [ht]))).isClosed
  · rintro ⟨x, _, hx⟩
    have h := a.map.map_target (show x ∈ a.map.target by simp [ht])
    rw [hs, hx] at h
    exact h (mem_singleton p)

/-- A punctured diffeomorphism that agrees with a chart near the puncture fills smoothly. -/
private def fillPuncture (c l : SmoothPartial M N) (p : M) (q : N)
    (hs : c.map.source = {p}ᶜ) (ht : c.map.target = {q}ᶜ)
    (hp : p ∈ l.map.source) (hq : l.map p = q)
    (h : ∀ᶠ x in 𝓝 p, x ≠ p → c.map x = l.map x) :
    Diffeomorph (𝓡 2) (𝓡 2) M N ∞ := by
  classical
  have hs' (x : M) : x ∈ c.map.source ↔ x ≠ p := by rw [hs]; rfl
  have ht' (y : N) : y ∈ c.map.target ↔ y ≠ q := by rw [ht]; rfl
  have hf (x : M) (hx : x ≠ p) : c.map x ≠ q :=
    (ht' _).mp (c.map.map_source ((hs' _).mpr hx))
  have hg (y : N) (hy : y ≠ q) : c.map.symm y ≠ p :=
    (hs' _).mp (c.map.map_target ((ht' _).mpr hy))
  let E : M ≃ N :=
    { toFun := fun x => if x = p then q else c.map x
      invFun := fun y => if y = q then p else c.map.symm y
      left_inv := by
        intro x
        by_cases hx : x = p
        · subst x; simp
        · simp [hx, hf x hx, c.map.left_inv ((hs' _).mpr hx)]
      right_inv := by
        intro y
        by_cases hy : y = q
        · subst y; simp
        · simp [hy, hg y hy, c.map.right_inv ((ht' _).mpr hy)] }
  have hE : ∀ᶠ x in 𝓝 p, E x = l.map x := by
    filter_upwards [h] with x hx
    by_cases hxp : x = p
    · subst x; simpa [E] using hq.symm
    · simpa [E, hxp] using hx hxp
  have hqt : q ∈ l.map.target := hq ▸ l.map.map_source hp
  have hqp : l.map.symm q = p := hq ▸ l.map.left_inv hp
  have hi : ContMDiffAt (𝓡 2) (𝓡 2) ∞ l.map.symm q := l.symm.at_source hqt
  have hEi : ∀ᶠ y in 𝓝 q, E.symm y = l.map.symm y := by
    have htend : Tendsto l.map.symm (𝓝 q) (𝓝 p) := hqp ▸ hi.continuousAt
    filter_upwards [htend.eventually hE, l.map.open_target.mem_nhds hqt] with y hy hyt
    apply E.injective
    rw [E.apply_symm_apply, hy, l.map.right_inv hyt]
  refine ⟨E, ?_, ?_⟩
  · intro x
    by_cases hx : x = p
    · subst x
      exact (l.at_source hp).congr_of_eventuallyEq hE
    · have hxs := (hs' x).mpr hx
      refine (c.at_source hxs).congr_of_eventuallyEq ?_
      filter_upwards [c.map.open_source.mem_nhds hxs] with z hz
      simp [E, (hs' z).mp hz]
  · intro y
    by_cases hy : y = q
    · subst y
      exact hi.congr_of_eventuallyEq hEi
    · have hyt := (ht' y).mpr hy
      refine (c.symm.at_source hyt).congr_of_eventuallyEq ?_
      filter_upwards [c.map.open_target.mem_nhds hyt] with z hz
      simp [E, (ht' z).mp hz, SmoothPartial.symm]

/-- Extend the transition near infinity and use it to match the charts at the punctures. -/
private theorem compactGlue [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N]
    (h2 : H2) (p : M) (q : N) (a : SmoothPartial M Plane) (b : SmoothPartial N Plane)
    (asrc : a.map.source = {p}ᶜ) (atgt : a.map.target = univ)
    (bsrc : b.map.source = {q}ᶜ) (btgt : b.map.target = univ)
    (l : SmoothPartial M N) (hp : p ∈ l.map.source) (hq : l.map p = q) :
    Nonempty (Diffeomorph (𝓡 2) (𝓡 2) M N ∞) := by
  let e := (a.symm.trans l).trans b
  have hpo (x : Plane) : a.map.symm x ≠ p := by
    have hx := a.map.map_target (show x ∈ a.map.target by simp [atgt])
    simpa [asrc] using hx
  have hqo (y : Plane) : b.map.symm y ≠ q := by
    have hy := b.map.map_target (show y ∈ b.map.target by simp [btgt])
    simpa [bsrc] using hy
  have hqt : q ∈ l.map.target := hq ▸ l.map.map_source hp
  have hqp : l.map.symm q = p := hq ▸ l.map.left_inv hp
  have hes : e.map.source = a.map.symm ⁻¹' l.map.source := by
    ext x
    change ((x ∈ a.map.target ∧ a.map.symm x ∈ l.map.source) ∧
      l.map (a.map.symm x) ∈ b.map.source) ↔ a.map.symm x ∈ l.map.source
    refine ⟨fun hx => hx.1.2, fun hx => ⟨⟨by simp [atgt], hx⟩, ?_⟩⟩
    rw [bsrc]
    exact fun heq => hpo x (l.map.injOn hx hp ((mem_singleton_iff.mp heq).trans hq.symm))
  have het : e.map.target = b.map.symm ⁻¹' l.map.target := by
    ext y
    change (y ∈ b.map.target ∧ (b.map.symm y ∈ l.map.target ∧
      l.map.symm (b.map.symm y) ∈ a.map.source)) ↔ b.map.symm y ∈ l.map.target
    refine ⟨fun hy => hy.2.1, fun hy => ⟨by simp [btgt], hy, ?_⟩⟩
    rw [asrc]
    exact fun heq => hqo y (l.map.symm.injOn hy hqt ((mem_singleton_iff.mp heq).trans hqp.symm))
  have hesc (K : Set Plane) (hK : IsCompact K) :
      ∃ L : Set Plane, IsCompact L ∧ ∀ x ∉ L, e.map x ∉ K := by
    obtain ⟨hc, hnot⟩ := compact_pullback_avoids b q bsrc btgt hK
    let U := l.map.source ∩ l.map ⁻¹' (b.map.symm '' K)ᶜ
    have hU : IsOpen U := l.map.isOpen_inter_preimage hc.isOpen_compl
    have hpU : p ∈ U := ⟨hp, by change l.map p ∉ b.map.symm '' K; rwa [hq]⟩
    refine ⟨(a.map.symm ⁻¹' U)ᶜ, compact_compl_pullback a p asrc atgt hU hpU, ?_⟩
    intro x hx
    have hx' : a.map.symm x ∈ U := by simpa using hx
    have he : x ∈ e.map.source := by rw [hes]; exact hx'.1
    have hb : l.map (a.map.symm x) ∈ b.map.source := he.2
    intro heK
    exact hx'.2 ⟨e.map x, heK, b.map.left_inv hb⟩
  obtain ⟨d, K, hK, hd⟩ := h2 e.map e.smooth e.smooth_symm
    (hes ▸ compact_compl_pullback a p asrc atgt l.map.open_source hp)
    (het ▸ compact_compl_pullback b q bsrc btgt l.map.open_target hqt) hesc
  let c := (a.trans (SmoothPartial.ofDiffeomorph d)).trans b.symm
  have hcs : c.map.source = {p}ᶜ := by
    simp [c, SmoothPartial.trans, SmoothPartial.symm, SmoothPartial.ofDiffeomorph,
      btgt, asrc]
  have hct : c.map.target = {q}ᶜ := by
    simp [c, SmoothPartial.trans, SmoothPartial.symm, SmoothPartial.ofDiffeomorph,
      atgt, bsrc]
  obtain ⟨hKc, hKp⟩ := compact_pullback_avoids a p asrc atgt hK
  refine ⟨fillPuncture c l p q hcs hct hp hq ?_⟩
  filter_upwards [l.map.open_source.mem_nhds hp, hKc.isOpen_compl.mem_nhds hKp] with x hx hk hxp
  have hxa : x ∈ a.map.source := by simpa [asrc] using hxp
  have hnotK : a.map x ∉ K := fun hm => hk ⟨a.map x, hm, a.map.left_inv hxa⟩
  have hxb : l.map x ∈ b.map.source := by
    rw [bsrc]
    exact fun heq => hxp (l.map.injOn hx hp ((mem_singleton_iff.mp heq).trans hq.symm))
  change b.map.symm (d (a.map x)) = l.map x
  rw [hd _ hnotK]
  change b.map.symm (b.map (l.map (a.map.symm (a.map x)))) = l.map x
  rw [a.map.left_inv hxa, b.map.left_inv hxb]


theorem main : H1 → H2 → H3 → OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 S _ _ _ _ _ ⟨e⟩
  let q : Sphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p : S := e.symm q
  obtain ⟨dB⟩ := h3 q
  have epq : e p = q := e.apply_symm_apply q
  let E : (punctured p) ≃ₜ (punctured q) := e.subtype (fun x => by
    simp only [mem_punctured, ← epq, e.injective.ne_iff])
  obtain ⟨dA⟩ := h1 (punctured p) ⟨E.trans dB.toHomeomorph⟩
  let l := localMatch p q
  obtain ⟨hp, hq⟩ := localMatch_at p q
  exact compactGlue h2 p q (puncturedChart p dA) (puncturedChart q dB)
    (puncturedChart_source p dA) (puncturedChart_target p dA)
    (puncturedChart_source q dB) (puncturedChart_target q dB) l hp hq

end
end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1
