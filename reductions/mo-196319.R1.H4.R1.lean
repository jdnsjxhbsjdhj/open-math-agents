import OMAReductions.R_mo_196319_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-196319.R1.H4 (Borsuk conjecture for finite sets in 9-dimensional
Euclidean space) into three standalone components:
- H1: Jung circumradius theorem in 9-dimensional Euclidean space together with the
  obtuse inner-product bound for unit-distance pairs around the Jung center.
- H2: No 11-clique exists in the unit-distance graph of 9-dimensional Euclidean space.
- H3: Proper 10-colorability of every unit-diameter 10-core non-dominated K11-free
  Finset centered in the Jung ball of squared radius 9/20.

The reduction main theorem formalizes rescaling to unit diameter, equivalence between
HasBorsukCover on finite sets and 10-coloring of the unit-distance graph, strong-induction
pruning to minimum degree at least 10 and no dominated vertices, and translation to the
Jung center.
-/

namespace OMA.R_mo_196319_R1_H4_R1

open Metric Finset
open scoped RealInnerProductSpace Classical

def H1 : Prop :=
  ∀ F : Finset (OMA.S_mo_196319.Space 9),
    F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) →
    ∃ p : OMA.S_mo_196319.Space 9,
      (∀ x ∈ F, ‖x - p‖ ^ 2 ≤ (9 : ℝ) / 20) ∧
      (∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → ⟪x - p, y - p⟫ ≤ -((1 : ℝ) / 20))

def H2 : Prop :=
  ∀ K : Finset (OMA.S_mo_196319.Space 9),
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ 10

def H3 : Prop :=
  ∀ F : Finset (OMA.S_mo_196319.Space 9),
    11 ≤ F.card →
    (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) →
    (∀ x ∈ F, 10 ≤ (F.filter (fun y => dist x y = 1)).card) →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (∀ z ∈ F, dist x z = 1 → dist y z = 1)) →
    (∀ K ⊆ F, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ 10) →
    (∀ x ∈ F, ‖x‖ ^ 2 ≤ (9 : ℝ) / 20) →
    (∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → ⟪x, y⟫ ≤ -((1 : ℝ) / 20)) →
    ∃ c : OMA.S_mo_196319.Space 9 → Fin 10,
      ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y

theorem main : H1 → H2 → H3 → OMA.R_mo_196319_R1.H4 := by
  intro h1 h2 h3
  have hcore :
      ∀ F : Finset (OMA.S_mo_196319.Space 9),
        11 ≤ F.card →
        (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) →
        (∀ x ∈ F, 10 ≤ (F.filter (fun y => dist x y = 1)).card) →
        (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (∀ z ∈ F, dist x z = 1 → dist y z = 1)) →
        ∃ c : OMA.S_mo_196319.Space 9 → Fin 10,
          ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y := by
    intro F hcard hdiam hdeg hndom
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hnorm, hinner⟩ := h1 F hne hdiam
    let shift : OMA.S_mo_196319.Space 9 → OMA.S_mo_196319.Space 9 := fun x => x - p
    have hshift_inj : Function.Injective shift := fun a b h => sub_left_inj.mp h
    have hshift_dist : ∀ a b, dist (shift a) (shift b) = dist a b := fun a b => dist_sub_right a b p
    let F' : Finset (OMA.S_mo_196319.Space 9) := F.image shift
    have hcard' : 11 ≤ F'.card := by
      rw [Finset.card_image_of_injective F hshift_inj]
      exact hcard
    have hdiam' : ∀ x' ∈ F', ∀ y' ∈ F', dist x' y' ≤ 1 := by
      intro x' hx' y' hy'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
      rw [hshift_dist]
      exact hdiam x hx y hy
    have hdeg' : ∀ x' ∈ F', 10 ≤ (F'.filter (fun y' => dist x' y' = 1)).card := by
      intro x' hx'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      have hsub :
          (F.filter (fun y => dist x y = 1)).image shift ⊆
            F'.filter (fun y' => dist (shift x) y' = 1) := by
        intro y' hy'
        rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_image_of_mem shift hy.1, ?_⟩
        rw [hshift_dist]
        exact hy.2
      calc
        10 ≤ (F.filter (fun y => dist x y = 1)).card := hdeg x hx
        _ = ((F.filter (fun y => dist x y = 1)).image shift).card :=
          (Finset.card_image_of_injective _ hshift_inj).symm
        _ ≤ (F'.filter (fun y' => dist (shift x) y' = 1)).card := Finset.card_le_card hsub
    have hndom' :
        ∀ x' ∈ F', ∀ y' ∈ F', x' ≠ y' → ¬ (∀ z' ∈ F', dist x' z' = 1 → dist y' z' = 1) := by
      intro x' hx' y' hy' hne' hdom'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h => hne' (congrArg shift h)
      apply hndom x hx y hy hxy
      intro z hz hxz
      have h1' : dist (shift x) (shift z) = 1 := by
        rw [hshift_dist]
        exact hxz
      have h2' := hdom' (shift z) (Finset.mem_image_of_mem shift hz) h1'
      rwa [hshift_dist] at h2'
    have hclique' : ∀ K ⊆ F', (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ 10 :=
      fun K _ hK => h2 K hK
    have hnorm' : ∀ x' ∈ F', ‖x'‖ ^ 2 ≤ (9 : ℝ) / 20 := by
      intro x' hx'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      exact hnorm x hx
    have hinner' : ∀ x' ∈ F', ∀ y' ∈ F', dist x' y' = 1 → ⟪x', y'⟫ ≤ -((1 : ℝ) / 20) := by
      intro x' hx' y' hy' hdist'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
      rw [hshift_dist] at hdist'
      exact hinner x hx y hy hdist'
    obtain ⟨c', hc'⟩ := h3 F' hcard' hdiam' hdeg' hndom' hclique' hnorm' hinner'
    refine ⟨fun x => c' (shift x), ?_⟩
    intro x hx y hy hdist
    exact hc' (shift x) (Finset.mem_image_of_mem shift hx)
      (shift y) (Finset.mem_image_of_mem shift hy) (by rw [hshift_dist]; exact hdist)
  have hunit :
      ∀ F : Finset (OMA.S_mo_196319.Space 9),
        (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) →
        ∃ c : OMA.S_mo_196319.Space 9 → Fin 10,
          ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y := by
    intro F
    induction hN : F.card using Nat.strong_induction_on generalizing F with
    | _ n ih =>
      intro hdiam
      by_cases hsmall : F.card ≤ 10
      · let e : F ≃ Fin F.card := F.equivFin
        refine ⟨fun x => if hx : x ∈ F then ⟨(e ⟨x, hx⟩).1, lt_of_lt_of_le (e ⟨x, hx⟩).2 hsmall⟩ else 0, ?_⟩
        intro x hx y hy hdist hEq
        have hxy : x ≠ y := by
          intro heq
          subst heq
          simp at hdist
        simp only [dif_pos hx, dif_pos hy, Fin.mk.injEq] at hEq
        have hfin : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Fin.ext hEq
        have hsub : (⟨x, hx⟩ : F) = ⟨y, hy⟩ := e.injective hfin
        exact hxy (congrArg Subtype.val hsub)
      · have hcard : 11 ≤ F.card := by omega
        by_cases hdeg : ∀ x ∈ F, 10 ≤ (F.filter (fun y => dist x y = 1)).card
        · by_cases hndom : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (∀ z ∈ F, dist x z = 1 → dist y z = 1)
          · exact hcore F hcard hdiam hdeg hndom
          · push_neg at hndom
            rcases hndom with ⟨x, hx, y, hy, hxy, hdom⟩
            have hcard_lt : (F.erase x).card < n := by
              rw [← hN]
              exact Finset.card_erase_lt_of_mem hx
            have hdiam' : ∀ u ∈ F.erase x, ∀ v ∈ F.erase x, dist u v ≤ 1 := by
              intro u hu v hv
              exact hdiam u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
            obtain ⟨c', hc'⟩ := ih (F.erase x).card hcard_lt (F.erase x) rfl hdiam'
            refine ⟨fun z => if z = x then c' y else c' z, ?_⟩
            intro u hu v hv hdist
            have hy' : y ∈ F.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
            by_cases hux : u = x
            · subst hux
              by_cases hvx : v = u
              · subst hvx
                simp at hdist
              · simp only [ite_true, if_neg hvx]
                have hv' : v ∈ F.erase u := Finset.mem_erase.mpr ⟨hvx, hv⟩
                exact hc' y hy' v hv' (hdom v hv hdist)
            · by_cases hvx : v = x
              · subst hvx
                simp only [if_neg hux, ite_true]
                have hu' : u ∈ F.erase v := Finset.mem_erase.mpr ⟨hux, hu⟩
                have hdyu : dist y u = 1 := hdom u hu (by rw [dist_comm]; exact hdist)
                exact (hc' y hy' u hu' hdyu).symm
              · simp only [if_neg hux, if_neg hvx]
                exact hc' u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) hdist
        · push_neg at hdeg
          rcases hdeg with ⟨x, hx, hlt⟩
          have hcard_lt : (F.erase x).card < n := by
            rw [← hN]
            exact Finset.card_erase_lt_of_mem hx
          have hdiam' : ∀ u ∈ F.erase x, ∀ v ∈ F.erase x, dist u v ≤ 1 := by
            intro u hu v hv
            exact hdiam u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
          obtain ⟨c', hc'⟩ := ih (F.erase x).card hcard_lt (F.erase x) rfl hdiam'
          let used : Finset (Fin 10) := (F.filter (fun y => dist x y = 1)).image c'
          have hused_lt : used.card < (Finset.univ : Finset (Fin 10)).card := by
            calc
              used.card ≤ (F.filter (fun y => dist x y = 1)).card := Finset.card_image_le
              _ < 10 := hlt
              _ = (Finset.univ : Finset (Fin 10)).card := by simp
          obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
          refine ⟨fun z => if z = x then col else c' z, ?_⟩
          intro u hu v hv hdist
          by_cases hux : u = x
          · subst hux
            by_cases hvx : v = u
            · subst hvx
              simp at hdist
            · simp only [ite_true, if_neg hvx]
              intro heq
              apply hcol
              rw [heq]
              exact Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨hv, hdist⟩)
          · by_cases hvx : v = x
            · subst hvx
              simp only [if_neg hux, ite_true]
              intro heq
              apply hcol
              rw [← heq]
              exact Finset.mem_image_of_mem c'
                (Finset.mem_filter.mpr ⟨hu, by rw [dist_comm]; exact hdist⟩)
            · simp only [if_neg hux, if_neg hvx]
              exact hc' u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) hdist
  intro T hfin hpos
  have hbdd : Metric.ediam T ≠ ⊤ := hfin.isBounded.ediam_ne_top
  let D : ℝ := Metric.diam T
  have hD_pos : 0 < D := ENNReal.toReal_pos hpos.ne' hbdd
  have hD_ediam : Metric.ediam T = ENNReal.ofReal D := (ENNReal.ofReal_toReal hbdd).symm
  let F : Finset (OMA.S_mo_196319.Space 9) := hfin.toFinset.image (fun x => D⁻¹ • x)
  have hdiamF : ∀ a ∈ F, ∀ b ∈ F, dist a b ≤ 1 := by
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have hxT : x ∈ T := hfin.mem_toFinset.mp hx
    have hyT : y ∈ T := hfin.mem_toFinset.mp hy
    have hxy : dist x y ≤ D := Metric.dist_le_diam_of_mem' hbdd hxT hyT
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le)]
    calc
      D⁻¹ * dist x y ≤ D⁻¹ * D := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hD_pos.le)
      _ = 1 := inv_mul_cancel₀ hD_pos.ne'
  obtain ⟨c, hc⟩ := hunit F hdiamF
  let parts : Fin 10 → Set (OMA.S_mo_196319.Space 9) := fun i => {x ∈ T | c (D⁻¹ • x) = i}
  refine ⟨parts, ?_, ?_⟩
  · ext x
    simp [parts]
  · intro i
    by_cases hne : (parts i).Nonempty
    · have hfin_i : (parts i).Finite := hfin.subset (fun x hx => hx.1)
      let Si : Finset (OMA.S_mo_196319.Space 9) := hfin_i.toFinset
      have hSi_ne : Si.Nonempty := by
        rcases hne with ⟨x, hx⟩
        exact ⟨x, hfin_i.mem_toFinset.mpr hx⟩
      obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Si ×ˢ Si) (fun q => dist q.1 q.2)
        (hSi_ne.product hSi_ne)
      have hp1 : p.1 ∈ parts i := hfin_i.mem_toFinset.mp (Finset.mem_product.mp hp).1
      have hp2 : p.2 ∈ parts i := hfin_i.mem_toFinset.mp (Finset.mem_product.mp hp).2
      have hle : dist p.1 p.2 ≤ D := Metric.dist_le_diam_of_mem' hbdd hp1.1 hp2.1
      have hneD : dist p.1 p.2 ≠ D := by
        intro heq
        have ha : D⁻¹ • p.1 ∈ F := Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hp1.1)
        have hb : D⁻¹ • p.2 ∈ F := Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hp2.1)
        have hd1 : dist (D⁻¹ • p.1) (D⁻¹ • p.2) = 1 := by
          rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), heq,
            inv_mul_cancel₀ hD_pos.ne']
        have hneq := hc _ ha _ hb hd1
        exact hneq (hp1.2.trans hp2.2.symm)
      have hlt : dist p.1 p.2 < D := lt_of_le_of_ne hle hneD
      have hediam_le : Metric.ediam (parts i) ≤ ENNReal.ofReal (dist p.1 p.2) := by
        apply Metric.ediam_le
        intro x hx y hy
        rw [edist_dist]
        apply ENNReal.ofReal_le_ofReal
        exact hmax (x, y) (Finset.mem_product.mpr
          ⟨hfin_i.mem_toFinset.mpr hx, hfin_i.mem_toFinset.mpr hy⟩)
      calc
        Metric.ediam (parts i) ≤ ENNReal.ofReal (dist p.1 p.2) := hediam_le
        _ < ENNReal.ofReal D := (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr hlt
        _ = Metric.ediam T := hD_ediam.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.ediam_empty]
      exact hpos

end OMA.R_mo_196319_R1_H4_R1
