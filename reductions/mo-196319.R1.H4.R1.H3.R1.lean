import OMAReductions.R_mo_196319_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-196319.R1.H4.R1.H3 (proper 10-colorability of unit-diameter 10-core
non-dominated K11-free Finsets in the 9-dimensional Jung ball) into four standalone components:
- H1: Geometric 8-clique join lemma in 9-dimensional Euclidean space (every unit-diameter
  set containing a unit 8-clique joined to all remaining points is 10-colorable, since the
  remaining points lie on a circle of radius 3/4 in a 2-dimensional orthogonal complement).
- H2: Small-cardinality combinatorial classification (any non-10-colorable K11-free
  non-dominated 10-core unit-distance graph on 11 to 13 vertices has an 8-clique joined
  to all remaining vertices).
- H3: Brooks theorem for maximum degree at most 10 and K11-free finite unit-distance graphs.
- H4: Proper 10-colorability of every 11-vertex-critical unit-diameter set in 9-dimensional
  Euclidean space with at least 14 points, minimum degree at least 10, maximum degree at
  least 11, no dominated vertices, no 11-clique, no clique cutset, spherical shell norm
  bounds 1/10 <= ||x||^2 <= 9/20, and inner-product band -9/20 <= <x, y> <= -1/20.
-/

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical

private lemma exists_inj_match {α : Type*} (K : Finset α)
    (cA cB : α → Fin 10)
    (hcA : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → cA x ≠ cA y)
    (hcB : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → cB x ≠ cB y) :
    ∃ σ : Fin 10 → Fin 10, Function.Injective σ ∧ ∀ x ∈ K, σ (cB x) = cA x := by
  let S : Finset (Fin 10) := K.image cB
  let T : Finset (Fin 10) := K.image cA
  have hcardS : S.card = K.card := Finset.card_image_of_injOn (fun x hx y hy h => by
    by_contra hne
    exact hcB x hx y hy hne h)
  have hcardT : T.card = K.card := Finset.card_image_of_injOn (fun x hx y hy h => by
    by_contra hne
    exact hcA x hx y hy hne h)
  have hcardCompl : Fintype.card {i : Fin 10 // i ∉ S} = Fintype.card {j : Fin 10 // j ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hcardS, hcardT]
  let e : {i : Fin 10 // i ∉ S} ≃ {j : Fin 10 // j ∉ T} := Fintype.equivOfCardEq hcardCompl
  let σ : Fin 10 → Fin 10 := fun i =>
    if hi : i ∈ S then cA (Classical.choose (Finset.mem_image.mp hi))
    else (e ⟨i, hi⟩).1
  refine ⟨σ, ?_, ?_⟩
  · intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S
    · simp only [σ, dif_pos h1, dif_pos h2] at heq
      set x₁ := Classical.choose (Finset.mem_image.mp h1)
      set x₂ := Classical.choose (Finset.mem_image.mp h2)
      have hx₁ : x₁ ∈ K ∧ cB x₁ = i₁ := Classical.choose_spec (Finset.mem_image.mp h1)
      have hx₂ : x₂ ∈ K ∧ cB x₂ = i₂ := Classical.choose_spec (Finset.mem_image.mp h2)
      have hxeq : x₁ = x₂ := by
        by_contra hne
        exact hcA x₁ hx₁.1 x₂ hx₂.1 hne heq
      rw [← hx₁.2, ← hx₂.2, hxeq]
    · simp only [σ, dif_pos h1, dif_neg h2] at heq
      set x₁ := Classical.choose (Finset.mem_image.mp h1)
      have hx₁ : x₁ ∈ K ∧ cB x₁ = i₁ := Classical.choose_spec (Finset.mem_image.mp h1)
      have hmemT : cA x₁ ∈ T := Finset.mem_image_of_mem cA hx₁.1
      rw [heq] at hmemT
      exact False.elim ((e ⟨i₂, h2⟩).2 hmemT)
    · simp only [σ, dif_neg h1, dif_pos h2] at heq
      set x₂ := Classical.choose (Finset.mem_image.mp h2)
      have hx₂ : x₂ ∈ K ∧ cB x₂ = i₂ := Classical.choose_spec (Finset.mem_image.mp h2)
      have hmemT : cA x₂ ∈ T := Finset.mem_image_of_mem cA hx₂.1
      rw [← heq] at hmemT
      exact False.elim ((e ⟨i₁, h1⟩).2 hmemT)
    · simp only [σ, dif_neg h1, dif_neg h2] at heq
      have hsub : e ⟨i₁, h1⟩ = e ⟨i₂, h2⟩ := Subtype.ext heq
      have hinj := e.injective hsub
      exact congrArg Subtype.val hinj
  · intro x hx
    have hmemS : cB x ∈ S := Finset.mem_image_of_mem cB hx
    simp only [σ, dif_pos hmemS]
    set x' := Classical.choose (Finset.mem_image.mp hmemS)
    have hx' : x' ∈ K ∧ cB x' = cB x := Classical.choose_spec (Finset.mem_image.mp hmemS)
    have hxeq : x' = x := by
      by_contra hne
      exact hcB x' hx'.1 x hx hne hx'.2
    rw [hxeq]

def H1 : Prop :=
  ∀ F : Finset (Space 9),
    (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) →
    (∃ K ⊆ F, K.card = 8 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      (∀ x ∈ F \ K, ∀ y ∈ K, dist x y = 1)) →
    ∃ c : Space 9 → Fin 10, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y

def H2 : Prop :=
  ∀ F : Finset (Space 9),
    11 ≤ F.card → F.card ≤ 13 →
    (∀ x ∈ F, 10 ≤ (F.filter (fun y => dist x y = 1)).card) →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (∀ z ∈ F, dist x z = 1 → dist y z = 1)) →
    (∀ K ⊆ F, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ 10) →
    (¬ ∃ c : Space 9 → Fin 10, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y) →
    ∃ K ⊆ F, K.card = 8 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      (∀ x ∈ F \ K, ∀ y ∈ K, dist x y = 1)

def H3 : Prop :=
  ∀ F : Finset (Space 9),
    (∀ x ∈ F, (F.filter (fun y => dist x y = 1)).card ≤ 10) →
    (∀ K ⊆ F, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ 10) →
    ∃ c : Space 9 → Fin 10, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y

def H4 : Prop :=
  ∀ F : Finset (Space 9),
    14 ≤ F.card →
    (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) →
    (∀ x ∈ F, 10 ≤ (F.filter (fun y => dist x y = 1)).card) →
    (∃ x ∈ F, 11 ≤ (F.filter (fun y => dist x y = 1)).card) →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (∀ z ∈ F, dist x z = 1 → dist y z = 1)) →
    (∀ K ⊆ F, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ 10) →
    (∀ x ∈ F, (1 : ℝ) / 10 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (9 : ℝ) / 20) →
    (∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → -((9 : ℝ) / 20) ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ -((1 : ℝ) / 20)) →
    (∀ F' ⊂ F, ∃ c : Space 9 → Fin 10, ∀ x ∈ F', ∀ y ∈ F', dist x y = 1 → c x ≠ c y) →
    (∀ A ⊆ F, ∀ B ⊆ F, A ∪ B = F → A ⊂ F → B ⊂ F →
      (∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → dist x y = 1) →
      ∃ x ∈ A \ B, ∃ y ∈ B \ A, dist x y = 1) →
    ∃ c : Space 9 → Fin 10, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_196319_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 F _ hdiam _ _ hclique hnorm hinner
  by_contra hnotcol
  let bad : Finset (Finset (OMA.S_mo_196319.Space 9)) :=
    F.powerset.filter (fun G => ¬ ∃ c : OMA.S_mo_196319.Space 9 → Fin 10,
      ∀ x ∈ G, ∀ y ∈ G, dist x y = 1 → c x ≠ c y)
  have hbad_ne : bad.Nonempty := ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hnotcol⟩⟩
  obtain ⟨F₀, hF₀_mem, hF₀_min⟩ := Finset.exists_min_image bad Finset.card hbad_ne
  have hF₀_sub : F₀ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₀_mem).1
  have hF₀_notcol : ¬ ∃ c : OMA.S_mo_196319.Space 9 → Fin 10,
      ∀ x ∈ F₀, ∀ y ∈ F₀, dist x y = 1 → c x ≠ c y :=
    (Finset.mem_filter.mp hF₀_mem).2
  have hF₀_crit : ∀ F' ⊂ F₀, ∃ c : OMA.S_mo_196319.Space 9 → Fin 10,
      ∀ x ∈ F', ∀ y ∈ F', dist x y = 1 → c x ≠ c y := by
    intro F' hss
    by_contra hnc
    have hmem : F' ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hss.subset.trans hF₀_sub), hnc⟩
    have hle := hF₀_min F' hmem
    have hlt := Finset.card_lt_card hss
    omega
  have hF₀_card11 : 11 ≤ F₀.card := by
    by_contra hlt
    have hle10 : F₀.card ≤ 10 := by omega
    apply hF₀_notcol
    let e : F₀ ≃ Fin F₀.card := F₀.equivFin
    refine ⟨fun x => if hx : x ∈ F₀ then ⟨(e ⟨x, hx⟩).1, lt_of_lt_of_le (e ⟨x, hx⟩).2 hle10⟩ else 0, ?_⟩
    intro x hx y hy hdist hEq
    have hxy : x ≠ y := by
      intro heq
      subst heq
      simp at hdist
    simp only [dif_pos hx, dif_pos hy, Fin.mk.injEq] at hEq
    have hfin : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Fin.ext hEq
    have hsub : (⟨x, hx⟩ : F₀) = ⟨y, hy⟩ := e.injective hfin
    exact hxy (congrArg Subtype.val hsub)
  have hF₀_diam : ∀ x ∈ F₀, ∀ y ∈ F₀, dist x y ≤ 1 :=
    fun x hx y hy => hdiam x (hF₀_sub hx) y (hF₀_sub hy)
  have hF₀_clique : ∀ K ⊆ F₀, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ 10 :=
    fun K hK => hclique K (hK.trans hF₀_sub)
  have hF₀_deg : ∀ x ∈ F₀, 10 ≤ (F₀.filter (fun y => dist x y = 1)).card := by
    intro x hx
    by_contra hlt
    have hlt10 : (F₀.filter (fun y => dist x y = 1)).card < 10 := by omega
    obtain ⟨c', hc'⟩ := hF₀_crit (F₀.erase x) (Finset.erase_ssubset hx)
    let used : Finset (Fin 10) := (F₀.filter (fun y => dist x y = 1)).image c'
    have hused_lt : used.card < (Finset.univ : Finset (Fin 10)).card := by
      calc
        used.card ≤ (F₀.filter (fun y => dist x y = 1)).card := Finset.card_image_le
        _ < 10 := hlt10
        _ = (Finset.univ : Finset (Fin 10)).card := by simp
    obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    apply hF₀_notcol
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
  have hF₀_ndom : ∀ x ∈ F₀, ∀ y ∈ F₀, x ≠ y → ¬ (∀ z ∈ F₀, dist x z = 1 → dist y z = 1) := by
    intro x hx y hy hxy hdom
    obtain ⟨c', hc'⟩ := hF₀_crit (F₀.erase x) (Finset.erase_ssubset hx)
    apply hF₀_notcol
    refine ⟨fun z => if z = x then c' y else c' z, ?_⟩
    intro u hu v hv hdist
    have hy' : y ∈ F₀.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    by_cases hux : u = x
    · subst hux
      by_cases hvx : v = u
      · subst hvx
        simp at hdist
      · simp only [ite_true, if_neg hvx]
        exact hc' y hy' v (Finset.mem_erase.mpr ⟨hvx, hv⟩) (hdom v hv hdist)
    · by_cases hvx : v = x
      · subst hvx
        simp only [if_neg hux, ite_true]
        exact (hc' y hy' u (Finset.mem_erase.mpr ⟨hux, hu⟩)
          (hdom u hu (by rw [dist_comm]; exact hdist))).symm
      · simp only [if_neg hux, if_neg hvx]
        exact hc' u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) hdist
  have hF₀_card14 : 14 ≤ F₀.card := by
    by_contra hlt
    have hle13 : F₀.card ≤ 13 := by omega
    have hjoin := h2 F₀ hF₀_card11 hle13 hF₀_deg hF₀_ndom hF₀_clique hF₀_notcol
    exact hF₀_notcol (h1 F₀ hF₀_diam hjoin)
  have hF₀_maxdeg : ∃ x ∈ F₀, 11 ≤ (F₀.filter (fun y => dist x y = 1)).card := by
    by_contra hall
    push_neg at hall
    have hle10 : ∀ x ∈ F₀, (F₀.filter (fun y => dist x y = 1)).card ≤ 10 := by
      intro x hx
      have := hall x hx
      omega
    exact hF₀_notcol (h3 F₀ hle10 hF₀_clique)
  have hF₀_shell : ∀ x ∈ F₀, (1 : ℝ) / 10 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (9 : ℝ) / 20 := by
    intro x hx
    refine ⟨?_, hnorm x (hF₀_sub hx)⟩
    have hpos : 0 < (F₀.filter (fun y => dist x y = 1)).card := by
      have := hF₀_deg x hx
      omega
    obtain ⟨y, hy_filt⟩ := Finset.card_pos.mp hpos
    have hy : y ∈ F₀ := (Finset.mem_filter.mp hy_filt).1
    have hd : dist x y = 1 := (Finset.mem_filter.mp hy_filt).2
    have hny : ‖y‖ ^ 2 ≤ (9 : ℝ) / 20 := hnorm y (hF₀_sub hy)
    have htri : (1 : ℝ) ≤ ‖x‖ + ‖y‖ := by
      have h1 : ‖x - y‖ = 1 := by rwa [← dist_eq_norm]
      have h2 := norm_sub_le x y
      linarith
    have hnx0 : 0 ≤ ‖x‖ := norm_nonneg x
    have hny0 : 0 ≤ ‖y‖ := norm_nonneg y
    by_contra hlt
    push_neg at hlt
    have hnx_lt : ‖x‖ < (8 : ℝ) / 25 := by nlinarith
    have hny_gt : (17 : ℝ) / 25 < ‖y‖ := by linarith
    nlinarith
  have hF₀_band :
      ∀ x ∈ F₀, ∀ y ∈ F₀, dist x y = 1 → -((9 : ℝ) / 20) ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ -((1 : ℝ) / 20) := by
    intro x hx y hy hd
    refine ⟨?_, hinner x (hF₀_sub hx) y (hF₀_sub hy) hd⟩
    have hnx : ‖x‖ ^ 2 ≤ (9 : ℝ) / 20 := hnorm x (hF₀_sub hx)
    have hny : ‖y‖ ^ 2 ≤ (9 : ℝ) / 20 := hnorm y (hF₀_sub hy)
    have hadd := norm_add_sq_real x y
    have hnn : 0 ≤ ‖x + y‖ ^ 2 := sq_nonneg _
    linarith
  have hF₀_nocut :
      ∀ A ⊆ F₀, ∀ B ⊆ F₀, A ∪ B = F₀ → A ⊂ F₀ → B ⊂ F₀ →
        (∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → dist x y = 1) →
        ∃ x ∈ A \ B, ∃ y ∈ B \ A, dist x y = 1 := by
    intro A hAF B hBF hunion hAss hBss hABclique
    by_contra hnoedge
    push_neg at hnoedge
    obtain ⟨cA, hcA⟩ := hF₀_crit A hAss
    obtain ⟨cB, hcB⟩ := hF₀_crit B hBss
    have hcA_K : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → cA x ≠ cA y := by
      intro x hx y hy hne
      exact hcA x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 (hABclique x hx y hy hne)
    have hcB_K : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → cB x ≠ cB y := by
      intro x hx y hy hne
      exact hcB x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 (hABclique x hx y hy hne)
    obtain ⟨σ, hσ_inj, hσ_match⟩ := exists_inj_match (A ∩ B) cA cB hcA_K hcB_K
    apply hF₀_notcol
    refine ⟨fun z => if z ∈ A then cA z else σ (cB z), ?_⟩
    intro u hu v hv hd
    have huAB : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (hunion.symm ▸ hu)
    have hvAB : v ∈ A ∨ v ∈ B := Finset.mem_union.mp (hunion.symm ▸ hv)
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · simp only [if_pos huA, if_pos hvA]
      exact hcA u huA v hvA hd
    · simp only [if_pos huA, if_neg hvA]
      have hvB : v ∈ B := hvAB.resolve_left hvA
      by_cases huB : u ∈ B
      · have huK : u ∈ A ∩ B := Finset.mem_inter.mpr ⟨huA, huB⟩
        rw [← hσ_match u huK]
        exact fun h => hcB u huB v hvB hd (hσ_inj h)
      · exact False.elim (hnoedge u (Finset.mem_sdiff.mpr ⟨huA, huB⟩)
          v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) hd)
    · simp only [if_neg huA, if_pos hvA]
      have huB : u ∈ B := huAB.resolve_left huA
      by_cases hvB : v ∈ B
      · have hvK : v ∈ A ∩ B := Finset.mem_inter.mpr ⟨hvA, hvB⟩
        rw [← hσ_match v hvK]
        exact fun h => hcB u huB v hvB hd (hσ_inj h)
      · exact False.elim (hnoedge v (Finset.mem_sdiff.mpr ⟨hvA, hvB⟩)
          u (Finset.mem_sdiff.mpr ⟨huB, huA⟩) (by rw [dist_comm]; exact hd))
    · simp only [if_neg huA, if_neg hvA]
      have huB : u ∈ B := huAB.resolve_left huA
      have hvB : v ∈ B := hvAB.resolve_left hvA
      exact fun h => hcB u huB v hvB hd (hσ_inj h)
  exact hF₀_notcol
    (h4 F₀ hF₀_card14 hF₀_diam hF₀_deg hF₀_maxdeg hF₀_ndom hF₀_clique hF₀_shell hF₀_band hF₀_crit hF₀_nocut)

end OMA.R_mo_196319_R1_H4_R1_H3_R1
