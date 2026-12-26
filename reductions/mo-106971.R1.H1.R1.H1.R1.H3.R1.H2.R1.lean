import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

-- Credit: @bigdegenenergy

open OMA.S_mo_106971
open CategoryTheory Limits AlgebraicTopology Simplicial
open scoped Topology unitInterval

namespace OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1

noncomputable section

private abbrev S3 := {v : E // ∑ i : Fin 4, v i ^ 2 = 1}

private def s0 : S3 := ⟨fun i => if i = 0 then 1 else 0, by simp⟩

private def K3 : SSet.{0} where
  obj n :=
    { c : (⦋3⦌ ⟶ n.unop) → ℤ //
      (∀ v, ¬ Function.Injective v.toOrderHom → c v = 0) ∧
      (∀ w : ⦋4⦌ ⟶ n.unop,
        ∑ i : Fin 5, (-1 : ℤ) ^ i.val * c (SimplexCategory.δ (n := 3) i ≫ w) = 0) }
  map f := TypeCat.ofHom fun c =>
    ⟨fun v => c.1 (v ≫ f.unop),
      fun v hv => c.2.1 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
        change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
        rw [hab]))),
      fun w => by
        have h := c.2.2 (w ≫ f.unop)
        simpa [Category.assoc] using h⟩

private def c0 : K3 _⦋0⦌ :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

private def k0 : SSet.toTop.obj K3 :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app K3).app (.op ⦋0⦌) c0)

private lemma K3_zero_subsingleton : Subsingleton (K3 _⦋0⦌) := by
  refine ⟨fun a b => Subtype.ext (funext fun v => ?_)⟩
  have hni : ¬ Function.Injective v.toOrderHom := by
    intro hinj
    have hcard := Fintype.card_le_of_injective v.toOrderHom hinj
    simp at hcard
  rw [a.2.1 v hni, b.2.1 v hni]

private lemma K3_two_subsingleton : Subsingleton (K3 _⦋2⦌) := by
  refine ⟨fun a b => Subtype.ext (funext fun v => ?_)⟩
  have hni : ¬ Function.Injective v.toOrderHom := by
    intro hinj
    have hcard := Fintype.card_le_of_injective v.toOrderHom hinj
    simp at hcard
  rw [a.2.1 v hni, b.2.1 v hni]

private lemma exists_adj_eq_of_hom_four_three (w : ⦋4⦌ ⟶ ⦋3⦌) :
    ∃ j : Fin 4, w.toOrderHom j.castSucc = w.toOrderHom j.succ := by
  by_contra h
  push Not at h
  have hlt : ∀ j : Fin 4, (w.toOrderHom j.castSucc).val < (w.toOrderHom j.succ).val := by
    intro j
    have hle : w.toOrderHom j.castSucc ≤ w.toOrderHom j.succ :=
      w.toOrderHom.monotone (Fin.castSucc_le_succ j)
    exact lt_of_le_of_ne hle (fun heq => h j (Fin.ext heq))
  have h01 : (w.toOrderHom 0).val < (w.toOrderHom 1).val := hlt 0
  have h12 : (w.toOrderHom 1).val < (w.toOrderHom 2).val := hlt 1
  have h23 : (w.toOrderHom 2).val < (w.toOrderHom 3).val := hlt 2
  have h34 : (w.toOrderHom 3).val < (w.toOrderHom 4).val := hlt 3
  have h4 : (w.toOrderHom 4).val < 4 := (w.toOrderHom 4).isLt
  omega

private def ι3 : K3 _⦋3⦌ := by
  classical
  refine ⟨fun v => if v = 𝟙 ⦋3⦌ then 1 else 0, ?_, ?_⟩
  · intro v hni
    have hne : v ≠ 𝟙 ⦋3⦌ := by
      intro h
      apply hni
      rw [h]
      exact Function.injective_id
    simp [hne]
  · intro w
    obtain ⟨j, hj⟩ := exists_adj_eq_of_hom_four_three w
    have hpair : SimplexCategory.δ (n := 3) j.castSucc ≫ w =
        SimplexCategory.δ (n := 3) j.succ ≫ w := by
      ext x
      change (w.toOrderHom (j.castSucc.succAbove x)).val = (w.toOrderHom (j.succ.succAbove x)).val
      by_cases hx : x.val < j.val
      · have h1 : j.castSucc.succAbove x = x.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by exact hx)
        have h2 : j.succ.succAbove x = x.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by
            change x.val < j.val + 1
            omega)
        rw [h1, h2]
      · by_cases hxeq : x.val = j.val
        · have h1 : j.castSucc.succAbove x = j.succ := by
            have hle : j.castSucc ≤ x.castSucc := by
              change j.val ≤ x.val
              omega
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            exact Fin.ext (by simp [hxeq])
          have h2 : j.succ.succAbove x = j.castSucc := by
            have hlt : x.castSucc < j.succ := by
              change x.val < j.val + 1
              omega
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
            exact Fin.ext (by simp [hxeq])
          rw [h1, h2, hj]
        · have h1 : j.castSucc.succAbove x = x.succ :=
            Fin.succAbove_of_le_castSucc _ _ (by
              change j.val ≤ x.val
              omega)
          have h2 : j.succ.succAbove x = x.succ :=
            Fin.succAbove_of_le_castSucc _ _ (by
              change j.val + 1 ≤ x.val
              omega)
          rw [h1, h2]
    have hother : ∀ i : Fin 5, i ≠ j.castSucc → i ≠ j.succ →
        SimplexCategory.δ (n := 3) i ≫ w ≠ 𝟙 ⦋3⦌ := by
      intro i hi1 hi2 heq
      have hinj : Function.Injective (SimplexCategory.δ (n := 3) i ≫ w).toOrderHom := by
        rw [heq]
        exact Function.injective_id
      have hsurj1 : ∃ x : Fin 4, i.succAbove x = j.castSucc := by
        rcases Fin.exists_succAbove_eq hi1.symm with ⟨x, hx⟩
        exact ⟨x, hx⟩
      have hsurj2 : ∃ y : Fin 4, i.succAbove y = j.succ := by
        rcases Fin.exists_succAbove_eq hi2.symm with ⟨y, hy⟩
        exact ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hsurj1
      obtain ⟨y, hy⟩ := hsurj2
      have hxy_ne : x ≠ y := by
        intro hxy
        subst hxy
        have : j.castSucc = j.succ := hx.symm.trans hy
        have := congrArg Fin.val this
        simp at this
      have hwxy : (SimplexCategory.δ (n := 3) i ≫ w).toOrderHom x =
          (SimplexCategory.δ (n := 3) i ≫ w).toOrderHom y := by
        change w.toOrderHom (i.succAbove x) = w.toOrderHom (i.succAbove y)
        rw [hx, hy, hj]
      exact hxy_ne (hinj hwxy)
    have hne : j.castSucc ≠ j.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase j.castSucc).erase j.succ,
        (-1 : ℤ) ^ i.val * (if SimplexCategory.δ (n := 3) i ≫ w = 𝟙 ⦋3⦌ then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : i ≠ j.castSucc := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hi2 : i ≠ j.succ := Finset.ne_of_mem_erase hi
      simp [hother i hi1 hi2]
    rw [hrest, add_zero, hpair]
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring

private def φ : C(stdSimplex ℝ (Fin 4), SSet.toTop.obj K3) :=
  TopCat.toSSetObjEquiv (SSet.toTop.obj K3) (.op ⦋3⦌)
    ((sSetTopAdj.unit.app K3).app (.op ⦋3⦌) ι3)

private lemma φ_boundary (t : stdSimplex ℝ (Fin 4)) (i : Fin 4) (ht : t.val i = 0) :
    φ t = k0 := by
  let t' : stdSimplex ℝ (Fin 3) :=
    ⟨fun j => t.val (i.succAbove j),
      fun j => t.2.1 (i.succAbove j),
      by
        have hsum := t.2.2
        rw [Fin.sum_univ_succAbove _ i, ht, zero_add] at hsum
        exact hsum⟩
  have hmap : stdSimplex.map i.succAbove t' = t := by
    apply Subtype.ext
    ext k
    change FunOnFinite.linearMap ℝ ℝ i.succAbove t'.val k = t.val k
    rw [FunOnFinite.linearMap_apply_apply]
    by_cases hk : k = i
    · subst hk
      rw [ht]
      refine Finset.sum_eq_zero fun j hj => ?_
      exfalso
      have hmem := Finset.mem_filter.mp hj
      exact Fin.succAbove_ne k j hmem.2
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      have hfilt : Finset.filter (fun x : Fin 3 => i.succAbove x = i.succAbove j) Finset.univ = {j} := by
        ext x
        simp [(Fin.succAbove_right_injective).eq_iff]
      rw [hfilt, Finset.sum_singleton]
  rw [← hmap]
  have h1 : φ (stdSimplex.map i.succAbove t') =
      TopCat.toSSetObjEquiv (SSet.toTop.obj K3) (.op ⦋2⦌)
        ((TopCat.toSSet.obj (SSet.toTop.obj K3)).δ i
          ((sSetTopAdj.unit.app K3).app (.op ⦋3⦌) ι3)) t' := by
    symm
    exact TopCat.toSSetObjEquiv_δ_apply _ i t'
  rw [h1]
  have hnat : (TopCat.toSSet.obj (SSet.toTop.obj K3)).δ i
      ((sSetTopAdj.unit.app K3).app (.op ⦋3⦌) ι3) =
      (sSetTopAdj.unit.app K3).app (.op ⦋2⦌) (K3.δ i ι3) := by
    have h := congrArg (fun m => m ι3)
      ((sSetTopAdj.unit.app K3).naturality (SimplexCategory.δ (n := 2) i).op)
    exact h.symm
  rw [hnat]
  have hconst : K3.δ i ι3 = K3.map (⦋2⦌.const ⦋0⦌ 0).op c0 :=
    @Subsingleton.elim _ K3_two_subsingleton _ _
  rw [hconst]
  have hnat2 : (sSetTopAdj.unit.app K3).app (.op ⦋2⦌) (K3.map (⦋2⦌.const ⦋0⦌ 0).op c0) =
      (TopCat.toSSet.obj (SSet.toTop.obj K3)).map (⦋2⦌.const ⦋0⦌ 0).op
        ((sSetTopAdj.unit.app K3).app (.op ⦋0⦌) c0) := by
    exact congrArg (fun m => m c0)
      ((sSetTopAdj.unit.app K3).naturality (⦋2⦌.const ⦋0⦌ 0).op)
  rw [hnat2]
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  have hpt : stdSimplex.map (⦋2⦌.const ⦋0⦌ 0) t' = (default : stdSimplex ℝ (Fin 1)) :=
    Subsingleton.elim _ _
  rw [hpt]
  rfl

-- Explicit quotient map uMap : Δ³ → S³ collapsing ∂Δ³ to s0

private def min4 (t : Fin 4 → ℝ) : ℝ :=
  min (t 0) (min (t 1) (min (t 2) (t 3)))

private lemma min4_le (t : Fin 4 → ℝ) (i : Fin 4) : min4 t ≤ t i := by
  fin_cases i
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

private lemma le_min4 (t : Fin 4 → ℝ) (a : ℝ) (h : ∀ i : Fin 4, a ≤ t i) : a ≤ min4 t :=
  le_min (h 0) (le_min (h 1) (le_min (h 2) (h 3)))

private lemma min4_nonneg (t : stdSimplex ℝ (Fin 4)) : 0 ≤ min4 t.val :=
  le_min4 t.val 0 t.2.1

private lemma min4_le_quarter (t : stdSimplex ℝ (Fin 4)) : min4 t.val ≤ 1 / 4 := by
  have h0 := min4_le t.val 0
  have h1 := min4_le t.val 1
  have h2 := min4_le t.val 2
  have h3 := min4_le t.val 3
  have hsum : t.val 0 + t.val 1 + t.val 2 + t.val 3 = 1 := by
    simpa [Fin.sum_univ_four] using t.2.2
  linarith

private lemma min4_eq_zero_iff (t : stdSimplex ℝ (Fin 4)) :
    min4 t.val = 0 ↔ ∃ i : Fin 4, t.val i = 0 := by
  constructor
  · intro h
    have h0 := t.2.1 0; have h1 := t.2.1 1; have h2 := t.2.1 2; have h3 := t.2.1 3
    by_cases c0 : t.val 0 = 0
    · exact ⟨0, c0⟩
    · by_cases c1 : t.val 1 = 0
      · exact ⟨1, c1⟩
      · by_cases c2 : t.val 2 = 0
        · exact ⟨2, c2⟩
        · by_cases c3 : t.val 3 = 0
          · exact ⟨3, c3⟩
          · have hp : 0 < min4 t.val := by
              unfold min4
              exact lt_min (lt_of_le_of_ne h0 (Ne.symm c0))
                (lt_min (lt_of_le_of_ne h1 (Ne.symm c1))
                  (lt_min (lt_of_le_of_ne h2 (Ne.symm c2)) (lt_of_le_of_ne h3 (Ne.symm c3))))
            linarith
  · rintro ⟨i, hi⟩
    exact le_antisymm (by rw [← hi]; exact min4_le t.val i) (min4_nonneg t)

private def μSimp (t : stdSimplex ℝ (Fin 4)) : ℝ := 1 - 4 * min4 t.val

private lemma μSimp_bounds (t : stdSimplex ℝ (Fin 4)) : 0 ≤ μSimp t ∧ μSimp t ≤ 1 := by
  unfold μSimp
  constructor <;> linarith [min4_nonneg t, min4_le_quarter t]

private def wSq (t : stdSimplex ℝ (Fin 4)) : ℝ :=
  (t.val 1 - 1 / 4) ^ 2 + (t.val 2 - 1 / 4) ^ 2 + (t.val 3 - 1 / 4) ^ 2

private lemma wSq_nonneg (t : stdSimplex ℝ (Fin 4)) : 0 ≤ wSq t := by
  unfold wSq; positivity

private lemma wSq_eq_zero_iff (t : stdSimplex ℝ (Fin 4)) :
    wSq t = 0 ↔ min4 t.val = 1 / 4 := by
  have hsum : t.val 0 + t.val 1 + t.val 2 + t.val 3 = 1 := by
    simpa [Fin.sum_univ_four] using t.2.2
  constructor
  · intro hw
    unfold wSq at hw
    have h1 : t.val 1 = 1 / 4 := by nlinarith [sq_nonneg (t.val 1 - 1 / 4), sq_nonneg (t.val 2 - 1 / 4), sq_nonneg (t.val 3 - 1 / 4)]
    have h2 : t.val 2 = 1 / 4 := by nlinarith [sq_nonneg (t.val 1 - 1 / 4), sq_nonneg (t.val 2 - 1 / 4), sq_nonneg (t.val 3 - 1 / 4)]
    have h3 : t.val 3 = 1 / 4 := by nlinarith [sq_nonneg (t.val 1 - 1 / 4), sq_nonneg (t.val 2 - 1 / 4), sq_nonneg (t.val 3 - 1 / 4)]
    have h0 : t.val 0 = 1 / 4 := by linarith
    simp [min4, h0, h1, h2, h3]
  · intro hm
    have h0 : 1 / 4 ≤ t.val 0 := hm ▸ min4_le t.val 0
    have h1 : 1 / 4 ≤ t.val 1 := hm ▸ min4_le t.val 1
    have h2 : 1 / 4 ≤ t.val 2 := hm ▸ min4_le t.val 2
    have h3 : 1 / 4 ≤ t.val 3 := hm ▸ min4_le t.val 3
    unfold wSq
    have e1 : t.val 1 = 1 / 4 := by linarith
    have e2 : t.val 2 = 1 / 4 := by linarith
    have e3 : t.val 3 = 1 / 4 := by linarith
    simp [e1, e2, e3]

private def uFun (t : stdSimplex ℝ (Fin 4)) : E := fun i =>
  if i = 0 then 2 * μSimp t - 1
  else if Real.sqrt (wSq t) = 0 then 0
  else Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) * (t.val i - 1 / 4) / Real.sqrt (wSq t)

private lemma uFun_mem_S3 (t : stdSimplex ℝ (Fin 4)) : ∑ i : Fin 4, (uFun t i) ^ 2 = 1 := by
  have hb := μSimp_bounds t
  have hs : 0 ≤ 1 - (2 * μSimp t - 1) ^ 2 := by nlinarith
  rw [Fin.sum_univ_four]
  simp only [uFun, ↓reduceIte, Fin.reduceEq]
  by_cases hn : Real.sqrt (wSq t) = 0
  · have hw : wSq t = 0 := by
      have := Real.sq_sqrt (wSq_nonneg t)
      rw [hn] at this
      linarith
    have hm : min4 t.val = 1 / 4 := (wSq_eq_zero_iff t).mp hw
    have hμ : μSimp t = 0 := by unfold μSimp; linarith
    simp [hn, hμ]
  · have hw_pos : 0 < wSq t := by
      rcases lt_or_eq_of_le (wSq_nonneg t) with h | h
      · exact h
      · exfalso; apply hn; simp [← h]
    have hsqn : Real.sqrt (wSq t) ^ 2 = wSq t := Real.sq_sqrt (wSq_nonneg t)
    have hsqr : Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) ^ 2 = 1 - (2 * μSimp t - 1) ^ 2 :=
      Real.sq_sqrt hs
    simp only [hn, ↓reduceIte]
    have hne : Real.sqrt (wSq t) ^ 2 ≠ 0 := pow_ne_zero 2 hn
    calc
      (2 * μSimp t - 1) ^ 2 +
          (Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) * (t.val 1 - 1 / 4) / Real.sqrt (wSq t)) ^ 2 +
          (Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) * (t.val 2 - 1 / 4) / Real.sqrt (wSq t)) ^ 2 +
          (Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) * (t.val 3 - 1 / 4) / Real.sqrt (wSq t)) ^ 2
        = (2 * μSimp t - 1) ^ 2 +
          Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) ^ 2 * wSq t / Real.sqrt (wSq t) ^ 2 := by
            unfold wSq; ring
      _ = (2 * μSimp t - 1) ^ 2 + (1 - (2 * μSimp t - 1) ^ 2) * wSq t / wSq t := by
            rw [hsqn, hsqr]
      _ = 1 := by
            have hwne : wSq t ≠ 0 := ne_of_gt hw_pos
            field_simp [hwne]
            ring

private lemma continuous_uFun : Continuous uFun := by
  have hmin : Continuous (fun t : stdSimplex ℝ (Fin 4) => min4 t.val) := by
    unfold min4
    have hc : ∀ i : Fin 4, Continuous (fun t : stdSimplex ℝ (Fin 4) => t.val i) :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    exact (hc 0).min ((hc 1).min ((hc 2).min (hc 3)))
  have hμ : Continuous μSimp := continuous_const.sub (continuous_const.mul hmin)
  have hs : Continuous (fun t : stdSimplex ℝ (Fin 4) => 2 * μSimp t - 1) :=
    (continuous_const.mul hμ).sub continuous_const
  have hrad : Continuous (fun t : stdSimplex ℝ (Fin 4) => Real.sqrt (1 - (2 * μSimp t - 1) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hs.pow 2))
  have hw : Continuous wSq := by
    unfold wSq
    have hc : ∀ i : Fin 4, Continuous (fun t : stdSimplex ℝ (Fin 4) => t.val i - 1 / 4) :=
      fun i => ((continuous_apply i).comp continuous_subtype_val).sub continuous_const
    exact (((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)
  have hn : Continuous (fun t : stdSimplex ℝ (Fin 4) => Real.sqrt (wSq t)) :=
    Real.continuous_sqrt.comp hw
  have hcoord : ∀ j : Fin 3, Continuous (fun t : stdSimplex ℝ (Fin 4) =>
      if Real.sqrt (wSq t) = 0 then (0 : ℝ) else
        Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) * (t.val j.succ - 1 / 4) / Real.sqrt (wSq t)) := by
    intro j
    rw [continuous_iff_continuousAt]
    intro t0
    by_cases h0 : Real.sqrt (wSq t0) = 0
    · have hμ0 : μSimp t0 = 0 := by
        have hw0 : wSq t0 = 0 := by
          have := Real.sq_sqrt (wSq_nonneg t0)
          rw [h0] at this; linarith
        unfold μSimp
        rw [(wSq_eq_zero_iff t0).mp hw0]
        ring
      have hrad0 : Real.sqrt (1 - (2 * μSimp t0 - 1) ^ 2) = 0 := by simp [hμ0]
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hrad_at := Metric.continuousAt_iff.mp (hrad.continuousAt (x := t0)) ε hε
      obtain ⟨δ, hδpos, hδ⟩ := hrad_at
      refine ⟨δ, hδpos, fun t ht => ?_⟩
      have hr : Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) < ε := by
        have := hδ ht
        rw [hrad0, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
        exact this
      simp only [h0, ↓reduceIte, Real.dist_eq, sub_zero]
      by_cases hnt : Real.sqrt (wSq t) = 0
      · simp [hnt, hε]
      · simp only [hnt, ↓reduceIte]
        have hle : abs (t.val j.succ - 1 / 4) ≤ Real.sqrt (wSq t) := by
          have hsq : (t.val j.succ - 1 / 4) ^ 2 ≤ wSq t := by
            unfold wSq
            fin_cases j
            · change (t.val 1 - 1 / 4) ^ 2 ≤ _; nlinarith [sq_nonneg (t.val 2 - 1 / 4), sq_nonneg (t.val 3 - 1 / 4)]
            · change (t.val 2 - 1 / 4) ^ 2 ≤ _; nlinarith [sq_nonneg (t.val 1 - 1 / 4), sq_nonneg (t.val 3 - 1 / 4)]
            · change (t.val 3 - 1 / 4) ^ 2 ≤ _; nlinarith [sq_nonneg (t.val 1 - 1 / 4), sq_nonneg (t.val 2 - 1 / 4)]
          calc
            abs (t.val j.succ - 1 / 4) = Real.sqrt ((t.val j.succ - 1 / 4) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (wSq t) := Real.sqrt_le_sqrt hsq
        have hnpos : 0 < Real.sqrt (wSq t) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnt)
        rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hnpos]
        have hdiv : abs (t.val j.succ - 1 / 4) / Real.sqrt (wSq t) ≤ 1 := (div_le_one hnpos).mpr hle
        calc
          Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) * abs (t.val j.succ - 1 / 4) / Real.sqrt (wSq t)
              = Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) * (abs (t.val j.succ - 1 / 4) / Real.sqrt (wSq t)) := by ring
          _ ≤ Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _)
          _ < ε := by linarith
    · have hopen : IsOpen {t | Real.sqrt (wSq t) ≠ 0} :=
        isOpen_ne.preimage hn
      have hcont_on : ContinuousAt (fun t : stdSimplex ℝ (Fin 4) =>
          Real.sqrt (1 - (2 * μSimp t - 1) ^ 2) * (t.val j.succ - 1 / 4) / Real.sqrt (wSq t)) t0 := by
        have hj : Continuous (fun t : stdSimplex ℝ (Fin 4) => t.val j.succ - 1 / 4) :=
          ((continuous_apply j.succ).comp continuous_subtype_val).sub continuous_const
        exact ((hrad.mul hj).continuousAt).div hn.continuousAt h0
      refine hcont_on.congr ?_
      filter_upwards [hopen.mem_nhds h0] with t ht
      simp [ht]
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [uFun] using hs
  · simpa [uFun] using hcoord 0
  · simpa [uFun] using hcoord 1
  · simpa [uFun] using hcoord 2

private def uMap : C(stdSimplex ℝ (Fin 4), S3) :=
  ⟨fun t => ⟨uFun t, uFun_mem_S3 t⟩, continuous_uFun.subtype_mk _⟩

private lemma uMap_boundary (t : stdSimplex ℝ (Fin 4)) (i : Fin 4) (ht : t.val i = 0) :
    uMap t = s0 := by
  have hm : min4 t.val = 0 := (min4_eq_zero_iff t).mpr ⟨i, ht⟩
  have hμ : μSimp t = 1 := by unfold μSimp; linarith
  ext k
  fin_cases k <;> simp [uMap, uFun, s0, hμ] <;> norm_num

private def uInv (y : S3) : stdSimplex ℝ (Fin 4) :=
  if h : y.val 0 = 1 ∨ y.val 0 = -1 then
    ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩
  else
    let μ := (y.val 0 + 1) / 2
    let d : Fin 4 → ℝ := fun i => if i = 0 then -(y.val 1 + y.val 2 + y.val 3) else y.val i
    let M := max (-d 0) (max (-d 1) (max (-d 2) (-d 3)))
    let lam := μ / (4 * M)
    ⟨fun i => 1 / 4 + lam * d i,
      by
        have hy : y.val 0 ^ 2 + y.val 1 ^ 2 + y.val 2 ^ 2 + y.val 3 ^ 2 = 1 := by
          simpa [Fin.sum_univ_four] using y.2
        have hlt1 : y.val 0 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]) (fun he => h (Or.inl he))
        have hgt1 : -1 < y.val 0 := lt_of_le_of_ne (by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]) (fun he => h (Or.inr he.symm))
        have hμ0 : 0 < μ := by dsimp only [μ]; linarith
        have hμ1 : μ < 1 := by dsimp only [μ]; linarith
        have hMpos : 0 < M := by
          by_contra hMle
          push Not at hMle
          have h0 : -d 0 ≤ 0 := le_trans (le_max_left _ _) hMle
          have h1 : -d 1 ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMle
          have h2 : -d 2 ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMle
          have h3 : -d 3 ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMle
          simp [d] at h0 h1 h2 h3
          have hy1 : y.val 1 = 0 := by linarith
          have hy2 : y.val 2 = 0 := by linarith
          have hy3 : y.val 3 = 0 := by linarith
          have hy0sq : y.val 0 ^ 2 = 1 := by nlinarith
          have : (y.val 0 - 1) * (y.val 0 + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with e | e
          · exact h (Or.inl (by linarith))
          · exact h (Or.inr (by linarith))
        intro i
        have hdi : -d i ≤ M := by
          fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hlam : 0 < lam := div_pos hμ0 (by positivity)
        have hmul : lam * (-d i) ≤ lam * M := mul_le_mul_of_nonneg_left hdi (le_of_lt hlam)
        have hlamM : lam * M = μ / 4 := by
          dsimp only [lam]
          field_simp [ne_of_gt hMpos]
        linarith,
      by
        simp [Fin.sum_univ_four, d]
        ring⟩

private lemma uMap_uInv {y : S3} (hy : y ≠ s0) : uMap (uInv y) = y := by
  have hy_sum : y.val 0 ^ 2 + y.val 1 ^ 2 + y.val 2 ^ 2 + y.val 3 ^ 2 = 1 := by
    simpa [Fin.sum_univ_four] using y.2
  have hy0_ne1 : y.val 0 ≠ 1 := by
    intro h1
    apply hy
    ext i
    have hy1 : y.val 1 = 0 := by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]
    have hy2 : y.val 2 = 0 := by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]
    have hy3 : y.val 3 = 0 := by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]
    fin_cases i <;> simp [s0, h1, hy1, hy2, hy3]
  by_cases hneg : y.val 0 = -1
  · have hy1 : y.val 1 = 0 := by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]
    have hy2 : y.val 2 = 0 := by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]
    have hy3 : y.val 3 = 0 := by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]
    have hif : y.val 0 = 1 ∨ y.val 0 = -1 := Or.inr hneg
    have hinv : uInv y = ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩ := by
      simp [uInv, hif]
    ext i
    rw [hinv]
    fin_cases i <;> simp [uMap, uFun, μSimp, min4, wSq, hneg, hy1, hy2, hy3]
  · have hif : ¬ (y.val 0 = 1 ∨ y.val 0 = -1) := by tauto
    set μ := (y.val 0 + 1) / 2
    set d : Fin 4 → ℝ := fun i => if i = 0 then -(y.val 1 + y.val 2 + y.val 3) else y.val i
    set M := max (-d 0) (max (-d 1) (max (-d 2) (-d 3)))
    set lam := μ / (4 * M)
    have hlt1 : y.val 0 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]) hy0_ne1
    have hgt1 : -1 < y.val 0 := lt_of_le_of_ne (by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]) (Ne.symm hneg)
    have hμ0 : 0 < μ := by dsimp only [μ]; linarith
    have hMpos : 0 < M := by
      by_contra hMle
      push Not at hMle
      have h0 : -d 0 ≤ 0 := le_trans (le_max_left _ _) hMle
      have h1 : -d 1 ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMle
      have h2 : -d 2 ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMle
      have h3 : -d 3 ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMle
      simp [d] at h0 h1 h2 h3
      have hy1 : y.val 1 = 0 := by linarith
      have hy2 : y.val 2 = 0 := by linarith
      have hy3 : y.val 3 = 0 := by linarith
      nlinarith
    have hlam_pos : 0 < lam := div_pos hμ0 (by positivity)
    have hmin_eq : min4 (uInv y).val = 1 / 4 - lam * M := by
      have hval : ∀ i : Fin 4, (uInv y).val i = 1 / 4 + lam * d i := by
        intro i; simp [uInv, hif, μ, d, M, lam]
      unfold min4
      rw [hval 0, hval 1, hval 2, hval 3]
      have hmax_neg : ∀ a b : ℝ, min (1 / 4 + lam * a) (1 / 4 + lam * b) = 1 / 4 - lam * max (-a) (-b) := by
        intro a b
        rcases le_total (-a) (-b) with hab | hab
        · rw [max_eq_right hab, min_eq_right (by nlinarith)]; ring
        · rw [max_eq_left hab, min_eq_left (by nlinarith)]; ring
      have hmin_sub : ∀ a b : ℝ, min (1 / 4 + lam * a) (1 / 4 - lam * b) = 1 / 4 - lam * max (-a) b := by
        intro a b
        rcases le_total (-a) b with hab | hab
        · rw [max_eq_right hab, min_eq_right (by nlinarith)]
        · rw [max_eq_left hab, min_eq_left (by nlinarith)]; ring
      rw [hmax_neg (d 2) (d 3), hmin_sub (d 1), hmin_sub (d 0)]
    have hμ_eq : μSimp (uInv y) = μ := by
      unfold μSimp
      rw [hmin_eq]
      dsimp only [lam]
      field_simp [ne_of_gt hMpos]
      ring
    have hs_eq : 2 * μSimp (uInv y) - 1 = y.val 0 := by
      rw [hμ_eq]; dsimp only [μ]; ring
    have hw_eq : wSq (uInv y) = lam ^ 2 * (1 - y.val 0 ^ 2) := by
      have hval : ∀ i : Fin 4, (uInv y).val i - 1 / 4 = lam * d i := by
        intro i; simp [uInv, hif, μ, d, M, lam]
      unfold wSq
      rw [hval 1, hval 2, hval 3]
      simp only [d, Fin.reduceEq, ↓reduceIte]
      linear_combination lam ^ 2 * hy_sum
    have hrad_pos : 0 < 1 - y.val 0 ^ 2 := by nlinarith
    have hnsqrt : Real.sqrt (wSq (uInv y)) = lam * Real.sqrt (1 - y.val 0 ^ 2) := by
      rw [hw_eq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq (le_of_lt hlam_pos)]
    have hnne : Real.sqrt (wSq (uInv y)) ≠ 0 := by
      rw [hnsqrt]
      exact mul_ne_zero (ne_of_gt hlam_pos) (ne_of_gt (Real.sqrt_pos.mpr hrad_pos))
    have hval1 : (uInv y).val 1 - 1 / 4 = lam * y.val 1 := by simp [uInv, hif, μ, d, M, lam]
    have hval2 : (uInv y).val 2 - 1 / 4 = lam * y.val 2 := by simp [uInv, hif, μ, d, M, lam]
    have hval3 : (uInv y).val 3 - 1 / 4 = lam * y.val 3 := by simp [uInv, hif, μ, d, M, lam]
    apply Subtype.ext
    ext i
    fin_cases i
    · change 2 * μSimp (uInv y) - 1 = y.val 0
      exact hs_eq
    · change (if Real.sqrt (wSq (uInv y)) = 0 then 0 else
        Real.sqrt (1 - (2 * μSimp (uInv y) - 1) ^ 2) * ((uInv y).val 1 - 1 / 4) / Real.sqrt (wSq (uInv y))) = y.val 1
      rw [if_neg hnne, hs_eq, hnsqrt, hval1]
      field_simp [ne_of_gt hlam_pos, ne_of_gt (Real.sqrt_pos.mpr hrad_pos)]
    · change (if Real.sqrt (wSq (uInv y)) = 0 then 0 else
        Real.sqrt (1 - (2 * μSimp (uInv y) - 1) ^ 2) * ((uInv y).val 2 - 1 / 4) / Real.sqrt (wSq (uInv y))) = y.val 2
      rw [if_neg hnne, hs_eq, hnsqrt, hval2]
      field_simp [ne_of_gt hlam_pos, ne_of_gt (Real.sqrt_pos.mpr hrad_pos)]
    · change (if Real.sqrt (wSq (uInv y)) = 0 then 0 else
        Real.sqrt (1 - (2 * μSimp (uInv y) - 1) ^ 2) * ((uInv y).val 3 - 1 / 4) / Real.sqrt (wSq (uInv y))) = y.val 3
      rw [if_neg hnne, hs_eq, hnsqrt, hval3]
      field_simp [ne_of_gt hlam_pos, ne_of_gt (Real.sqrt_pos.mpr hrad_pos)]

private lemma uInv_uMap {t : stdSimplex ℝ (Fin 4)} (ht : uMap t ≠ s0) : uInv (uMap t) = t := by
  have hμ_lt1 : μSimp t < 1 := by
    by_contra hge
    push Not at hge
    have hμ1 : μSimp t = 1 := le_antisymm (μSimp_bounds t).2 hge
    have hm0 : min4 t.val = 0 := by unfold μSimp at hμ1; linarith
    obtain ⟨i, hi⟩ := (min4_eq_zero_iff t).mp hm0
    exact ht (uMap_boundary t i hi)
  by_cases hμ0 : μSimp t = 0
  · have hm : min4 t.val = 1 / 4 := by unfold μSimp at hμ0; linarith
    have hw : wSq t = 0 := (wSq_eq_zero_iff t).mpr hm
    have hsum : t.val 0 + t.val 1 + t.val 2 + t.val 3 = 1 := by
      simpa [Fin.sum_univ_four] using t.2.2
    have h1 : t.val 1 = 1 / 4 := by unfold wSq at hw; nlinarith [sq_nonneg (t.val 1 - 1 / 4), sq_nonneg (t.val 2 - 1 / 4), sq_nonneg (t.val 3 - 1 / 4)]
    have h2 : t.val 2 = 1 / 4 := by unfold wSq at hw; nlinarith [sq_nonneg (t.val 1 - 1 / 4), sq_nonneg (t.val 2 - 1 / 4), sq_nonneg (t.val 3 - 1 / 4)]
    have h3 : t.val 3 = 1 / 4 := by unfold wSq at hw; nlinarith [sq_nonneg (t.val 1 - 1 / 4), sq_nonneg (t.val 2 - 1 / 4), sq_nonneg (t.val 3 - 1 / 4)]
    have h0 : t.val 0 = 1 / 4 := by linarith
    have hu0 : (uMap t).val 0 = -1 := by simp [uMap, uFun, hμ0]
    apply Subtype.ext
    ext i
    simp only [uInv, Or.inr hu0, ↓reduceDIte]
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  · have hμ_pos : 0 < μSimp t := lt_of_le_of_ne (μSimp_bounds t).1 (Ne.symm hμ0)
    have hu0 : (uMap t).val 0 = 2 * μSimp t - 1 := by simp [uMap, uFun]
    have hif : ¬ ((uMap t).val 0 = 1 ∨ (uMap t).val 0 = -1) := by
      rw [hu0]; intro h; rcases h with h | h <;> linarith
    have hm_ne : min4 t.val ≠ 1 / 4 := by
      intro h; apply hμ0; unfold μSimp; rw [h]; ring
    have hw_pos : 0 < wSq t := lt_of_le_of_ne (wSq_nonneg t) (fun h => hm_ne ((wSq_eq_zero_iff t).mp h.symm))
    have hn_pos : 0 < Real.sqrt (wSq t) := Real.sqrt_pos.mpr hw_pos
    have hn_ne : Real.sqrt (wSq t) ≠ 0 := ne_of_gt hn_pos
    set rad := Real.sqrt (1 - (2 * μSimp t - 1) ^ 2)
    have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (by nlinarith)
    set c := rad / Real.sqrt (wSq t)
    have hc_pos : 0 < c := div_pos hrad_pos hn_pos
    have hsum : t.val 0 + t.val 1 + t.val 2 + t.val 3 = 1 := by
      simpa [Fin.sum_univ_four] using t.2.2
    have h1 : (uMap t).val 1 = c * (t.val 1 - 1 / 4) := by
      change (if Real.sqrt (wSq t) = 0 then 0 else rad * (t.val 1 - 1 / 4) / Real.sqrt (wSq t)) = c * (t.val 1 - 1 / 4)
      rw [if_neg hn_ne]; dsimp only [c]; ring
    have h2 : (uMap t).val 2 = c * (t.val 2 - 1 / 4) := by
      change (if Real.sqrt (wSq t) = 0 then 0 else rad * (t.val 2 - 1 / 4) / Real.sqrt (wSq t)) = c * (t.val 2 - 1 / 4)
      rw [if_neg hn_ne]; dsimp only [c]; ring
    have h3 : (uMap t).val 3 = c * (t.val 3 - 1 / 4) := by
      change (if Real.sqrt (wSq t) = 0 then 0 else rad * (t.val 3 - 1 / 4) / Real.sqrt (wSq t)) = c * (t.val 3 - 1 / 4)
      rw [if_neg hn_ne]; dsimp only [c]; ring
    have h0 : -((uMap t).val 1 + (uMap t).val 2 + (uMap t).val 3) = c * (t.val 0 - 1 / 4) := by
      rw [h1, h2, h3]; linear_combination -c * hsum
    have hM : max (-( -((uMap t).val 1 + (uMap t).val 2 + (uMap t).val 3) ))
        (max (-(uMap t).val 1) (max (-(uMap t).val 2) (-(uMap t).val 3))) = c * (μSimp t / 4) := by
      rw [h0, h1, h2, h3]
      have hmax_mul : ∀ a b : ℝ, max (c * a) (c * b) = c * max a b := fun a b =>
        (mul_max_of_nonneg a b (le_of_lt hc_pos)).symm
      have hr : ∀ x : ℝ, -(c * (x - 1 / 4)) = c * (1 / 4 - x) := fun x => by ring
      rw [hr (t.val 0), hr (t.val 1), hr (t.val 2), hr (t.val 3),
        hmax_mul, hmax_mul, hmax_mul]
      have hmax_sub : max (1 / 4 - t.val 0) (max (1 / 4 - t.val 1) (max (1 / 4 - t.val 2) (1 / 4 - t.val 3))) =
          1 / 4 - min4 t.val := by
        unfold min4
        have hm1 : ∀ a b : ℝ, max (1 / 4 - a) (1 / 4 - b) = 1 / 4 - min a b := by
          intro a b
          rcases le_total a b with hab | hab
          · rw [min_eq_left hab, max_eq_left (by linarith)]
          · rw [min_eq_right hab, max_eq_right (by linarith)]
        rw [hm1 (t.val 2) (t.val 3), hm1 (t.val 1), hm1 (t.val 0)]
      rw [hmax_sub]
      unfold μSimp; ring
    have hμ_inv : ((uMap t).val 0 + 1) / 2 = μSimp t := by rw [hu0]; ring
    apply Subtype.ext
    ext i
    simp only [uInv, hif, ↓reduceDIte, hμ_inv]
    change 1 / 4 + μSimp t / (4 * max (-( -((uMap t).val 1 + (uMap t).val 2 + (uMap t).val 3)))
      (max (-(uMap t).val 1) (max (-(uMap t).val 2) (-(uMap t).val 3)))) *
      (if i = 0 then -((uMap t).val 1 + (uMap t).val 2 + (uMap t).val 3) else (uMap t).val i) = t.val i
    rw [hM]
    fin_cases i
    · change 1 / 4 + μSimp t / (4 * (c * (μSimp t / 4))) *
        (-((uMap t).val 1 + (uMap t).val 2 + (uMap t).val 3)) = t.val 0
      rw [h0]
      field_simp [ne_of_gt hc_pos, ne_of_gt hμ_pos]; ring
    · change 1 / 4 + μSimp t / (4 * (c * (μSimp t / 4))) * (uMap t).val 1 = t.val 1
      rw [h1]
      field_simp [ne_of_gt hc_pos, ne_of_gt hμ_pos]; ring
    · change 1 / 4 + μSimp t / (4 * (c * (μSimp t / 4))) * (uMap t).val 2 = t.val 2
      rw [h2]
      field_simp [ne_of_gt hc_pos, ne_of_gt hμ_pos]; ring
    · change 1 / 4 + μSimp t / (4 * (c * (μSimp t / 4))) * (uMap t).val 3 = t.val 3
      rw [h3]
      field_simp [ne_of_gt hc_pos, ne_of_gt hμ_pos]; ring

private lemma uMap_surjective : Function.Surjective uMap := by
  intro y
  by_cases hy : y = s0
  · subst hy
    refine ⟨⟨fun i => if i = 0 then 0 else 1 / 3, fun i => by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_four]; norm_num⟩, ?_⟩
    exact uMap_boundary _ 0 (by simp)
  · exact ⟨uInv y, uMap_uInv hy⟩

private def gFun (y : S3) : SSet.toTop.obj K3 :=
  if y = s0 then k0 else φ (uInv y)

private lemma gFun_comp_uMap (t : stdSimplex ℝ (Fin 4)) : gFun (uMap t) = φ t := by
  unfold gFun
  by_cases ht : uMap t = s0
  · rw [if_pos ht]
    have hμ1 : μSimp t = 1 := by
      have h0 := congrArg (fun y : S3 => y.val 0) ht
      simp [uMap, uFun, s0] at h0
      linarith
    have hm0 : min4 t.val = 0 := by unfold μSimp at hμ1; linarith
    obtain ⟨i, hi⟩ := (min4_eq_zero_iff t).mp hm0
    exact (φ_boundary t i hi).symm
  · rw [if_neg ht, uInv_uMap ht]

private def gMap : C(S3, SSet.toTop.obj K3) :=
  ⟨gFun, by
    have hquot : Topology.IsQuotientMap uMap :=
      uMap.continuous.isClosedMap.isQuotientMap uMap.continuous uMap_surjective
    rw [hquot.continuous_iff]
    have heq : gFun ∘ uMap = φ := funext gFun_comp_uMap
    rw [heq]
    exact φ.continuous⟩

-- Path-connectedness of |K3| from H_0 isomorphism

private lemma pathConnectedSpace_K3
    (hiso0 : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) 0)) :
    PathConnectedSpace (SSet.toTop.obj K3) := by
  have : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) 0) := hiso0
  have hπ0_uniq : Unique (SSet.π₀ K3) :=
    { default := SSet.π₀.mk c0
      uniq := fun x => by
        obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective x
        rw [@Subsingleton.elim _ K3_zero_subsingleton c c0] }
  let eK : K3.homology (AddCommGrpCat.of ℤ) 0 ≅ AddCommGrpCat.of ℤ :=
    K3.homology₀Iso (AddCommGrpCat.of ℤ) ≪≫
      Limits.coproductUniqueIso (fun _ : SSet.π₀ K3 => AddCommGrpCat.of ℤ)
  let eTop : (∐ fun _ : ZerothHomotopy (SSet.toTop.obj K3) => AddCommGrpCat.of ℤ) ≅
      AddCommGrpCat.of ℤ :=
    (TopCat.singularHomology₀Iso (SSet.toTop.obj K3) (AddCommGrpCat.of ℤ)).symm ≪≫
      (asIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) 0)).symm ≪≫ eK
  have hsub : Subsingleton (ZerothHomotopy (SSet.toTop.obj K3)) := by
    refine ⟨fun a b => ?_⟩
    by_contra hab
    classical
    let pa : (∐ fun _ : ZerothHomotopy (SSet.toTop.obj K3) => AddCommGrpCat.of ℤ) ⟶
        AddCommGrpCat.of ℤ :=
      Sigma.desc fun x => if x = a then 𝟙 _ else 0
    let pb : (∐ fun _ : ZerothHomotopy (SSet.toTop.obj K3) => AddCommGrpCat.of ℤ) ⟶
        AddCommGrpCat.of ℤ :=
      Sigma.desc fun x => if x = b then 𝟙 _ else 0
    let ia : AddCommGrpCat.of ℤ ⟶ _ := Sigma.ι (fun _ : ZerothHomotopy (SSet.toTop.obj K3) => AddCommGrpCat.of ℤ) a
    let ib : AddCommGrpCat.of ℤ ⟶ _ := Sigma.ι (fun _ : ZerothHomotopy (SSet.toTop.obj K3) => AddCommGrpCat.of ℤ) b
    let za : ℤ := (ia ≫ eTop.hom) (1 : ℤ)
    let zb : ℤ := (ib ≫ eTop.hom) (1 : ℤ)
    have hcomb : zb • (ia (1 : ℤ)) - za • (ib (1 : ℤ)) = 0 := by
      have h0 : eTop.hom (zb • (ia (1 : ℤ)) - za • (ib (1 : ℤ))) = 0 := by
        rw [map_sub, map_zsmul, map_zsmul]
        change zb • za - za • zb = 0
        simp [mul_comm]
      have h1 := congrArg eTop.inv h0
      rw [map_zero] at h1
      have hcancel : eTop.inv (eTop.hom (zb • (ia (1 : ℤ)) - za • (ib (1 : ℤ)))) =
          zb • (ia (1 : ℤ)) - za • (ib (1 : ℤ)) :=
        ConcreteCategory.congr_hom eTop.hom_inv_id _
      exact hcancel.symm.trans h1
    have hzb : zb = 0 := by
      have hpa := congrArg pa hcomb
      rw [map_zero, map_sub, map_zsmul, map_zsmul] at hpa
      have h1 : pa (ia (1 : ℤ)) = 1 := by
        have : ia ≫ pa = 𝟙 _ := by simp [ia, pa]
        exact ConcreteCategory.congr_hom this 1
      have h2 : pa (ib (1 : ℤ)) = 0 := by
        have : ib ≫ pa = 0 := by simp [ib, pa, Ne.symm hab]
        exact ConcreteCategory.congr_hom this 1
      rw [h1, h2] at hpa
      simpa [zsmul_eq_mul] using hpa
    have hpb_ib : pb (ib (1 : ℤ)) = 1 := by
      have : ib ≫ pb = 𝟙 _ := by simp [ib, pb]
      exact ConcreteCategory.congr_hom this 1
    have hib_zero : ib (1 : ℤ) = 0 := by
      have h1 := congrArg eTop.inv (show eTop.hom (ib (1 : ℤ)) = 0 from hzb)
      rw [map_zero] at h1
      exact (ConcreteCategory.congr_hom eTop.hom_inv_id _).symm.trans h1
    rw [hib_zero, map_zero] at hpb_ib
    exact zero_ne_one hpb_ib
  refine pathConnectedSpace_iff_univ.mpr ⟨k0, Set.mem_univ _, fun y _ => ?_⟩
  rw [joinedIn_univ]
  have heq : @Quotient.mk' _ (pathSetoid (SSet.toTop.obj K3)) k0 =
      @Quotient.mk' _ (pathSetoid (SSet.toTop.obj K3)) y :=
    @Subsingleton.elim _ hsub _ _
  exact Quotient.exact heq

-- Nonvanishing of H_3(gMap)

private lemma H3_gMap_ne_zero
    (hiso3 : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) 3)) :
    (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 3).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom gMap)).hom ≠ 0 := by
  have : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) 3) := hiso3
  let Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  let C_K := K3.chainComplex Z
  let C_S := (TopCat.toSSet.obj (TopCat.of S3)).chainComplex Z
  let C_T := (TopCat.toSSet.obj (SSet.toTop.obj K3)).chainComplex Z
  -- 1. ι3 is a 3-cycle in C_K
  have hι3_cyc : K3.ιChainComplex (R := Z) ι3 ≫ C_K.d 3 2 = 0 := by
    rw [SSet.ιChainComplex_d]
    let c2 : K3 _⦋2⦌ := K3.δ 0 ι3
    have hδ : ∀ i : Fin 4, K3.δ i ι3 = c2 := fun i => @Subsingleton.elim _ K3_two_subsingleton _ _
    simp only [hδ, ← Finset.sum_smul]
    have hsum0 : (∑ i : Fin 4, (-1 : ℤ) ^ i.val) = 0 := by decide
    rw [hsum0, zero_smul]
  -- 2. uSimp is a 3-cycle in C_S
  let uSimp : (TopCat.toSSet.obj (TopCat.of S3)) _⦋3⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of S3) (.op ⦋3⦌)).symm uMap
  have hu_cyc : (TopCat.toSSet.obj (TopCat.of S3)).ιChainComplex (R := Z) uSimp ≫ C_S.d 3 2 = 0 := by
    rw [SSet.ιChainComplex_d]
    let s0Const : (TopCat.toSSet.obj (TopCat.of S3)) _⦋2⦌ :=
      (TopCat.toSSetObjEquiv (TopCat.of S3) (.op ⦋2⦌)).symm (ContinuousMap.const _ s0)
    have hδ : ∀ i : Fin 4, (TopCat.toSSet.obj (TopCat.of S3)).δ i uSimp = s0Const := by
      intro i
      apply (TopCat.toSSetObjEquiv (TopCat.of S3) (.op ⦋2⦌)).injective
      apply ContinuousMap.ext
      intro t
      rw [TopCat.toSSetObjEquiv_δ_apply]
      change uMap (stdSimplex.map i.succAbove t) = s0
      refine uMap_boundary _ i ?_
      change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val i = 0
      rw [FunOnFinite.linearMap_apply_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      exfalso
      have hmem := Finset.mem_filter.mp hj
      exact Fin.succAbove_ne i j hmem.2
    simp only [hδ, ← Finset.sum_smul]
    have hsum0 : (∑ i : Fin 4, (-1 : ℤ) ^ i.val) = 0 := by decide
    rw [hsum0, zero_smul]
  -- 3. Cocycle evaluation map ε : C_K.X 3 ⟶ Z
  let ε : C_K.X 3 ⟶ Z :=
    Sigma.desc fun c : K3 _⦋3⦌ => AddCommGrpCat.ofHom
      { toFun := fun m : ℤ => m * c.1 (𝟙 ⦋3⦌)
        map_zero' := by simp
        map_add' := fun x y => by ring }
  have hε_d : C_K.d 4 3 ≫ ε = 0 := by
    apply SSet.chainComplex_hom_ext
    intro w
    rw [comp_zero, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    apply AddCommGrpCat.hom_ext
    ext
    have hsum_hom : (∑ i : Fin 5, (((-1 : ℤ) ^ i.val) • K3.ιChainComplex (R := Z) (K3.δ i w)) ≫ ε).hom =
        ∑ i : Fin 5, ((((-1 : ℤ) ^ i.val) • K3.ιChainComplex (R := Z) (K3.δ i w)) ≫ ε).hom := by
      simpa only [AddCommGrpCat.homAddEquiv_apply] using map_sum AddCommGrpCat.homAddEquiv
        (fun i : Fin 5 => (((-1 : ℤ) ^ i.val) • K3.ιChainComplex (R := Z) (K3.δ i w)) ≫ ε) Finset.univ
    rw [hsum_hom]
    simp only [Preadditive.zsmul_comp, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply,
      AddMonoidHom.finsetSum_apply, AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
    have hterm : ∀ i : Fin 5,
        (K3.ιChainComplex (R := Z) (K3.δ i w) ≫ ε).hom (1 : ℤ) =
          w.1 (SimplexCategory.δ (n := 3) i) := by
      intro i
      have hcomp : K3.ιChainComplex (R := Z) (K3.δ i w) ≫ ε =
          AddCommGrpCat.ofHom
            { toFun := fun m : ℤ => m * (K3.δ i w).1 (𝟙 ⦋3⦌)
              map_zero' := by simp
              map_add' := fun x y => by ring } :=
        Sigma.ι_desc _ _
      rw [hcomp]
      change (1 : ℤ) * w.1 (𝟙 ⦋3⦌ ≫ SimplexCategory.δ (n := 3) i) = w.1 (SimplexCategory.δ (n := 3) i)
      simp
    have hsum := w.2.2 (𝟙 ⦋4⦌)
    simp only [Category.comp_id] at hsum
    calc
      ∑ i : Fin 5, ((-1 : ℤ) ^ i.val) • (K3.ιChainComplex (R := Z) (K3.δ i w) ≫ ε).hom (1 : ℤ)
          = ∑ i : Fin 5, (-1 : ℤ) ^ i.val * w.1 (SimplexCategory.δ (n := 3) i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hterm i, zsmul_eq_mul]
            simp
      _ = 0 := hsum
  have hε_ι3 : K3.ιChainComplex (R := Z) ι3 ≫ ε = 𝟙 Z := by
    have hcomp : K3.ιChainComplex (R := Z) ι3 ≫ ε =
        AddCommGrpCat.ofHom
          { toFun := fun m : ℤ => m * ι3.1 (𝟙 ⦋3⦌)
            map_zero' := by simp
            map_add' := fun x y => by ring } :=
      Sigma.ι_desc _ _
    rw [hcomp]
    apply AddCommGrpCat.hom_ext
    ext
    simp [ι3]
    rfl
  -- 4. Descend ε to H_3(K3) ⟶ Z and prove [ι3] ≠ 0
  let εOp : C_K.opcycles 3 ⟶ Z := C_K.descOpcycles ε 4 (by simp) hε_d
  let εH : K3.homology Z 3 ⟶ Z := C_K.homologyι 3 ≫ εOp
  let cycK : Z ⟶ C_K.cycles 3 := C_K.liftCycles (K3.ιChainComplex ι3) 2 (by simp) hι3_cyc
  have hcycK_eval : cycK ≫ C_K.homologyπ 3 ≫ εH = 𝟙 Z := by
    calc
      cycK ≫ C_K.homologyπ 3 ≫ εH
          = cycK ≫ (C_K.homologyπ 3 ≫ C_K.homologyι 3) ≫ εOp := by simp [εH, Category.assoc]
      _ = cycK ≫ (C_K.iCycles 3 ≫ C_K.pOpcycles 3) ≫ εOp := by
            rw [HomologicalComplex.homology_π_ι]
      _ = (cycK ≫ C_K.iCycles 3) ≫ (C_K.pOpcycles 3 ≫ εOp) := by simp [Category.assoc]
      _ = K3.ιChainComplex ι3 ≫ ε := by
            rw [HomologicalComplex.liftCycles_i, HomologicalComplex.p_descOpcycles]
      _ = 𝟙 Z := hε_ι3
  -- 5. Compare g_*(uSimp) with unit(ι3)
  have hmap_eq : (TopCat.toSSet.map (TopCat.ofHom gMap)).app (.op ⦋3⦌) uSimp =
      (sSetTopAdj.unit.app K3).app (.op ⦋3⦌) ι3 := by
    apply (TopCat.toSSetObjEquiv (SSet.toTop.obj K3) (.op ⦋3⦌)).injective
    ext t
    exact gFun_comp_uMap t
  -- 6. Homology map naturality
  let cycS : Z ⟶ C_S.cycles 3 :=
    C_S.liftCycles ((TopCat.toSSet.obj (TopCat.of S3)).ιChainComplex uSimp) 2 (by simp) hu_cyc
  let f_g : C_S ⟶ C_T := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom gMap)) Z
  let f_η : C_K ⟶ C_T := SSet.chainComplexMap (sSetTopAdj.unit.app K3) Z
  have hcyc_match : cycS ≫ HomologicalComplex.cyclesMap f_g 3 =
      cycK ≫ HomologicalComplex.cyclesMap f_η 3 := by
    rw [← cancel_mono (C_T.iCycles 3), Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i_assoc]
    change (TopCat.toSSet.obj (TopCat.of S3)).ιChainComplex uSimp ≫ f_g.f 3 =
      K3.ιChainComplex ι3 ≫ f_η.f 3
    rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, hmap_eq]
    rfl
  have hhom_match : (cycS ≫ C_S.homologyπ 3) ≫ HomologicalComplex.homologyMap f_g 3 =
      (cycK ≫ C_K.homologyπ 3) ≫ SSet.homologyMap (sSetTopAdj.unit.app K3) Z 3 := by
    change cycS ≫ C_S.homologyπ 3 ≫ HomologicalComplex.homologyMap f_g 3 =
      cycK ≫ C_K.homologyπ 3 ≫ HomologicalComplex.homologyMap f_η 3
    rw [HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality,
      ← Category.assoc, ← Category.assoc, hcyc_match]
  intro hzero
  have hcat_zero : HomologicalComplex.homologyMap f_g 3 = 0 := by
    ext x
    exact congrFun (congrArg DFunLike.coe hzero) x
  rw [hcat_zero, comp_zero] at hhom_match
  have hinv := congrArg (fun m => m ≫ inv (SSet.homologyMap (sSetTopAdj.unit.app K3) Z 3) ≫ εH) hhom_match
  simp only [zero_comp, Category.assoc, IsIso.hom_inv_id_assoc] at hinv
  rw [hcycK_eval] at hinv
  have h10 : (0 : ℤ) = (1 : ℤ) := ConcreteCategory.congr_hom hinv (1 : ℤ)
  exact zero_ne_one h10

/-- Vanishing of homotopy groups of the geometric realization of the simplicial Eilenberg-MacLane model K(Z, 3) outside degree 3. -/
def H1 : Prop :=
  let K3 : SSet.{0} :=
    { obj := fun n =>
        { c : (⦋3⦌ ⟶ n.unop) → ℤ //
          (∀ v, ¬ Function.Injective v.toOrderHom → c v = 0) ∧
          (∀ w : ⦋4⦌ ⟶ n.unop,
            ∑ i : Fin 5, (-1 : ℤ) ^ i.val * c (SimplexCategory.δ (n := 3) i ≫ w) = 0) }
      map := fun f => TypeCat.ofHom fun c =>
        ⟨fun v => c.1 (v ≫ f.unop),
          fun v hv => c.2.1 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
            change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
            rw [hab]))),
          fun w => by
            have h := c.2.2 (w ≫ f.unop)
            simpa [Category.assoc] using h⟩ }
  let c0 : K3 _⦋0⦌ := ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩
  let k0 : SSet.toTop.obj K3 :=
    TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app K3).app (.op ⦋0⦌) c0)
  Subsingleton (HomotopyGroup.Pi 1 (SSet.toTop.obj K3) k0) ∧
  Subsingleton (HomotopyGroup.Pi 2 (SSet.toTop.obj K3) k0) ∧
  ∀ n : ℕ, 4 ≤ n → Subsingleton (HomotopyGroup.Pi n (SSet.toTop.obj K3) k0)

/-- The geometric realization adjunction unit induces an isomorphism on integral homology for K(Z, 3). -/
def H2 : Prop :=
  let K3 : SSet.{0} :=
    { obj := fun n =>
        { c : (⦋3⦌ ⟶ n.unop) → ℤ //
          (∀ v, ¬ Function.Injective v.toOrderHom → c v = 0) ∧
          (∀ w : ⦋4⦌ ⟶ n.unop,
            ∑ i : Fin 5, (-1 : ℤ) ^ i.val * c (SimplexCategory.δ (n := 3) i ≫ w) = 0) }
      map := fun f => TypeCat.ofHom fun c =>
        ⟨fun v => c.1 (v ≫ f.unop),
          fun v hv => c.2.1 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
            change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
            rw [hab]))),
          fun w => by
            have h := c.2.2 (w ≫ f.unop)
            simpa [Category.assoc] using h⟩ }
  ∀ k : ℕ, IsIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) k)

/-- Simplicial integral homology of K(Z, 3) is Z in degree 3 and finite in all other positive degrees. -/
def H3 : Prop :=
  let K3 : SSet.{0} :=
    { obj := fun n =>
        { c : (⦋3⦌ ⟶ n.unop) → ℤ //
          (∀ v, ¬ Function.Injective v.toOrderHom → c v = 0) ∧
          (∀ w : ⦋4⦌ ⟶ n.unop,
            ∑ i : Fin 5, (-1 : ℤ) ^ i.val * c (SimplexCategory.δ (n := 3) i ≫ w) = 0) }
      map := fun f => TypeCat.ofHom fun c =>
        ⟨fun v => c.1 (v ≫ f.unop),
          fun v hv => c.2.1 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
            change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
            rw [hab]))),
          fun w => by
            have h := c.2.2 (w ≫ f.unop)
            simpa [Category.assoc] using h⟩ }
  Nonempty ((SSet.homology (C := AddCommGrpCat.{0}) K3 (AddCommGrpCat.of ℤ) 3) ≃+ ℤ) ∧
  ∀ k : ℕ, 1 ≤ k → k ≠ 3 → Finite (SSet.homology (C := AddCommGrpCat.{0}) K3 (AddCommGrpCat.of ℤ) k)

theorem main : H1 → H2 → H3 → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1.H2
  dsimp only at h1 h2 h3 ⊢
  obtain ⟨hpi1, hpi2, hpi4⟩ := h1
  obtain ⟨⟨eH3⟩, hHfin⟩ := h3
  refine ⟨SSet.toTop.obj K3, inferInstance, k0, gMap, ?_, ?_, hpi1, hpi2, hpi4, ?_, ?_, ?_⟩
  · change gFun _ = k0
    exact if_pos (Subtype.ext rfl)
  · exact pathConnectedSpace_K3 (h2 0)
  · have : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) 3) := h2 3
    let iso3 := (asIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) 3)).addCommGroupIsoToAddEquiv
    exact ⟨iso3.symm.trans eH3⟩
  · intro k hk1 hk3
    have : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) k) := h2 k
    let isok := (asIso (SSet.homologyMap (sSetTopAdj.unit.app K3) (AddCommGrpCat.of ℤ) k)).addCommGroupIsoToAddEquiv
    exact @Finite.of_equiv _ _ (hHfin k hk1 hk3) isok.toEquiv
  · exact H3_gMap_ne_zero (h2 3)

end

end OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1
