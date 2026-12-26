import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H1_R1
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact

/-!
# Small chains for two open sets

Proof of `OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1.H2` by barycentric subdivision
and the Lebesgue number lemma on the compact standard simplex `BarySimplex j`.

All subdivision and cone-homotopy constructions are carried out first on affine
chains in `BarySimplex m` (tuples of vertices in `BarySimplex m`), then realized
as singular chains and pushed forward by each simplex of the given cycle.
-/

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1
open Set
open scoped BigOperators

namespace OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2

/-! ### 1. Affine simplices and their barycenters -/

noncomputable def stdVerts (k : ℕ) : Fin (k + 1) → BarySimplex k :=
  fun i => _root_.stdSimplex.vertex i

noncomputable def affineFun {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) : BarySimplex m :=
  ⟨∑ i : Fin (k + 1), t.val i • (v i).val, by
    refine ⟨?_, ?_⟩
    · intro j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have h : ∀ i : Fin (k + 1), ∑ j : Fin (m + 1), t.val i * (v i).val j = t.val i := by
        intro i
        rw [← Finset.mul_sum, (v i).property.2, mul_one]
      simp_rw [h]
      exact t.property.2⟩

noncomputable def affineSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    C(BarySimplex k, BarySimplex m) :=
  ⟨affineFun v, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

@[simp] lemma affineSimplex_apply_val {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) :
    (affineSimplex v t).val = ∑ i : Fin (k + 1), t.val i • (v i).val := rfl

lemma affineSimplex_stdVerts (k : ℕ) :
    affineSimplex (stdVerts k) = ContinuousMap.id (BarySimplex k) := by
  ext t j
  change (∑ i : Fin (k + 1), t.val i • (_root_.stdSimplex.vertex i : BarySimplex k).val) j = t.val j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∀ i : Fin (k + 1),
      t.val i * (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) j = if i = j then t.val i else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp_rw [h]
  simp

lemma affineSimplex_face {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affineSimplex v) i = affineSimplex (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  funext j
  change (∑ a : Fin (k + 2), (_root_.stdSimplex.map i.succAbove t).val a • (v a).val) j =
    (∑ b : Fin (k + 1), t.val b • (v (i.succAbove b)).val) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succAbove _ i]
  have hzero : (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
    simp [_root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  have hsucc : ∀ b : Fin (k + 1),
      (_root_.stdSimplex.map i.succAbove t).val (i.succAbove b) = t.val b := by
    intro b
    change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) (i.succAbove b) = t.val b
    rw [FunOnFinite.linearMap_apply_apply]
    simp [Fin.succAbove_right_injective.eq_iff, Finset.filter_eq']
  rw [hzero, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun b _ => by rw [hsucc b]

lemma affineSimplex_comp {k r m : ℕ} (v : Fin (r + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex r) :
    (affineSimplex v).comp (affineSimplex w) = affineSimplex (fun t => affineSimplex v (w t)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp only [ContinuousMap.comp_apply, affineSimplex_apply_val, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma affineSimplex_succAbove_eq_map {k : ℕ} (i : Fin (k + 2)) :
    affineSimplex (stdVerts (k + 1) ∘ i.succAbove) =
      ⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩ := by
  rw [← affineSimplex_face (stdVerts (k + 1)) i, affineSimplex_stdVerts]
  rfl

noncomputable def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
  ⟨fun j => (∑ i : Fin (k + 1), (v i).val j) / (k + 1 : ℝ), by
    have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · intro j
      exact div_nonneg (Finset.sum_nonneg fun i _ => (v i).property.1 j) hk.le
    · rw [← Finset.sum_div, Finset.sum_comm]
      have h : ∀ i : Fin (k + 1), ∑ j : Fin (m + 1), (v i).val j = 1 := fun i => (v i).property.2
      simp_rw [h]
      simp [hk.ne']⟩

lemma affineSimplex_bary {k r m : ℕ} (v : Fin (r + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex r) :
    affineSimplex v (bary w) = bary (fun i => affineSimplex v (w i)) := by
  apply Subtype.ext
  funext j
  simp only [affineSimplex_apply_val, bary, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ### 2. Pushforward on singular chains -/

noncomputable def mapChain {j : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.linearCombination ℚ fun s => Finsupp.single (f.comp s) 1

@[simp] lemma mapChain_single {j : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (s : Simplex j E) (q : ℚ) :
    mapChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [mapChain]

lemma mapChain_comp {j : ℕ} {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace G] (g : C(F, G)) (f : C(E, F)) (c : Chain j E) :
    mapChain (g.comp f) c = mapChain g (mapChain f c) := by
  suffices h : (mapChain (j := j) (g.comp f)) = (mapChain g).comp (mapChain f) from
    DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun s q => ?_
  simp only [LinearMap.comp_apply, mapChain_single, ContinuousMap.comp_assoc]

lemma mapChain_id {j : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain j E) :
    mapChain (ContinuousMap.id E) c = c := by
  suffices h : mapChain (j := j) (ContinuousMap.id E) = LinearMap.id from
    DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun s q => ?_
  simp

lemma mapChain_boundary {j : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (c : Chain (j + 1) E) :
    mapChain f (boundary j c) = boundary j (mapChain f c) := by
  suffices h : (mapChain (j := j) f).comp (boundary j) = (boundary j).comp (mapChain f) from
    DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun s q => ?_
  have hq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by simp
  simp only [LinearMap.comp_apply, hq, map_smul, mapChain_single, boundary_atom]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [simplexFace, ContinuousMap.comp_assoc]

lemma mapChain_in {j : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Y : Set F} (f : C(E, F)) (hf : ∀ x, f x ∈ Y) (c : Chain j E) :
    ChainIn Y (mapChain f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [ChainIn]
  | add c₁ c₂ h₁ h₂ =>
    rw [map_add]
    exact chainIn_add h₁ h₂
  | single s q =>
    rw [mapChain_single]
    intro r hr x
    by_cases he : r = f.comp s
    · subst he; exact hf _
    · simp [Ne.symm he] at hr

/-! ### 3. Affine chains, boundary, cone, barycentric subdivision, and homotopy -/

abbrev AChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

noncomputable def aface {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    Fin (k + 1) → BarySimplex m :=
  v ∘ i.succAbove

noncomputable def aboundary {k m : ℕ} : AChain (k + 1) m →ₗ[ℚ] AChain k m :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (aface v i) ((-1 : ℚ) ^ i.val)

lemma aboundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) :
    aboundary (Finsupp.single v 1) =
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • Finsupp.single (aface v i) (1 : ℚ) := by
  simp [aboundary, Finsupp.smul_single]

lemma aface_pair {k m : ℕ} (v : Fin (k + 3) → BarySimplex m) (i : Fin (k + 3)) (r : Fin (k + 2)) :
    aface (aface v (i.succAbove r)) (r.predAbove i) = aface (aface v i) r := by
  funext x
  exact congrArg v (Fin.succAbove_succAbove_succAbove_predAbove i r x)

lemma aboundary_aboundary {k m : ℕ} (c : AChain (k + 2) m) :
    aboundary (aboundary c) = 0 := by
  suffices h : (aboundary (k := k) (m := m)).comp aboundary = 0 from
    DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun v q => ?_
  have h1 : aboundary (aboundary (Finsupp.single v (1 : ℚ))) = 0 := by
    simp only [aboundary_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    let f := fun p : Fin (k + 3) × Fin (k + 2) =>
      ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
        Finsupp.single (aface (aface v p.1) p.2) (1 : ℚ)
    suffices hsum : ∑ p, f p = 0 by rw [Fintype.sum_prod_type] at hsum; exact hsum
    refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, r⟩ _
      simp only [f, aface_pair, sign_pair, neg_smul, add_neg_cancel]
    · rintro ⟨i, r⟩ _ _ he
      exact Fin.succAbove_ne i r (congrArg Prod.fst he)
    · rintro ⟨i, r⟩ _; exact Finset.mem_univ _
    · rintro ⟨i, r⟩ _
      simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
  simp only [LinearMap.comp_apply, hq, map_smul, h1, smul_zero, LinearMap.zero_apply]

noncomputable def acone {k m : ℕ} (w : BarySimplex m) : AChain k m →ₗ[ℚ] AChain (k + 1) m :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (Fin.cons w v) 1

@[simp] lemma acone_single {k m : ℕ} (w : BarySimplex m) (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    acone w (Finsupp.single v q) = Finsupp.single (Fin.cons w v) q := by
  simp [acone]

noncomputable def coeffSum {m : ℕ} : AChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ => (1 : ℚ)

@[simp] lemma coeffSum_single {m : ℕ} (v : Fin 1 → BarySimplex m) (q : ℚ) :
    coeffSum (Finsupp.single v q) = q := by
  simp [coeffSum]

lemma aboundary_acone_zero {m : ℕ} (w : BarySimplex m) (c : AChain 0 m) :
    aboundary (acone w c) = c - coeffSum c • Finsupp.single (fun _ : Fin 1 => w) 1 := by
  suffices h : (aboundary (k := 0) (m := m)).comp (acone w) =
      LinearMap.id - (LinearMap.smulRight coeffSum (Finsupp.single (fun _ : Fin 1 => w) (1 : ℚ))) from
    DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun v q => ?_
  have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, hq, map_smul, acone_single, aboundary_single, coeffSum_single]
  rw [Fin.sum_univ_two]
  have hf0 : aface (Fin.cons w v) 0 = v := by
    funext x; fin_cases x; simp [aface]
  have hf1 : aface (Fin.cons w v) 1 = fun _ : Fin 1 => w := by
    funext x; fin_cases x; simp [aface]
  rw [hf0, hf1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ← sub_eq_add_neg, smul_sub]

lemma aboundary_acone_succ {k m : ℕ} (w : BarySimplex m) (c : AChain (k + 1) m) :
    aboundary (acone w c) = c - acone w (aboundary c) := by
  suffices h : (aboundary (k := k + 1) (m := m)).comp (acone w) =
      LinearMap.id - (acone w).comp aboundary from DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun v q => ?_
  have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hq,
    map_smul, acone_single, aboundary_single]
  congr 1
  rw [Fin.sum_univ_succ]
  have hf0 : aface (Fin.cons w v) 0 = v := by
    funext x; simp [aface]
  have hfs : ∀ i : Fin (k + 2), aface (Fin.cons w v) i.succ = Fin.cons w (aface v i) := by
    intro i; funext x
    cases x using Fin.cases with
    | zero => simp [aface]
    | succ y => simp [aface, Fin.succ_succAbove_succ]
  rw [hf0]
  simp only [Fin.val_zero, pow_zero, one_smul, hfs, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, map_sum, map_smul, acone_single, ← sub_eq_add_neg]

noncomputable def realize {k m : ℕ} : AChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (affineSimplex v) 1

@[simp] lemma realize_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    realize (Finsupp.single v q) = Finsupp.single (affineSimplex v) q := by
  simp [realize]

lemma realize_aboundary {k m : ℕ} (c : AChain (k + 1) m) :
    realize (aboundary c) = boundary k (realize c) := by
  suffices h : (realize (k := k) (m := m)).comp aboundary = (boundary k).comp realize from
    DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun v q => ?_
  have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
  simp only [LinearMap.comp_apply, hq, map_smul, aboundary_single, realize_single,
    boundary_atom, map_sum, affineSimplex_face]
  rfl

noncomputable def apush {k r m : ℕ} (v : Fin (r + 1) → BarySimplex m) :
    AChain k r →ₗ[ℚ] AChain k m :=
  Finsupp.linearCombination ℚ fun w => Finsupp.single (fun i => affineSimplex v (w i)) 1

@[simp] lemma apush_single {k r m : ℕ} (v : Fin (r + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex r) (q : ℚ) :
    apush v (Finsupp.single w q) = Finsupp.single (fun i => affineSimplex v (w i)) q := by
  simp [apush]

lemma realize_apush {k r m : ℕ} (v : Fin (r + 1) → BarySimplex m) (c : AChain k r) :
    realize (apush v c) = mapChain (affineSimplex v) (realize c) := by
  suffices h : (realize (k := k) (m := m)).comp (apush v) =
      (mapChain (affineSimplex v)).comp realize from DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun w q => ?_
  simp only [LinearMap.comp_apply, apush_single, realize_single, mapChain_single,
    affineSimplex_comp]

lemma apush_aboundary {k r m : ℕ} (v : Fin (r + 1) → BarySimplex m) (c : AChain (k + 1) r) :
    apush v (aboundary c) = aboundary (apush v c) := by
  suffices h : (apush (k := k) v).comp aboundary = aboundary.comp (apush v) from
    DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun w q => ?_
  have hq : Finsupp.single w q = q • Finsupp.single w (1 : ℚ) := by simp
  simp only [LinearMap.comp_apply, hq, map_smul, aboundary_single, apush_single, map_sum]
  rfl

lemma apush_acone {k r m : ℕ} (v : Fin (r + 1) → BarySimplex m) (x : BarySimplex r)
    (c : AChain k r) :
    apush v (acone x c) = acone (affineSimplex v x) (apush v c) := by
  suffices h : (apush (k := k + 1) v).comp (acone x) =
      (acone (affineSimplex v x)).comp (apush v) from DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun w q => ?_
  simp only [LinearMap.comp_apply, acone_single, apush_single]
  congr 1; funext i; cases i using Fin.cases <;> simp

noncomputable def aSd {m : ℕ} : (k : ℕ) → AChain k m →ₗ[ℚ] AChain k m
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination ℚ fun v =>
      acone (bary v) (aSd k (aboundary (Finsupp.single v 1)))

lemma aSd_zero_apply {m : ℕ} (c : AChain 0 m) : aSd 0 c = c := rfl

lemma aSd_succ_single {m k : ℕ} (v : Fin (k + 2) → BarySimplex m) :
    aSd (k + 1) (Finsupp.single v 1) =
      acone (bary v) (aSd k (aboundary (Finsupp.single v 1))) := by
  simp [aSd]

lemma aboundary_aSd {m : ℕ} : ∀ (k : ℕ) (c : AChain (k + 1) m),
    aboundary (aSd (k + 1) c) = aSd k (aboundary c)
  | 0, c => by
    suffices h : (aboundary (k := 0) (m := m)).comp (aSd 1) = (aSd 0).comp aboundary from
      DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun v q => ?_
    have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
    simp only [LinearMap.comp_apply, hq, map_smul, aSd_succ_single, aSd_zero_apply]
    congr 1
    rw [aboundary_acone_zero]
    have hcoeff : coeffSum (aboundary (Finsupp.single v (1 : ℚ))) = 0 := by
      rw [aboundary_single, Fin.sum_univ_two, map_add, map_smul, map_smul]
      simp
    rw [hcoeff, zero_smul, sub_zero]
  | k + 1, c => by
    suffices h : (aboundary (k := k + 1) (m := m)).comp (aSd (k + 2)) =
        (aSd (k + 1)).comp aboundary from DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun v q => ?_
    have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
    simp only [LinearMap.comp_apply, hq, map_smul, aSd_succ_single]
    congr 1
    rw [aboundary_acone_succ, aboundary_aSd k, aboundary_aboundary, map_zero, map_zero, sub_zero]

lemma apush_aSd {r m : ℕ} (v : Fin (r + 1) → BarySimplex m) :
    ∀ (k : ℕ) (c : AChain k r), apush v (aSd k c) = aSd k (apush v c)
  | 0, c => rfl
  | k + 1, c => by
    suffices h : (apush (k := k + 1) v).comp (aSd (k + 1)) =
        (aSd (k + 1)).comp (apush v) from DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun w q => ?_
    have hq : Finsupp.single w q = q • Finsupp.single w (1 : ℚ) := by simp
    simp only [LinearMap.comp_apply, hq, map_smul, aSd_succ_single, apush_single,
      apush_acone, apush_aSd v k, apush_aboundary, affineSimplex_bary]

lemma apush_aSd_iter {r m : ℕ} (v : Fin (r + 1) → BarySimplex m) (k : ℕ) :
    ∀ (n : ℕ) (c : AChain k r), apush v ((aSd k)^[n] c) = (aSd k)^[n] (apush v c)
  | 0, _ => rfl
  | n + 1, c => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', apush_aSd, apush_aSd_iter v k n]

noncomputable def aT {m : ℕ} : (k : ℕ) → AChain k m →ₗ[ℚ] AChain (k + 1) m
  | 0 => 0
  | k + 1 => Finsupp.linearCombination ℚ fun v =>
      acone (bary v)
        (Finsupp.single v 1 - aSd (k + 1) (Finsupp.single v 1) - aT k (aboundary (Finsupp.single v 1)))

lemma aT_succ_single {m k : ℕ} (v : Fin (k + 2) → BarySimplex m) :
    aT (k + 1) (Finsupp.single v 1) =
      acone (bary v)
        (Finsupp.single v 1 - aSd (k + 1) (Finsupp.single v 1) - aT k (aboundary (Finsupp.single v 1))) := by
  simp [aT]

lemma aboundary_aT {m : ℕ} : ∀ (k : ℕ) (c : AChain (k + 1) m),
    aboundary (aT (k + 1) c) + aT k (aboundary c) = c - aSd (k + 1) c
  | 0, c => by
    suffices h : (aboundary (k := 1) (m := m)).comp (aT 1) + (aT 0).comp aboundary =
        LinearMap.id - aSd 1 from DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun v q => ?_
    have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      aT, LinearMap.zero_apply, add_zero, hq, map_smul, Finsupp.linearCombination_single, one_smul,
      sub_zero]
    congr 1
    rw [aboundary_acone_succ, map_sub, aboundary_aSd 0, aSd_zero_apply, sub_self, map_zero, sub_zero]
  | k + 1, c => by
    suffices h : (aboundary (k := k + 2) (m := m)).comp (aT (k + 2)) +
        (aT (k + 1)).comp aboundary = LinearMap.id - aSd (k + 2) from DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun v q => ?_
    have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hq, map_smul, aT_succ_single]
    congr 1
    rw [aboundary_acone_succ]
    have harg : aboundary (Finsupp.single v (1 : ℚ) - aSd (k + 2) (Finsupp.single v 1) -
        aT (k + 1) (aboundary (Finsupp.single v 1))) = 0 := by
      have ih := aboundary_aT k (aboundary (Finsupp.single v (1 : ℚ)))
      rw [aboundary_aboundary, map_zero, add_zero] at ih
      rw [map_sub, map_sub, aboundary_aSd (k + 1), ih]
      abel
    rw [harg, map_zero, sub_zero]
    abel

lemma apush_aT {r m : ℕ} (v : Fin (r + 1) → BarySimplex m) :
    ∀ (k : ℕ) (c : AChain k r), apush v (aT k c) = aT k (apush v c)
  | 0, _ => by simp [aT]
  | k + 1, c => by
    suffices h : (apush (k := k + 2) v).comp (aT (k + 1)) =
        (aT (k + 1)).comp (apush v) from DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun w q => ?_
    have hq : Finsupp.single w q = q • Finsupp.single w (1 : ℚ) := by simp
    simp only [LinearMap.comp_apply, hq, map_smul, aT_succ_single, apush_single,
      apush_acone, map_sub, apush_aSd v (k + 1), apush_aT v k, apush_aboundary, affineSimplex_bary]

lemma aboundary_aT_sum {m k : ℕ} : ∀ (n : ℕ) (c : AChain (k + 1) m),
    aboundary (∑ i ∈ Finset.range n, aT (k + 1) ((aSd (k + 1))^[i] c)) +
      (∑ i ∈ Finset.range n, aT k ((aSd k)^[i] (aboundary c))) =
      c - (aSd (k + 1))^[n] c
  | 0, c => by simp
  | n + 1, c => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add]
    have ih := aboundary_aT_sum n c
    have hcomm : aboundary ((aSd (k + 1))^[n] c) = (aSd k)^[n] (aboundary c) := by
      clear ih
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aboundary_aSd, ihn]
    have hstep := aboundary_aT k ((aSd (k + 1))^[n] c)
    rw [hcomm] at hstep
    calc
      aboundary (∑ i ∈ Finset.range n, aT (k + 1) ((aSd (k + 1))^[i] c)) +
          aboundary (aT (k + 1) ((aSd (k + 1))^[n] c)) +
          ((∑ i ∈ Finset.range n, aT k ((aSd k)^[i] (aboundary c))) +
            aT k ((aSd k)^[n] (aboundary c)))
          = (aboundary (∑ i ∈ Finset.range n, aT (k + 1) ((aSd (k + 1))^[i] c)) +
              ∑ i ∈ Finset.range n, aT k ((aSd k)^[i] (aboundary c))) +
            (aboundary (aT (k + 1) ((aSd (k + 1))^[n] c)) + aT k ((aSd k)^[n] (aboundary c))) := by
            abel
      _ = (c - (aSd (k + 1))^[n] c) + ((aSd (k + 1))^[n] c - aSd (k + 1) ((aSd (k + 1))^[n] c)) := by
            rw [ih, hstep]
      _ = c - (aSd (k + 1))^[n + 1] c := by
            rw [Function.iterate_succ_apply']; abel

/-! ### 4. Diameter shrinkage under barycentric subdivision -/

lemma dist_barySimplex_le_one {m : ℕ} (x y : BarySimplex m) : dist x y ≤ 1 := by
  change dist x.val y.val ≤ 1
  rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  rw [Real.dist_eq, abs_le]
  have hx0 := x.property.1 i
  have hy0 := y.property.1 i
  have hx1 : x.val i ≤ 1 := by
    calc x.val i ≤ ∑ j, x.val j := Finset.single_le_sum (fun j _ => x.property.1 j) (Finset.mem_univ i)
      _ = 1 := x.property.2
  have hy1 : y.val i ≤ 1 := by
    calc y.val i ≤ ∑ j, y.val j := Finset.single_le_sum (fun j _ => y.property.1 j) (Finset.mem_univ i)
      _ = 1 := y.property.2
  constructor <;> linarith

lemma dist_bary_vertex_le {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (i : Fin (k + 1)) :
    dist (bary v) (v i) ≤ (k / (k + 1 : ℝ)) * D := by
  change dist (bary v).val (v i).val ≤ (k / (k + 1 : ℝ)) * D
  have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  rw [dist_pi_le_iff (mul_nonneg (div_nonneg (Nat.cast_nonneg k) hk.le) hD)]
  intro c
  rw [Real.dist_eq]
  have hdiff : (bary v).val c - (v i).val c = (∑ j : Fin (k + 1), ((v j).val c - (v i).val c)) / (k + 1 : ℝ) := by
    simp only [bary, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [hdiff, abs_div, abs_of_pos hk]
  have hsum : |∑ j : Fin (k + 1), ((v j).val c - (v i).val c)| ≤ k * D := by
    calc |∑ j : Fin (k + 1), ((v j).val c - (v i).val c)|
        ≤ ∑ j : Fin (k + 1), |(v j).val c - (v i).val c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i, |(v j).val c - (v i).val c| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, abs_zero, zero_add]
      _ ≤ ∑ _j ∈ Finset.univ.erase i, D := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hji := hv j i
          change dist (v j).val (v i).val ≤ D at hji
          rw [dist_pi_le_iff hD] at hji
          simpa [Real.dist_eq] using hji c
      _ = k * D := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [div_le_iff₀ hk]
  calc |∑ j : Fin (k + 1), ((v j).val c - (v i).val c)| ≤ k * D := hsum
    _ = k / (k + 1 : ℝ) * D * (k + 1 : ℝ) := by field_simp

lemma dist_conv_le {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (x : BarySimplex k)
    (y : BarySimplex m) {D : ℝ} (hD : 0 ≤ D) (hv : ∀ i, dist (v i) y ≤ D) :
    dist (affineSimplex v x) y ≤ D := by
  change dist (affineSimplex v x).val y.val ≤ D
  rw [dist_pi_le_iff hD]
  intro c
  rw [Real.dist_eq]
  have hdiff : (affineSimplex v x).val c - y.val c =
      ∑ i : Fin (k + 1), x.val i * ((v i).val c - y.val c) := by
    simp only [affineSimplex_apply_val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.property.2, one_mul]
  rw [hdiff]
  calc |∑ i : Fin (k + 1), x.val i * ((v i).val c - y.val c)|
      ≤ ∑ i : Fin (k + 1), |x.val i * ((v i).val c - y.val c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (k + 1), x.val i * |(v i).val c - y.val c| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (x.property.1 i)]
    _ ≤ ∑ i : Fin (k + 1), x.val i * D := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (x.property.1 i)
        have hi := hv i
        change dist (v i).val y.val ≤ D at hi
        rw [dist_pi_le_iff hD] at hi
        simpa [Real.dist_eq] using hi c
    _ = D := by rw [← Finset.sum_mul, x.property.2, one_mul]

lemma dist_affineSimplex_le {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (x y : BarySimplex k) :
    dist (affineSimplex v x) (affineSimplex v y) ≤ D :=
  dist_conv_le v x (affineSimplex v y) hD fun i => by
    rw [dist_comm]
    exact dist_conv_le v y (v i) hD fun j => by
      rw [dist_comm]; exact hv i j

lemma aSd_support_in_conv {m : ℕ} : ∀ (k : ℕ) (v : Fin (k + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex m),
    aSd k (Finsupp.single v 1) w ≠ 0 →
    ∀ j, ∃ t : BarySimplex k, w j = affineSimplex v t
  | 0, v, w, hw, j => by
    have : w = v := by
      by_contra h
      exact hw (by simp [aSd, Ne.symm h])
    subst this
    exact ⟨_root_.stdSimplex.vertex j, by
      apply Subtype.ext; funext c
      fin_cases j
      simp [affineSimplex_apply_val, _root_.stdSimplex.vertex]⟩
  | k + 1, v, w, hw, j => by
    rw [aSd_succ_single, aboundary_single, map_sum, map_sum] at hw
    have hex : ∃ i : Fin (k + 2),
        (acone (bary v) (aSd k (((-1 : ℚ) ^ i.val) • Finsupp.single (aface v i) 1))) w ≠ 0 := by
      by_contra! hall
      exact hw (by rw [Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun i _ => hall i)
    obtain ⟨i, hi⟩ := hex
    rw [map_smul, map_smul, Finsupp.smul_apply] at hi
    have hi' : (acone (bary v) (aSd k (Finsupp.single (aface v i) 1))) w ≠ 0 :=
      right_ne_zero_of_smul hi
    have hcons : ∃ u : Fin (k + 1) → BarySimplex m,
        aSd k (Finsupp.single (aface v i) 1) u ≠ 0 ∧ w = Fin.cons (bary v) u := by
      by_contra! hno
      apply hi'
      rw [← Finsupp.sum_single (aSd k (Finsupp.single (aface v i) 1)),
        Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro u hu
      rw [acone_single]
      have hne : w ≠ Fin.cons (bary v) u := hno u (Finsupp.mem_support_iff.mp hu)
      simp [Ne.symm hne]
    obtain ⟨u, hu, rfl⟩ := hcons
    cases j using Fin.cases with
    | zero =>
      refine ⟨bary (stdVerts (k + 1)), ?_⟩
      rw [affineSimplex_bary]
      have hid : (fun i => affineSimplex v (stdVerts (k + 1) i)) = v := by
        funext a; apply Subtype.ext; funext c
        change (∑ i : Fin (k + 2), (_root_.stdSimplex.vertex a : BarySimplex (k + 1)).val i • (v i).val) c = (v a).val c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have h : ∀ i : Fin (k + 2),
            (Pi.single a (1 : ℝ) : Fin (k + 2) → ℝ) i * (v i).val c = if i = a then (v i).val c else 0 := by
          intro i
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        simp_rw [h]; simp
      simp [hid]
    | succ r =>
      obtain ⟨t, ht⟩ := aSd_support_in_conv k (aface v i) u hu r
      refine ⟨_root_.stdSimplex.map i.succAbove t, ?_⟩
      rw [Fin.cons_succ, ht, aface, ← affineSimplex_face v i]
      rfl

lemma aSd_diam_bound {m : ℕ} : ∀ (k : ℕ) (v : Fin (k + 1) → BarySimplex m) {D : ℝ},
    0 ≤ D → (∀ i j, dist (v i) (v j) ≤ D) →
    ∀ w : Fin (k + 1) → BarySimplex m, aSd k (Finsupp.single v 1) w ≠ 0 →
      ∀ i j, dist (w i) (w j) ≤ (k / (k + 1 : ℝ)) * D
  | 0, v, D, hD, _, w, hw, i, j => by
    have : w = v := by
      by_contra h
      exact hw (by simp [aSd, Ne.symm h])
    subst this
    fin_cases i; fin_cases j; simp
  | k + 1, v, D, hD, hv, w, hw, i, j => by
    rw [aSd_succ_single, aboundary_single, map_sum, map_sum] at hw
    have hex : ∃ r : Fin (k + 2),
        (acone (bary v) (aSd k (((-1 : ℚ) ^ r.val) • Finsupp.single (aface v r) 1))) w ≠ 0 := by
      by_contra! hall
      exact hw (by rw [Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun r _ => hall r)
    obtain ⟨r, hr⟩ := hex
    rw [map_smul, map_smul, Finsupp.smul_apply] at hr
    have hr' : (acone (bary v) (aSd k (Finsupp.single (aface v r) 1))) w ≠ 0 :=
      right_ne_zero_of_smul hr
    have hcons : ∃ u : Fin (k + 1) → BarySimplex m,
        aSd k (Finsupp.single (aface v r) 1) u ≠ 0 ∧ w = Fin.cons (bary v) u := by
      by_contra! hno
      apply hr'
      rw [← Finsupp.sum_single (aSd k (Finsupp.single (aface v r) 1)),
        Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro u hu
      rw [acone_single]
      have hne : w ≠ Fin.cons (bary v) u := hno u (Finsupp.mem_support_iff.mp hu)
      simp [Ne.symm hne]
    obtain ⟨u, hu, rfl⟩ := hcons
    have hratio : (k : ℝ) / (k + 1 : ℝ) ≤ (k + 1 : ℝ) / (k + 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hvb : ∀ a : Fin (k + 1), dist (bary v) (u a) ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * D := by
      intro a
      obtain ⟨t, ht⟩ := aSd_support_in_conv k (aface v r) u hu a
      rw [ht, dist_comm]
      exact dist_conv_le (aface v r) t (bary v)
        (mul_nonneg (div_nonneg (by positivity) (by positivity)) hD) fun s => by
          rw [dist_comm]
          have h := dist_bary_vertex_le v hD hv (r.succAbove s)
          have hcast : ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
            push_cast; ring
          rw [hcast] at h
          exact h
    have hcast' : ((k : ℝ) + 1) / ((k : ℝ) + 2) = ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast; ring
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, dist_self]
        positivity
      | succ b =>
        rw [Fin.cons_zero, Fin.cons_succ, ← hcast']
        exact hvb b
    | succ a =>
      cases j using Fin.cases with
      | zero =>
        rw [dist_comm, Fin.cons_zero, Fin.cons_succ, ← hcast']
        exact hvb a
      | succ b =>
        simp only [Fin.cons_succ]
        rw [← hcast']
        calc dist (u a) (u b)
            ≤ (k / (k + 1 : ℝ)) * D :=
              aSd_diam_bound k (aface v r) hD (fun p q => hv _ _) u hu a b
          _ ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * D :=
              mul_le_mul_of_nonneg_right hratio hD

lemma aSd_iter_diam_bound {m : ℕ} (k : ℕ) : ∀ (n : ℕ) (v : Fin (k + 1) → BarySimplex m) {D : ℝ},
    0 ≤ D → (∀ i j, dist (v i) (v j) ≤ D) →
    ∀ w : Fin (k + 1) → BarySimplex m, (aSd k)^[n] (Finsupp.single v 1) w ≠ 0 →
      ∀ i j, dist (w i) (w j) ≤ (k / (k + 1 : ℝ)) ^ n * D
  | 0, v, D, _, hv, w, hw, i, j => by
    have : w = v := by
      by_contra h
      exact hw (by simp [Ne.symm h])
    subst this
    simpa using hv i j
  | n + 1, v, D, hD, hv, w, hw, i, j => by
    rw [Function.iterate_succ_apply'] at hw
    have hex : ∃ u : Fin (k + 1) → BarySimplex m,
        (aSd k)^[n] (Finsupp.single v 1) u ≠ 0 ∧ aSd k (Finsupp.single u 1) w ≠ 0 := by
      by_contra! hall
      apply hw
      rw [← Finsupp.sum_single ((aSd k)^[n] (Finsupp.single v 1)),
        Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro u hu
      have hq : Finsupp.single u (((aSd k)^[n] (Finsupp.single v 1)) u) =
          (((aSd k)^[n] (Finsupp.single v 1)) u) • Finsupp.single u (1 : ℚ) := by simp
      rw [hq, map_smul, Finsupp.smul_apply, hall u (Finsupp.mem_support_iff.mp hu), smul_zero]
    obtain ⟨u, hu, hwu⟩ := hex
    have hdu := aSd_iter_diam_bound k n v hD hv u hu
    have hD' : 0 ≤ (k / (k + 1 : ℝ)) ^ n * D := by positivity
    calc dist (w i) (w j)
        ≤ (k / (k + 1 : ℝ)) * ((k / (k + 1 : ℝ)) ^ n * D) :=
          aSd_diam_bound k u hD' hdu w hwu i j
      _ = (k / (k + 1 : ℝ)) ^ (n + 1) * D := by ring

/-! ### 5. Iterated subdivision and chain homotopy on singular chains -/

noncomputable def sdPow {E : Type*} [TopologicalSpace E] (j n : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s =>
    mapChain s (realize ((aSd j)^[n] (Finsupp.single (stdVerts j) 1)))

noncomputable def sdHom {E : Type*} [TopologicalSpace E] (j n : ℕ) : Chain j E →ₗ[ℚ] Chain (j + 1) E :=
  Finsupp.linearCombination ℚ fun s =>
    mapChain s (realize (∑ i ∈ Finset.range n, aT j ((aSd j)^[i] (Finsupp.single (stdVerts j) 1))))

lemma sdPow_in {E : Type} [TopologicalSpace E] {Y : Set E} {j n : ℕ} {a : Chain j E}
    (ha : ChainIn Y a) : ChainIn Y (sdPow j n a) := by
  refine linear_in (sdPow j n) a fun s hs => ?_
  simp only [sdPow, Finsupp.linearCombination_single, one_smul]
  exact mapChain_in s (ha s hs) _

lemma sdHom_in {E : Type} [TopologicalSpace E] {Y : Set E} {j n : ℕ} {a : Chain j E}
    (ha : ChainIn Y a) : ChainIn Y (sdHom j n a) := by
  refine linear_in (sdHom j n) a fun s hs => ?_
  simp only [sdHom, Finsupp.linearCombination_single, one_smul]
  exact mapChain_in s (ha s hs) _

lemma boundary_sdHom {E : Type} [TopologicalSpace E] (k n : ℕ) (a : Chain (k + 1) E) :
    boundary (k + 1) (sdHom (k + 1) n a) + sdHom k n (boundary k a) = a - sdPow (k + 1) n a := by
  suffices h : (boundary (k + 1)).comp (sdHom (k + 1) n) + (sdHom k n).comp (boundary k) =
      LinearMap.id - sdPow (k + 1) n from DFunLike.congr_fun h a
  refine Finsupp.lhom_ext fun s q => ?_
  have hq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by simp
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hq, map_smul, sdHom, sdPow, Finsupp.linearCombination_single, one_smul]
  congr 1
  rw [← mapChain_boundary, ← realize_aboundary]
  have hterm2 : Finsupp.linearCombination ℚ (fun t : Simplex k E =>
      mapChain t (realize (∑ i ∈ Finset.range n, aT k ((aSd k)^[i] (Finsupp.single (stdVerts k) 1)))))
      (boundary k (Finsupp.single s 1)) =
      mapChain s (realize (∑ i ∈ Finset.range n,
        aT k ((aSd k)^[i] (aboundary (Finsupp.single (stdVerts (k + 1)) 1))))) := by
    have hiter_sum : ∀ (S : Finset (Fin (k + 2))) (f : Fin (k + 2) → AChain k (k + 1)) (m : ℕ),
        (aSd k)^[m] (∑ i ∈ S, f i) = ∑ i ∈ S, (aSd k)^[m] (f i) := by
      intro S f m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_sum]
        refine Finset.sum_congr rfl fun i _ => (Function.iterate_succ_apply' _ _ _).symm
    have hiter_smul : ∀ (c : ℚ) (x : AChain k (k + 1)) (m : ℕ),
        (aSd k)^[m] (c • x) = c • (aSd k)^[m] x := by
      intro c x m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, ← Function.iterate_succ_apply' (aSd k) m x]
    rw [boundary_atom, map_sum, aboundary_single, map_sum, map_sum]
    simp_rw [map_smul, Finsupp.linearCombination_single, one_smul, map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hiter_sum Finset.univ]
    simp_rw [hiter_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hface : simplexFace s i = s.comp (affineSimplex (aface (stdVerts (k + 1)) i)) := by
      rw [aface, affineSimplex_succAbove_eq_map]
      rfl
    rw [hface, mapChain_comp, ← realize_apush, apush_aT, apush_aSd_iter, apush_single]
    have hv : (fun i_1 => affineSimplex (aface (stdVerts (k + 1)) i) (stdVerts k i_1)) =
        aface (stdVerts (k + 1)) i := by
      funext a; apply Subtype.ext; funext c
      change (∑ t : Fin (k + 1), (_root_.stdSimplex.vertex a : BarySimplex k).val t •
        (aface (stdVerts (k + 1)) i t).val) c = (aface (stdVerts (k + 1)) i a).val c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h : ∀ t : Fin (k + 1),
          (Pi.single a (1 : ℝ) : Fin (k + 1) → ℝ) t * (aface (stdVerts (k + 1)) i t).val c =
            if t = a then (aface (stdVerts (k + 1)) i t).val c else 0 := by
        intro t
        by_cases hta : t = a
        · subst hta; simp
        · simp [hta]
      simp_rw [h]; simp
    rw [hv]
  rw [hterm2, ← map_add, ← map_add, aboundary_aT_sum n (Finsupp.single (stdVerts (k + 1)) 1),
    map_sub, map_sub, realize_single, affineSimplex_stdVerts, mapChain_single, ContinuousMap.comp_id]

end OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1.H2 := by
  intro E _ Y U V hU hV hY j a ha hcyc
  cases j with
  | zero =>
    refine ⟨a, ha, trivial, ?_, 0, chainIn_zero' Y, by rw [map_zero, sub_self]⟩
    intro s hs
    have h0 : s (_root_.stdSimplex.vertex 0) ∈ U ∪ V := hY (ha s hs _)
    have hall : ∀ x : BarySimplex 0, x = _root_.stdSimplex.vertex 0 := fun x => by
      apply Subtype.ext; funext i; fin_cases i
      have hx := x.property.2
      simp at hx
      simpa [_root_.stdSimplex.vertex] using hx
    rcases h0 with hU0 | hV0
    · exact Or.inl fun x => (hall x).symm ▸ hU0
    · exact Or.inr fun x => (hall x).symm ▸ hV0
  | succ k =>
    let j := k + 1
    -- For each simplex in `a.support`, get a Lebesgue number for the cover `{s ⁻¹' U, s ⁻¹' V}` of `BarySimplex j`.
    have hleb : ∀ s ∈ a.support, ∃ δ : ℝ, 0 < δ ∧
        ∀ x : BarySimplex j, Metric.ball x δ ⊆ s ⁻¹' U ∨ Metric.ball x δ ⊆ s ⁻¹' V := by
      intro s hs
      let c : Bool → Set (BarySimplex j) := fun b => if b then s ⁻¹' U else s ⁻¹' V
      have ho : ∀ b, IsOpen (c b) := fun b => by
        cases b
        · exact hV.preimage s.continuous
        · exact hU.preimage s.continuous
      have hcov : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ b, c b := by
        intro x _
        have hx : s x ∈ U ∪ V := hY (ha s (Finsupp.mem_support_iff.mp hs) x)
        rcases hx with hUx | hVx
        · exact Set.mem_iUnion.mpr ⟨true, hUx⟩
        · exact Set.mem_iUnion.mpr ⟨false, hVx⟩
      obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := BarySimplex j)) ho hcov
      refine ⟨δ, hδ, fun x => ?_⟩
      obtain ⟨b, hb⟩ := h x (Set.mem_univ x)
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    -- For each simplex in `a.support`, pick a subdivision count `n_s` making `(j / (j+1))^n_s < δ_s`.
    have hratio_lt : (j : ℝ) / (j + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; norm_cast; omega
    have hratio_nonneg : (0 : ℝ) ≤ (j : ℝ) / (j + 1 : ℝ) := by positivity
    have hpow : ∀ s ∈ a.support, ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
        (j / (j + 1 : ℝ)) ^ n < δ ∧
        ∀ x : BarySimplex j, Metric.ball x δ ⊆ s ⁻¹' U ∨ Metric.ball x δ ⊆ s ⁻¹' V := by
      intro s hs
      obtain ⟨δ, hδ, h⟩ := hleb s hs
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hratio_lt
      exact ⟨n, δ, hδ, hn, h⟩
    classical
    choose ns δs hδpos hδlt hδcov using fun (s : a.support) => hpow s.val s.property
    let n : ℕ := Finset.univ.sup ns
    let u := OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.sdPow j n a
    let b := OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.sdHom j n a
    have hbdry : boundary j b = a - u := by
      have h := OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.boundary_sdHom k n a
      change boundary k a = 0 at hcyc
      rw [hcyc, map_zero, add_zero] at h
      exact h
    have hu_in : ChainIn Y u := OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.sdPow_in ha
    have hb_in : ChainIn Y b := OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.sdHom_in ha
    have hu_cyc : IsCycle u := by
      have heq : a - boundary j b = u := by rw [hbdry, sub_sub_cancel]
      exact heq ▸ sub_cycles hcyc (boundary_cycle b)
    refine ⟨u, hu_in, hu_cyc, ?_, b, hb_in, hbdry⟩
    intro r hr
    -- `r` must appear in `sdPow j n (single s 1)` for some `s ∈ a.support`.
    have hex : ∃ s : a.support,
        (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.sdPow j n (Finsupp.single s.val 1)) r ≠ 0 := by
      by_contra! hall
      apply hr
      change (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.sdPow j n a) r = 0
      rw [← atom_decomp a, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro s hs
      rw [map_smul, Finsupp.smul_apply, hall ⟨s, hs⟩, smul_zero]
    obtain ⟨s, hrs⟩ := hex
    simp only [OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.sdPow,
      Finsupp.linearCombination_single, one_smul] at hrs
    -- Unfold `mapChain s (realize ...)` to find `w` in the support of `(aSd j)^[n] (single stdVerts 1)`.
    set c := (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.aSd j)^[n]
      (Finsupp.single (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.stdVerts j) 1)
    have hexw : ∃ w : Fin (j + 1) → BarySimplex j, c w ≠ 0 ∧
        r = s.val.comp (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.affineSimplex w) := by
      by_contra! hno
      apply hrs
      change ((OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.mapChain s.val)
        (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.realize c)) r = 0
      rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro w hw
      have hq : Finsupp.single w (c w) = c w • Finsupp.single w (1 : ℚ) := by simp
      rw [hq, map_smul, map_smul,
        OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.realize_single,
        OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.mapChain_single, Finsupp.smul_apply]
      have hne := hno w (Finsupp.mem_support_iff.mp hw)
      simp [Ne.symm hne]
    obtain ⟨w, hw, rfl⟩ := hexw
    have hdiam : ∀ p q : Fin (j + 1), dist (w p) (w q) ≤ (j / (j + 1 : ℝ)) ^ n * 1 :=
      OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.aSd_iter_diam_bound j n
        (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.stdVerts j) (by norm_num)
        (fun p q => OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.dist_barySimplex_le_one _ _)
        w hw
    have hpow_le : (j / (j + 1 : ℝ)) ^ n < δs s := by
      calc (j / (j + 1 : ℝ)) ^ n
          ≤ (j / (j + 1 : ℝ)) ^ (ns s) :=
            pow_le_pow_of_le_one hratio_nonneg hratio_lt.le (Finset.le_sup (Finset.mem_univ s))
        _ < δs s := hδlt s
    let x₀ : BarySimplex j := _root_.stdSimplex.vertex 0
    have hball : ∀ x : BarySimplex j,
        OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.affineSimplex w x ∈
          Metric.ball (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.affineSimplex w x₀) (δs s) := by
      intro x
      rw [Metric.mem_ball]
      calc dist (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.affineSimplex w x)
            (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.affineSimplex w x₀)
          ≤ (j / (j + 1 : ℝ)) ^ n * 1 :=
            OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.dist_affineSimplex_le w
              (by positivity) hdiam x x₀
        _ = (j / (j + 1 : ℝ)) ^ n := mul_one _
        _ < δs s := hpow_le
    rcases hδcov s (OMA.P_wp_hodge_conjecture_R1_H3_R1_H1_R1_H2.affineSimplex w x₀) with hU' | hV'
    · exact Or.inl fun x => hU' (hball x)
    · exact Or.inr fun x => hV' (hball x)
