import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1_H1_R1
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @bigdegenenergy
open OMA.S_mo_106971 CategoryTheory
open scoped Topology unitInterval Simplicial Classical

namespace OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1

noncomputable section

private abbrev PathSpace (X : Type) [TopologicalSpace X] (x0 : X) : Type :=
  {γ : C(I, X) // γ 0 = x0}

private abbrev SingCells (Y : Type) [TopologicalSpace Y] : Type :=
  Σ k : ℕ, Σ _ : C(Delta k, Y), Delta k

private abbrev SingRel (Y : Type) [TopologicalSpace Y] (a b : SingCells Y) : Prop :=
  ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : C(Delta k, Y)) (t : Delta m),
    a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
    b = ⟨k, u, stdSimplex.map f t⟩

private abbrev SSetCells (S : SSet.{0}) : Type :=
  Σ k : ℕ, Σ _ : S _⦋k⦌, Delta k

private abbrev SSetRel (S : SSet.{0}) (a b : SSetCells S) : Prop :=
  ∃ (m k : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌) (u : S _⦋k⦌) (t : Delta m),
    a = ⟨m, S.map f.op u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f.toOrderHom t⟩

private def ssetMapReal {A B : SSet.{0}} (φ : A ⟶ B) :
    C(Quot (SSetRel A), Quot (SSetRel B)) :=
  ⟨Quot.map (fun c => ⟨c.1, φ.app _ c.2.1, c.2.2⟩) (by
    rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
    exact ⟨m, k, f, φ.app _ u, t,
      congrArg (fun x => (⟨m, x, t⟩ : SSetCells B)) (ConcreteCategory.congr_hom (φ.naturality f.op) u),
      rfl⟩),
    continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
      change Continuous fun t : Delta k => (⟨k, φ.app _ u, t⟩ : SSetCells B)
      exact continuous_sigmaMk.comp (continuous_sigmaMk (i := φ.app _ u)))⟩

private def singRealHomeo (Y : Type) [TopologicalSpace Y] :
    Quot (SingRel Y) ≃ₜ Quot (SSetRel (TopCat.toSSet.obj (TopCat.of Y))) where
  toFun := Quot.map (fun c : SingCells Y =>
    ⟨c.1, ((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋c.1⦌)).symm c.2.1, c.2.2⟩) (by
      rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
      let f' : ⦋m⦌ ⟶ ⦋k⦌ := SimplexCategory.Hom.mk f
      refine ⟨m, k, f', ((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌)).symm u, t, ?_, rfl⟩
      exact congrArg (fun x => (⟨m, x, t⟩ : SSetCells (TopCat.toSSet.obj (TopCat.of Y))))
        (TopCat.toSSetObjEquiv_symm_naturality (X := TopCat.of Y) f' u).symm)
  invFun := Quot.map (fun c : SSetCells (TopCat.toSSet.obj (TopCat.of Y)) =>
    ⟨c.1, (TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋c.1⦌) c.2.1, c.2.2⟩) (by
      rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
      refine ⟨m, k, f.toOrderHom, (TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌) u, t, ?_, rfl⟩
      exact congrArg (fun x => (⟨m, x, t⟩ : SingCells Y))
        (ContinuousMap.ext fun s => TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of Y) f u s))
  left_inv z := by
    refine Quot.inductionOn z fun c => ?_
    rcases c with ⟨k, u, t⟩
    change Quot.mk (SingRel Y)
      ⟨k, (TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌) (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌)).symm u), t⟩ = _
    rw [Equiv.apply_symm_apply]
  right_inv z := by
    refine Quot.inductionOn z fun c => ?_
    rcases c with ⟨k, u, t⟩
    change Quot.mk (SSetRel _)
      ⟨k, ((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌)).symm ((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌) u), t⟩ = _
    rw [Equiv.symm_apply_apply]
  continuous_toFun := continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
    change Continuous fun t : Delta k =>
      (⟨k, ((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌)).symm u, t⟩ : SSetCells (TopCat.toSSet.obj (TopCat.of Y)))
    exact continuous_sigmaMk.comp (continuous_sigmaMk (i := ((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌)).symm u)))
  continuous_invFun := continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
    change Continuous fun t : Delta k =>
      (⟨k, (TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌) u, t⟩ : SingCells Y)
    exact continuous_sigmaMk.comp (continuous_sigmaMk (i := (TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋k⦌) u)))

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.sup' hs (fun i => f i a)) := by
  refine Finset.Nonempty.cons_induction ?_ ?_ hs hf
  · intro i hf
    simpa only [Finset.sup'_singleton] using hf i (Finset.mem_singleton_self i)
  · intro i s hi hs ih hf
    have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i s)
    have h2 : Continuous (fun a => s.sup' hs (fun j => f j a)) :=
      ih fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a => (Finset.cons i s hi).sup' (Finset.cons_nonempty hi) (fun j => f j a)) =
        fun a => max (f i a) (s.sup' hs (fun j => f j a)) :=
      funext fun a => Finset.sup'_cons (H := hs) (f := fun j => f j a)
    exact heq ▸ h1.max h2

private lemma erase_nonempty {k : ℕ} (i : Fin (k + 2)) :
    (Finset.univ.erase i).Nonempty := by
  have hcard : (Finset.univ.erase i).card = k + 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  exact Finset.card_pos.mp (by omega)

private def hornMu {k : ℕ} (i : Fin (k + 2)) (p : Delta (k + 1) × I) : ℝ :=
  max ((Finset.univ.erase i).sup' (erase_nonempty i)
        (fun j => 1 - ((k + 1 : ℝ) / 2) * p.1.val j))
      (abs (2 * (p.2 : ℝ) - 1))

private lemma continuous_hornMu {k : ℕ} (i : Fin (k + 2)) : Continuous (hornMu i) := by
  unfold hornMu
  refine Continuous.max ?_ ?_
  · refine continuous_finset_sup' (erase_nonempty i) fun j _ => ?_
    exact continuous_const.sub (continuous_const.mul ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))
  · exact ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const).abs

private lemma hornMu_le_one {k : ℕ} (i : Fin (k + 2)) (p : Delta (k + 1) × I) :
    hornMu i p ≤ 1 := by
  unfold hornMu
  refine max_le ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have hj : 0 ≤ p.1.val j := p.1.property.1 j
    have hk : (0 : ℝ) ≤ (k + 1 : ℝ) / 2 := by positivity
    nlinarith
  · rw [abs_le]
    have h0 : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.2.1
    have h1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
    constructor <;> linarith

private lemma half_le_hornMu {k : ℕ} (i : Fin (k + 2)) (p : Delta (k + 1) × I) :
    (1 : ℝ) / 2 ≤ hornMu i p := by
  have hsup : ∀ j ∈ Finset.univ.erase i,
      1 - ((k + 1 : ℝ) / 2) * p.1.val j ≤ hornMu i p := fun j hj =>
    le_trans (Finset.le_sup' (f := fun j => 1 - ((k + 1 : ℝ) / 2) * p.1.val j) hj) (le_max_left _ _)
  have hsum := Finset.sum_le_sum hsup
  have hcard : ((Finset.univ.erase i).card : ℝ) = (k + 1 : ℝ) := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hsum_er : ∑ j ∈ Finset.univ.erase i, p.1.val j = 1 - p.1.val i := by
    have h := Finset.add_sum_erase Finset.univ p.1.val (Finset.mem_univ i)
    rw [p.1.property.2] at h
    linarith
  have hleft : ∑ j ∈ Finset.univ.erase i, (1 - ((k + 1 : ℝ) / 2) * p.1.val j) =
      (k + 1 : ℝ) - ((k + 1 : ℝ) / 2) * (1 - p.1.val i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hcard, hsum_er]
  have hright : ∑ _j ∈ Finset.univ.erase i, hornMu i p = (k + 1 : ℝ) * hornMu i p := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hleft, hright] at hsum
  have hi : 0 ≤ p.1.val i := p.1.property.1 i
  have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  nlinarith

private lemma hornMu_pos {k : ℕ} (i : Fin (k + 2)) (p : Delta (k + 1) × I) :
    0 < hornMu i p := lt_of_lt_of_le (by norm_num) (half_le_hornMu i p)

private def hornPole {k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 2)) : ℝ :=
  if j = i then -1 else 2 / (k + 1 : ℝ)

private lemma sum_hornPole {k : ℕ} (i : Fin (k + 2)) :
    ∑ j : Fin (k + 2), hornPole i j = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi : hornPole i i = -1 := by simp [hornPole]
  have her : ∑ j ∈ Finset.univ.erase i, hornPole i j =
      ∑ _j ∈ Finset.univ.erase i, (2 / (k + 1 : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hornPole, (Finset.mem_erase.mp hj).1]
  have hcard : ((Finset.univ.erase i).card : ℝ) = (k + 1 : ℝ) := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  rw [hi, her, Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp [hk]
  ring

private def hornRetract {k : ℕ} (i : Fin (k + 2)) (p : Delta (k + 1) × I) : Delta (k + 1) × I :=
  let μ := hornMu i p
  let lam := 1 / μ
  (⟨fun j => (1 - lam) * hornPole i j + lam * p.1.val j, by
    have hμpos : 0 < μ := hornMu_pos i p
    have hμle : μ ≤ 1 := hornMu_le_one i p
    have hlam_ge : 1 ≤ lam := (one_le_div hμpos).mpr hμle
    constructor
    · intro j
      by_cases hji : j = i
      · subst hji
        simp only [hornPole, ↓reduceIte]
        have ht : 0 ≤ p.1.val j := p.1.property.1 j
        nlinarith
      · simp only [hornPole, hji, ↓reduceIte]
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hle : 1 - ((k + 1 : ℝ) / 2) * p.1.val j ≤ μ :=
          le_trans (Finset.le_sup' (f := fun j => 1 - ((k + 1 : ℝ) / 2) * p.1.val j) hjmem) (le_max_left _ _)
        have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have hcalc : (1 - lam) * (2 / (k + 1 : ℝ)) + lam * p.1.val j =
            (2 / ((k + 1 : ℝ) * μ)) * (μ - (1 - ((k + 1 : ℝ) / 2) * p.1.val j)) := by
          dsimp [lam]
          field_simp [hμpos.ne', hk.ne']
          ring
        rw [hcalc]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_hornPole, p.1.property.2]
      ring⟩,
   ⟨(1 : ℝ) / 2 + lam * ((p.2 : ℝ) - (1 : ℝ) / 2), by
    have hμpos : 0 < μ := hornMu_pos i p
    have habs : abs (2 * (p.2 : ℝ) - 1) ≤ μ := le_max_right _ _
    rw [abs_le] at habs
    have h1 : -(1 : ℝ) ≤ lam * (2 * (p.2 : ℝ) - 1) := by
      dsimp [lam]; rw [one_div_mul_eq_div, le_div_iff₀ hμpos]; linarith
    have h2 : lam * (2 * (p.2 : ℝ) - 1) ≤ 1 := by
      dsimp [lam]; rw [one_div_mul_eq_div, div_le_iff₀ hμpos]; linarith
    constructor <;> linarith⟩)

private lemma continuous_hornRetract {k : ℕ} (i : Fin (k + 2)) : Continuous (hornRetract i) := by
  have hlam : Continuous (fun p : Delta (k + 1) × I => (1 : ℝ) / hornMu i p) :=
    continuous_const.div (continuous_hornMu i) (fun p => (hornMu_pos i p).ne')
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact ((continuous_const.sub hlam).mul continuous_const).add
      (hlam.mul ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))
  · refine Continuous.subtype_mk ?_ _
    exact continuous_const.add (hlam.mul ((continuous_subtype_val.comp continuous_snd).sub continuous_const))

private lemma hornRetract_mem {k : ℕ} (i : Fin (k + 2)) (p : Delta (k + 1) × I) :
    (hornRetract i p).2 = 0 ∨ (hornRetract i p).2 = 1 ∨
      ∃ j : Fin (k + 2), j ≠ i ∧ (hornRetract i p).1.val j = 0 := by
  have hμpos : 0 < hornMu i p := hornMu_pos i p
  rcases max_choice ((Finset.univ.erase i).sup' (erase_nonempty i)
        (fun j => 1 - ((k + 1 : ℝ) / 2) * p.1.val j)) (abs (2 * (p.2 : ℝ) - 1)) with hleft | hright
  · right; right
    obtain ⟨j, hjmem, hj⟩ := Finset.exists_mem_eq_sup' (erase_nonempty i)
      (fun j => 1 - ((k + 1 : ℝ) / 2) * p.1.val j)
    have hji : j ≠ i := (Finset.mem_erase.mp hjmem).1
    refine ⟨j, hji, ?_⟩
    change (1 - 1 / hornMu i p) * hornPole i j + (1 / hornMu i p) * p.1.val j = 0
    have hμeq : hornMu i p = 1 - ((k + 1 : ℝ) / 2) * p.1.val j := by
      unfold hornMu; rw [hleft, hj]
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    simp only [hornPole, hji, ↓reduceIte]
    have hmul : (hornMu i p) * ((1 - 1 / hornMu i p) * (2 / (k + 1 : ℝ)) + (1 / hornMu i p) * p.1.val j) = 0 := by
      have h1 : hornMu i p * (1 - 1 / hornMu i p) = hornMu i p - 1 := by
        field_simp [hμpos.ne']
      have h2 : hornMu i p * (1 / hornMu i p) = 1 := mul_one_div_cancel hμpos.ne'
      calc hornMu i p * ((1 - 1 / hornMu i p) * (2 / (k + 1 : ℝ)) + (1 / hornMu i p) * p.1.val j)
          = (hornMu i p * (1 - 1 / hornMu i p)) * (2 / (k + 1 : ℝ)) + (hornMu i p * (1 / hornMu i p)) * p.1.val j := by ring
        _ = (hornMu i p - 1) * (2 / (k + 1 : ℝ)) + 1 * p.1.val j := by rw [h1, h2]
        _ = (-((k + 1 : ℝ) / 2) * p.1.val j) * (2 / (k + 1 : ℝ)) + p.1.val j := by rw [hμeq]; ring
        _ = 0 := by field_simp [hk]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hμpos.ne'
  · have hμeq : hornMu i p = abs (2 * (p.2 : ℝ) - 1) := by unfold hornMu; exact hright
    rcases le_or_gt 0 (2 * (p.2 : ℝ) - 1) with hpos | hneg
    · right; left
      apply Subtype.ext
      change (1 : ℝ) / 2 + (1 / hornMu i p) * ((p.2 : ℝ) - (1 : ℝ) / 2) = 1
      have hval : hornMu i p = 2 * (p.2 : ℝ) - 1 := hμeq.trans (abs_of_nonneg hpos)
      have h2 : (1 / hornMu i p) * ((p.2 : ℝ) - (1 : ℝ) / 2) = (1 : ℝ) / 2 := by
        rw [one_div_mul_eq_div, div_eq_iff hμpos.ne', hval]; ring
      linarith
    · left
      apply Subtype.ext
      change (1 : ℝ) / 2 + (1 / hornMu i p) * ((p.2 : ℝ) - (1 : ℝ) / 2) = 0
      have hval : hornMu i p = -(2 * (p.2 : ℝ) - 1) := hμeq.trans (abs_of_neg hneg)
      have h2 : (1 / hornMu i p) * ((p.2 : ℝ) - (1 : ℝ) / 2) = -((1 : ℝ) / 2) := by
        rw [one_div_mul_eq_div, div_eq_iff hμpos.ne', hval]; ring
      linarith

private lemma hornRetract_eq_self {k : ℕ} (i : Fin (k + 2)) (p : Delta (k + 1) × I)
    (hp : p.2 = 0 ∨ p.2 = 1 ∨ ∃ j : Fin (k + 2), j ≠ i ∧ p.1.val j = 0) :
    hornRetract i p = p := by
  have hμ1 : hornMu i p = 1 := by
    apply le_antisymm (hornMu_le_one i p)
    rcases hp with h0 | h1 | ⟨j, hji, hj⟩
    · refine le_trans ?_ (le_max_right _ _)
      rw [h0]; norm_num
    · refine le_trans ?_ (le_max_right _ _)
      rw [h1]; norm_num
    · refine le_trans ?_ (le_max_left _ _)
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hsup := Finset.le_sup' (f := fun j => 1 - ((k + 1 : ℝ) / 2) * p.1.val j) hjmem
      have hval : 1 - ((k + 1 : ℝ) / 2) * p.1.val j = 1 := by rw [hj]; ring
      linarith
  apply Prod.ext
  · apply Subtype.ext; ext j
    change (1 - 1 / hornMu i p) * hornPole i j + (1 / hornMu i p) * p.1.val j = p.1.val j
    rw [hμ1]; ring
  · apply Subtype.ext
    change (1 : ℝ) / 2 + (1 / hornMu i p) * ((p.2 : ℝ) - (1 : ℝ) / 2) = (p.2 : ℝ)
    rw [hμ1]; ring

private def dropFace {k : ℕ} (j : Fin (k + 2)) (t : Delta (k + 1)) (ht : t.val j = 0) : Delta k :=
  ⟨fun r => t.val (j.succAbove r), fun r => t.property.1 _, by
    have hsum := Fin.sum_univ_succAbove t.val j
    rw [t.property.2, ht, zero_add] at hsum
    exact hsum.symm⟩

private lemma map_succAbove_dropFace {k : ℕ} (j : Fin (k + 2)) (t : Delta (k + 1)) (ht : t.val j = 0) :
    stdSimplex.map (Fin.succAboveOrderEmb j).toOrderHom (dropFace j t ht) = t := by
  apply Subtype.ext; ext r
  change FunOnFinite.linearMap ℝ ℝ (Fin.succAboveOrderEmb j) (fun s => t.val (j.succAbove s)) r = t.val r
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hrj : r = j
  · subst hrj; rw [ht]
    apply Finset.sum_eq_zero; intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAboveOrderEmb_apply] at hs
    exact absurd hs (r.succAbove_ne s)
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hrj
    have hfilt : Finset.univ.filter (fun x : Fin (k + 1) => Fin.succAboveOrderEmb j x = j.succAbove s) = {s} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.succAboveOrderEmb_apply]
      exact j.succAbove_right_injective.eq_iff
    rw [hfilt, Finset.sum_singleton]

private lemma map_succAbove_apply_self {k : ℕ} (j : Fin (k + 2)) (s : Delta k) :
    (stdSimplex.map (Fin.succAboveOrderEmb j).toOrderHom s).val j = 0 := by
  change FunOnFinite.linearMap ℝ ℝ (Fin.succAboveOrderEmb j) s.val j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero; intro r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAboveOrderEmb_apply] at hr
  exact absurd hr (j.succAbove_ne r)

private lemma dropFace_map_succAbove {k : ℕ} (j : Fin (k + 2)) (s : Delta k) :
    dropFace j (stdSimplex.map (Fin.succAboveOrderEmb j).toOrderHom s)
      (map_succAbove_apply_self j s) = s := by
  apply Subtype.ext; ext r
  change FunOnFinite.linearMap ℝ ℝ (Fin.succAboveOrderEmb j) s.val (j.succAbove r) = s.val r
  rw [FunOnFinite.linearMap_apply_apply]
  have hfilt : Finset.univ.filter (fun x : Fin (k + 1) => Fin.succAboveOrderEmb j x = j.succAbove r) = {r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.succAboveOrderEmb_apply]
    exact j.succAbove_right_injective.eq_iff
  rw [hfilt, Finset.sum_singleton]

private lemma yonedaEquiv_δ_comp {S : SSet.{0}} {n : ℕ} (j : Fin (n + 2)) (φ : Δ[n + 1] ⟶ S) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ φ) = S.δ j (SSet.yonedaEquiv φ) := by
  have hnat := ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ j).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  exact hnat

private lemma toSSet_pEnd_kanFib (Xtop : Type) [TopologicalSpace Xtop] (x0 : Xtop) :
    let PX := PathSpace Xtop x0
    let pEnd : C(PX, Xtop) := ⟨fun γ => γ.val 1, (continuous_eval_const (1 : I)).comp continuous_subtype_val⟩
    SSet.modelCategoryQuillen.J.rlp (TopCat.toSSet.map (TopCat.ofHom pEnd)) := by
  intro PX pEnd
  intro Aobj Bobj f hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  rcases hf with ⟨k, ⟨i⟩⟩
  refine ⟨fun {g b} sq => ?_⟩
  let E := TopCat.toSSet.obj (TopCat.of PX)
  let B' := TopCat.toSSet.obj (TopCat.of Xtop)
  let p : E ⟶ B' := TopCat.toSSet.map (TopCat.ofHom pEnd)
  let bTop : C(Delta (k + 1), Xtop) := (TopCat.of Xtop).toSSetObjEquiv _ (SSet.yonedaEquiv b)
  let aTop (j : Fin (k + 2)) (hj : j ≠ i) : C(Delta k, PX) :=
    (TopCat.of PX).toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ g))
  have ha_over : ∀ (j : Fin (k + 2)) (hj : j ≠ i) (s : Delta k),
      (aTop j hj s).val 1 = bTop (stdSimplex.map (Fin.succAboveOrderEmb j).toOrderHom s) := by
    intro j hj s
    have hcomm : SSet.horn.ι i j hj ≫ g ≫ p = SSet.stdSimplex.δ j ≫ b := by
      have hw : g ≫ p = Λ[k + 1, i].ι ≫ b := sq.w
      rw [hw, SSet.horn.ι_ι_assoc]
    have hcomp := congrArg (fun m : Δ[k] ⟶ B' => (TopCat.of Xtop).toSSetObjEquiv _ (SSet.yonedaEquiv m) s) hcomm
    have hlhs : (TopCat.of Xtop).toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ g ≫ p)) s =
        (aTop j hj s).val 1 := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    have hrhs : (TopCat.of Xtop).toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ b)) s =
        bTop (stdSimplex.map (Fin.succAboveOrderEmb j).toOrderHom s) := by
      rw [yonedaEquiv_δ_comp]
      exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of Xtop) (SSet.yonedaEquiv b) j s
    exact hlhs.symm.trans (hcomp.trans hrhs)
  have ha_compat : ∀ (j₁ j₂ : Fin (k + 2)) (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i)
      (t : Delta (k + 1)) (ht₁ : t.val j₁ = 0) (ht₂ : t.val j₂ = 0),
      aTop j₁ hj₁ (dropFace j₁ t ht₁) = aTop j₂ hj₂ (dropFace j₂ t ht₂) := by
    suffices hlt : ∀ (j₁ j₂ : Fin (k + 2)) (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (_ : j₁ < j₂)
        (t : Delta (k + 1)) (ht₁ : t.val j₁ = 0) (ht₂ : t.val j₂ = 0),
        aTop j₁ hj₁ (dropFace j₁ t ht₁) = aTop j₂ hj₂ (dropFace j₂ t ht₂) by
      intro j₁ j₂ hj₁ hj₂ t ht₁ ht₂
      rcases lt_trichotomy j₁ j₂ with h | rfl | h
      · exact hlt j₁ j₂ hj₁ hj₂ h t ht₁ ht₂
      · rfl
      · exact (hlt j₂ j₁ hj₂ hj₁ h t ht₂ ht₁).symm
    intro j₁ j₂ hj₁ hj₂ hjk t ht₁ ht₂
    cases k with
    | zero =>
      have h0 : j₁ = 0 := by omega
      have h1 : j₂ = 1 := by omega
      have hsum := t.property.2
      rw [Fin.sum_univ_two, ← h0, ← h1, ht₁, ht₂] at hsum
      norm_num at hsum
    | succ m =>
      let j₂' : Fin (m + 2) := j₂.pred (Fin.ne_zero_of_lt hjk)
      let j₁' : Fin (m + 2) := j₁.castPred (Fin.ne_last_of_lt hjk)
      have hle' : j₁' ≤ j₂' := by
        rw [Fin.le_iff_val_le_val]
        simp only [j₁', j₂', Fin.coe_castPred, Fin.val_pred]
        omega
      have hs1 : j₁.succAbove j₂' = j₂ := by
        dsimp [j₂']
        rw [Fin.succAbove_of_le_castSucc]
        · exact Fin.succ_pred _ _
        · rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]; omega
      have hs2 : j₂.succAbove j₁' = j₁ := by
        dsimp [j₁']
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · rw [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred]; exact hjk
      have ht12 : (dropFace j₁ t ht₁).val j₂' = 0 := by
        change t.val (j₁.succAbove j₂') = 0; rw [hs1]; exact ht₂
      have ht21 : (dropFace j₂ t ht₂).val j₁' = 0 := by
        change t.val (j₂.succAbove j₁') = 0; rw [hs2]; exact ht₁
      let w : Delta m := dropFace j₂' (dropFace j₁ t ht₁) ht12
      have hw1 : stdSimplex.map (Fin.succAboveOrderEmb j₂').toOrderHom w = dropFace j₁ t ht₁ :=
        map_succAbove_dropFace j₂' (dropFace j₁ t ht₁) ht12
      have hw2 : stdSimplex.map (Fin.succAboveOrderEmb j₁').toOrderHom w = dropFace j₂ t ht₂ := by
        have hweq : w = dropFace j₁' (dropFace j₂ t ht₂) ht21 := by
          apply Subtype.ext; ext r
          change t.val (j₁.succAbove (j₂'.succAbove r)) = t.val (j₂.succAbove (j₁'.succAbove r))
          have hcomp : j₁.succAbove (j₂'.succAbove r) = j₂.succAbove (j₁'.succAbove r) := by
            apply Fin.ext
            simp only [Fin.succAbove]
            split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, j₁', j₂',
              Fin.coe_castPred, Fin.val_pred] at * <;> omega
          rw [hcomp]
        rw [hweq]
        exact map_succAbove_dropFace j₁' (dropFace j₂ t ht₂) ht21
      have hsim : SSet.stdSimplex.δ j₂' ≫ SSet.horn.ι i j₁ hj₁ =
          SSet.stdSimplex.δ j₁' ≫ SSet.horn.ι i j₂ hj₂ := by
        rw [← cancel_mono (SSet.horn (m + 2) i).ι, Category.assoc, Category.assoc,
          SSet.horn.ι_ι, SSet.horn.ι_ι]
        have hδ := SSet.stdSimplex.δ_comp_δ (n := m) (i := j₁') (j := j₂') hle'
        have hj2succ : j₂'.succ = j₂ := Fin.succ_pred _ _
        have hj1cast : j₁'.castSucc = j₁ := Fin.castSucc_castPred _ _
        simpa [hj2succ, hj1cast] using hδ.symm
      have hsim_g : SSet.stdSimplex.δ j₂' ≫ (SSet.horn.ι i j₁ hj₁ ≫ g) =
          SSet.stdSimplex.δ j₁' ≫ (SSet.horn.ι i j₂ hj₂ ≫ g) := by
        rw [← Category.assoc, ← Category.assoc, hsim]
      have heq := congrArg (fun φ : Δ[m] ⟶ E => (TopCat.of PX).toSSetObjEquiv _ (SSet.yonedaEquiv φ) w) hsim_g
      have hlhs : (TopCat.of PX).toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.δ j₂' ≫ (SSet.horn.ι i j₁ hj₁ ≫ g))) w =
          aTop j₁ hj₁ (stdSimplex.map (Fin.succAboveOrderEmb j₂').toOrderHom w) := by
        rw [yonedaEquiv_δ_comp]
        exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of PX) (SSet.yonedaEquiv (SSet.horn.ι i j₁ hj₁ ≫ g)) j₂' w
      have hrhs : (TopCat.of PX).toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.δ j₁' ≫ (SSet.horn.ι i j₂ hj₂ ≫ g))) w =
          aTop j₂ hj₂ (stdSimplex.map (Fin.succAboveOrderEmb j₁').toOrderHom w) := by
        rw [yonedaEquiv_δ_comp]
        exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of PX) (SSet.yonedaEquiv (SSet.horn.ι i j₂ hj₂ ≫ g)) j₁' w
      rw [← hw1, ← hw2]
      exact hlhs.symm.trans (heq.trans hrhs)
  let Aset : Set (Delta (k + 1) × I) :=
    {q | q.2 = 0 ∨ q.2 = 1 ∨ ∃ j : Fin (k + 2), j ≠ i ∧ q.1.val j = 0}
  let F : Delta (k + 1) × I → Xtop := fun q =>
    if q.2 = 0 then x0
    else if q.2 = 1 then bTop q.1
    else if h : ∃ j : Fin (k + 2), j ≠ i ∧ q.1.val j = 0 then
      (aTop h.choose h.choose_spec.1 (dropFace h.choose q.1 h.choose_spec.2)).val q.2
    else x0
  have hF0 : ∀ q : Delta (k + 1) × I, q.2 = 0 → F q = x0 := fun q hq => by
    dsimp [F]; rw [if_pos hq]
  have hF1 : ∀ q : Delta (k + 1) × I, q.2 = 1 → F q = bTop q.1 := fun q hq => by
    dsimp [F]
    have hne : q.2 ≠ 0 := by rw [hq]; exact one_ne_zero
    rw [if_neg hne, if_pos hq]
  have hFface : ∀ (j : Fin (k + 2)) (hj : j ≠ i) (q : Delta (k + 1) × I) (hq : q.1.val j = 0),
      F q = (aTop j hj (dropFace j q.1 hq)).val q.2 := by
    intro j hj q hq
    dsimp [F]
    by_cases h0 : q.2 = 0
    · rw [if_pos h0, h0]
      exact (aTop j hj (dropFace j q.1 hq)).property.symm
    · rw [if_neg h0]
      by_cases h1 : q.2 = 1
      · rw [if_pos h1, h1, ha_over j hj (dropFace j q.1 hq), map_succAbove_dropFace j q.1 hq]
      · rw [if_neg h1]
        have hex : ∃ j' : Fin (k + 2), j' ≠ i ∧ q.1.val j' = 0 := ⟨j, hj, hq⟩
        rw [dif_pos hex]
        exact congrArg (fun γ : PX => γ.val q.2)
          (ha_compat hex.choose j hex.choose_spec.1 hj q.1 hex.choose_spec.2 hq)
  have hFcont : ContinuousOn F Aset := by
    let S0 : Set (Delta (k + 1) × I) := {q | q.2 = 0}
    let S1 : Set (Delta (k + 1) × I) := {q | q.2 = 1}
    let Sj (j : Fin (k + 2)) : Set (Delta (k + 1) × I) := {q | q.1.val j = 0}
    have hS0_cl : IsClosed S0 := isClosed_eq continuous_snd continuous_const
    have hS1_cl : IsClosed S1 := isClosed_eq continuous_snd continuous_const
    have hSj_cl : ∀ j, IsClosed (Sj j) := fun j =>
      isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)) continuous_const
    have hC0 : ContinuousOn F S0 := continuousOn_const.congr fun q hq => hF0 q hq
    have hC1 : ContinuousOn F S1 := (bTop.continuous.comp continuous_fst).continuousOn.congr fun q hq => hF1 q hq
    have hCj : ∀ (j : Fin (k + 2)) (hj : j ≠ i), ContinuousOn F (Sj j) := by
      intro j hj
      let dropC : C(Sj j, Delta k) :=
        ⟨fun q => dropFace j q.val.1 q.property, by
          refine Continuous.subtype_mk (continuous_pi fun r => ?_) _
          exact (continuous_apply (j.succAbove r)).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))⟩
      have hcont_sub : Continuous (fun q : Sj j => (aTop j hj (dropC q)).val q.val.2) :=
        continuous_eval.comp ((continuous_subtype_val.comp ((aTop j hj).continuous.comp dropC.continuous)).prodMk
          (continuous_snd.comp continuous_subtype_val))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcont_sub.congr fun q => ?_
      exact (hFface j hj q.val q.property).symm
    have hUfin : ∀ (s : Finset (Fin (k + 2))), (∀ j ∈ s, j ≠ i) →
        ContinuousOn F (⋃ j ∈ s, Sj j) ∧ IsClosed (⋃ j ∈ s, Sj j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp [continuousOn_empty]
      | @insert j s _ ih =>
        intro hs
        have hji : j ≠ i := hs j (Finset.mem_insert_self j s)
        have ⟨hcs, hcls⟩ := ih fun j' hj' => hs j' (Finset.mem_insert_of_mem hj')
        rw [Finset.set_biUnion_insert]
        exact ⟨(hCj j hji).union_of_isClosed hcs (hSj_cl j) hcls, (hSj_cl j).union hcls⟩
    have ⟨hChorn, hClhorn⟩ := hUfin (Finset.univ.erase i) (fun j hj => (Finset.mem_erase.mp hj).1)
    have hAeq : Aset = S0 ∪ (S1 ∪ ⋃ j ∈ Finset.univ.erase i, Sj j) := by
      ext q
      simp only [Aset, S0, S1, Sj, Set.mem_union, Set.mem_iUnion,
        Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq, exists_prop]
    rw [hAeq]
    exact hC0.union_of_isClosed (hC1.union_of_isClosed hChorn hS1_cl hClhorn) hS0_cl (hS1_cl.union hClhorn)
  let H : C(Delta (k + 1) × I, Xtop) :=
    ⟨fun q => F (hornRetract i q), hFcont.comp_continuous (continuous_hornRetract i) (hornRetract_mem i)⟩
  have hH0 : ∀ t : Delta (k + 1), H (t, 0) = x0 := fun t => by
    change F (hornRetract i (t, 0)) = x0
    rw [hornRetract_eq_self i (t, 0) (Or.inl rfl)]
    exact hF0 (t, 0) rfl
  let eTop : C(Delta (k + 1), PX) :=
    ⟨fun t =>
      ⟨⟨fun r => H (t, r), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, hH0 t⟩,
      Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ H.continuous) hH0⟩
  let lift : Δ[k + 1] ⟶ E := SSet.yonedaEquiv.symm (((TopCat.of PX).toSSetObjEquiv _).symm eTop)
  refine ⟨⟨{ l := lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply SSet.horn.hom_ext'
    intro j hj
    rw [SSet.horn.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    apply ((TopCat.of PX).toSSetObjEquiv _).injective
    apply ContinuousMap.ext; intro s
    apply Subtype.ext; apply ContinuousMap.ext; intro r
    have hlhs : ((TopCat.of PX).toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ lift)) s).val r =
        (eTop (stdSimplex.map (Fin.succAboveOrderEmb j).toOrderHom s)).val r := by
      have h1 := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of PX) (SSet.yonedaEquiv lift) j s
      have h2 : (TopCat.of PX).toSSetObjEquiv _ (SSet.yonedaEquiv lift) = eTop := by
        simp [lift]
      rw [yonedaEquiv_δ_comp, h1, h2]
      rfl
    rw [hlhs]
    change F (hornRetract i (stdSimplex.map (Fin.succAboveOrderEmb j).toOrderHom s, r)) = (aTop j hj s).val r
    rw [hornRetract_eq_self i _ (Or.inr (Or.inr ⟨j, hj, map_succAbove_apply_self j s⟩))]
    rw [hFface j hj _ (map_succAbove_apply_self j s), dropFace_map_succAbove j s]
  · apply SSet.yonedaEquiv.injective
    apply ((TopCat.of Xtop).toSSetObjEquiv _).injective
    apply ContinuousMap.ext; intro t
    have hlhs : (TopCat.of Xtop).toSSetObjEquiv _ (SSet.yonedaEquiv (lift ≫ p)) t = (eTop t).val 1 := by
      rw [SSet.yonedaEquiv_comp]
      simp only [lift, Equiv.apply_symm_apply]
      rfl
    rw [hlhs]
    change F (hornRetract i (t, 1)) = bTop t
    rw [hornRetract_eq_self i (t, 1) (Or.inr (Or.inl rfl))]
    exact hF1 (t, 1) rfl

/-- Every Kan fibration factors as a trivial Kan fibration followed by a simplex-wise trivial map. -/
def H1 : Prop :=
  ∀ (E B : SSet.{0}) (p : E ⟶ B),
    SSet.modelCategoryQuillen.J.rlp p →
    ∃ (M : SSet.{0}) (r : E ⟶ M) (q : M ⟶ B),
      r ≫ q = p ∧
      SSet.modelCategoryQuillen.I.rlp r ∧
      ∀ (k : ℕ) (s : Δ[k] ⟶ B),
        ∃ (F : SSet.{0}) (e : CategoryTheory.Limits.pullback q s ≅ Δ[k] ⨯ F),
          e.hom ≫ CategoryTheory.Limits.prod.fst = CategoryTheory.Limits.pullback.snd q s

/-- Relative cube homotopy lifting for the geometric realization of any trivial Kan fibration. -/
def H2 : Prop :=
  ∀ (E M : SSet.{0}) (r : E ⟶ M),
    SSet.modelCategoryQuillen.I.rlp r →
    let rel (S : SSet.{0}) (a b : Σ k : ℕ, Σ _ : S _⦋k⦌, Delta k) : Prop :=
      ∃ (m k : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌) (u : S _⦋k⦌) (t : Delta m),
        a = ⟨m, S.map f.op u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f.toOrderHom t⟩
    let qr : C(Quot (rel E), Quot (rel M)) :=
      ⟨Quot.map (fun c => ⟨c.1, r.app _ c.2.1, c.2.2⟩) (by
        rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
        exact ⟨m, k, f, r.app _ u, t,
          congrArg (fun x => (⟨m, x, t⟩ : Σ k, Σ _ : M _⦋k⦌, Delta k))
            (ConcreteCategory.congr_hom (r.naturality f.op) u), rfl⟩),
        continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
          change Continuous fun t : Delta k => (⟨k, r.app _ u, t⟩ : Σ k, Σ _ : M _⦋k⦌, Delta k)
          exact continuous_sigmaMk.comp (continuous_sigmaMk (i := r.app _ u)))⟩
    ∀ (n : ℕ) (g : C(I^Fin n, Quot (rel E))) (h : C(I × (I^Fin n), Quot (rel M))),
      (∀ t, h (0, t) = qr (g t)) →
      (∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = qr (g t)) →
      ∃ l : C(I × (I^Fin n), Quot (rel E)),
        (∀ t, l (0, t) = g t) ∧
        (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
        (∀ s t, qr (l (s, t)) = h (s, t))

/-- Relative cube homotopy lifting for the geometric realization of any simplex-wise trivial map. -/
def H3 : Prop :=
  ∀ (M B : SSet.{0}) (q : M ⟶ B),
    (∀ (k : ℕ) (s : Δ[k] ⟶ B),
      ∃ (F : SSet.{0}) (e : CategoryTheory.Limits.pullback q s ≅ Δ[k] ⨯ F),
        e.hom ≫ CategoryTheory.Limits.prod.fst = CategoryTheory.Limits.pullback.snd q s) →
    let rel (S : SSet.{0}) (a b : Σ k : ℕ, Σ _ : S _⦋k⦌, Delta k) : Prop :=
      ∃ (m k : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌) (u : S _⦋k⦌) (t : Delta m),
        a = ⟨m, S.map f.op u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f.toOrderHom t⟩
    let qq : C(Quot (rel M), Quot (rel B)) :=
      ⟨Quot.map (fun c => ⟨c.1, q.app _ c.2.1, c.2.2⟩) (by
        rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
        exact ⟨m, k, f, q.app _ u, t,
          congrArg (fun x => (⟨m, x, t⟩ : Σ k, Σ _ : B _⦋k⦌, Delta k))
            (ConcreteCategory.congr_hom (q.naturality f.op) u), rfl⟩),
        continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
          change Continuous fun t : Delta k => (⟨k, q.app _ u, t⟩ : Σ k, Σ _ : B _⦋k⦌, Delta k)
          exact continuous_sigmaMk.comp (continuous_sigmaMk (i := q.app _ u)))⟩
    ∀ (n : ℕ) (g : C(I^Fin n, Quot (rel M))) (h : C(I × (I^Fin n), Quot (rel B))),
      (∀ t, h (0, t) = qq (g t)) →
      (∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = qq (g t)) →
      ∃ l : C(I × (I^Fin n), Quot (rel M)),
        (∀ t, l (0, t) = g t) ∧
        (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
        (∀ s t, qq (l (s, t)) = h (s, t))

theorem main : H1 → H2 → H3 → OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1.H3
  dsimp only at h1 h2 h3 ⊢
  intro X _ x0 n g h hg0 hgbd
  let PX := PathSpace X x0
  let pEnd : C(PX, X) := ⟨fun γ => γ.val 1, (continuous_eval_const (1 : I)).comp continuous_subtype_val⟩
  let E := TopCat.toSSet.obj (TopCat.of PX)
  let B := TopCat.toSSet.obj (TopCat.of X)
  let p : E ⟶ B := TopCat.toSSet.map (TopCat.ofHom pEnd)
  have hp : SSet.modelCategoryQuillen.J.rlp p := toSSet_pEnd_kanFib X x0
  obtain ⟨M, r, q, hrq, hr, hq⟩ := h1 E B p hp
  let eE := singRealHomeo PX
  let eB := singRealHomeo X
  let qOrig : C(Quot (SingRel PX), Quot (SingRel X)) :=
    ⟨Quot.map (fun c => ⟨c.1, pEnd.comp c.2.1, c.2.2⟩) (by
      rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
      exact ⟨m, k, f, pEnd.comp u, t, rfl, rfl⟩),
      continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
        change Continuous fun t : Delta k => (⟨k, pEnd.comp u, t⟩ : SingCells X)
        exact continuous_sigmaMk.comp (continuous_sigmaMk (i := pEnd.comp u)))⟩
  have hcomm : ∀ z : Quot (SingRel PX), eB (qOrig z) = ssetMapReal p (eE z) := by
    intro z
    refine Quot.inductionOn z fun c => ?_
    rcases c with ⟨k, u, t⟩
    rfl
  have hcomp_rq : ∀ z : Quot (SSetRel E), ssetMapReal q (ssetMapReal r z) = ssetMapReal p z := by
    intro z
    refine Quot.inductionOn z fun c => ?_
    rcases c with ⟨k, u, t⟩
    change Quot.mk (SSetRel B) ⟨k, (r ≫ q).app _ u, t⟩ = Quot.mk (SSetRel B) ⟨k, p.app _ u, t⟩
    rw [hrq]
  let gE : C(I^Fin n, Quot (SSetRel E)) := (⟨eE, eE.continuous⟩ : C(_, _)).comp g
  let hB : C(I × (I^Fin n), Quot (SSetRel B)) := (⟨eB, eB.continuous⟩ : C(_, _)).comp h
  have hB0 : ∀ t, hB (0, t) = ssetMapReal q ((ssetMapReal r).comp gE t) := by
    intro t
    change eB (h (0, t)) = ssetMapReal q (ssetMapReal r (eE (g t)))
    rw [hg0 t, hcomm (g t), hcomp_rq]
  have hBbd : ∀ s t, t ∈ Cube.boundary (Fin n) → hB (s, t) = ssetMapReal q ((ssetMapReal r).comp gE t) := by
    intro s t ht
    change eB (h (s, t)) = ssetMapReal q (ssetMapReal r (eE (g t)))
    rw [hgbd s t ht, hcomm (g t), hcomp_rq]
  obtain ⟨lM, hlM0, hlMbd, hlMq⟩ := h3 M B q hq n ((ssetMapReal r).comp gE) hB hB0 hBbd
  obtain ⟨lE, hlE0, hlEbd, hlEr⟩ := h2 E M r hr n gE lM hlM0 hlMbd
  let l : C(I × (I^Fin n), Quot (SingRel PX)) := (⟨eE.symm, eE.symm.continuous⟩ : C(_, _)).comp lE
  refine ⟨l, ?_, ?_, ?_⟩
  · intro t
    change eE.symm (lE (0, t)) = g t
    rw [hlE0 t]
    exact eE.symm_apply_apply (g t)
  · intro s t ht
    change eE.symm (lE (s, t)) = g t
    rw [hlEbd s t ht]
    exact eE.symm_apply_apply (g t)
  · intro s t
    apply eB.injective
    change eB (qOrig (eE.symm (lE (s, t)))) = eB (h (s, t))
    rw [hcomm, eE.apply_symm_apply, ← hcomp_rq]
    exact (congrArg (ssetMapReal q) (hlEr s t)).trans (hlMq s t)

end

end OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1
