import OMAReductions.R_mo_361723_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy


open scoped Topology
open CategoryTheory Limits AlgebraicTopology Simplicial

namespace OMA.P_mo_361723_R1_H3_R1_H1

abbrev Δ (m : ℕ) := ↥(stdSimplex ℝ (Fin (m + 1)))

abbrev Box (m : ℕ) := Fin m → Set.Icc (-1 : ℝ) 1

lemma continuous_finset_sup' {Y I : Type*} [TopologicalSpace Y]
    {s : Finset I} (hs : s.Nonempty) {f : I → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => s.sup' hs (fun i => f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun y => (insert a t).sup' hs (fun i => f i y)) =
          (fun y => max (f a y) (t.sup' ht (fun i => f i y))) := by
        ext y; exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

noncomputable def faceMap {m : ℕ} (i : Fin (m + 2)) : C(Δ m, Δ (m + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

lemma faceMap_apply_self {m : ℕ} (i : Fin (m + 2)) (t : Δ m) :
    faceMap i t i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact (Fin.succAbove_ne i k hk).elim

lemma faceMap_apply_succAbove {m : ℕ} (i : Fin (m + 2)) (t : Δ m) (k : Fin (m + 1)) :
    faceMap i t (i.succAbove k) = t k := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t (i.succAbove k) = t k
  rw [FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_eq_single k]
  · intro b hb hbk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact (hbk (Fin.succAbove_right_injective hb)).elim
  · intro hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact (hk trivial).elim

lemma faceMap_injective {m : ℕ} (i : Fin (m + 2)) : Function.Injective (faceMap i) := by
  intro t₁ t₂ h
  ext k
  have hk := congrArg (fun s : Δ (m + 1) => s (i.succAbove k)) h
  simpa only [faceMap_apply_succAbove] using hk

lemma faceMap_comp_faceMap {m : ℕ} {i j : Fin (m + 3)} (hij : i < j) :
    let j' : Fin (m + 2) := j.pred (Fin.ne_zero_of_lt hij)
    let i' : Fin (m + 2) := i.castPred (Fin.ne_last_of_lt hij)
    (faceMap i).comp (faceMap j') = (faceMap j).comp (faceMap i') := by
  intro j' i'
  ext u r
  have hcomp : i.succAbove ∘ j'.succAbove = j.succAbove ∘ i'.succAbove := by
    ext k
    simp only [Function.comp_apply, Fin.succAbove, j', i']
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_pred,
      Fin.coe_castPred] at * <;> omega
  change (stdSimplex.map i.succAbove (stdSimplex.map j'.succAbove u)).1 r =
    (stdSimplex.map j.succAbove (stdSimplex.map i'.succAbove u)).1 r
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, hcomp]

noncomputable def boxEquivCube (m : ℕ) : Box m ≃ₜ (Fin m → unitInterval) where
  toFun x i := ⟨((x i : ℝ) + 1) / 2, by
    have h := (x i).2
    constructor <;> linarith [h.1, h.2]⟩
  invFun u i := ⟨2 * (u i : ℝ) - 1, by
    have h := (u i).2
    constructor <;> linarith [h.1, h.2]⟩
  left_inv x := by ext i; dsimp; ring
  right_inv u := by ext i; dsimp; ring
  continuous_toFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (((continuous_subtype_val.comp (continuous_apply i)).add continuous_const).div_const 2)
  continuous_invFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)

lemma boxEquivCube_mem_boundary {m : ℕ} (x : Box m) :
    boxEquivCube m x ∈ Cube.boundary (Fin m) ↔ ∃ i : Fin m, |(x i : ℝ)| = 1 := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · refine ⟨i, ?_⟩
      have h : ((x i : ℝ) + 1) / 2 = 0 := congrArg Subtype.val hi
      have hx : (x i : ℝ) = -1 := by linarith
      rw [hx]; norm_num
    · refine ⟨i, ?_⟩
      have h : ((x i : ℝ) + 1) / 2 = 1 := congrArg Subtype.val hi
      have hx : (x i : ℝ) = 1 := by linarith
      rw [hx]; norm_num
  · rintro ⟨i, hi⟩
    rcases eq_or_eq_neg_of_abs_eq hi with h | h
    · refine ⟨i, Or.inr (Subtype.ext ?_)⟩
      dsimp [boxEquivCube]; linarith
    · refine ⟨i, Or.inl (Subtype.ext ?_)⟩
      dsimp [boxEquivCube]; linarith

section SimplexCube

variable {m : ℕ}

def toVec (t : Δ m) : Fin m → ℝ :=
  fun i => (m + 1 : ℝ) * t i.castSucc - 1

noncomputable def fromVec (v : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases ((1 - ∑ i : Fin m, v i) / (m + 1 : ℝ)) (fun i => (v i + 1) / (m + 1 : ℝ))

lemma continuous_toVec : Continuous (toVec (m := m)) := by
  refine continuous_pi fun i => ?_
  exact (continuous_const.mul ((continuous_apply i.castSucc).comp continuous_subtype_val)).sub continuous_const

lemma continuous_fromVec : Continuous (fromVec (m := m)) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ ?_ j
  · simp only [fromVec, Fin.lastCases_last]
    exact (continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)).div_const _
  · intro i
    simp only [fromVec, Fin.lastCases_castSucc]
    exact ((continuous_apply i).add continuous_const).div_const _

lemma fromVec_toVec (t : Δ m) : fromVec (toVec t) = (t : Fin (m + 1) → ℝ) := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp only [fromVec, Fin.lastCases_last, toVec]
    have hsum : ∑ i : Fin m, ((m + 1 : ℝ) * t i.castSucc - 1) =
        (m + 1 : ℝ) * (∑ i : Fin m, t i.castSucc) - m := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htot : ∑ k : Fin (m + 1), t k = 1 := t.2.2
    rw [Fin.sum_univ_castSucc] at htot
    rw [hsum]
    field_simp [hm1]
    nlinarith
  · intro i
    simp only [fromVec, Fin.lastCases_castSucc, toVec]
    field_simp [hm1]
    ring

lemma toVec_fromVec (v : Fin m → ℝ) (hv : fromVec v ∈ stdSimplex ℝ (Fin (m + 1))) :
    toVec ⟨fromVec v, hv⟩ = v := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  ext i
  change (m + 1 : ℝ) * fromVec v i.castSucc - 1 = v i
  simp only [fromVec, Fin.lastCases_castSucc]
  field_simp [hm1]
  ring

def pT (hm : 0 < m) (v : Fin m → ℝ) : ℝ :=
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  max (Finset.univ.sup' Finset.univ_nonempty (fun i => -v i)) (∑ i : Fin m, v i)

def pB (hm : 0 < m) (v : Fin m → ℝ) : ℝ :=
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun i => |v i|)

lemma continuous_pT (hm : 0 < m) : Continuous (pT hm) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pT
  refine Continuous.max ?_ (continuous_finsetSum _ fun i _ => continuous_apply i)
  exact continuous_finset_sup' Finset.univ_nonempty fun i _ => (continuous_apply i).neg

lemma continuous_pB (hm : 0 < m) : Continuous (pB hm) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pB
  exact continuous_finset_sup' Finset.univ_nonempty fun i _ => (continuous_apply i).abs

lemma neg_le_pT (hm : 0 < m) (v : Fin m → ℝ) (i : Fin m) : -v i ≤ pT hm v := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pT
  exact le_trans (Finset.le_sup' (fun j => -v j) (Finset.mem_univ i)) (le_max_left _ _)

lemma sum_le_pT (hm : 0 < m) (v : Fin m → ℝ) : ∑ i : Fin m, v i ≤ pT hm v := by
  unfold pT
  exact le_max_right _ _

lemma abs_le_pB (hm : 0 < m) (v : Fin m → ℝ) (i : Fin m) : |v i| ≤ pB hm v := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pB
  exact Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)

lemma pT_nonneg (hm : 0 < m) (v : Fin m → ℝ) : 0 ≤ pT hm v := by
  by_contra h
  push Not at h
  have hv : ∀ i : Fin m, 0 < v i := fun i => by linarith [neg_le_pT hm v i]
  have hsum : 0 < ∑ i : Fin m, v i :=
    Finset.sum_pos (fun i _ => hv i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  linarith [sum_le_pT hm v]

lemma pB_nonneg (hm : 0 < m) (v : Fin m → ℝ) : 0 ≤ pB hm v :=
  le_trans (abs_nonneg _) (abs_le_pB hm v ⟨0, hm⟩)

lemma pT_eq_zero_iff (hm : 0 < m) (v : Fin m → ℝ) : pT hm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hv : ∀ i : Fin m, 0 ≤ v i := fun i => by linarith [neg_le_pT hm v i]
    have hsum : ∑ i : Fin m, v i = 0 :=
      le_antisymm (by linarith [sum_le_pT hm v]) (Finset.sum_nonneg fun i _ => hv i)
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).mp hsum i (Finset.mem_univ i)
  · rintro rfl
    apply le_antisymm _ (pT_nonneg hm 0)
    unfold pT
    rw [max_le_iff]
    constructor
    · rw [Finset.sup'_le_iff]; intro i _; simp
    · simp

lemma pB_eq_zero_iff (hm : 0 < m) (v : Fin m → ℝ) : pB hm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : |v i| ≤ 0 := h ▸ abs_le_pB hm v i
    exact abs_nonpos_iff.mp hi
  · rintro rfl
    apply le_antisymm _ (pB_nonneg hm 0)
    unfold pB
    rw [Finset.sup'_le_iff]; intro i _; simp

lemma pT_smul (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) (v : Fin m → ℝ) :
    pT hm (c • v) = c * pT hm v := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pT
  rw [mul_max_of_nonneg _ _ hc]
  congr 1
  · apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => -v j) (Finset.mem_univ i)) hc
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m)) (fun j => -v j)
      rw [hi]
      have := Finset.le_sup' (fun j : Fin m => -(c • v) j) (Finset.mem_univ i)
      simpa only [Pi.smul_apply, smul_eq_mul, ← mul_neg] using this
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

lemma pB_smul (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) (v : Fin m → ℝ) :
    pB hm (c • v) = c * pB hm v := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pB
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)) hc
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m)) (fun j => |v j|)
    rw [hi]
    have := Finset.le_sup' (fun j : Fin m => |(c • v) j|) (Finset.mem_univ i)
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc] using this

lemma pB_le_mul_pT (hm : 0 < m) (v : Fin m → ℝ) : pB hm v ≤ (m : ℝ) * pT hm v := by
  unfold pB
  rw [Finset.sup'_le_iff]
  intro i _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpt : 0 ≤ pT hm v := pT_nonneg hm v
  rw [abs_le]
  constructor
  · nlinarith [neg_le_pT hm v i]
  · have hsplit : v i = (∑ j : Fin m, v j) + ∑ j ∈ Finset.univ.erase i, (-v j) := by
      rw [Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have herase : ∑ j ∈ Finset.univ.erase i, (-v j) ≤ ((m : ℝ) - 1) * pT hm v := by
      calc ∑ j ∈ Finset.univ.erase i, (-v j)
          ≤ ∑ _j ∈ Finset.univ.erase i, pT hm v := Finset.sum_le_sum fun j _ => neg_le_pT hm v j
        _ = ((Finset.univ.erase i).card : ℝ) * pT hm v := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((m : ℝ) - 1) * pT hm v := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub hm, Nat.cast_one]
    linarith [sum_le_pT hm v]

lemma pT_le_mul_pB (hm : 0 < m) (v : Fin m → ℝ) : pT hm v ≤ (m : ℝ) * pB hm v := by
  unfold pT
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpb : 0 ≤ pB hm v := pB_nonneg hm v
  rw [max_le_iff]
  constructor
  · rw [Finset.sup'_le_iff]
    intro i _
    have hi : -v i ≤ |v i| := neg_le_abs (v i)
    nlinarith [abs_le_pB hm v i]
  · calc ∑ i : Fin m, v i
        ≤ ∑ i : Fin m, |v i| := Finset.sum_le_sum fun i _ => le_abs_self (v i)
      _ ≤ ∑ _i : Fin m, pB hm v := Finset.sum_le_sum fun i _ => abs_le_pB hm v i
      _ = (m : ℝ) * pB hm v := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma pT_toVec_le_one (hm : 0 < m) (t : Δ m) : pT hm (toVec t) ≤ 1 := by
  unfold pT
  rw [max_le_iff]
  constructor
  · rw [Finset.sup'_le_iff]
    intro i _
    simp only [toVec]
    have h0 : 0 ≤ t i.castSucc := t.2.1 _
    have hm0 : (0 : ℝ) ≤ m + 1 := by positivity
    nlinarith
  · simp only [toVec]
    have hsum : ∑ i : Fin m, ((m + 1 : ℝ) * t i.castSucc - 1) =
        (m + 1 : ℝ) * (∑ i : Fin m, t i.castSucc) - m := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htot : ∑ k : Fin (m + 1), t k = 1 := t.2.2
    rw [Fin.sum_univ_castSucc] at htot
    have hlast : 0 ≤ t (Fin.last m) := t.2.1 _
    nlinarith

lemma pT_toVec_eq_one_iff (hm : 0 < m) (t : Δ m) :
    pT hm (toVec t) = 1 ↔ ∃ j : Fin (m + 1), t j = 0 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hsum : ∑ i : Fin m, toVec t i = 1 - (m + 1 : ℝ) * t (Fin.last m) := by
    simp only [toVec]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htot : ∑ k : Fin (m + 1), t k = 1 := t.2.2
    rw [Fin.sum_univ_castSucc] at htot
    nlinarith
  constructor
  · intro h
    unfold pT at h
    rcases max_choice (Finset.univ.sup' Finset.univ_nonempty (fun i => -toVec t i))
      (∑ i : Fin m, toVec t i) with hmax | hmax
    · rw [hmax] at h
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m)) (fun j => -toVec t j)
      rw [hi] at h
      refine ⟨i.castSucc, ?_⟩
      simp only [toVec] at h
      nlinarith
    · rw [hmax, hsum] at h
      refine ⟨Fin.last m, ?_⟩
      nlinarith
  · rintro ⟨j, hj⟩
    apply le_antisymm (pT_toVec_le_one hm t)
    refine Fin.lastCases ?_ ?_ j hj
    · intro hlast
      have := sum_le_pT hm (toVec t)
      rw [hsum, hlast, mul_zero, sub_zero] at this
      exact this
    · intro i hi
      have := neg_le_pT hm (toVec t) i
      simp only [toVec, hi, mul_zero, zero_sub, neg_neg] at this
      exact this

lemma fromVec_mem_stdSimplex (hm : 0 < m) {v : Fin m → ℝ} (hv : pT hm v ≤ 1) :
    fromVec v ∈ stdSimplex ℝ (Fin (m + 1)) := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  refine ⟨fun j => ?_, ?_⟩
  · refine Fin.lastCases ?_ ?_ j
    · simp only [fromVec, Fin.lastCases_last]
      exact div_nonneg (by linarith [sum_le_pT hm v]) (le_of_lt hm1)
    · intro i
      simp only [fromVec, Fin.lastCases_castSucc]
      exact div_nonneg (by linarith [neg_le_pT hm v i]) (le_of_lt hm1)
  · rw [Fin.sum_univ_castSucc]
    simp only [fromVec, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [ne_of_gt hm1]
    ring

noncomputable def vecToBoxVec (hm : 0 < m) (v : Fin m → ℝ) : Fin m → ℝ :=
  if pB hm v = 0 then 0 else (pT hm v / pB hm v) • v

noncomputable def boxVecToVec (hm : 0 < m) (w : Fin m → ℝ) : Fin m → ℝ :=
  if pT hm w = 0 then 0 else (pB hm w / pT hm w) • w

lemma pB_vecToBoxVec (hm : 0 < m) (v : Fin m → ℝ) : pB hm (vecToBoxVec hm v) = pT hm v := by
  unfold vecToBoxVec
  split_ifs with h
  · have hv : v = 0 := (pB_eq_zero_iff hm v).mp h
    subst hv
    rw [(pB_eq_zero_iff hm 0).mpr rfl, (pT_eq_zero_iff hm 0).mpr rfl]
  · have hpb : 0 < pB hm v := lt_of_le_of_ne (pB_nonneg hm v) (Ne.symm h)
    rw [pB_smul hm (div_nonneg (pT_nonneg hm v) (le_of_lt hpb)), div_mul_cancel₀ _ h]

lemma pT_boxVecToVec (hm : 0 < m) (w : Fin m → ℝ) : pT hm (boxVecToVec hm w) = pB hm w := by
  unfold boxVecToVec
  split_ifs with h
  · have hw : w = 0 := (pT_eq_zero_iff hm w).mp h
    subst hw
    rw [(pB_eq_zero_iff hm 0).mpr rfl, (pT_eq_zero_iff hm 0).mpr rfl]
  · have hpt : 0 < pT hm w := lt_of_le_of_ne (pT_nonneg hm w) (Ne.symm h)
    rw [pT_smul hm (div_nonneg (pB_nonneg hm w) (le_of_lt hpt)), div_mul_cancel₀ _ h]

lemma boxVecToVec_vecToBoxVec (hm : 0 < m) (v : Fin m → ℝ) :
    boxVecToVec hm (vecToBoxVec hm v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [vecToBoxVec, boxVecToVec, (pB_eq_zero_iff hm 0).mpr rfl, (pT_eq_zero_iff hm 0).mpr rfl]
  · have hpb : pB hm v ≠ 0 := mt (pB_eq_zero_iff hm v).mp hv
    have hpt : pT hm v ≠ 0 := mt (pT_eq_zero_iff hm v).mp hv
    have hpb_pos : 0 < pB hm v := lt_of_le_of_ne (pB_nonneg hm v) (Ne.symm hpb)
    have hpt_pos : 0 < pT hm v := lt_of_le_of_ne (pT_nonneg hm v) (Ne.symm hpt)
    have h1 : vecToBoxVec hm v = (pT hm v / pB hm v) • v := if_neg hpb
    have h2 : pT hm (vecToBoxVec hm v) ≠ 0 := by
      rw [h1, pT_smul hm (div_nonneg (le_of_lt hpt_pos) (le_of_lt hpb_pos))]
      positivity
    rw [boxVecToVec, if_neg h2, pB_vecToBoxVec, h1,
      pT_smul hm (div_nonneg (le_of_lt hpt_pos) (le_of_lt hpb_pos)), smul_smul]
    have hc : pT hm v / (pT hm v / pB hm v * pT hm v) * (pT hm v / pB hm v) = 1 := by
      field_simp [hpb, hpt]
    rw [hc, one_smul]

lemma vecToBoxVec_boxVecToVec (hm : 0 < m) (w : Fin m → ℝ) :
    vecToBoxVec hm (boxVecToVec hm w) = w := by
  by_cases hw : w = 0
  · subst hw; simp [vecToBoxVec, boxVecToVec, (pB_eq_zero_iff hm 0).mpr rfl, (pT_eq_zero_iff hm 0).mpr rfl]
  · have hpb : pB hm w ≠ 0 := mt (pB_eq_zero_iff hm w).mp hw
    have hpt : pT hm w ≠ 0 := mt (pT_eq_zero_iff hm w).mp hw
    have hpb_pos : 0 < pB hm w := lt_of_le_of_ne (pB_nonneg hm w) (Ne.symm hpb)
    have hpt_pos : 0 < pT hm w := lt_of_le_of_ne (pT_nonneg hm w) (Ne.symm hpt)
    have h1 : boxVecToVec hm w = (pB hm w / pT hm w) • w := if_neg hpt
    have h2 : pB hm (boxVecToVec hm w) ≠ 0 := by
      rw [h1, pB_smul hm (div_nonneg (le_of_lt hpb_pos) (le_of_lt hpt_pos))]
      positivity
    rw [vecToBoxVec, if_neg h2, pT_boxVecToVec, h1,
      pB_smul hm (div_nonneg (le_of_lt hpb_pos) (le_of_lt hpt_pos)), smul_smul]
    have hc : pB hm w / (pB hm w / pT hm w * pB hm w) * (pB hm w / pT hm w) = 1 := by
      field_simp [hpb, hpt]
    rw [hc, one_smul]

lemma dist_zero_eq_pB (hm : 0 < m) (v : Fin m → ℝ) : dist v 0 = pB hm v := by
  apply le_antisymm
  · rw [dist_pi_le_iff (pB_nonneg hm v)]
    intro i
    rw [Pi.zero_apply, Real.dist_0_eq_abs]
    exact abs_le_pB hm v i
  · unfold pB
    rw [Finset.sup'_le_iff]
    intro i _
    rw [← Real.dist_0_eq_abs]
    exact dist_le_pi_dist v 0 i

lemma continuous_vecToBoxVec (hm : 0 < m) : Continuous (vecToBoxVec hm) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : pB hm v = 0
  · have hv0 : v = 0 := (pB_eq_zero_iff hm v).mp hv
    subst hv0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (m : ℝ), by positivity, fun u hu => ?_⟩
    have h0 : vecToBoxVec hm 0 = 0 := by simp [vecToBoxVec, (pB_eq_zero_iff hm 0).mpr rfl]
    rw [h0, dist_zero_eq_pB hm, pB_vecToBoxVec hm]
    calc pT hm u ≤ (m : ℝ) * pB hm u := pT_le_mul_pB hm u
      _ = (m : ℝ) * dist u 0 := by rw [dist_zero_eq_pB hm]
      _ < (m : ℝ) * (ε / (m : ℝ)) := by
          have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
          exact mul_lt_mul_of_pos_left hu hmpos
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · have hcont : ContinuousAt (fun u => (pT hm u / pB hm u) • u) v :=
      ((continuous_pT hm).continuousAt.div (continuous_pB hm).continuousAt hv).smul continuousAt_id
    refine hcont.congr ?_
    have hopen : IsOpen ((pB hm) ⁻¹' {0}ᶜ) :=
      isOpen_ne.preimage (continuous_pB hm)
    filter_upwards [hopen.mem_nhds hv] with u hu
    have hu' : pB hm u ≠ 0 := hu
    dsimp only [vecToBoxVec]
    rw [if_neg hu']

lemma continuous_boxVecToVec (hm : 0 < m) : Continuous (boxVecToVec hm) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : pT hm w = 0
  · have hw0 : w = 0 := (pT_eq_zero_iff hm w).mp hw
    subst hw0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (m : ℝ), by positivity, fun u hu => ?_⟩
    have h0 : boxVecToVec hm 0 = 0 := by simp [boxVecToVec, (pT_eq_zero_iff hm 0).mpr rfl]
    rw [h0, dist_zero_eq_pB hm]
    calc pB hm (boxVecToVec hm u)
        ≤ (m : ℝ) * pT hm (boxVecToVec hm u) := pB_le_mul_pT hm _
      _ = (m : ℝ) * pB hm u := by rw [pT_boxVecToVec hm]
      _ = (m : ℝ) * dist u 0 := by rw [dist_zero_eq_pB hm]
      _ < (m : ℝ) * (ε / (m : ℝ)) := by
          have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
          exact mul_lt_mul_of_pos_left hu hmpos
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · have hcont : ContinuousAt (fun u => (pB hm u / pT hm u) • u) w :=
      ((continuous_pB hm).continuousAt.div (continuous_pT hm).continuousAt hw).smul continuousAt_id
    refine hcont.congr ?_
    have hopen : IsOpen ((pT hm) ⁻¹' {0}ᶜ) :=
      isOpen_ne.preimage (continuous_pT hm)
    filter_upwards [hopen.mem_nhds hw] with u hu
    have hu' : pT hm u ≠ 0 := hu
    dsimp only [boxVecToVec]
    rw [if_neg hu']

noncomputable def simplexEquivBox (hm : 0 < m) : Δ m ≃ₜ Box m where
  toFun t i := ⟨vecToBoxVec hm (toVec t) i, by
    rw [Set.mem_Icc, ← abs_le]
    calc |vecToBoxVec hm (toVec t) i|
        ≤ pB hm (vecToBoxVec hm (toVec t)) := abs_le_pB hm _ i
      _ = pT hm (toVec t) := pB_vecToBoxVec hm _
      _ ≤ 1 := pT_toVec_le_one hm t⟩
  invFun w := ⟨fromVec (boxVecToVec hm (fun i => (w i : ℝ))),
    fromVec_mem_stdSimplex hm (by
      rw [pT_boxVecToVec hm]
      unfold pB
      rw [Finset.sup'_le_iff]
      intro i _
      exact abs_le.mpr (w i).2)⟩
  left_inv t := by
    ext j
    change fromVec (boxVecToVec hm (vecToBoxVec hm (toVec t))) j = t j
    rw [boxVecToVec_vecToBoxVec hm, fromVec_toVec]
  right_inv w := by
    ext i
    change vecToBoxVec hm (toVec ⟨fromVec (boxVecToVec hm (fun j => (w j : ℝ))), _⟩) i = (w i : ℝ)
    rw [toVec_fromVec, vecToBoxVec_boxVecToVec hm]
  continuous_toFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (continuous_apply i).comp ((continuous_vecToBoxVec hm).comp continuous_toVec)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_fromVec.comp ((continuous_boxVecToVec hm).comp ?_)
    exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

lemma simplexEquivBox_boundary_iff (hm : 0 < m) (t : Δ m) :
    (∃ i : Fin m, |(simplexEquivBox hm t i : ℝ)| = 1) ↔ ∃ j : Fin (m + 1), t j = 0 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← pT_toVec_eq_one_iff hm t, ← pB_vecToBoxVec hm (toVec t)]
  change (∃ i : Fin m, |vecToBoxVec hm (toVec t) i| = 1) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    apply le_antisymm
    · rw [pB_vecToBoxVec hm]; exact pT_toVec_le_one hm t
    · rw [← hi]; exact abs_le_pB hm _ i
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m))
      (fun j => |vecToBoxVec hm (toVec t) j|)
    exact ⟨i, by rw [← hi]; exact h⟩

noncomputable def simplexEquivCube (hm : 0 < m) : Δ m ≃ₜ (Fin m → unitInterval) :=
  (simplexEquivBox hm).trans (boxEquivCube m)

lemma simplexEquivCube_boundary_iff (hm : 0 < m) (t : Δ m) :
    simplexEquivCube hm t ∈ Cube.boundary (Fin m) ↔ ∃ j : Fin (m + 1), t j = 0 := by
  rw [simplexEquivCube, Homeomorph.trans_apply, boxEquivCube_mem_boundary,
    simplexEquivBox_boundary_iff hm]

end SimplexCube

-- Section 2: Eilenberg Deformation and Retraction

section EilenbergDef

lemma continuous_of_closed_cover {Y Z I : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Fintype I] {A : I → Set Y} (hclosed : ∀ i, IsClosed (A i))
    (hcover : ⋃ i, A i = Set.univ) {f : Y → Z} (hf : ∀ i, ContinuousOn f (A i)) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro U hU
  have heq : f ⁻¹' U = ⋃ i, (A i ∩ f ⁻¹' U) := by
    rw [← Set.iUnion_inter, hcover, Set.univ_inter]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i => (hf i).preimage_isClosed_of_isClosed (hclosed i) hU

def inSkel (n : ℕ) {q : ℕ} (t : Δ q) : Prop :=
  (Finset.univ.filter (fun j : Fin (q + 1) => t j ≠ 0)).card ≤ n

lemma inSkel_of_lt {n q : ℕ} (hq : q < n) (t : Δ q) : inSkel n t := by
  unfold inSkel
  calc (Finset.univ.filter (fun j : Fin (q + 1) => t j ≠ 0)).card
      ≤ (Finset.univ : Finset (Fin (q + 1))).card := Finset.card_filter_le _ _
    _ = q + 1 := by simp
    _ ≤ n := hq

lemma exists_zero_of_inSkel {n q : ℕ} (hq : n ≤ q) {t : Δ q} (ht : inSkel n t) :
    ∃ j : Fin (q + 1), t j = 0 := by
  by_contra h
  push Not at h
  have hfilt : Finset.univ.filter (fun j : Fin (q + 1) => t j ≠ 0) = Finset.univ := by
    ext j; simp [h j]
  unfold inSkel at ht
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at ht
  omega

lemma inSkel_iff_bd {n : ℕ} (t : Δ n) : inSkel n t ↔ ∃ j : Fin (n + 1), t j = 0 := by
  constructor
  · exact exists_zero_of_inSkel le_rfl
  · rintro ⟨j, hj⟩
    unfold inSkel
    have hsub : Finset.univ.filter (fun i : Fin (n + 1) => t i ≠ 0) ⊆ Finset.univ.erase j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj), Finset.mem_univ i⟩
    calc (Finset.univ.filter (fun i : Fin (n + 1) => t i ≠ 0)).card
        ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
      _ = n := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega

lemma inSkel_faceMap (n : ℕ) {q : ℕ} (i : Fin (q + 2)) (t : Δ q) :
    inSkel n (faceMap i t) ↔ inSkel n t := by
  unfold inSkel
  have heq : Finset.univ.filter (fun j : Fin (q + 2) => faceMap i t j ≠ 0) =
      (Finset.univ.filter (fun k : Fin (q + 1) => t k ≠ 0)).map
        ⟨i.succAbove, Fin.succAbove_right_injective⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      have hji : j ≠ i := fun h => hj (h ▸ faceMap_apply_self i t)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      exact ⟨k, by simpa only [faceMap_apply_succAbove] using hj, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      simpa only [faceMap_apply_succAbove] using hk
  rw [heq, Finset.card_map]

abbrev Cup (m : ℕ) :=
  {p : Δ m × unitInterval // p.2 = 0 ∨ ∃ i : Fin (m + 1), p.1 i = 0}

abbrev BoxCup (m : ℕ) :=
  {p : Box m × unitInterval // p.2 = 0 ∨ ∃ i : Fin m, |(p.1 i : ℝ)| = 1}

noncomputable def unface {q : ℕ} (i : Fin (q + 2)) (t : Δ (q + 1)) (ht : t i = 0) : Δ q :=
  ⟨fun k => t (i.succAbove k), fun k => t.2.1 _, by
    have hsum : ∑ j : Fin (q + 2), t j = 1 := t.2.2
    rw [Fin.sum_univ_succAbove (fun j => t j) i, ht, zero_add] at hsum
    exact hsum⟩

lemma faceMap_unface {q : ℕ} (i : Fin (q + 2)) (t : Δ (q + 1)) (ht : t i = 0) :
    faceMap i (unface i t ht) = t := by
  ext j
  by_cases hji : j = i
  · subst hji; rw [faceMap_apply_self, ht]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    exact faceMap_apply_succAbove i _ k

noncomputable def glueCup {X : Type*} [TopologicalSpace X] {q : ℕ}
    (σ : C(Δ (q + 1), X))
    (f : Fin (q + 2) → C(Δ q × unitInterval, X))
    (h0 : ∀ i u, f i (u, 0) = σ (faceMap i u))
    (hface : ∀ i j u v s, faceMap i u = faceMap j v → f i (u, s) = f j (v, s)) :
    C(Cup (q + 1), X) := by
  classical
  let g : Cup (q + 1) → X := fun p =>
    if h : p.1.2 = 0 then σ p.1.1
    else
      let hex : ∃ i : Fin (q + 2), p.1.1 i = 0 := p.2.resolve_left h
      let i := Classical.choose hex
      f i (unface i p.1.1 (Classical.choose_spec hex), p.1.2)
  have hg_zero : ∀ (p : Cup (q + 1)), p.1.2 = 0 → g p = σ p.1.1 := fun p hp => dif_pos hp
  have hg_face : ∀ (p : Cup (q + 1)) (i : Fin (q + 2)) (u : Δ q),
      p.1.1 = faceMap i u → g p = f i (u, p.1.2) := by
    intro p i u hu
    by_cases hs : p.1.2 = 0
    · rw [hg_zero p hs, hs, hu, h0]
    · simp only [g, dif_neg hs]
      refine hface _ i _ u p.1.2 ?_
      rw [faceMap_unface, hu]
  refine ⟨g, ?_⟩
  let A : Option (Fin (q + 2)) → Set (Cup (q + 1)) := fun o =>
    match o with
    | none => {p | p.1.2 = 0}
    | some i => {p | p.1.1 i = 0}
  refine continuous_of_closed_cover (A := A) ?_ ?_ ?_
  · rintro (_ | i)
    · exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    · exact isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))) continuous_const
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases p.2 with h | ⟨i, hi⟩
    · exact ⟨none, h⟩
    · exact ⟨some i, hi⟩
  · rintro (_ | i)
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (A none).domRestrict g = fun p => σ p.1.1.1 := by
        ext p; exact hg_zero p.1 p.2
      rw [heq]
      exact σ.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (A (some i)).domRestrict g = fun p => f i (unface i p.1.1.1 p.2, p.1.1.2) := by
        ext p
        exact hg_face p.1 i (unface i p.1.1.1 p.2) (faceMap_unface i p.1.1.1 p.2).symm
      rw [heq]
      refine (f i).continuous.comp (Continuous.prodMk ?_ ?_)
      · refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
        exact (continuous_apply (i.succAbove k)).comp (continuous_subtype_val.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
      · exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

lemma glueCup_zero {X : Type*} [TopologicalSpace X] {q : ℕ}
    (σ : C(Δ (q + 1), X)) (f : Fin (q + 2) → C(Δ q × unitInterval, X))
    (h0 : ∀ i u, f i (u, 0) = σ (faceMap i u))
    (hface : ∀ i j u v s, faceMap i u = faceMap j v → f i (u, s) = f j (v, s))
    (p : Cup (q + 1)) (hp : p.1.2 = 0) :
    glueCup σ f h0 hface p = σ p.1.1 := by
  classical
  simp [glueCup, hp]

lemma glueCup_face {X : Type*} [TopologicalSpace X] {q : ℕ}
    (σ : C(Δ (q + 1), X)) (f : Fin (q + 2) → C(Δ q × unitInterval, X))
    (h0 : ∀ i u, f i (u, 0) = σ (faceMap i u))
    (hface : ∀ i j u v s, faceMap i u = faceMap j v → f i (u, s) = f j (v, s))
    (p : Cup (q + 1)) (i : Fin (q + 2)) (u : Δ q) (hu : p.1.1 = faceMap i u) :
    glueCup σ f h0 hface p = f i (u, p.1.2) := by
  classical
  by_cases hs : p.1.2 = 0
  · rw [glueCup_zero σ f h0 hface p hs, hs, hu, h0]
  · simp only [glueCup, ContinuousMap.coe_mk, dif_neg hs]
    exact hface _ i _ u p.1.2 (by rw [faceMap_unface, hu])

noncomputable def cupMu {m : ℕ} (p : Δ m × unitInterval) : ℝ :=
  max ((2 - (p.2 : ℝ)) / 2)
    (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1 j))

lemma continuous_cupMu {m : ℕ} : Continuous (cupMu (m := m)) := by
  unfold cupMu
  refine Continuous.max ?_ ?_
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div_const 2
  · refine continuous_finset_sup' Finset.univ_nonempty fun j _ => ?_
    exact continuous_const.sub (continuous_const.mul ((continuous_apply j).comp
      (continuous_subtype_val.comp continuous_fst)))

lemma half_le_cupMu {m : ℕ} (p : Δ m × unitInterval) : (1 / 2 : ℝ) ≤ cupMu p := by
  have hs : (p.2 : ℝ) ≤ 1 := p.2.2.2
  exact le_trans (by linarith) (le_max_left _ _)

lemma cupMu_le_one {m : ℕ} (p : Δ m × unitInterval) : cupMu p ≤ 1 := by
  unfold cupMu
  rw [max_le_iff]
  constructor
  · linarith [p.2.2.1]
  · rw [Finset.sup'_le_iff]
    intro j _
    have hj : 0 ≤ p.1 j := p.1.2.1 j
    have hm : (0 : ℝ) ≤ m + 1 := by positivity
    nlinarith

lemma cupMu_eq_one_of_mem {m : ℕ} (p : Cup m) : cupMu p.1 = 1 := by
  apply le_antisymm (cupMu_le_one p.1)
  rcases p.2 with hs | ⟨j, hj⟩
  · have hval : (p.1.2 : ℝ) = 0 := congrArg Subtype.val hs
    calc (1 : ℝ) = (2 - (p.1.2 : ℝ)) / 2 := by rw [hval]; ring
      _ ≤ cupMu p.1 := le_max_left _ _
  · calc (1 : ℝ) = 1 - (m + 1 : ℝ) * p.1.1 j := by rw [hj]; ring
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1.1 k) :=
          Finset.le_sup' (fun k : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1.1 k) (Finset.mem_univ j)
      _ ≤ cupMu p.1 := le_max_right _ _

noncomputable def cupRetract (m : ℕ) : C(Δ m × unitInterval, Cup m) := by
  let b : ℝ := 1 / (m + 1 : ℝ)
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  let tp : Δ m × unitInterval → Δ m := fun p =>
    ⟨fun j => b + (p.1 j - b) / cupMu p,
      fun j => by
        have hmu_pos : 0 < cupMu p := lt_of_lt_of_le (by norm_num) (half_le_cupMu p)
        have hle : 1 - (m + 1 : ℝ) * p.1 j ≤ cupMu p :=
          le_trans (Finset.le_sup' (fun k : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1 k)
            (Finset.mem_univ j)) (le_max_right _ _)
        have hcalc : b + (p.1 j - b) / cupMu p =
            (cupMu p - (1 - (m + 1 : ℝ) * p.1 j)) / ((m + 1 : ℝ) * cupMu p) := by
          dsimp [b]; field_simp [ne_of_gt hm_pos, ne_of_gt hmu_pos]; ring
        dsimp only
        rw [hcalc]
        exact div_nonneg (by linarith) (by positivity),
      by
        have hsum : ∑ j : Fin (m + 1), (b + (p.1 j - b) / cupMu p) =
            (∑ _j : Fin (m + 1), b) +
            ((∑ j : Fin (m + 1), p.1 j) - ∑ _j : Fin (m + 1), b) / cupMu p := by
          rw [Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
        have hsb : ∑ _j : Fin (m + 1), b = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          dsimp [b]; field_simp [ne_of_gt hm_pos]
        have htot : ∑ j : Fin (m + 1), p.1 j = 1 := p.1.2.2
        rw [hsum, hsb, htot, sub_self, zero_div, add_zero]⟩
  let sp : Δ m × unitInterval → unitInterval := fun p =>
    ⟨2 - (2 - (p.2 : ℝ)) / cupMu p, by
      have hmu_pos : 0 < cupMu p := lt_of_lt_of_le (by norm_num) (half_le_cupMu p)
      have hmu_le : cupMu p ≤ 1 := cupMu_le_one p
      have hle : (2 - (p.2 : ℝ)) / 2 ≤ cupMu p := le_max_left _ _
      constructor
      · have h1 : (2 - (p.2 : ℝ)) / cupMu p ≤ 2 := by
          rw [div_le_iff₀ hmu_pos]; linarith
        linarith
      · have h2 : 2 - (p.2 : ℝ) ≤ (2 - (p.2 : ℝ)) / cupMu p := by
          rw [le_div_iff₀ hmu_pos]
          have hpos : 0 ≤ 2 - (p.2 : ℝ) := by linarith [p.2.2.2]
          nlinarith
        linarith [p.2.2.2]⟩
  have hmem : ∀ p : Δ m × unitInterval, (sp p = 0 ∨ ∃ j : Fin (m + 1), tp p j = 0) := by
    intro p
    have hmu_pos : 0 < cupMu p := lt_of_lt_of_le (by norm_num) (half_le_cupMu p)
    rcases max_choice ((2 - (p.2 : ℝ)) / 2)
      (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1 j)) with
      hmax | hmax
    · left
      apply Subtype.ext
      change 2 - (2 - (p.2 : ℝ)) / cupMu p = 0
      have hmu_eq : cupMu p = (2 - (p.2 : ℝ)) / 2 := hmax
      rw [hmu_eq]
      have h2s : 2 - (p.2 : ℝ) ≠ 0 := by linarith [p.2.2.2]
      field_simp [h2s]; ring
    · right
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (m + 1)))
        (fun k : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1 k)
      refine ⟨j, ?_⟩
      change b + (p.1 j - b) / cupMu p = 0
      have hmu_eq : cupMu p = 1 - (m + 1 : ℝ) * p.1 j := hmax.trans hj
      rw [hmu_eq]
      have hden : 1 - (m + 1 : ℝ) * p.1 j ≠ 0 := hmu_eq ▸ ne_of_gt hmu_pos
      dsimp [b]
      field_simp [ne_of_gt hm_pos, hden]; ring
  refine ⟨fun p => ⟨(tp p, sp p), hmem p⟩, Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _⟩
  · refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    have hne : ∀ p : Δ m × unitInterval, cupMu p ≠ 0 :=
      fun p => ne_of_gt (lt_of_lt_of_le (by norm_num) (half_le_cupMu p))
    exact continuous_const.add
      ((((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const).div continuous_cupMu hne)
  · refine Continuous.subtype_mk ?_ _
    have hne : ∀ p : Δ m × unitInterval, cupMu p ≠ 0 :=
      fun p => ne_of_gt (lt_of_lt_of_le (by norm_num) (half_le_cupMu p))
    exact continuous_const.sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div continuous_cupMu hne)

lemma cupRetract_eq_self {m : ℕ} (p : Cup m) : cupRetract m p.1 = p := by
  have hmu : cupMu p.1 = 1 := cupMu_eq_one_of_mem p
  apply Subtype.ext
  apply Prod.ext
  · ext j
    change 1 / (m + 1 : ℝ) + (p.1.1 j - 1 / (m + 1 : ℝ)) / cupMu p.1 = p.1.1 j
    rw [hmu, div_one]; ring
  · apply Subtype.ext
    change 2 - (2 - (p.1.2 : ℝ)) / cupMu p.1 = (p.1.2 : ℝ)
    rw [hmu, div_one]; ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma extend_cup_of_subsingleton {X : Type*} [TopologicalSpace X] {x₀ : X} {m : ℕ} (hm : 0 < m)
    (hpi : Subsingleton (HomotopyGroup.Pi m X x₀))
    (g_cup : C(Cup m, X))
    (htop : ∀ (t : Δ m) (ht : ∃ i : Fin (m + 1), t i = 0),
      g_cup ⟨(t, 1), Or.inr ht⟩ = x₀) :
    ∃ H : C(Δ m × unitInterval, X),
      (∀ p : Cup m, H p.1 = g_cup p) ∧ (∀ t : Δ m, H (t, 1) = x₀) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let e := simplexEquivBox hm
  let toCupMem : ∀ p : BoxCup m, p.1.2 = 0 ∨ ∃ i : Fin (m + 1), e.symm p.1.1 i = 0 := fun p => by
    rcases p.2 with hs | hbd
    · exact Or.inl hs
    · right
      rw [← simplexEquivBox_boundary_iff hm (e.symm p.1.1)]
      simpa [e] using hbd
  let toCup : C(BoxCup m, Cup m) :=
    ⟨fun p => ⟨(e.symm p.1.1, p.1.2), toCupMem p⟩,
      Continuous.subtype_mk (Continuous.prodMk
        (e.continuous_invFun.comp (continuous_fst.comp continuous_subtype_val))
        (continuous_snd.comp continuous_subtype_val)) toCupMem⟩
  let g_box : C(BoxCup m, X) := g_cup.comp toCup
  have hg_top : ∀ (y : Box m) (hy : ∃ i : Fin m, |(y i : ℝ)| = 1),
      g_box ⟨(y, 1), Or.inr hy⟩ = x₀ := by
    intro y hy
    change g_cup ⟨(e.symm y, 1), _⟩ = x₀
    exact htop (e.symm y) ((simplexEquivBox_boundary_iff hm (e.symm y)).mp (by simpa [e] using hy))
  let rBox (x : Box m) : ℝ := pB hm (fun i => (x i : ℝ))
  have hrBox_cont : Continuous rBox :=
    (continuous_pB hm).comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  have hrBox_le_one : ∀ x, rBox x ≤ 1 := fun x => by
    unfold rBox pB
    rw [Finset.sup'_le_iff]
    intro i _; exact abs_le.mpr (x i).2
  let phiY (x : Box m) : Box m := fun i =>
    ⟨(x i : ℝ) / max (1 / 2) (rBox x), by
      have hmax_pos : 0 < max (1 / 2 : ℝ) (rBox x) :=
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hmax_pos, div_le_one hmax_pos]
      exact le_trans (abs_le_pB hm (fun j => (x j : ℝ)) i) (le_max_right _ _)⟩
  let phiS (x : Box m) : unitInterval :=
    ⟨max 0 (2 * rBox x - 1), le_max_left _ _, max_le zero_le_one (by linarith [hrBox_le_one x])⟩
  let phiMem : ∀ x : Box m, phiS x = 0 ∨ ∃ i : Fin m, |(phiY x i : ℝ)| = 1 := fun x => by
    by_cases hr : rBox x ≤ 1 / 2
    · left; apply Subtype.ext; dsimp [phiS]; exact max_eq_left (by linarith)
    · push Not at hr
      right
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m))
        (fun j => |(x j : ℝ)|)
      refine ⟨i, ?_⟩
      have hrx : rBox x = |(x i : ℝ)| := hi
      have hmax : max (1 / 2) (rBox x) = rBox x := max_eq_right (le_of_lt hr)
      dsimp [phiY]
      rw [hmax, abs_div, abs_of_pos (lt_trans (by norm_num) hr), ← hrx,
        div_self (ne_of_gt (lt_trans (by norm_num) hr))]
  let phi : C(Box m, BoxCup m) :=
    ⟨fun x => ⟨(phiY x, phiS x), phiMem x⟩,
      Continuous.subtype_mk (Continuous.prodMk
        (continuous_pi fun i => Continuous.subtype_mk
          ((continuous_subtype_val.comp (continuous_apply i)).div
            (continuous_const.max hrBox_cont)
            (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))) _)
        (Continuous.subtype_mk (continuous_const.max ((continuous_const.mul hrBox_cont).sub continuous_const)) _))
        phiMem⟩
  let loopMap : C(Fin m → unitInterval, X) :=
    g_box.comp (phi.comp ⟨(boxEquivCube m).symm, (boxEquivCube m).continuous_invFun⟩)
  have hloop_bd : ∀ u ∈ Cube.boundary (Fin m), loopMap u = x₀ := by
    intro u hu
    let x : Box m := (boxEquivCube m).symm u
    have hx : ∃ i : Fin m, |(x i : ℝ)| = 1 := by
      rw [← boxEquivCube_mem_boundary]
      simpa [x] using hu
    have hr1 : rBox x = 1 := by
      apply le_antisymm (hrBox_le_one x)
      obtain ⟨i, hi⟩ := hx
      rw [← hi]; exact abs_le_pB hm (fun j => (x j : ℝ)) i
    have hphi : phi x = ⟨(x, 1), Or.inr hx⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · ext i
        change (x i : ℝ) / max (1 / 2) (rBox x) = (x i : ℝ)
        rw [hr1, max_eq_right (by norm_num), div_one]
      · apply Subtype.ext
        change max 0 (2 * rBox x - 1) = 1
        rw [hr1]; norm_num
    change g_box (phi x) = x₀
    rw [hphi]
    exact hg_top x hx
  let gl : GenLoop (Fin m) X x₀ := ⟨loopMap, hloop_bd⟩
  have hhom : GenLoop.Homotopic gl GenLoop.const :=
    Quotient.exact (hpi.elim ⟦gl⟧ ⟦GenLoop.const⟧)
  obtain ⟨K⟩ := hhom
  let cVal (p : Box m × unitInterval) : ℝ :=
    1 / 2 + (p.2 : ℝ) * (1 / 2 + 2 * (1 - rBox p.1))
  have hcVal_cont : Continuous cVal :=
    continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.add (continuous_const.mul (continuous_const.sub (hrBox_cont.comp continuous_fst)))))
  have hcVal_nonneg : ∀ p, 0 ≤ cVal p := fun p => by
    unfold cVal
    have h1 : 0 ≤ (p.2 : ℝ) := p.2.2.1
    have h2 : 0 ≤ 1 - rBox p.1 := by linarith [hrBox_le_one p.1]
    nlinarith
  let yMap : C(Box m × unitInterval, Box m) :=
    ⟨fun p i => ⟨(cVal p / max 1 (rBox p.1 * cVal p)) * (p.1 i : ℝ), by
      have hden : 0 < max 1 (rBox p.1 * cVal p) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_div, abs_of_nonneg (hcVal_nonneg p),
        abs_of_pos hden, div_mul_eq_mul_div, div_le_one hden]
      have h1 : cVal p * |(p.1 i : ℝ)| ≤ rBox p.1 * cVal p := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_le_pB hm (fun j => (p.1 j : ℝ)) i) (hcVal_nonneg p)
      exact le_trans h1 (le_max_right _ _)⟩,
      continuous_pi fun i => Continuous.subtype_mk
        ((hcVal_cont.div (continuous_const.max ((hrBox_cont.comp continuous_fst).mul hcVal_cont))
          (fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))) _⟩
  let bMap : C(Box m × unitInterval, unitInterval) :=
    ⟨fun p => ⟨min 1 ((p.2 : ℝ) * 2 * (1 - rBox p.1)),
      le_min zero_le_one (by
        have h1 : 0 ≤ (p.2 : ℝ) := p.2.2.1
        have h2 : 0 ≤ 1 - rBox p.1 := by linarith [hrBox_le_one p.1]
        nlinarith),
      min_le_left _ _⟩,
      Continuous.subtype_mk
        (continuous_const.min (((continuous_subtype_val.comp continuous_snd).mul continuous_const).mul
          (continuous_const.sub (hrBox_cont.comp continuous_fst)))) _⟩
  let boxToCubeMap : C(Box m, Fin m → unitInterval) :=
    ⟨boxEquivCube m, (boxEquivCube m).continuous_toFun⟩
  let eMap : C(Δ m, Box m) := ⟨e, e.continuous_toFun⟩
  let H_box : C(Box m × unitInterval, X) :=
    K.toContinuousMap.comp (ContinuousMap.prodMk bMap (boxToCubeMap.comp yMap))
  refine ⟨H_box.comp (ContinuousMap.prodMk (eMap.comp ContinuousMap.fst) ContinuousMap.snd),
    ?_, ?_⟩
  · intro p
    let y : Box m := e p.1.1
    let s : unitInterval := p.1.2
    have hy_mem : s = 0 ∨ ∃ i : Fin m, |(y i : ℝ)| = 1 := by
      rcases p.2 with hs | hbd
      · exact Or.inl hs
      · right; exact (simplexEquivBox_boundary_iff hm p.1.1).mpr hbd
    have hb0 : bMap (y, s) = 0 := by
      apply Subtype.ext
      change min 1 ((s : ℝ) * 2 * (1 - rBox y)) = 0
      rcases hy_mem with hs | hbd
      · have hs0 : (s : ℝ) = 0 := congrArg Subtype.val hs
        rw [hs0]; norm_num
      · have hr1 : rBox y = 1 := by
          apply le_antisymm (hrBox_le_one y)
          obtain ⟨i, hi⟩ := hbd
          rw [← hi]; exact abs_le_pB hm (fun j => (y j : ℝ)) i
        rw [hr1]; norm_num
    have hphi_y : phi (yMap (y, s)) = ⟨(y, s), hy_mem⟩ := by
      rcases hy_mem with hs | hbd
      · have hs0 : (s : ℝ) = 0 := congrArg Subtype.val hs
        have hc : cVal (y, s) = 1 / 2 := by simp [cVal, hs0]
        have hrc : rBox y * cVal (y, s) ≤ 1 := by rw [hc]; linarith [hrBox_le_one y]
        have hyMap : ∀ i, (yMap (y, s) i : ℝ) = (1 / 2) * (y i : ℝ) := fun i => by
          change (cVal (y, s) / max 1 (rBox y * cVal (y, s))) * (y i : ℝ) = _
          rw [max_eq_left hrc, div_one, hc]
        have hry' : rBox (yMap (y, s)) = (1 / 2) * rBox y := by
          have : (fun i => (yMap (y, s) i : ℝ)) = (1 / 2 : ℝ) • (fun i => (y i : ℝ)) := by
            ext i; exact hyMap i
          change pB hm _ = _
          rw [this, pB_smul hm (by norm_num)]
        have hry'_le : rBox (yMap (y, s)) ≤ 1 / 2 := by rw [hry']; linarith [hrBox_le_one y]
        apply Subtype.ext; apply Prod.ext
        · ext i
          change (yMap (y, s) i : ℝ) / max (1 / 2) (rBox (yMap (y, s))) = (y i : ℝ)
          rw [max_eq_left hry'_le, hyMap i]; ring
        · apply Subtype.ext
          change max 0 (2 * rBox (yMap (y, s)) - 1) = (s : ℝ)
          rw [hs0, max_eq_left (by linarith)]
      · have hr1 : rBox y = 1 := by
          apply le_antisymm (hrBox_le_one y)
          obtain ⟨i, hi⟩ := hbd
          rw [← hi]; exact abs_le_pB hm (fun j => (y j : ℝ)) i
        have hc : cVal (y, s) = (1 + (s : ℝ)) / 2 := by simp [cVal, hr1]; ring
        have hrc : rBox y * cVal (y, s) ≤ 1 := by rw [hr1, one_mul, hc]; linarith [s.2.2]
        have hyMap : ∀ i, (yMap (y, s) i : ℝ) = ((1 + (s : ℝ)) / 2) * (y i : ℝ) := fun i => by
          change (cVal (y, s) / max 1 (rBox y * cVal (y, s))) * (y i : ℝ) = _
          rw [max_eq_left hrc, div_one, hc]
        have hry' : rBox (yMap (y, s)) = (1 + (s : ℝ)) / 2 := by
          have : (fun i => (yMap (y, s) i : ℝ)) = ((1 + (s : ℝ)) / 2) • (fun i => (y i : ℝ)) := by
            ext i; exact hyMap i
          change pB hm _ = _
          rw [this, pB_smul hm (by linarith [s.2.1])]
          change _ * rBox y = _; rw [hr1, mul_one]
        apply Subtype.ext; apply Prod.ext
        · ext i
          change (yMap (y, s) i : ℝ) / max (1 / 2) (rBox (yMap (y, s))) = (y i : ℝ)
          rw [hry', max_eq_right (by linarith [s.2.1]), hyMap i]
          have hpos : (1 + (s : ℝ)) ≠ 0 := by linarith [s.2.1]
          field_simp [hpos]
        · apply Subtype.ext
          change max 0 (2 * rBox (yMap (y, s)) - 1) = (s : ℝ)
          rw [hry']; have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have hsimp : 2 * ((1 + (s : ℝ)) / 2) - 1 = (s : ℝ) := by ring
          rw [hsimp, max_eq_right hs0]
    change K (bMap (y, s), boxEquivCube m (yMap (y, s))) = g_cup p
    rw [hb0, K.apply_zero]
    change g_box (phi ((boxEquivCube m).symm (boxEquivCube m (yMap (y, s))))) = g_cup p
    rw [Homeomorph.symm_apply_apply, hphi_y]
    change g_cup (toCup ⟨(y, s), hy_mem⟩) = g_cup p
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · exact e.symm_apply_apply p.1.1
    · rfl
  · intro t
    let y : Box m := e t
    change K (bMap (y, 1), boxEquivCube m (yMap (y, 1))) = x₀
    by_cases hr : rBox y ≤ 1 / 2
    · have hb1 : bMap (y, 1) = 1 := by
        apply Subtype.ext
        change min 1 ((1 : ℝ) * 2 * (1 - rBox y)) = 1
        exact min_eq_left (by linarith)
      rw [hb1, K.apply_one]
      rfl
    · push Not at hr
      have hrc : 1 ≤ rBox y * cVal (y, 1) := by
        have hc : cVal (y, 1) = 3 - 2 * rBox y := by simp [cVal]; ring
        rw [hc]
        have h1 : rBox y ≤ 1 := hrBox_le_one y
        nlinarith
      have hy_bd : ∃ i : Fin m, |(yMap (y, 1) i : ℝ)| = 1 := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m))
          (fun j => |(y j : ℝ)|)
        refine ⟨i, ?_⟩
        have hrx : rBox y = |(y i : ℝ)| := hi
        change |(cVal (y, 1) / max 1 (rBox y * cVal (y, 1))) * (y i : ℝ)| = 1
        have hcpos : 0 < cVal (y, 1) := by
          have : cVal (y, 1) = 3 - 2 * rBox y := by simp [cVal]; ring
          linarith [hrBox_le_one y]
        have hrpos : 0 < rBox y := lt_trans (by norm_num) hr
        rw [max_eq_right hrc, abs_mul, abs_div, abs_of_pos hcpos, abs_of_pos (mul_pos hrpos hcpos),
          ← hrx]
        field_simp [ne_of_gt hrpos, ne_of_gt hcpos]
      have hmem : boxEquivCube m (yMap (y, 1)) ∈ Cube.boundary (Fin m) :=
        (boxEquivCube_mem_boundary _).mpr hy_bd
      rw [K.eq_fst _ hmem]
      exact hloop_bd _ hmem

structure DefFamily (X : Type*) [TopologicalSpace X] (x₀ : X) (n : ℕ) (M : ℕ) where
  H : ∀ q ≤ M, C(Δ q, X) → C(Δ q × unitInterval, X)
  at_zero : ∀ q (hq : q ≤ M) (σ : C(Δ q, X)) (t : Δ q), H q hq σ (t, 0) = σ t
  at_one : ∀ q (hq : q ≤ M) (σ : C(Δ q, X)) (t : Δ q), inSkel n t → H q hq σ (t, 1) = x₀
  const_of_skel : ∀ q (hq : q ≤ M) (σ : C(Δ q, X)),
    (∀ t : Δ q, inSkel n t → σ t = x₀) → ∀ t s, H q hq σ (t, s) = σ t
  face_compat : ∀ q (hq : q + 1 ≤ M) (σ : C(Δ (q + 1), X)) (i : Fin (q + 2)) (u : Δ q) (s : unitInterval),
    H (q + 1) hq σ (faceMap i u, s) = H q (Nat.le_of_succ_le hq) (σ.comp (faceMap i)) (u, s)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma exists_defFamily {X : Type*} [TopologicalSpace X] (x₀ : X) (n : ℕ) (hn : 1 ≤ n)
    (hpc : PathConnectedSpace X)
    (hpi : ∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (HomotopyGroup.Pi k X x₀)) :
    ∀ M : ℕ, Nonempty (DefFamily X x₀ n M) := by
  intro M
  induction M with
  | zero =>
    classical
    let H0 : C(Δ 0, X) → C(Δ 0 × unitInterval, X) := fun σ =>
      if h : σ default = x₀ then
        ⟨fun p => σ p.1, σ.continuous.comp continuous_fst⟩
      else
        let γ : Path (σ default) x₀ := hpc.somePath (σ default) x₀
        ⟨fun p => γ p.2, γ.continuous.comp continuous_snd⟩
    refine ⟨⟨fun q hq => by
      obtain rfl : q = 0 := Nat.le_zero.mp hq
      exact H0, ?_, ?_, ?_, ?_⟩⟩
    · intro q hq σ t
      obtain rfl : q = 0 := Nat.le_zero.mp hq
      have ht : t = default := Subsingleton.elim t default
      subst ht
      simp only [H0]
      split_ifs with h
      · rfl
      · exact (hpc.somePath (σ default) x₀).source
    · intro q hq σ t _
      obtain rfl : q = 0 := Nat.le_zero.mp hq
      have ht : t = default := Subsingleton.elim t default
      subst ht
      simp only [H0]
      split_ifs with h
      · exact h
      · exact (hpc.somePath (σ default) x₀).target
    · intro q hq σ hσ t s
      obtain rfl : q = 0 := Nat.le_zero.mp hq
      have ht : t = default := Subsingleton.elim t default
      subst ht
      have h0 : σ default = x₀ := hσ default (inSkel_of_lt hn default)
      simp [H0, h0]
    · intro q hq; omega
  | succ M ih =>
    classical
    obtain ⟨prev⟩ := ih
    -- Build H_{M+1} for any σ : C(Δ (M + 1), X)
    have hstep : ∀ σ : C(Δ (M + 1), X),
        ∃ h : C(Δ (M + 1) × unitInterval, X),
          (∀ t, h (t, 0) = σ t) ∧
          (∀ t, inSkel n t → h (t, 1) = x₀) ∧
          ((∀ t, inSkel n t → σ t = x₀) → ∀ t s, h (t, s) = σ t) ∧
          (∀ (i : Fin (M + 2)) (u : Δ M) (s : unitInterval),
            h (faceMap i u, s) = prev.H M le_rfl (σ.comp (faceMap i)) (u, s)) := by
      intro σ
      by_cases hskel : ∀ t : Δ (M + 1), inSkel n t → σ t = x₀
      · refine ⟨⟨fun p => σ p.1, σ.continuous.comp continuous_fst⟩,
          fun _ => rfl, fun t ht => hskel t ht, fun _ _ _ => rfl, ?_⟩
        intro i u s
        symm
        refine prev.const_of_skel M le_rfl (σ.comp (faceMap i)) ?_ u s
        intro w hw
        exact hskel (faceMap i w) ((inSkel_faceMap n i w).mpr hw)
      · let f : Fin (M + 2) → C(Δ M × unitInterval, X) :=
          fun i => prev.H M le_rfl (σ.comp (faceMap i))
        have hf0 : ∀ i u, f i (u, 0) = σ (faceMap i u) :=
          fun i u => prev.at_zero M le_rfl (σ.comp (faceMap i)) u
        have hfface : ∀ i j u v s, faceMap i u = faceMap j v → f i (u, s) = f j (v, s) := by
          have hlt : ∀ {i j : Fin (M + 2)} {u v : Δ M} {s : unitInterval},
              i < j → faceMap i u = faceMap j v → f i (u, s) = f j (v, s) := by
            intro i j u v s hij huv
            cases M with
            | zero =>
              have hi0 : (faceMap i u).1 i = 0 := faceMap_apply_self i u
              have hj0 : (faceMap i u).1 j = 0 := huv ▸ faceMap_apply_self j v
              have hsum : (faceMap i u).1 0 + (faceMap i u).1 1 = 1 := by
                simpa [Fin.sum_univ_two] using (faceMap i u).2.2
              fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> linarith
            | succ m =>
              let j' : Fin (m + 2) := j.pred (Fin.ne_zero_of_lt hij)
              let i' : Fin (m + 2) := i.castPred (Fin.ne_last_of_lt hij)
              have hj'eq : i.succAbove j' = j := by
                simp only [Fin.succAbove, j']
                split_ifs with h
                · exfalso
                  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h
                  have : i.val < j.val := hij
                  omega
                · exact Fin.succ_pred j _
              have hu0 : u j' = 0 := by
                have := congrArg (fun t : Δ (m + 2) => t j) huv
                rw [← hj'eq, faceMap_apply_succAbove, faceMap_apply_self] at this
                exact this
              let w : Δ m := unface j' u hu0
              have huw : u = faceMap j' w := (faceMap_unface j' u hu0).symm
              have hcomp : (faceMap i).comp (faceMap j') = (faceMap j).comp (faceMap i') :=
                faceMap_comp_faceMap hij
              have hvw : v = faceMap i' w := by
                apply faceMap_injective j
                calc faceMap j v = faceMap i u := huv.symm
                  _ = ((faceMap i).comp (faceMap j')) w := by rw [huw]; rfl
                  _ = ((faceMap j).comp (faceMap i')) w := by rw [hcomp]
                  _ = faceMap j (faceMap i' w) := rfl
              rw [huw, hvw]
              dsimp only [f]
              rw [prev.face_compat m le_rfl (σ.comp (faceMap i)) j' w s,
                  prev.face_compat m le_rfl (σ.comp (faceMap j)) i' w s]
              have hσcomp : (σ.comp (faceMap i)).comp (faceMap j') =
                  (σ.comp (faceMap j)).comp (faceMap i') := by
                rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, hcomp]
              rw [hσcomp]
          intro i j u v s huv
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact hlt hij huv
          · rw [faceMap_injective i huv]
          · exact (hlt hji huv.symm).symm
        let g_cup : C(Cup (M + 1), X) := glueCup σ f hf0 hfface
        by_cases hlt_n : M + 1 < n
        · have htop : ∀ (t : Δ (M + 1)) (ht : ∃ i : Fin (M + 2), t i = 0),
              g_cup ⟨(t, 1), Or.inr ht⟩ = x₀ := by
            intro t ⟨i, hi⟩
            let u := unface i t hi
            rw [glueCup_face σ f hf0 hfface ⟨(t, 1), Or.inr ⟨i, hi⟩⟩ i u (faceMap_unface i t hi).symm]
            exact prev.at_one M le_rfl (σ.comp (faceMap i)) u (inSkel_of_lt (by omega) u)
          obtain ⟨h, hh_cup, hh_top⟩ :=
            extend_cup_of_subsingleton (Nat.succ_pos M) (hpi (M + 1) (Nat.succ_le_succ (Nat.zero_le M)) hlt_n) g_cup htop
          refine ⟨h, ?_, ?_, fun h' => (hskel h').elim, ?_⟩
          · intro t
            have := hh_cup ⟨(t, 0), Or.inl rfl⟩
            rwa [glueCup_zero σ f hf0 hfface ⟨(t, 0), Or.inl rfl⟩ rfl] at this
          · intro t _; exact hh_top t
          · intro i u s
            have hi : (faceMap i u) i = 0 := faceMap_apply_self i u
            have := hh_cup ⟨(faceMap i u, s), Or.inr ⟨i, hi⟩⟩
            rwa [glueCup_face σ f hf0 hfface ⟨(faceMap i u, s), Or.inr ⟨i, hi⟩⟩ i u rfl] at this
        · push Not at hlt_n
          let h : C(Δ (M + 1) × unitInterval, X) := g_cup.comp (cupRetract (M + 1))
          refine ⟨h, ?_, ?_, fun h' => (hskel h').elim, ?_⟩
          · intro t
            change g_cup (cupRetract (M + 1) (t, 0)) = σ t
            have hret := cupRetract_eq_self (⟨(t, 0), Or.inl rfl⟩ : Cup (M + 1))
            rw [hret, glueCup_zero σ f hf0 hfface ⟨(t, 0), Or.inl rfl⟩ rfl]
          · intro t ht
            obtain ⟨i, hi⟩ := exists_zero_of_inSkel hlt_n ht
            let u := unface i t hi
            have hu : t = faceMap i u := (faceMap_unface i t hi).symm
            change g_cup (cupRetract (M + 1) (t, 1)) = x₀
            have hret := cupRetract_eq_self (⟨(t, 1), Or.inr ⟨i, hi⟩⟩ : Cup (M + 1))
            rw [hret, glueCup_face σ f hf0 hfface ⟨(t, 1), Or.inr ⟨i, hi⟩⟩ i u hu]
            have hu_skel : inSkel n u := (inSkel_faceMap n i u).mp (hu ▸ ht)
            exact prev.at_one M le_rfl (σ.comp (faceMap i)) u hu_skel
          · intro i u s
            have hi : (faceMap i u) i = 0 := faceMap_apply_self i u
            change g_cup (cupRetract (M + 1) (faceMap i u, s)) = f i (u, s)
            have hret := cupRetract_eq_self (⟨(faceMap i u, s), Or.inr ⟨i, hi⟩⟩ : Cup (M + 1))
            rw [hret, glueCup_face σ f hf0 hfface ⟨(faceMap i u, s), Or.inr ⟨i, hi⟩⟩ i u rfl]
    let Hnew : C(Δ (M + 1), X) → C(Δ (M + 1) × unitInterval, X) :=
      fun σ => Classical.choose (hstep σ)
    have hnew_spec : ∀ σ,
        (∀ t, Hnew σ (t, 0) = σ t) ∧
        (∀ t, inSkel n t → Hnew σ (t, 1) = x₀) ∧
        ((∀ t, inSkel n t → σ t = x₀) → ∀ t s, Hnew σ (t, s) = σ t) ∧
        (∀ (i : Fin (M + 2)) (u : Δ M) (s : unitInterval),
          Hnew σ (faceMap i u, s) = prev.H M le_rfl (σ.comp (faceMap i)) (u, s)) :=
      fun σ => Classical.choose_spec (hstep σ)
    let Htot : ∀ q ≤ M + 1, C(Δ q, X) → C(Δ q × unitInterval, X) := fun q hq =>
      if h : q ≤ M then prev.H q h
      else
        have heq : q = M + 1 := by omega
        heq ▸ Hnew
    refine ⟨⟨Htot, ?_, ?_, ?_, ?_⟩⟩
    · intro q hq σ t
      dsimp only [Htot]
      split_ifs with h
      · exact prev.at_zero q h σ t
      · obtain rfl : q = M + 1 := by omega
        exact (hnew_spec σ).1 t
    · intro q hq σ t ht
      dsimp only [Htot]
      split_ifs with h
      · exact prev.at_one q h σ t ht
      · obtain rfl : q = M + 1 := by omega
        exact (hnew_spec σ).2.1 t ht
    · intro q hq σ hσ t s
      dsimp only [Htot]
      split_ifs with h
      · exact prev.const_of_skel q h σ hσ t s
      · obtain rfl : q = M + 1 := by omega
        exact (hnew_spec σ).2.2.1 hσ t s
    · intro q hq σ i u s
      dsimp only [Htot]
      split_ifs with h1 h2
      · exact prev.face_compat q h1 σ i u s
      · omega
      · obtain rfl : q = M := by omega
        exact (hnew_spec σ).2.2.2 i u s
      · omega

end EilenbergDef

-- Section 4: Homology Vanishing Bridge

section HomologyBridge

lemma toSSetObjEquiv_delta (X : Type) [TopologicalSpace X] {m : ℕ} (i : Fin (m + 2))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m + 1⦌) :
    TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋m⦌)
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
    (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋m + 1⦌) σ).comp (faceMap i) := by
  ext t
  rfl

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma homology_vanishing_bridge
    (X : Type) [TopologicalSpace X] (x₀ : X) (n : ℕ) (hn : 2 ≤ n)
    [Nontrivial (Fin n)]
    (hzero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)))
    (r_n : C(Δ n, X) → C(Δ n, X))
    (Φ : C(Δ n, X) → HomotopyGroup.Pi n X x₀)
    (hmiracle : ∀ τ : C(Δ (n + 1), X),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Additive.ofMul (Φ (r_n (τ.comp (faceMap i)))) = 0)
    (σ_f c_n : C(Δ n, X))
    (hfaces : ∀ (m : ℕ) (hm : m + 1 = n) (i : Fin (m + 2)),
      (σ_f.comp ⟨Equiv.cast (by rw [hm]), by subst hm; exact continuous_id⟩).comp (faceMap i) =
      (c_n.comp ⟨Equiv.cast (by rw [hm]), by subst hm; exact continuous_id⟩).comp (faceMap i)) :
    Additive.ofMul (Φ (r_n σ_f)) - Additive.ofMul (Φ (r_n c_n)) = 0 := by
  let S : SSet.{0} := TopCat.toSSet.obj (TopCat.of X)
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let K : ChainComplex (ModuleCat.{0} ℤ) ℕ := S.chainComplex R
  let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Additive (HomotopyGroup.Pi n X x₀))
  let toSimp (m : ℕ) (σ : S _⦋m⦌) : C(Δ m, X) :=
    TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋m⦌) σ
  let ψ : K.X n ⟶ A := Sigma.desc fun (σ : S _⦋n⦌) =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Additive (HomotopyGroup.Pi n X x₀))
      (Additive.ofMul (Φ (r_n (toSimp n σ)))))
  have hψ_d : K.d (n + 1) n ≫ ψ = 0 := by
    apply S.chainComplex_hom_ext
    intro τ
    rw [comp_zero, S.ιChainComplex_d_assoc, Preadditive.sum_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, ModuleCat.hom_zero, LinearMap.zero_apply]
    have hterm : ∀ i : Fin (n + 2),
        ((S.ιChainComplex (S.δ i τ) ≫ ψ).hom : ℤ →ₗ[ℤ] _) (1 : ℤ) =
        Additive.ofMul (Φ (r_n ((toSimp (n + 1) τ).comp (faceMap i)))) := by
      intro i
      change ((Sigma.ι (fun _ : S _⦋n⦌ => R) (S.δ i τ) ≫ ψ).hom) 1 = _
      rw [Sigma.ι_desc]
      change (LinearMap.toSpanSingleton ℤ (Additive (HomotopyGroup.Pi n X x₀))
        (Additive.ofMul (Φ (r_n (toSimp n (S.δ i τ)))))) 1 = _
      rw [LinearMap.toSpanSingleton_apply_one]
      change Additive.ofMul (Φ (r_n (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)
        ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)))) = _
      rw [toSSetObjEquiv_delta]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => congrArg (fun a : Additive (HomotopyGroup.Pi n X x₀) => (-1 : ℤ) ^ i.val • a) (hterm i))
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (hsum.trans (hmiracle (toSimp (n + 1) τ)))
    change ψ.hom ((-1 : ℤ) ^ i.val • ((S.ιChainComplex (S.δ i τ) : R ⟶ K.X n).hom 1)) =
      (-1 : ℤ) ^ i.val • (S.ιChainComplex (S.δ i τ) ≫ ψ).hom 1
    rw [map_zsmul]
    rfl
  let s_f : S _⦋n⦌ := (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm σ_f
  let s_c : S _⦋n⦌ := (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm c_n
  let z : R ⟶ K.X n := S.ιChainComplex s_f - S.ιChainComplex s_c
  have hz_d : z ≫ K.d n (n - 1) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, m + 1 = n := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    change (S.ιChainComplex s_f - S.ιChainComplex s_c) ≫ (S.chainComplex R).d (m + 1) m = 0
    simp only [Preadditive.sub_comp, S.ιChainComplex_d, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    apply (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋m⦌)).injective
    rw [toSSetObjEquiv_delta, toSSetObjEquiv_delta]
    simp only [s_f, s_c, Equiv.apply_symm_apply]
    ext t
    exact DFunLike.congr_fun (hfaces m rfl i) t
  have hzeroK : IsZero (K.homology n) := hzero
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n by simp)
  have hnext : (ComplexShape.down ℕ).next n = n - 1 :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel n (n - 1) by simp; omega)
  have hcomp : z ≫ ψ = 0 := by
    have h1 : K.liftCycles z (n - 1) hnext hz_d ≫ K.iCycles n = z := K.liftCycles_i _ _ _ _
    have h2 : K.pOpcycles n ≫ K.descOpcycles ψ (n + 1) hprev hψ_d = ψ := K.p_descOpcycles _ _ _ _
    rw [← h1, ← h2, Category.assoc, ← Category.assoc (K.iCycles n), ← K.homology_π_ι,
      Category.assoc, hzeroK.eq_of_tgt (K.homologyπ n) 0, zero_comp, comp_zero]
  have heval := congrArg (fun f : R ⟶ A => f.hom (1 : ℤ)) hcomp
  simp only [z, Preadditive.sub_comp, ModuleCat.hom_sub, LinearMap.sub_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at heval
  have he1 : ((S.ιChainComplex s_f ≫ ψ).hom) (1 : ℤ) = Additive.ofMul (Φ (r_n σ_f)) := by
    change ((Sigma.ι (fun _ : S _⦋n⦌ => R) s_f ≫ ψ).hom) 1 = _
    rw [Sigma.ι_desc]
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one, toSimp, s_f, Equiv.apply_symm_apply]
    exact LinearMap.toSpanSingleton_apply_one ℤ _ _
  have he2 : ((S.ιChainComplex s_c ≫ ψ).hom) (1 : ℤ) = Additive.ofMul (Φ (r_n c_n)) := by
    change ((Sigma.ι (fun _ : S _⦋n⦌ => R) s_c ≫ ψ).hom) 1 = _
    rw [Sigma.ι_desc]
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one, toSimp, s_c, Equiv.apply_symm_apply]
    exact LinearMap.toSpanSingleton_apply_one ℤ _ _
  rw [he1, he2] at heval
  exact heval

end HomologyBridge

-- Section 3: The Miracle Lemma for τ : C(Δ (n + 1), X) vanishing on the (n-1)-skeleton

section MiracleLemma

noncomputable def toGenLoop {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    (σ : C(Δ n, X)) (hσ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ t = x₀) :
    GenLoop (Fin n) X x₀ :=
  ⟨σ.comp ⟨(simplexEquivCube hn).symm, (simplexEquivCube hn).continuous_invFun⟩, fun u hu => by
    apply hσ
    rw [← simplexEquivCube_boundary_iff hn]
    simpa using hu⟩

noncomputable def phiOf {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    (σ : C(Δ n, X)) (hσ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ t = x₀) :
    HomotopyGroup.Pi n X x₀ :=
  ⟦toGenLoop hn σ hσ⟧

lemma phiOf_eq_of_homotopy {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    {σ₁ σ₂ : C(Δ n, X)}
    (h₁ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ₁ t = x₀)
    (h₂ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ₂ t = x₀)
    (H : C(unitInterval × Δ n, X))
    (hH0 : ∀ t, H (0, t) = σ₁ t)
    (hH1 : ∀ t, H (1, t) = σ₂ t)
    (hHbd : ∀ s t, (∃ j : Fin (n + 1), t j = 0) → H (s, t) = x₀) :
    phiOf hn σ₁ h₁ = phiOf hn σ₂ h₂ := by
  apply Quotient.sound
  refine ⟨⟨⟨⟨fun p => H (p.1, (simplexEquivCube hn).symm p.2),
    H.continuous.comp (Continuous.prodMk continuous_fst
      ((simplexEquivCube hn).continuous_invFun.comp continuous_snd))⟩,
    fun u => hH0 _, fun u => hH1 _⟩, ?_⟩⟩
  intro s u hu
  have hbd : ∃ j : Fin (n + 1), (simplexEquivCube hn).symm u j = 0 := by
    rw [← simplexEquivCube_boundary_iff hn]
    simpa using hu
  change H (s, (simplexEquivCube hn).symm u) = (toGenLoop hn σ₁ h₁) u
  exact (hHbd s _ hbd).trans ((toGenLoop hn σ₁ h₁).2 u hu).symm

lemma phiOf_const {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    [Nonempty (Fin n)] :
    phiOf hn (ContinuousMap.const (Δ n) x₀) (fun _ _ => rfl) = 1 := by
  rw [HomotopyGroup.one_def]
  apply Quotient.sound
  exact GenLoop.Homotopic.refl _

-- 3.1: Horn map q : Δ n → Δ (n + 1) and homotopy faceMap 0 ~ hornMap

def minCoord {n : ℕ} (t : Δ n) : ℝ :=
  -(Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => -t j))

lemma continuous_minCoord {n : ℕ} : Continuous (minCoord (n := n)) :=
  (continuous_finset_sup' Finset.univ_nonempty fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).neg).neg

lemma minCoord_nonneg {n : ℕ} (t : Δ n) : 0 ≤ minCoord t := by
  unfold minCoord
  have h : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => -t j) ≤ 0 := by
    rw [Finset.sup'_le_iff]
    intro j _
    have hj : 0 ≤ t j := t.2.1 j
    linarith
  linarith

lemma minCoord_le {n : ℕ} (t : Δ n) (j : Fin (n + 1)) : minCoord t ≤ t j := by
  unfold minCoord
  have h := Finset.le_sup' (fun i : Fin (n + 1) => -t i) (Finset.mem_univ j)
  linarith

lemma exists_eq_minCoord {n : ℕ} (t : Δ n) : ∃ j : Fin (n + 1), t j = minCoord t := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
    (fun i : Fin (n + 1) => -t i)
  refine ⟨j, ?_⟩
  unfold minCoord
  linarith

lemma minCoord_eq_zero_of_bd {n : ℕ} {t : Δ n} (ht : ∃ j : Fin (n + 1), t j = 0) :
    minCoord t = 0 := by
  obtain ⟨j, hj⟩ := ht
  exact le_antisymm (hj ▸ minCoord_le t j) (minCoord_nonneg t)

noncomputable def hornMap (n : ℕ) : C(Δ n, Δ (n + 1)) :=
  ⟨fun t => ⟨Fin.cases ((n + 1 : ℝ) * minCoord t) (fun j => t j - minCoord t),
    fun j => by
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cases_zero]
        exact mul_nonneg (by positivity) (minCoord_nonneg t)
      · intro i
        simp only [Fin.cases_succ]
        linarith [minCoord_le t i],
    by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have htot : ∑ i : Fin (n + 1), t i = 1 := t.2.2
      linarith⟩,
    Continuous.subtype_mk (continuous_pi fun j => by
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cases_zero]
        exact continuous_const.mul continuous_minCoord
      · intro i
        simp only [Fin.cases_succ]
        exact ((continuous_apply i).comp continuous_subtype_val).sub continuous_minCoord) _⟩

lemma hornMap_eq_faceMap_zero_of_bd {n : ℕ} {t : Δ n} (ht : ∃ j : Fin (n + 1), t j = 0) :
    hornMap n t = faceMap 0 t := by
  have hm0 : minCoord t = 0 := minCoord_eq_zero_of_bd ht
  ext j
  refine Fin.cases ?_ ?_ j
  · change (n + 1 : ℝ) * minCoord t = faceMap 0 t 0
    rw [hm0, mul_zero, faceMap_apply_self]
  · intro i
    change t i - minCoord t = faceMap 0 t i.succ
    rw [hm0, sub_zero]
    have hs : (0 : Fin (n + 2)).succAbove i = i.succ := by
      simp [Fin.succAbove]
    rw [← hs, faceMap_apply_succAbove]

lemma phiOf_faceMap_zero_eq_hornMap {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (hn : 0 < n) (τ : C(Δ (n + 1), X))
    (hτ : ∀ t : Δ (n + 1), inSkel n t → τ t = x₀) :
    phiOf hn (τ.comp (faceMap 0)) (fun t ht => hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))) =
    phiOf hn (τ.comp (hornMap n)) (fun t ht => by
      change τ (hornMap n t) = x₀
      rw [hornMap_eq_faceMap_zero_of_bd ht]
      exact hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))) := by
  let H : C(unitInterval × Δ n, X) :=
    ⟨fun p => τ ⟨(1 - (p.1 : ℝ)) • (faceMap 0 p.2 : Fin (n + 2) → ℝ) +
        (p.1 : ℝ) • (hornMap n p.2 : Fin (n + 2) → ℝ),
      convex_stdSimplex ℝ (Fin (n + 2)) (faceMap 0 p.2).2 (hornMap n p.2).2
        (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩,
      τ.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp ((faceMap 0).continuous.comp continuous_snd))).add
         ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp ((hornMap n).continuous.comp continuous_snd)))) _)⟩
  refine phiOf_eq_of_homotopy hn _ _ H ?_ ?_ ?_
  · intro t
    change τ ⟨_, _⟩ = τ (faceMap 0 t)
    congr 1; ext j
    change (1 - (0 : ℝ)) * faceMap 0 t j + (0 : ℝ) * hornMap n t j = faceMap 0 t j
    ring
  · intro t
    change τ ⟨_, _⟩ = τ (hornMap n t)
    congr 1; ext j
    change (1 - (1 : ℝ)) * faceMap 0 t j + (1 : ℝ) * hornMap n t j = hornMap n t j
    ring
  · intro s t ht
    have hq : hornMap n t = faceMap 0 t := hornMap_eq_faceMap_zero_of_bd ht
    have hpt : (⟨(1 - (s : ℝ)) • (faceMap 0 t : Fin (n + 2) → ℝ) +
        (s : ℝ) • (hornMap n t : Fin (n + 2) → ℝ),
        convex_stdSimplex ℝ (Fin (n + 2)) (faceMap 0 t).2 (hornMap n t).2
          (by linarith [s.2.2]) s.2.1 (by ring)⟩ : Δ (n + 1)) = faceMap 0 t := by
      ext j
      change (1 - (s : ℝ)) * faceMap 0 t j + (s : ℝ) * hornMap n t j = faceMap 0 t j
      rw [hq]; ring
    change τ _ = x₀
    rw [hpt]
    exact hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))

-- 3.2: Permutations, B_k, A_k, regions R_k

def permSimplex {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Δ n ≃ₜ Δ n where
  toFun t := ⟨fun j => t (π j), fun j => t.2.1 (π j), by
    rw [Equiv.sum_comp π (fun j => t j)]; exact t.2.2⟩
  invFun t := ⟨fun j => t (π.symm j), fun j => t.2.1 (π.symm j), by
    rw [Equiv.sum_comp π.symm (fun j => t j)]; exact t.2.2⟩
  left_inv t := by ext j; change t (π (π.symm j)) = t j; simp
  right_inv t := by ext j; change t (π.symm (π j)) = t j; simp
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun j => (continuous_apply (π j)).comp
      (continuous_subtype_val : Continuous fun t : Δ n => (t : Fin (n + 1) → ℝ))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun j => (continuous_apply (π.symm j)).comp
      (continuous_subtype_val : Continuous fun t : Δ n => (t : Fin (n + 1) → ℝ))) _

def cyclePerm {n : ℕ} : (k : ℕ) → k ≤ n → Equiv.Perm (Fin (n + 1)) :=
  Nat.rec (motive := fun k => k ≤ n → Equiv.Perm (Fin (n + 1)))
    (fun _ => 1)
    (fun k ih hk => ih (Nat.le_of_succ_le hk) *
      Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩)

lemma cyclePerm_apply {n : ℕ} : ∀ (k : ℕ) (hk : k ≤ n) (j : Fin (n + 1)),
    (cyclePerm k hk j : ℕ) =
      if j.val = k then 0
      else if j.val < k then j.val + 1
      else j.val := by
  intro k
  induction k with
  | zero =>
    intro _ j
    simp only [cyclePerm, Equiv.Perm.coe_one, id_eq, Nat.not_lt_zero, ↓reduceIte]
    split_ifs with h
    · exact h
    · rfl
  | succ k ih =>
    intro hk j
    let a : Fin (n + 1) := ⟨k, by omega⟩
    let b : Fin (n + 1) := ⟨k + 1, by omega⟩
    change (cyclePerm k (Nat.le_of_succ_le hk) (Equiv.swap a b j)).val = _
    by_cases ha : j = a
    · subst j
      rw [Equiv.swap_apply_left, ih]
      dsimp [a, b]
      split_ifs <;> omega
    · by_cases hb : j = b
      · subst j
        rw [Equiv.swap_apply_right, ih]
        dsimp [a, b]
        split_ifs <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb, ih]
        have ha' : j.val ≠ k := fun h => ha (Fin.ext h)
        have hb' : j.val ≠ k + 1 := fun h => hb (Fin.ext h)
        split_ifs <;> omega

noncomputable def bkMap {n : ℕ} (k : Fin (n + 1)) (s : unitInterval) : C(Δ n, Δ n) :=
  ⟨fun u =>
    ⟨fun j => if j = k then ((1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ)) * u k
      else u j + ((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k,
     fun j => by
       have hs0 : 0 ≤ (s : ℝ) := s.2.1
       have hs1 : 0 ≤ 1 - (s : ℝ) := by linarith [s.2.2]
       have hn1 : (0 : ℝ) < n + 1 := by positivity
       dsimp only
       split_ifs
       · exact mul_nonneg (by positivity) (u.2.1 k)
       · exact add_nonneg (u.2.1 j) (mul_nonneg (div_nonneg hs1 (le_of_lt hn1)) (u.2.1 k)),
     by
       have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
       have herase : ∑ j ∈ Finset.univ.erase k,
           (if j = k then ((1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ)) * u k
            else u j + ((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) =
           (∑ j ∈ Finset.univ.erase k, u j) +
           (n : ℝ) * (((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) := by
         calc ∑ j ∈ Finset.univ.erase k, _
             = ∑ j ∈ Finset.univ.erase k, (u j + ((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) :=
               Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
           _ = (∑ j ∈ Finset.univ.erase k, u j) +
               ∑ _j ∈ Finset.univ.erase k, (((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) :=
               Finset.sum_add_distrib
           _ = _ := by
               rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                 Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
       rw [herase]
       have htot : ∑ j : Fin (n + 1), u j = 1 := u.2.2
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
       have hcomb : ((1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ)) * u k +
           (n : ℝ) * (((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) = u k := by
         field_simp [hn1]; ring
       linarith⟩,
    Continuous.subtype_mk (continuous_pi fun j => by
      split_ifs
      · exact continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)
      · exact ((continuous_apply j).comp continuous_subtype_val).add
          (continuous_const.mul ((continuous_apply k).comp continuous_subtype_val))) _⟩

noncomputable def akMap {n : ℕ} (k : Fin (n + 1)) : C(Δ n, Δ n) :=
  (bkMap k 0).comp ⟨permSimplex (cyclePerm k.val (Nat.le_of_lt_succ k.isLt)),
    (permSimplex _).continuous_toFun⟩

def region {n : ℕ} (k : Fin (n + 1)) : Set (Δ n) :=
  setOf (fun t : Δ n => ∀ j : Fin (n + 1), t k ≤ t j)

lemma hornMap_akMap {n : ℕ} (k : Fin (n + 1)) (u : Δ n) :
    hornMap n (akMap k u) = faceMap k.succ u := by
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
  have hπk : π k = 0 := Fin.ext (by
    rw [cyclePerm_apply]; simp)
  have hcoord_k : akMap k u k = u 0 / (n + 1 : ℝ) := by
    change (if k = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) * u (π k)
      else _) = u 0 / (n + 1 : ℝ)
    rw [if_pos rfl, hπk]
    ring
  have hcoord_ne : ∀ j : Fin (n + 1), j ≠ k →
      akMap k u j = u (π j) + u 0 / (n + 1 : ℝ) := by
    intro j hjk
    change (if j = k then _ else u (π j) + ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * u (π k)) = _
    rw [if_neg hjk, hπk]; ring
  have hmin : minCoord (akMap k u) = u 0 / (n + 1 : ℝ) := by
    apply le_antisymm
    · rw [← hcoord_k]; exact minCoord_le _ k
    · unfold minCoord
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => -(akMap k u j)) ≤
          -(u 0 / (n + 1 : ℝ)) := by
        rw [Finset.sup'_le_iff]
        intro j _
        by_cases hjk : j = k
        · rw [hjk, hcoord_k]
        · rw [hcoord_ne j hjk]
          have hu : 0 ≤ u (π j) := u.2.1 (π j)
          linarith only [hu]
      linarith
  ext r
  refine Fin.cases ?_ ?_ r
  · change (n + 1 : ℝ) * minCoord (akMap k u) = faceMap k.succ u 0
    rw [hmin]
    have h0 : (k.succ : Fin (n + 2)).succAbove 0 = 0 := by
      simp [Fin.succAbove]
    rw [← h0, faceMap_apply_succAbove]
    field_simp [hn1]
  · intro j
    change akMap k u j - minCoord (akMap k u) = faceMap k.succ u j.succ
    by_cases hjk : j = k
    · subst hjk
      rw [hcoord_k, hmin, sub_self, faceMap_apply_self]
    · rw [hcoord_ne j hjk, hmin, add_sub_cancel_right]
      have hsucc : k.succ.succAbove (π j) = j.succ := by
        apply Fin.ext
        have hjne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        have hπj := cyclePerm_apply k.val (Nat.le_of_lt_succ k.isLt) j
        change (π j).val = _ at hπj
        rw [if_neg hjne] at hπj
        by_cases hjlt : j.val < k.val
        · rw [if_pos hjlt] at hπj
          rw [Fin.succAbove_of_castSucc_lt _ _ (by
            change (π j).val < k.val + 1
            omega)]
          exact hπj
        · rw [if_neg hjlt] at hπj
          rw [Fin.succAbove_of_le_castSucc _ _ (by
            change k.val + 1 ≤ (π j).val
            omega)]
          exact congrArg (· + 1) hπj
      rw [← hsucc, faceMap_apply_succAbove]

lemma akMap_mem_region {n : ℕ} (k : Fin (n + 1)) (u : Δ n) : akMap k u ∈ region k := by
  change ∀ j : Fin (n + 1), akMap k u k ≤ akMap k u j
  intro j
  let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
  have hπk : π k = 0 := Fin.ext (by rw [cyclePerm_apply]; simp)
  by_cases hjk : j = k
  · rw [hjk]
  · change (if k = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) * u (π k) else _) ≤
      (if j = k then _ else u (π j) + ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * u (π k))
    rw [if_pos rfl, if_neg hjk]
    have hu : 0 ≤ u (π j) := u.2.1 _
    linarith

lemma region_subset_range_bkMap_zero {n : ℕ} (k : Fin (n + 1)) {t : Δ n} (ht : t ∈ region k) :
    ∃ u : Δ n, bkMap k 0 u = t := by
  change ∀ j : Fin (n + 1), t k ≤ t j at ht
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  let u : Δ n := ⟨fun j => if j = k then (n + 1 : ℝ) * t k else t j - t k,
    fun j => by
      dsimp only
      split_ifs
      · exact mul_nonneg (by positivity) (t.2.1 k)
      · linarith [ht j],
    by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
      have herase : ∑ j ∈ Finset.univ.erase k,
          (if j = k then (n + 1 : ℝ) * t k else t j - t k) =
          (∑ j ∈ Finset.univ.erase k, t j) - (n : ℝ) * t k := by
        calc ∑ j ∈ Finset.univ.erase k, _
            = ∑ j ∈ Finset.univ.erase k, (t j - t k) :=
              Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
          _ = (∑ j ∈ Finset.univ.erase k, t j) - ∑ _j ∈ Finset.univ.erase k, t k :=
              Finset.sum_sub_distrib _ _
          _ = _ := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [herase]
      have htot : ∑ j : Fin (n + 1), t j = 1 := t.2.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
      linarith⟩
  refine ⟨u, ?_⟩
  ext j
  change (if j = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) * u k
    else u j + ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * u k) = t j
  have huk : u k = (n + 1 : ℝ) * t k := by change (if k = k then _ else _) = _; rw [if_pos rfl]
  split_ifs with hjk
  · subst hjk
    rw [huk]; field_simp [hn1]; ring
  · have huj : u j = t j - t k := by change (if j = k then _ else _) = _; rw [if_neg hjk]
    rw [huj, huk]; field_simp [hn1]; ring

-- 3.3: Slab-splitting lemma on I^n

noncomputable def cutLeft {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (i : Fin n) (h : GenLoop (Fin n) X x₀) (c : ℝ)
    (hcut : ∀ u, (u i : ℝ) = c → h u = x₀) : GenLoop (Fin n) X x₀ :=
  ⟨⟨fun u => if (u i : ℝ) ≤ c then h u else x₀,
    h.1.continuous.if_le continuous_const
      (continuous_subtype_val.comp (continuous_apply i)) continuous_const hcut⟩,
    fun u hu => by
      change (if (u i : ℝ) ≤ c then h u else x₀) = x₀
      split_ifs
      · exact h.2 u hu
      · rfl⟩

noncomputable def cutRight {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (i : Fin n) (h : GenLoop (Fin n) X x₀) (c : ℝ)
    (hcut : ∀ u, (u i : ℝ) = c → h u = x₀) : GenLoop (Fin n) X x₀ :=
  ⟨⟨fun u => if c ≤ (u i : ℝ) then h u else x₀,
    h.1.continuous.if_le continuous_const
      continuous_const (continuous_subtype_val.comp (continuous_apply i))
      (fun u hu => hcut u hu.symm)⟩,
    fun u hu => by
      change (if c ≤ (u i : ℝ) then h u else x₀) = x₀
      split_ifs
      · exact h.2 u hu
      · rfl⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma split_at_hyperplane {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    (h : GenLoop (Fin n) X x₀) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ u : Fin n → unitInterval, (u ⟨0, by omega⟩ : ℝ) = c → h u = x₀) :
    let i0 : Fin n := ⟨0, by omega⟩
    let hL := cutLeft i0 h c hcut
    let hR := cutRight i0 h c hcut
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    (⟦h⟧ : HomotopyGroup.Pi n X x₀) = @Mul.mul (HomotopyGroup.Pi n X x₀) inferInstance ⟦hL⟧ ⟦hR⟧ := by
  intro i0 hL hR
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  -- Reparameterize [0, 1] sending 1/2 to c
  let αRaw (t : unitInterval) : ℝ :=
    if (t : ℝ) ≤ 1 / 2 then 2 * c * (t : ℝ) else c + 2 * (1 - c) * ((t : ℝ) - 1 / 2)
  have hα_mem (t : unitInterval) : αRaw t ∈ unitInterval := by
    dsimp only [αRaw]
    split_ifs with ht
    · constructor <;> nlinarith [t.2.1, t.2.2]
    · push Not at ht; constructor <;> nlinarith [t.2.1, t.2.2]
  have hα_cont : Continuous αRaw := by
    dsimp only [αRaw]
    apply Continuous.if _ (continuous_const.mul continuous_subtype_val)
      (continuous_const.add (continuous_const.mul (continuous_subtype_val.sub continuous_const)))
    intro t ht
    have heq : (t : ℝ) = 1 / 2 :=
      frontier_le_subset_eq continuous_subtype_val continuous_const ht
    change 2 * c * (t : ℝ) = c + 2 * (1 - c) * ((t : ℝ) - 1 / 2)
    rw [heq]
    ring
  let α : C(unitInterval, unitInterval) := ⟨fun t => ⟨αRaw t, hα_mem t⟩,
    Continuous.subtype_mk hα_cont hα_mem⟩
  have hα0 : α 0 = 0 := Subtype.ext (by dsimp [α, αRaw]; norm_num)
  have hα1 : α 1 = 1 := Subtype.ext (by dsimp [α, αRaw]; split_ifs <;> linarith)
  -- hL' and hR' scaled to [0, 1]
  let hL' : GenLoop (Fin n) X x₀ :=
    ⟨⟨fun u => h (Function.update u i0 ⟨c * (u i0 : ℝ), by nlinarith [(u i0).2.1, (u i0).2.2],
        by nlinarith [(u i0).2.1, (u i0).2.2]⟩),
      h.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i0))) _
        · simp only [Function.update_of_ne hj]; exact continuous_apply j)⟩,
     fun u hu => by
       obtain ⟨j, hj⟩ := hu
       by_cases hji : j = i0
       · subst hji
         rcases hj with h0 | h1
         · apply h.2; refine ⟨i0, Or.inl (Subtype.ext ?_)⟩
           simp [h0]
         · apply hcut
           change (Function.update u i0 _ i0 : ℝ) = c
           simp [h1]
       · apply h.2; refine ⟨j, ?_⟩; simpa [Function.update_of_ne hji] using hj⟩
  let hR' : GenLoop (Fin n) X x₀ :=
    ⟨⟨fun u => h (Function.update u i0 ⟨c + (1 - c) * (u i0 : ℝ),
        by nlinarith [(u i0).2.1, (u i0).2.2], by nlinarith [(u i0).2.1, (u i0).2.2]⟩),
      h.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk (continuous_const.add (continuous_const.mul
            (continuous_subtype_val.comp (continuous_apply i0)))) _
        · simp only [Function.update_of_ne hj]; exact continuous_apply j)⟩,
     fun u hu => by
       obtain ⟨j, hj⟩ := hu
       by_cases hji : j = i0
       · subst hji
         rcases hj with h0 | h1
         · apply hcut
           change (Function.update u i0 _ i0 : ℝ) = c
           simp [h0]
         · apply h.2; refine ⟨i0, Or.inr (Subtype.ext ?_)⟩
           simp [h1]
       · apply h.2; refine ⟨j, ?_⟩; simpa [Function.update_of_ne hji] using hj⟩
  -- 1. h ~ transAt i0 hL' hR'
  have h1 : (⟦h⟧ : HomotopyGroup.Pi n X x₀) = ⟦GenLoop.transAt i0 hL' hR'⟧ := by
    apply Quotient.sound
    refine ⟨⟨⟨⟨fun p => h (Function.update p.2 i0
        ⟨(1 - (p.1 : ℝ)) * (p.2 i0 : ℝ) + (p.1 : ℝ) * (α (p.2 i0) : ℝ),
          by nlinarith [p.1.2.1, p.1.2.2, (p.2 i0).2.1, (α (p.2 i0)).2.1],
          by nlinarith [p.1.2.1, p.1.2.2, (p.2 i0).2.2, (α (p.2 i0)).2.2]⟩),
      h.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp ((continuous_apply i0).comp continuous_snd))).add
             ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp (α.continuous.comp ((continuous_apply i0).comp continuous_snd))))) _
        · simp only [Function.update_of_ne hj]
          exact (continuous_apply j).comp continuous_snd)⟩,
      fun u => by
        change h (Function.update u i0 _) = h u
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp
        · simp [Function.update_of_ne hj],
      fun u => by
        change h (Function.update u i0 _) = GenLoop.transAt i0 hL' hR' u
        rw [GenLoop.transAt, GenLoop.coe_copy]
        split_ifs with hle
        · change h _ = h _
          congr 1; funext j
          by_cases hj : j = i0
          · subst hj; apply Subtype.ext
            simp only [Function.update_self, Set.projIcc]
            have h2t : 2 * (u i0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [(u i0).2.1], by linarith⟩
            change (1 - (1 : ℝ)) * _ + 1 * (if (u i0 : ℝ) ≤ 1 / 2 then 2 * c * (u i0 : ℝ) else _) =
              c * max 0 (min 1 (2 * (u i0 : ℝ)))
            rw [if_pos hle, min_eq_right h2t.2, max_eq_right h2t.1]; ring
          · simp [Function.update_of_ne hj]
        · push Not at hle
          change h _ = h _
          congr 1; funext j
          by_cases hj : j = i0
          · subst hj; apply Subtype.ext
            simp only [Function.update_self, Set.projIcc]
            have h2t : 2 * (u i0 : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [(u i0).2.2]⟩
            change (1 - (1 : ℝ)) * _ + 1 * (if (u i0 : ℝ) ≤ 1 / 2 then _ else c + 2 * (1 - c) * ((u i0 : ℝ) - 1 / 2)) =
              c + (1 - c) * max 0 (min 1 (2 * (u i0 : ℝ) - 1))
            rw [if_neg (not_le.mpr hle), min_eq_right h2t.2, max_eq_right h2t.1]; ring
          · simp [Function.update_of_ne hj]⟩, ?_⟩⟩
    intro s u hu
    obtain ⟨j, hj⟩ := hu
    change h (Function.update u i0 _) = h u
    refine Eq.trans ?_ (h.2 u ⟨j, hj⟩).symm
    apply h.2
    refine ⟨j, ?_⟩
    by_cases hji : j = i0
    · subst hji
      rcases hj with h0 | h1
      · left; apply Subtype.ext; simp [h0, hα0]
      · right; apply Subtype.ext; simp [h1, hα1]
    · simpa [Function.update_of_ne hji] using hj
  -- 2. hL ~ hL'
  have h2 : (⟦hL⟧ : HomotopyGroup.Pi n X x₀) = ⟦hL'⟧ := by
    apply Quotient.sound
    refine ⟨⟨⟨⟨fun p => hL (Function.update p.2 i0
        ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * c) * (p.2 i0 : ℝ),
          by exact mul_nonneg (by nlinarith [p.1.2.1, p.1.2.2]) (p.2 i0).2.1,
          by
            have hc : (1 - (p.1 : ℝ)) + (p.1 : ℝ) * c ≤ 1 := by nlinarith [p.1.2.1]
            exact mul_le_one₀ hc (p.2 i0).2.1 (p.2 i0).2.2⟩),
      hL.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
              (continuous_subtype_val.comp ((continuous_apply i0).comp continuous_snd))) _
        · simp only [Function.update_of_ne hj]
          exact (continuous_apply j).comp continuous_snd)⟩,
      fun u => by
        change hL (Function.update u i0 _) = hL u
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp
        · simp [Function.update_of_ne hj],
      fun u => by
        have hle : ((1 - (1 : ℝ)) + 1 * c) * (u i0 : ℝ) ≤ c := by nlinarith [(u i0).2.2]
        change (if ((1 - (1 : ℝ)) + 1 * c) * (u i0 : ℝ) ≤ c then _ else _) = hL' u
        rw [if_pos hle]
        change h _ = h _
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp
        · simp [Function.update_of_ne hj]⟩, ?_⟩⟩
    intro s u hu
    obtain ⟨j, hj⟩ := hu
    by_cases hji : j = i0
    · subst hji
      rcases hj with h0 | h1
      · change hL (Function.update u i0 _) = hL u
        refine Eq.trans ?_ (hL.2 u ⟨i0, Or.inl h0⟩).symm
        apply hL.2
        exact ⟨i0, Or.inl (Subtype.ext (by simp [h0]))⟩
      · have hge : c ≤ ((1 - (s : ℝ)) + (s : ℝ) * c) * (u i0 : ℝ) := by
          have : (u i0 : ℝ) = 1 := congrArg Subtype.val h1
          rw [this]; nlinarith [s.2.1, s.2.2]
        change (if ((1 - (s : ℝ)) + (s : ℝ) * c) * (u i0 : ℝ) ≤ c then _ else x₀) = hL u
        refine Eq.trans ?_ (hL.2 u ⟨i0, Or.inr h1⟩).symm
        split_ifs with hle
        · apply hcut
          change (Function.update u i0 _ i0 : ℝ) = c
          rw [Function.update_self]
          exact le_antisymm hle hge
        · rfl
    · change hL (Function.update u i0 _) = hL u
      refine Eq.trans ?_ (hL.2 u ⟨j, hj⟩).symm
      apply hL.2
      exact ⟨j, by simpa [Function.update_of_ne hji] using hj⟩
  -- 3. hR ~ hR'
  have h3 : (⟦hR⟧ : HomotopyGroup.Pi n X x₀) = ⟦hR'⟧ := by
    apply Quotient.sound
    refine ⟨⟨⟨⟨fun p => hR (Function.update p.2 i0
        ⟨1 - ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (1 - c)) * (1 - (p.2 i0 : ℝ)),
          by
            have hc : (1 - (p.1 : ℝ)) + (p.1 : ℝ) * (1 - c) ≤ 1 := by nlinarith [p.1.2.1]
            exact sub_nonneg.mpr (mul_le_one₀ hc (by linarith [(p.2 i0).2.2]) (by linarith [(p.2 i0).2.1])),
          by
            have hp : 0 ≤ ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (1 - c)) *
                (1 - (p.2 i0 : ℝ)) := mul_nonneg (by nlinarith [p.1.2.1, p.1.2.2])
                  (by linarith [(p.2 i0).2.2])
            linarith⟩),
      hR.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk
            (continuous_const.sub (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
              (continuous_const.sub (continuous_subtype_val.comp ((continuous_apply i0).comp continuous_snd))))) _
        · simp only [Function.update_of_ne hj]
          exact (continuous_apply j).comp continuous_snd)⟩,
      fun u => by
        change hR (Function.update u i0 _) = hR u
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp
        · simp [Function.update_of_ne hj],
      fun u => by
        have hge : c ≤ 1 - ((1 - (1 : ℝ)) + 1 * (1 - c)) * (1 - (u i0 : ℝ)) := by
          nlinarith [(u i0).2.1]
        change (if c ≤ 1 - ((1 - (1 : ℝ)) + 1 * (1 - c)) * (1 - (u i0 : ℝ)) then _ else _) = hR' u
        rw [if_pos hge]
        change h _ = h _
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp; ring
        · simp [Function.update_of_ne hj]⟩, ?_⟩⟩
    intro s u hu
    obtain ⟨j, hj⟩ := hu
    by_cases hji : j = i0
    · subst hji
      rcases hj with h0 | h1
      · have hle : 1 - ((1 - (s : ℝ)) + (s : ℝ) * (1 - c)) * (1 - (u i0 : ℝ)) ≤ c := by
          have : (u i0 : ℝ) = 0 := congrArg Subtype.val h0
          rw [this]; nlinarith [s.2.1, s.2.2]
        change (if c ≤ 1 - ((1 - (s : ℝ)) + (s : ℝ) * (1 - c)) * (1 - (u i0 : ℝ)) then _ else x₀) = hR u
        refine Eq.trans ?_ (hR.2 u ⟨i0, Or.inl h0⟩).symm
        split_ifs with hge
        · apply hcut
          change (Function.update u i0 _ i0 : ℝ) = c
          rw [Function.update_self]
          exact le_antisymm hle hge
        · rfl
      · change hR (Function.update u i0 _) = hR u
        refine Eq.trans ?_ (hR.2 u ⟨i0, Or.inr h1⟩).symm
        apply hR.2
        exact ⟨i0, Or.inr (Subtype.ext (by simp [h1]))⟩
    · change hR (Function.update u i0 _) = hR u
      refine Eq.trans ?_ (hR.2 u ⟨j, hj⟩).symm
      apply hR.2
      exact ⟨j, by simpa [Function.update_of_ne hji] using hj⟩
  rw [h1, h2, h3]
  exact (HomotopyGroup.mul_spec (N := Fin n) (X := X) (x := x₀)
    (i := i0) (p := hR') (q := hL')).symm.trans
      (@mul_comm (HomotopyGroup.Pi n X x₀) inferInstance ⟦hR'⟧ ⟦hL'⟧)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma prod_of_disjoint_slabs {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a b : ι → ℝ)
    (hab : ∀ k ∈ S, 0 < a k ∧ a k < b k ∧ b k < 1)
    (hdisj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → b k₁ < a k₂ ∨ b k₂ < a k₁)
    (h : GenLoop (Fin n) X x₀)
    (hsupp : ∀ u : Fin n → unitInterval,
      (∀ k ∈ S, ¬ (a k < (u ⟨0, by omega⟩ : ℝ) ∧ (u ⟨0, by omega⟩ : ℝ) < b k)) → h u = x₀)
    (hk : ι → GenLoop (Fin n) X x₀)
    (hhk : ∀ k ∈ S, ∀ u : Fin n → unitInterval,
      hk k u = if a k ≤ (u ⟨0, by omega⟩ : ℝ) ∧ (u ⟨0, by omega⟩ : ℝ) ≤ b k then h u else x₀) :
    (⟦h⟧ : HomotopyGroup.Pi n X x₀) = (∏ k ∈ S, (⟦hk k⟧ : HomotopyGroup.Pi n X x₀) : HomotopyGroup.Pi n X x₀) := by
  induction S using Finset.strongInduction generalizing h with
  | H S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨k₀, hk₀S, hk₀min⟩ := Finset.exists_min_image S a hS
      let i0 : Fin n := ⟨0, by omega⟩
      have hab0 := hab k₀ hk₀S
      have hlt_rest : ∀ k ∈ S.erase k₀, b k₀ < a k := by
        intro k hk'
        have hkS := Finset.mem_of_mem_erase hk'
        have hne := Finset.ne_of_mem_erase hk'
        rcases hdisj k₀ hk₀S k hkS hne.symm with h1 | h2
        · exact h1
        · exfalso
          have ha_le : a k₀ ≤ a k := hk₀min k hkS
          have habk := hab k hkS
          linarith
      have hcut : ∀ u : Fin n → unitInterval, (u i0 : ℝ) = b k₀ → h u = x₀ := by
        intro u hu
        apply hsupp u
        rintro k hkS ⟨ha1, hb1⟩
        by_cases hkk : k = k₀
        · subst hkk; exact (ne_of_lt hb1) hu
        · have := hlt_rest k (Finset.mem_erase.mpr ⟨hkk, hkS⟩)
          linarith
      have hsplit := split_at_hyperplane hn h (lt_trans hab0.1 hab0.2.1) hab0.2.2 hcut
      -- Let hL and hR be the two halves from split_at_hyperplane
      let hL := cutLeft i0 h (b k₀) hcut
      let hR := cutRight i0 h (b k₀) hcut
      change (⟦h⟧ : HomotopyGroup.Pi n X x₀) = @Mul.mul (HomotopyGroup.Pi n X x₀) inferInstance ⟦hL⟧ ⟦hR⟧ at hsplit
      have hhL : hL = hk k₀ := by
        ext u
        rw [hhk k₀ hk₀S u]
        change (if (u i0 : ℝ) ≤ b k₀ then h u else x₀) =
          if a k₀ ≤ (u i0 : ℝ) ∧ (u i0 : ℝ) ≤ b k₀ then h u else x₀
        split_ifs with h1 h2 h3
        · rfl
        · push Not at h2
          apply hsupp u
          rintro k hkS ⟨ha1, hb1⟩
          by_cases hkk : k = k₀
          · subst hkk
            exact (not_lt_of_ge h1) (h2 (le_of_lt ha1))
          · have := hlt_rest k (Finset.mem_erase.mpr ⟨hkk, hkS⟩)
            linarith
        · exact (h1 h3.2).elim
        · rfl
      have hR_eq : (⟦hR⟧ : HomotopyGroup.Pi n X x₀) =
          (∏ k ∈ S.erase k₀, (⟦hk k⟧ : HomotopyGroup.Pi n X x₀) : HomotopyGroup.Pi n X x₀) := by
        refine ih (S.erase k₀) (Finset.erase_ssubset hk₀S)
          (fun k hk' => hab k (Finset.mem_of_mem_erase hk'))
          (fun k₁ hk₁ k₂ hk₂ => hdisj k₁ (Finset.mem_of_mem_erase hk₁) k₂ (Finset.mem_of_mem_erase hk₂))
          hR ?_ ?_
        · intro u hu
          change (if b k₀ ≤ (u i0 : ℝ) then h u else x₀) = x₀
          split_ifs with hge
          · apply hsupp u
            rintro k hkS ⟨ha1, hb1⟩
            by_cases hkk : k = k₀
            · subst hkk; linarith
            · exact hu k (Finset.mem_erase.mpr ⟨hkk, hkS⟩) ⟨ha1, hb1⟩
          · rfl
        · intro k hk' u
          rw [hhk k (Finset.mem_of_mem_erase hk') u]
          have hbk := hlt_rest k hk'
          change (if a k ≤ (u i0 : ℝ) ∧ (u i0 : ℝ) ≤ b k then h u else x₀) =
            if a k ≤ (u i0 : ℝ) ∧ (u i0 : ℝ) ≤ b k then
              (if b k₀ ≤ (u i0 : ℝ) then h u else x₀) else x₀
          split_ifs with h1 h2
          · rfl
          · exfalso; linarith [h1.1]
          · rfl
      rw [hsplit, hhL, hR_eq, ← Finset.mul_prod_erase (M := HomotopyGroup.Pi n X x₀) S (fun k => ⟦hk k⟧) hk₀S] <;> rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      have hempty : (∏ k ∈ (∅ : Finset ι), (⟦hk k⟧ : HomotopyGroup.Pi n X x₀) :
          HomotopyGroup.Pi n X x₀) = 1 := Finset.prod_empty
      rw [hempty, HomotopyGroup.one_def]
      have heq : h = GenLoop.const := by
        ext u; exact hsupp u (fun _ hk => (Finset.notMem_empty _ hk).elim)
      rw [heq]

-- Continuation of Section 3 (radial expansion, bkMap homotopy, transpositions, Miracle Lemma)

-- 3.4: Radial expansion on Δ n and disjoint-interior additivity for τ ∘ hornMap

noncomputable def expandSimplex {n : ℕ} (p : Δ n) (hp : ∀ j : Fin (n + 1), 0 < p j)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) : C(unitInterval × Δ n, Δ n) :=
  let M : Δ n → ℝ := fun t =>
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => 1 - t j / p j)
  let alpha : unitInterval → ℝ := fun s => 1 + (s : ℝ) * (1 / lam - 1)
  let sc : unitInterval × Δ n → ℝ := fun q => alpha q.1 / max 1 (alpha q.1 * M q.2)
  ⟨fun q =>
    ⟨fun j => p j + sc q * (q.2 j - p j),
      fun j => by
        have h1 : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
        have halpha1 : 1 ≤ alpha q.1 := by dsimp only [alpha]; nlinarith [q.1.2.1]
        have hden : 0 < max 1 (alpha q.1 * M q.2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hscM : sc q * M q.2 ≤ 1 := by
          dsimp only [sc]
          rw [div_mul_eq_mul_div, div_le_one hden]
          exact le_max_right _ _
        have hsc0 : 0 ≤ sc q := div_nonneg (by linarith) (le_of_lt hden)
        have hj : 1 - q.2 j / p j ≤ M q.2 :=
          Finset.le_sup' (fun i : Fin (n + 1) => 1 - q.2 i / p i) (Finset.mem_univ j)
        have hcalc : p j + sc q * (q.2 j - p j) = p j * (1 - sc q * (1 - q.2 j / p j)) := by
          have hpj : p j ≠ 0 := ne_of_gt (hp j)
          field_simp [hpj]; ring
        dsimp only
        rw [hcalc]
        exact mul_nonneg (le_of_lt (hp j)) (by nlinarith),
      by
        have hsum : ∑ j : Fin (n + 1), (p j + sc q * (q.2 j - p j)) =
            (∑ j : Fin (n + 1), p j) + sc q * ((∑ j : Fin (n + 1), q.2 j) - ∑ j : Fin (n + 1), p j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hp1 : ∑ j : Fin (n + 1), p j = 1 := p.2.2
        have hq1 : ∑ j : Fin (n + 1), q.2 j = 1 := q.2.2.2
        rw [hsum, hp1, hq1, sub_self, mul_zero, add_zero]⟩,
    by
      have hM_cont : Continuous M :=
        continuous_finset_sup' Finset.univ_nonempty fun j _ =>
          continuous_const.sub (((continuous_apply j).comp
            (continuous_subtype_val : Continuous fun t : Δ n => (t : Fin (n + 1) → ℝ))).div_const (p j))
      have halpha_cont : Continuous alpha :=
        continuous_const.add (continuous_subtype_val.mul continuous_const)
      have hsc_cont : Continuous sc :=
        (halpha_cont.comp continuous_fst).div
          (continuous_const.max ((halpha_cont.comp continuous_fst).mul (hM_cont.comp continuous_snd)))
          (fun q => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
      exact Continuous.subtype_mk (continuous_pi fun j =>
        continuous_const.add (hsc_cont.mul
          (((continuous_apply j).comp
            ((continuous_subtype_val : Continuous fun t : Δ n => (t : Fin (n + 1) → ℝ)).comp continuous_snd)).sub
            continuous_const))) _⟩

lemma expandSimplex_zero {n : ℕ} (p : Δ n) (hp : ∀ j : Fin (n + 1), 0 < p j)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (t : Δ n) :
    expandSimplex p hp lam hlam0 hlam1 (0, t) = t := by
  ext j
  change p j + ((1 + (0 : ℝ) * (1 / lam - 1)) /
    max 1 ((1 + (0 : ℝ) * (1 / lam - 1)) *
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i))) * (t j - p j) = t j
  have hle : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i) ≤ 1 := by
    rw [Finset.sup'_le_iff]; intro i _
    have hti : 0 ≤ t i := t.2.1 i
    have := div_nonneg hti (le_of_lt (hp i)); linarith
  simp only [zero_mul, add_zero, one_mul, max_eq_left hle, div_one]
  ring

lemma expandSimplex_bd {n : ℕ} (p : Δ n) (hp : ∀ j : Fin (n + 1), 0 < p j)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (s : unitInterval) {t : Δ n}
    (ht : ∃ j : Fin (n + 1), t j = 0) :
    expandSimplex p hp lam hlam0 hlam1 (s, t) = t := by
  have hM1 : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i) = 1 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _
      have hti : 0 ≤ t i := t.2.1 i
      have := div_nonneg hti (le_of_lt (hp i)); linarith
    · obtain ⟨j, hj⟩ := ht
      calc (1 : ℝ) = 1 - t j / p j := by rw [hj, zero_div, sub_zero]
        _ ≤ _ := Finset.le_sup' (fun i : Fin (n + 1) => 1 - t i / p i) (Finset.mem_univ j)
  have h1 : 1 ≤ 1 + (s : ℝ) * (1 / lam - 1) := by
    have : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
    nlinarith [s.2.1]
  ext j
  change p j + ((1 + (s : ℝ) * (1 / lam - 1)) /
    max 1 ((1 + (s : ℝ) * (1 / lam - 1)) *
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i))) * (t j - p j) = t j
  rw [hM1, mul_one, max_eq_right h1, div_self (by linarith), one_mul]
  ring

lemma expandSimplex_one_bd_of_dist_ge {n : ℕ} (p : Δ n) (hp : ∀ j : Fin (n + 1), 0 < p j)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {t : Δ n} (hdist : lam ≤ dist t p) :
    ∃ j : Fin (n + 1), expandSimplex p hp lam hlam0 hlam1 (1, t) j = 0 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i)
  have hM_ge : lam ≤ M := by
    by_contra hlt
    push Not at hlt
    have hM_nonneg : 0 ≤ M := by
      by_contra h
      push Not at h
      have h1 : ∀ j : Fin (n + 1), p j < t j := fun j => by
        have hj : 1 - t j / p j < 0 :=
          lt_of_le_of_lt (Finset.le_sup' (fun i => 1 - t i / p i) (Finset.mem_univ j)) h
        exact (one_lt_div (hp j)).mp (by linarith)
      have hsum : ∑ j : Fin (n + 1), p j < ∑ j : Fin (n + 1), t j :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h1 j
      have hp1 : ∑ j : Fin (n + 1), p j = 1 := p.2.2
      have ht1 : ∑ j : Fin (n + 1), t j = 1 := t.2.2
      rw [hp1, ht1] at hsum; exact lt_irrefl 1 hsum
    have hdist_le : dist t p ≤ M := by
      change dist (t : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ) ≤ M
      rw [dist_pi_le_iff hM_nonneg]
      intro j
      rw [Real.dist_eq, abs_le]
      have hsub : ∀ i : Fin (n + 1), p i - t i ≤ p i * M := fun i => by
        have hi : 1 - t i / p i ≤ M :=
          Finset.le_sup' (fun r => 1 - t r / p r) (Finset.mem_univ i)
        have hpi : 0 < p i := hp i
        have := (mul_le_mul_of_nonneg_left hi (le_of_lt hpi))
        have hmul : p i * (1 - t i / p i) = p i - t i := by field_simp [ne_of_gt hpi]
        linarith
      constructor
      · have hpj : p j ≤ 1 := by
          have hp1 : ∑ i : Fin (n + 1), p i = 1 := p.2.2
          rw [← hp1]; exact Finset.single_le_sum (fun i _ => p.2.1 i) (Finset.mem_univ j)
        nlinarith [hsub j]
      · have htot : t j - p j = ∑ i ∈ Finset.univ.erase j, (p i - t i) := by
          have ht : ∑ i : Fin (n + 1), t i = 1 := t.2.2
          have hp2 : ∑ i : Fin (n + 1), p i = 1 := p.2.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at ht hp2
          rw [Finset.sum_sub_distrib]
          linarith
        rw [htot]
        calc ∑ i ∈ Finset.univ.erase j, (p i - t i)
            ≤ ∑ i ∈ Finset.univ.erase j, (p i * M) := Finset.sum_le_sum fun i _ => hsub i
          _ = (∑ i ∈ Finset.univ.erase j, p i) * M := by rw [← Finset.sum_mul]
          _ ≤ 1 * M := by
              have hle1 : ∑ i ∈ Finset.univ.erase j, p i ≤ 1 := by
                have hp1 : ∑ i : Fin (n + 1), p i = 1 := p.2.2
                rw [← hp1]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _)
                  (fun i _ _ => p.2.1 i)
              exact mul_le_mul_of_nonneg_right hle1 hM_nonneg
          _ = M := one_mul M
    linarith
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
    (fun i : Fin (n + 1) => 1 - t i / p i)
  refine ⟨j, ?_⟩
  change p j + ((1 + (1 : ℝ) * (1 / lam - 1)) /
    max 1 ((1 + (1 : ℝ) * (1 / lam - 1)) * M)) * (t j - p j) = 0
  have halpha : 1 + (1 : ℝ) * (1 / lam - 1) = 1 / lam := by ring
  rw [halpha]
  have hge1 : 1 ≤ (1 / lam) * M := by
    rw [one_div_mul_eq_div, one_le_div hlam0]; exact hM_ge
  rw [max_eq_right hge1]
  have hMpos : 0 < M := lt_of_lt_of_le hlam0 hM_ge
  have hpj : p j ≠ 0 := ne_of_gt (hp j)
  have hMj : M = 1 - t j / p j := hj
  rw [hMj] at hMpos ⊢
  have hd : p j - t j ≠ 0 := by
    intro heq
    have htj : t j = p j := by linarith
    rw [htj, div_self hpj, sub_self] at hMpos
    exact (lt_irrefl _ hMpos)
  field_simp [ne_of_gt hlam0, ne_of_gt hMpos, hpj, hd]
  <;> ring

-- 3.5: Affine deformation B_k^(s) homotopy

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma phiOf_bkMap_zero {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    (k : Fin (n + 1)) (f : C(Δ n, X))
    (hf : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f t = x₀)
    (g : C(Δ n, X))
    (hg_in : ∀ u : Δ n, g (bkMap k 0 u) = f u)
    (hg_out : ∀ t : Δ n, t ∉ region k → g t = x₀)
    (hg_bd : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → g t = x₀) :
    phiOf hn g hg_bd = phiOf hn f hf := by
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  let alpha (s : unitInterval) : ℝ := (1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ)
  let beta (s : unitInterval) : ℝ := (1 - (s : ℝ)) / (n + 1 : ℝ)
  have halpha_pos : ∀ s : unitInterval, 0 < alpha s := fun s => by
    have h1 : (1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ) = (1 + (n : ℝ) * (s : ℝ)) / (n + 1 : ℝ) := by
      field_simp [ne_of_gt hn1_pos]; ring
    dsimp only [alpha]; rw [h1]
    exact div_pos (by nlinarith [s.2.1]) hn1_pos
  have halpha_cont : Continuous alpha :=
    ((continuous_const.sub continuous_subtype_val).div_const _).add continuous_subtype_val
  have hbeta_cont : Continuous beta :=
    (continuous_const.sub continuous_subtype_val).div_const _
  let uRaw (p : unitInterval × Δ n) (j : Fin (n + 1)) : ℝ :=
    if j = k then p.2 k / alpha p.1 else p.2 j - beta p.1 * (p.2 k / alpha p.1)
  have huRaw_cont : ∀ j, Continuous (fun p => uRaw p j) := fun j => by
    dsimp only [uRaw]
    split_ifs
    · exact ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).div
        (halpha_cont.comp continuous_fst) (fun p => ne_of_gt (halpha_pos p.1))
    · exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).sub
        ((hbeta_cont.comp continuous_fst).mul
          (((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).div
            (halpha_cont.comp continuous_fst) (fun p => ne_of_gt (halpha_pos p.1))))
  have huRaw_sum : ∀ p : unitInterval × Δ n, ∑ j : Fin (n + 1), uRaw p j = 1 := fun p => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hk : uRaw p k = p.2 k / alpha p.1 := if_pos rfl
    have herase : ∑ j ∈ Finset.univ.erase k, uRaw p j =
        (∑ j ∈ Finset.univ.erase k, p.2 j) - (n : ℝ) * (beta p.1 * (p.2 k / alpha p.1)) := by
      calc ∑ j ∈ Finset.univ.erase k, uRaw p j
          = ∑ j ∈ Finset.univ.erase k, (p.2 j - beta p.1 * (p.2 k / alpha p.1)) :=
            Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
        _ = (∑ j ∈ Finset.univ.erase k, p.2 j) -
            ∑ _j ∈ Finset.univ.erase k, (beta p.1 * (p.2 k / alpha p.1)) :=
            Finset.sum_sub_distrib _ _
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hk, herase]
    have htot : ∑ j : Fin (n + 1), p.2 j = 1 := p.2.2.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
    have halp_eq : 1 - (n : ℝ) * beta p.1 = alpha p.1 := by
      dsimp only [alpha, beta]; field_simp [ne_of_gt hn1_pos]; ring
    have hcomb : p.2 k / alpha p.1 - (n : ℝ) * (beta p.1 * (p.2 k / alpha p.1)) = p.2 k := by
      calc p.2 k / alpha p.1 - (n : ℝ) * (beta p.1 * (p.2 k / alpha p.1))
          = (1 - (n : ℝ) * beta p.1) * (p.2 k / alpha p.1) := by ring
        _ = alpha p.1 * (p.2 k / alpha p.1) := by rw [halp_eq]
        _ = p.2 k := mul_div_cancel₀ _ (ne_of_gt (halpha_pos p.1))
    linarith
  classical
  let Hfun : unitInterval × Δ n → X := fun p =>
    if h : ∀ j : Fin (n + 1), 0 ≤ uRaw p j then
      f ⟨uRaw p, h, huRaw_sum p⟩
    else x₀
  have hH_cont : Continuous Hfun := by
    let D : Set (unitInterval × Δ n) := {p | ∀ j : Fin (n + 1), 0 ≤ uRaw p j}
    let E : Set (unitInterval × Δ n) := {p | ∃ j : Fin (n + 1), uRaw p j ≤ 0}
    refine continuous_of_closed_cover (A := fun b : Bool => if b then D else E) ?_ ?_ ?_
    · rintro (_ | _)
      · have hE : E = ⋃ j : Fin (n + 1), {p | uRaw p j ≤ 0} := by ext p; simp [E]
        rw [hE]
        exact isClosed_iUnion_of_finite fun j => isClosed_le (huRaw_cont j) continuous_const
      · have hD : D = ⋂ j : Fin (n + 1), {p | 0 ≤ uRaw p j} := by ext p; simp [D]
        rw [hD]
        exact isClosed_iInter fun j => isClosed_le continuous_const (huRaw_cont j)
    · ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases h : ∀ j, 0 ≤ uRaw p j
      · exact ⟨true, h⟩
      · push Not at h
        obtain ⟨j, hj⟩ := h
        exact ⟨false, ⟨j, le_of_lt hj⟩⟩
    · rintro (_ | _)
      · change ContinuousOn Hfun E
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : E.domRestrict Hfun = fun _ => x₀ := by
          ext p
          dsimp [Set.domRestrict, Hfun]
          split_ifs with h
          · obtain ⟨j, hj⟩ := p.2
            exact hf ⟨uRaw p.1, h, huRaw_sum p.1⟩ ⟨j, le_antisymm hj (h j)⟩
          · rfl
        rw [heq]; exact continuous_const
      · change ContinuousOn Hfun D
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : D.domRestrict Hfun = fun p => f ⟨uRaw p.1, p.2, huRaw_sum p.1⟩ := by
          ext p; dsimp [Set.domRestrict, Hfun]; exact dif_pos p.2
        rw [heq]
        exact f.continuous.comp (Continuous.subtype_mk
          (continuous_pi fun j => (huRaw_cont j).comp continuous_subtype_val) _)
  refine phiOf_eq_of_homotopy hn hg_bd hf ⟨Hfun, hH_cont⟩ ?_ ?_ ?_
  · intro t
    change Hfun (0, t) = g t
    have h0_iff : (∀ j : Fin (n + 1), 0 ≤ uRaw (0, t) j) ↔ t ∈ region k := by
      have ha0 : alpha 0 = 1 / (n + 1 : ℝ) := by simp [alpha]
      have hb0 : beta 0 = 1 / (n + 1 : ℝ) := by simp [beta]
      constructor
      · intro h j
        by_cases hjk : j = k
        · rw [hjk]
        · have hj := h j
          dsimp only [uRaw] at hj
          rw [if_neg hjk, ha0, hb0] at hj
          have hsimp : (1 / (n + 1 : ℝ)) * (t k / (1 / (n + 1 : ℝ))) = t k := by
            field_simp [ne_of_gt hn1_pos]
          linarith
      · intro ht j
        dsimp only [uRaw]
        split_ifs with hjk
        · rw [ha0]; exact div_nonneg (t.2.1 k) (by positivity)
        · rw [ha0, hb0]
          have hsimp : (1 / (n + 1 : ℝ)) * (t k / (1 / (n + 1 : ℝ))) = t k := by
            field_simp [ne_of_gt hn1_pos]
          linarith [ht j]
    dsimp only [Hfun]
    split_ifs with h
    · have ht : t ∈ region k := h0_iff.mp h
      let u : Δ n := ⟨uRaw (0, t), h, huRaw_sum (0, t)⟩
      have hbu : bkMap k 0 u = t := by
        have ha0 : alpha 0 = 1 / (n + 1 : ℝ) := by simp [alpha]
        have hb0 : beta 0 = 1 / (n + 1 : ℝ) := by simp [beta]
        ext j
        change (if j = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) * u k
          else u j + ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * u k) = t j
        have huk : u k = (n + 1 : ℝ) * t k := by
          change uRaw (0, t) k = _
          dsimp only [uRaw]; rw [if_pos rfl, ha0]
          field_simp [ne_of_gt hn1_pos]
        split_ifs with hjk
        · rw [hjk, huk]; field_simp [ne_of_gt hn1_pos]; ring
        · have huj : u j = t j - t k := by
            change uRaw (0, t) j = _
            dsimp only [uRaw]; rw [if_neg hjk, ha0, hb0]
            field_simp [ne_of_gt hn1_pos]
          rw [huj, huk]; field_simp [ne_of_gt hn1_pos]; ring
      exact (hg_in u).symm.trans (congrArg g hbu)
    · exact (hg_out t (mt h0_iff.mpr h)).symm
  · intro t
    change Hfun (1, t) = f t
    have hu1 : uRaw (1, t) = (t : Fin (n + 1) → ℝ) := by
      have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
      ext j
      dsimp only [uRaw, alpha, beta]
      rw [h1val]
      split_ifs with h
      · subst j; norm_num
      · norm_num
    have h1 : ∀ j, 0 ≤ uRaw (1, t) j := by rw [hu1]; exact t.2.1
    dsimp only [Hfun]
    rw [dif_pos h1]
    congr 1; ext j; exact congrFun hu1 j
  · intro s t ⟨m, hm⟩
    change Hfun (s, t) = x₀
    dsimp only [Hfun]
    split_ifs with h
    · apply hf ⟨uRaw (s, t), h, huRaw_sum (s, t)⟩
      refine ⟨m, ?_⟩
      by_cases hmk : m = k
      · subst hmk
        change uRaw (s, t) m = 0
        dsimp only [uRaw]; rw [if_pos rfl, hm, zero_div]
      · apply le_antisymm _ (h m)
        change uRaw (s, t) m ≤ 0
        dsimp only [uRaw]; rw [if_neg hmk, hm, zero_sub]
        have hb : 0 ≤ beta s := div_nonneg (by linarith [s.2.2]) (le_of_lt hn1_pos)
        have hd : 0 ≤ t k / alpha s := div_nonneg (t.2.1 k) (le_of_lt (halpha_pos s))
        nlinarith
    · rfl

-- 3.6: Transpositions = inverse in π_n(X, x₀)

noncomputable def boxRefl {n : ℕ} (j : Fin n) : Box n ≃ₜ Box n where
  toFun x i := if i = j then ⟨-(x i : ℝ), by linarith [(x i).2.2], by linarith [(x i).2.1]⟩ else x i
  invFun x i := if i = j then ⟨-(x i : ℝ), by linarith [(x i).2.2], by linarith [(x i).2.1]⟩ else x i
  left_inv x := by ext i; dsimp; split_ifs <;> simp
  right_inv x := by ext i; dsimp; split_ifs <;> simp
  continuous_toFun := continuous_pi fun i => by
    split_ifs
    · exact Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_apply i)).neg) _
    · exact continuous_apply i
  continuous_invFun := continuous_pi fun i => by
    split_ifs
    · exact Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_apply i)).neg) _
    · exact continuous_apply i

lemma genLoop_boxRefl_eq_symmAt {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (j : Fin n) (h : GenLoop (Fin n) X x₀) :
    (⟨h.1.comp ⟨fun u => boxEquivCube n (boxRefl j ((boxEquivCube n).symm u)),
      (boxEquivCube n).continuous_toFun.comp ((boxRefl j).continuous_toFun.comp
        (boxEquivCube n).continuous_invFun)⟩,
      fun u hu => by
        apply h.2
        change boxEquivCube n (boxRefl j ((boxEquivCube n).symm u)) ∈ Cube.boundary (Fin n)
        rw [boxEquivCube_mem_boundary]
        have hu' : ∃ i : Fin n, |(((boxEquivCube n).symm u) i : ℝ)| = 1 := by
          rw [← boxEquivCube_mem_boundary]; simpa using hu
        obtain ⟨i, hi⟩ := hu'
        refine ⟨i, ?_⟩
        dsimp [boxRefl]
        split_ifs
        · simpa [abs_neg] using hi
        · exact hi⟩ : GenLoop (Fin n) X x₀) = GenLoop.symmAt j h := by
  ext u
  rw [GenLoop.symmAt, GenLoop.coe_copy]
  change h _ = h _
  congr 1; ext i
  change ((boxEquivCube n (boxRefl j ((boxEquivCube n).symm u)) i : unitInterval) : ℝ) =
    ((if i = j then unitInterval.symm (u j) else u i : unitInterval) : ℝ)
  dsimp [boxEquivCube, boxRefl]
  split_ifs with hji
  · subst hji; change (-(2 * (u i : ℝ) - 1) + 1) / 2 = 1 - (u i : ℝ); ring
  · change ((2 * (u i : ℝ) - 1) + 1) / 2 = (u i : ℝ); ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma phiOf_swap_lt {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)] (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂)
    (f : C(Δ n, X)) (hf : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f t = x₀) :
    phiOf (by omega : 0 < n)
      (f.comp ⟨permSimplex (Equiv.swap j₁.castSucc j₂.castSucc),
        (permSimplex _).continuous_toFun⟩)
      (fun t ⟨m, hm⟩ => hf _ ⟨(Equiv.swap j₁.castSucc j₂.castSucc).symm m, by
        dsimp only [ContinuousMap.coe_mk]
        change t ((Equiv.swap j₁.castSucc j₂.castSucc) ((Equiv.swap j₁.castSucc j₂.castSucc).symm m)) = 0
        rw [Equiv.apply_symm_apply]; exact hm⟩) =
    (phiOf (by omega : 0 < n) f hf)⁻¹ := by
  have hn0 : 0 < n := by omega
  let e := simplexEquivBox hn0
  -- First show e (permSimplex (swap j₁.castSucc j₂.castSucc) t) swaps coords j₁ and j₂
  have hswap_e : ∀ t : Δ n, ∀ i : Fin n,
      (e (permSimplex (Equiv.swap j₁.castSucc j₂.castSucc) t) i : ℝ) =
      (e t (Equiv.swap j₁ j₂ i) : ℝ) := by
    intro t i
    let sw := Equiv.swap j₁ j₂
    let sw' := Equiv.swap j₁.castSucc j₂.castSucc
    have htoVec : toVec (permSimplex sw' t) = fun r => toVec t (sw r) := by
      ext r
      simp only [toVec, permSimplex, sw, sw']
      have heq : (Equiv.swap j₁.castSucc j₂.castSucc) r.castSucc = ((Equiv.swap j₁ j₂) r).castSucc := by
        by_cases h1 : r = j₁
        · subst h1; simp
        · by_cases h2 : r = j₂
          · subst h2; simp
          · have h1' : r.castSucc ≠ j₁.castSucc := fun h => h1 (Fin.castSucc_injective _ h)
            have h2' : r.castSucc ≠ j₂.castSucc := fun h => h2 (Fin.castSucc_injective _ h)
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
      change (n + 1 : ℝ) * t ((Equiv.swap j₁.castSucc j₂.castSucc) r.castSucc) - 1 =
        (n + 1 : ℝ) * t ((Equiv.swap j₁ j₂ r).castSucc) - 1
      rw [heq]
    have hpT : pT hn0 (fun r => toVec t (sw r)) = pT hn0 (toVec t) := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      unfold pT
      congr 1
      · apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro r _
          exact Finset.le_sup' (fun q => -toVec t q) (Finset.mem_univ (sw r))
        · rw [Finset.sup'_le_iff]; intro r _
          have := Finset.le_sup' (fun q => -toVec t (sw q)) (Finset.mem_univ (sw.symm r))
          rw [Equiv.apply_symm_apply] at this
          exact this
      · exact Equiv.sum_comp sw (fun r => toVec t r)
    have hpB : pB hn0 (fun r => toVec t (sw r)) = pB hn0 (toVec t) := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      unfold pB
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro r _
        exact Finset.le_sup' (fun q => |toVec t q|) (Finset.mem_univ (sw r))
      · rw [Finset.sup'_le_iff]; intro r _
        have := Finset.le_sup' (fun q => |toVec t (sw q)|) (Finset.mem_univ (sw.symm r))
        rw [Equiv.apply_symm_apply] at this
        exact this
    change vecToBoxVec hn0 (toVec (permSimplex sw' t)) i = vecToBoxVec hn0 (toVec t) (sw i)
    rw [htoVec]
    unfold vecToBoxVec
    rw [hpB, hpT]
    split_ifs <;> simp
  -- 2D rotation normalized in max norm
  let rotRaw (θ a b : ℝ) : ℝ × ℝ :=
    (a * Real.cos θ + b * Real.sin θ, -a * Real.sin θ + b * Real.cos θ)
  have hrot_norm_sq : ∀ θ a b : ℝ, (rotRaw θ a b).1 ^ 2 + (rotRaw θ a b).2 ^ 2 = a ^ 2 + b ^ 2 := by
    intro θ a b; dsimp only [rotRaw]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hrot_max_pos : ∀ θ a b : ℝ, max |a| |b| ≠ 0 →
      0 < max |(rotRaw θ a b).1| |(rotRaw θ a b).2| := by
    intro θ a b hab
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      by_contra h
      push Not at h
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      apply hab; simp [ha, hb]
    have hsq : 0 < (rotRaw θ a b).1 ^ 2 + (rotRaw θ a b).2 ^ 2 := by
      rw [hrot_norm_sq]; exact hpos
    by_contra h
    push Not at h
    have h1 : |(rotRaw θ a b).1| ≤ 0 := le_trans (le_max_left _ _) h
    have h2 : |(rotRaw θ a b).2| ≤ 0 := le_trans (le_max_right _ _) h
    have h1' : (rotRaw θ a b).1 = 0 := abs_nonpos_iff.mp h1
    have h2' : (rotRaw θ a b).2 = 0 := abs_nonpos_iff.mp h2
    rw [h1', h2'] at hsq; norm_num at hsq
  let rot2D (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
    let θ := p.1; let a := p.2.1; let b := p.2.2
    if max |a| |b| = 0 then (0, 0)
    else
      let r := rotRaw θ a b
      let sc := max |a| |b| / max |r.1| |r.2|
      (sc * r.1, sc * r.2)
  have hrot2D_max : ∀ θ a b : ℝ, max |(rot2D (θ, a, b)).1| |(rot2D (θ, a, b)).2| = max |a| |b| := by
    intro θ a b
    dsimp only [rot2D]
    split_ifs with h
    · simp [h]
    · have hm_pos : 0 < max |a| |b| := lt_of_le_of_ne (le_trans (abs_nonneg a) (le_max_left _ _)) (Ne.symm h)
      have hr_pos : 0 < max |(rotRaw θ a b).1| |(rotRaw θ a b).2| := hrot_max_pos θ a b h
      have hsc_pos : 0 ≤ max |a| |b| / max |(rotRaw θ a b).1| |(rotRaw θ a b).2| :=
        div_nonneg (le_of_lt hm_pos) (le_of_lt hr_pos)
      rw [abs_mul, abs_mul, abs_of_nonneg hsc_pos, ← mul_max_of_nonneg _ _ hsc_pos,
        div_mul_cancel₀ _ (ne_of_gt hr_pos)]
  have hrot2D_cont : Continuous rot2D := by
    rw [continuous_iff_continuousAt]
    rintro ⟨θ, a, b⟩
    by_cases hab : max |a| |b| = 0
    · have ha : a = 0 := abs_nonpos_iff.mp (hab ▸ le_max_left |a| |b|)
      have hb : b = 0 := abs_nonpos_iff.mp (hab ▸ le_max_right |a| |b|)
      subst ha; subst hb
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun q hq => ?_⟩
      have h0 : rot2D (θ, 0, 0) = (0, 0) := by simp [rot2D]
      rw [h0, Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs, hrot2D_max]
      have hq' := max_le_iff.mp (le_of_lt hq)
      have hq2 : max |q.2.1| |q.2.2| < ε := by
        have := lt_of_le_of_lt (le_max_right (dist q.1 θ) (dist q.2 (0, 0))) hq
        simpa [Prod.dist_eq, Real.dist_0_eq_abs] using this
      exact hq2
    · have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
          let r := rotRaw p.1 p.2.1 p.2.2
          let sc := max |p.2.1| |p.2.2| / max |r.1| |r.2|
          (sc * r.1, sc * r.2)) (θ, a, b) := by
        have hr1 : Continuous (fun p : ℝ × ℝ × ℝ => (rotRaw p.1 p.2.1 p.2.2).1) :=
          ((continuous_fst.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)).add
            ((continuous_snd.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst))
        have hr2 : Continuous (fun p : ℝ × ℝ × ℝ => (rotRaw p.1 p.2.1 p.2.2).2) :=
          (((continuous_fst.comp continuous_snd).neg).mul (Real.continuous_sin.comp continuous_fst)).add
            ((continuous_snd.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst))
        have hnum : Continuous (fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|) :=
          ((continuous_fst.comp continuous_snd).abs).max ((continuous_snd.comp continuous_snd).abs)
        have hden : Continuous (fun p : ℝ × ℝ × ℝ => max |(rotRaw p.1 p.2.1 p.2.2).1| |(rotRaw p.1 p.2.1 p.2.2).2|) :=
          hr1.abs.max hr2.abs
        have hsc : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
            max |p.2.1| |p.2.2| / max |(rotRaw p.1 p.2.1 p.2.2).1| |(rotRaw p.1 p.2.1 p.2.2).2|) (θ, a, b) :=
          hnum.continuousAt.div hden.continuousAt (ne_of_gt (hrot_max_pos θ a b hab))
        exact (hsc.mul hr1.continuousAt).prodMk (hsc.mul hr2.continuousAt)
      refine hcont.congr ?_
      have hopen : IsOpen ((fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|) ⁻¹' {0}ᶜ) :=
        isOpen_ne.preimage (((continuous_fst.comp continuous_snd).abs).max ((continuous_snd.comp continuous_snd).abs))
      filter_upwards [hopen.mem_nhds hab] with p hp
      have hp' : max |p.2.1| |p.2.2| ≠ 0 := hp
      dsimp only [rot2D]
      rw [if_neg hp']
  -- Build homotopy on Box n from boxRefl j₁ to boxSwap j₁ j₂
  let Rbox : C(unitInterval × Box n, Box n) :=
    ⟨fun p i =>
      let θ := (p.1 : ℝ) * (Real.pi / 2)
      let y := boxRefl j₁ p.2
      let r := rot2D (θ, (y j₁ : ℝ), (y j₂ : ℝ))
      if i = j₁ then ⟨r.1, by
        rw [Set.mem_Icc, ← abs_le]
        calc |r.1| ≤ max |r.1| |r.2| := le_max_left _ _
          _ = max |(y j₁ : ℝ)| |(y j₂ : ℝ)| := hrot2D_max _ _ _
          _ ≤ 1 := max_le (abs_le.mpr (y j₁).2) (abs_le.mpr (y j₂).2)⟩
      else if i = j₂ then ⟨r.2, by
        rw [Set.mem_Icc, ← abs_le]
        calc |r.2| ≤ max |r.1| |r.2| := le_max_right _ _
          _ = max |(y j₁ : ℝ)| |(y j₂ : ℝ)| := hrot2D_max _ _ _
          _ ≤ 1 := max_le (abs_le.mpr (y j₁).2) (abs_le.mpr (y j₂).2)⟩
      else y i,
      continuous_pi fun i => by
        let yCont : Continuous (fun p : unitInterval × Box n => boxRefl j₁ p.2) :=
          (boxRefl j₁).continuous_toFun.comp continuous_snd
        let rCont : Continuous (fun p : unitInterval × Box n =>
            rot2D ((p.1 : ℝ) * (Real.pi / 2), (boxRefl j₁ p.2 j₁ : ℝ), (boxRefl j₁ p.2 j₂ : ℝ))) :=
          hrot2D_cont.comp (Continuous.prodMk
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
            (Continuous.prodMk
              (continuous_subtype_val.comp ((continuous_apply j₁).comp yCont))
              (continuous_subtype_val.comp ((continuous_apply j₂).comp yCont))))
        by_cases h1 : i = j₁
        · simp only [h1, ↓reduceIte]
          exact Continuous.subtype_mk (continuous_fst.comp rCont) _
        · by_cases h2 : i = j₂
          · simp only [h1, h2, Ne.symm hne, ↓reduceIte]
            exact Continuous.subtype_mk (continuous_snd.comp rCont) _
          · simp only [h1, h2, ↓reduceIte]
            exact (continuous_apply i).comp yCont⟩
  -- Use Rbox to equate phiOf (f ∘ swap) with (phiOf f)⁻¹
  unfold phiOf
  rw [HomotopyGroup.inv_spec (i := j₁), ← genLoop_boxRefl_eq_symmAt j₁ (toGenLoop hn0 f hf)]
  symm
  apply Quotient.sound
  refine ⟨⟨⟨⟨fun p => f (e.symm (Rbox (p.1, (boxEquivCube n).symm p.2))),
    f.continuous.comp (e.continuous_invFun.comp (Rbox.continuous.comp
      (Continuous.prodMk continuous_fst ((boxEquivCube n).continuous_invFun.comp continuous_snd))))⟩,
    fun u => by
      change f (e.symm (Rbox (0, (boxEquivCube n).symm u))) =
        f (e.symm ((boxEquivCube n).symm (boxEquivCube n (boxRefl j₁ ((boxEquivCube n).symm u)))))
      rw [Homeomorph.symm_apply_apply]
      congr 2; ext i
      dsimp only [Rbox, ContinuousMap.coe_mk]
      change _ = _
      have h0val : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [h0val, zero_mul]
      let y := boxRefl j₁ ((boxEquivCube n).symm u)
      have h0 : rot2D (0, (y j₁ : ℝ), (y j₂ : ℝ)) = ((y j₁ : ℝ), (y j₂ : ℝ)) := by
        dsimp only [rot2D, rotRaw]
        simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add, neg_zero]
        split_ifs with h
        · have h1 : (y j₁ : ℝ) = 0 := abs_nonpos_iff.mp (h ▸ le_max_left _ _)
          have h2 : (y j₂ : ℝ) = 0 := abs_nonpos_iff.mp (h ▸ le_max_right _ _)
          exact Prod.ext h1.symm h2.symm
        · rw [div_self h, one_mul, one_mul]
      split_ifs with h1 h2
      · subst h1; exact congrArg Prod.fst h0
      · subst h2; exact congrArg Prod.snd h0
      · rfl,
    fun u => by
      change f (e.symm (Rbox (1, (boxEquivCube n).symm u))) =
        f (permSimplex (Equiv.swap j₁.castSucc j₂.castSucc) (e.symm ((boxEquivCube n).symm u)))
      congr 1
      apply e.injective
      rw [e.apply_symm_apply]
      ext i
      rw [hswap_e]
      dsimp only [Rbox, ContinuousMap.coe_mk]
      have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1val, one_mul]
      let x := (boxEquivCube n).symm u
      let y := boxRefl j₁ x
      have hy1 : (y j₁ : ℝ) = -(x j₁ : ℝ) := by simp [y, boxRefl]
      have hy2 : (y j₂ : ℝ) = (x j₂ : ℝ) := by simp [y, boxRefl, hne.symm]
      have hpi : rot2D (Real.pi / 2, (y j₁ : ℝ), (y j₂ : ℝ)) = ((x j₂ : ℝ), (x j₁ : ℝ)) := by
        dsimp only [rot2D, rotRaw]
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two, hy1, hy2]
        simp only [mul_zero, mul_one, zero_add, add_zero, neg_neg, abs_neg]
        split_ifs with h
        · have h1 : (x j₁ : ℝ) = 0 := abs_nonpos_iff.mp (h ▸ le_max_left _ _)
          have h2 : (x j₂ : ℝ) = 0 := abs_nonpos_iff.mp (h ▸ le_max_right _ _)
          exact Prod.ext h2.symm h1.symm
        · rw [max_comm |(x j₂ : ℝ)| |(x j₁ : ℝ)|, div_self h, one_mul, one_mul]
      have hex : (e (e.symm x) (Equiv.swap j₁ j₂ i) : ℝ) = (x (Equiv.swap j₁ j₂ i) : ℝ) := by
        rw [e.apply_symm_apply]
      rw [hex]
      split_ifs with h1 h2
      · subst h1; simp only [Equiv.swap_apply_left]; exact congrArg Prod.fst hpi
      · subst h2; simp only [Equiv.swap_apply_right]; exact congrArg Prod.snd hpi
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [y, boxRefl, h1, x]⟩, ?_⟩⟩
  intro s u hu
  let x := (boxEquivCube n).symm u
  have hx_bd : ∃ i : Fin n, |(x i : ℝ)| = 1 := by
    rw [← boxEquivCube_mem_boundary]; simpa [x] using hu
  have hR_bd : ∃ i : Fin n, |(Rbox (s, x) i : ℝ)| = 1 := by
    obtain ⟨i, hi⟩ := hx_bd
    by_cases h1 : i = j₁ ∨ i = j₂
    · let y := boxRefl j₁ x
      have hmax : max |(y j₁ : ℝ)| |(y j₂ : ℝ)| = 1 := by
        apply le_antisymm (max_le (abs_le.mpr (y j₁).2) (abs_le.mpr (y j₂).2))
        rcases h1 with rfl | rfl
        · have : |(y i : ℝ)| = 1 := by simpa [y, boxRefl, abs_neg] using hi
          exact (ge_of_eq this).trans (le_max_left _ _)
        · have : |(y i : ℝ)| = 1 := by simpa [y, boxRefl, hne.symm] using hi
          exact (ge_of_eq this).trans (le_max_right _ _)
      have hrmax := hrot2D_max ((s : ℝ) * (Real.pi / 2)) (y j₁ : ℝ) (y j₂ : ℝ)
      rw [hmax] at hrmax
      rcases max_choice |(rot2D ((s : ℝ) * (Real.pi / 2), (y j₁ : ℝ), (y j₂ : ℝ))).1|
        |(rot2D ((s : ℝ) * (Real.pi / 2), (y j₁ : ℝ), (y j₂ : ℝ))).2| with hm | hm
      · refine ⟨j₁, ?_⟩; dsimp only [Rbox, ContinuousMap.coe_mk]; rw [if_pos rfl]; linarith
      · refine ⟨j₂, ?_⟩; dsimp only [Rbox, ContinuousMap.coe_mk]; rw [if_neg hne.symm, if_pos rfl]; linarith
    · push Not at h1
      refine ⟨i, ?_⟩
      dsimp only [Rbox, ContinuousMap.coe_mk]
      rw [if_neg h1.1, if_neg h1.2]
      simpa [boxRefl, h1.1] using hi
  have hL : f (e.symm (Rbox (s, x))) = x₀ := by
    apply hf
    rw [← simplexEquivBox_boundary_iff hn0]
    simpa [e] using hR_bd
  have hR : (GenLoop.symmAt j₁ (toGenLoop hn0 f hf)) u = x₀ := by
    exact (GenLoop.symmAt j₁ (toGenLoop hn0 f hf)).2 u hu
  rw [← genLoop_boxRefl_eq_symmAt j₁ (toGenLoop hn0 f hf)] at hR
  exact hL.trans hR.symm

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma phiOf_swap_last {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)]
    (f : C(Δ n, X)) (hf : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f t = x₀) :
    let ilast : Fin n := ⟨n - 1, by omega⟩
    phiOf (by omega : 0 < n)
      (f.comp ⟨permSimplex (Equiv.swap ilast.castSucc (Fin.last n)),
        (permSimplex _).continuous_toFun⟩)
      (fun t ⟨m, hm⟩ => hf _ ⟨(Equiv.swap ilast.castSucc (Fin.last n)).symm m, by
        dsimp only [ContinuousMap.coe_mk]
        change t ((Equiv.swap ilast.castSucc (Fin.last n)) ((Equiv.swap ilast.castSucc (Fin.last n)).symm m)) = 0
        rw [Equiv.apply_symm_apply]; exact hm⟩) =
    (phiOf (by omega : 0 < n) f hf)⁻¹ := by
  intro ilast
  have hn0 : 0 < n := by omega
  let e := simplexEquivBox hn0
  -- M_s involution on Fin n → ℝ
  let M (s : unitInterval) (w : Fin n → ℝ) : Fin n → ℝ :=
    fun i => if i = ilast then -((s : ℝ) * (∑ j ∈ Finset.univ.erase ilast, w j) + w ilast) else w i
  have hM_invol : ∀ s w, M s (M s w) = w := by
    intro s w; ext i
    by_cases hi : i = ilast
    · subst hi
      dsimp only [M]
      rw [if_pos rfl, if_pos rfl]
      have hsum : ∑ j ∈ Finset.univ.erase ilast, (if j = ilast then
          -((s : ℝ) * (∑ r ∈ Finset.univ.erase ilast, w r) + w ilast) else w j) =
          ∑ j ∈ Finset.univ.erase ilast, w j :=
        Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      rw [hsum]; ring
    · dsimp only [M]
      rw [if_neg hi, if_neg hi]
  have hM_cont : Continuous (fun p : unitInterval × (Fin n → ℝ) => M p.1 p.2) := by
    refine continuous_pi fun i => ?_
    dsimp only [M]
    by_cases hi : i = ilast
    · simp only [hi, ↓reduceIte]
      have hsnd : Continuous (fun p : unitInterval × (Fin n → ℝ) => p.2) := continuous_snd
      exact (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_finsetSum _ fun j _ => (continuous_apply j).comp hsnd)).add
        ((continuous_apply ilast).comp hsnd)).neg
    · simp only [hi, ↓reduceIte]
      exact (continuous_apply i).comp (continuous_snd : Continuous fun p : unitInterval × (Fin n → ℝ) => p.2)
  have hM_pB_cont : Continuous (fun p : unitInterval × (Fin n → ℝ) => pB hn0 (M p.1 p.2)) :=
    (continuous_pB hn0).comp hM_cont
  have hM_pB_ne : ∀ s w, pB hn0 w ≠ 0 → pB hn0 (M s w) ≠ 0 := fun s w hw h => by
    have h0 : M s w = 0 := (pB_eq_zero_iff hn0 _).mp h
    have hw0 : w = 0 := by rw [← hM_invol s w, h0]; ext i; simp [M]
    exact hw ((pB_eq_zero_iff hn0 w).mpr hw0)
  let N (p : unitInterval × (Fin n → ℝ)) : Fin n → ℝ :=
    if pB hn0 p.2 = 0 then 0 else (pB hn0 p.2 / pB hn0 (M p.1 p.2)) • M p.1 p.2
  have hN_pB : ∀ s w, pB hn0 (N (s, w)) = pB hn0 w := fun s w => by
    dsimp only [N]
    split_ifs with h
    · rw [(pB_eq_zero_iff hn0 0).mpr rfl, h]
    · have h1 : 0 < pB hn0 w := lt_of_le_of_ne (pB_nonneg hn0 w) (Ne.symm h)
      have h2 : 0 < pB hn0 (M s w) := lt_of_le_of_ne (pB_nonneg hn0 _) (Ne.symm (hM_pB_ne s w h))
      rw [pB_smul hn0 (div_nonneg (le_of_lt h1) (le_of_lt h2)), div_mul_cancel₀ _ (ne_of_gt h2)]
  have hN_cont : Continuous N := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, w⟩
    by_cases hw : pB hn0 w = 0
    · have hw0 : w = 0 := (pB_eq_zero_iff hn0 w).mp hw
      subst hw0
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun q hq => ?_⟩
      have h0 : N (s, 0) = 0 := by simp [N, (pB_eq_zero_iff hn0 0).mpr rfl]
      rw [h0, dist_zero_eq_pB hn0, hN_pB, ← dist_zero_eq_pB hn0]
      exact lt_of_le_of_lt (le_max_right (dist q.1 s) (dist q.2 0)) hq
    · have hcont : ContinuousAt (fun p : unitInterval × (Fin n → ℝ) =>
          (pB hn0 p.2 / pB hn0 (M p.1 p.2)) • M p.1 p.2) (s, w) :=
        (((continuous_pB hn0).comp continuous_snd).continuousAt.div
          hM_pB_cont.continuousAt (hM_pB_ne s w hw)).smul hM_cont.continuousAt
      refine hcont.congr ?_
      have hopen : IsOpen ((fun p : unitInterval × (Fin n → ℝ) => pB hn0 p.2) ⁻¹' {0}ᶜ) :=
        isOpen_ne.preimage ((continuous_pB hn0).comp continuous_snd)
      filter_upwards [hopen.mem_nhds hw] with p hp
      have hp' : pB hn0 p.2 ≠ 0 := hp
      dsimp only [N]; rw [if_neg hp']
  let Nbox : C(unitInterval × Box n, Box n) :=
    ⟨fun p i => ⟨N (p.1, fun j => (p.2 j : ℝ)) i, by
      rw [Set.mem_Icc, ← abs_le]
      calc |N (p.1, fun j => (p.2 j : ℝ)) i|
          ≤ pB hn0 (N (p.1, fun j => (p.2 j : ℝ))) := abs_le_pB hn0 _ i
        _ = pB hn0 (fun j => (p.2 j : ℝ)) := hN_pB _ _
        _ ≤ 1 := by
            unfold pB; rw [Finset.sup'_le_iff]
            intro j _; exact abs_le.mpr (p.2 j).2⟩,
      continuous_pi fun i => Continuous.subtype_mk
        ((continuous_apply i).comp (hN_cont.comp (Continuous.prodMk continuous_fst
          (continuous_pi fun j => continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))))) _⟩
  -- Key identity: M 1 preserves pT and satisfies M 1 (toVec t) = toVec (permSimplex swap t)
  have hM1_toVec : ∀ t : Δ n, M 1 (toVec t) = toVec (permSimplex (Equiv.swap ilast.castSucc (Fin.last n)) t) := by
    intro t; ext i
    dsimp only [M, toVec, permSimplex, Equiv.coe_fn_mk]
    split_ifs with hi
    · subst hi
      change _ = (n + 1 : ℝ) * t (Equiv.swap ilast.castSucc (Fin.last n) ilast.castSucc) - 1
      rw [Equiv.swap_apply_left]
      have hsum : ∑ j : Fin n, ((n + 1 : ℝ) * t j.castSucc - 1) =
          (n + 1 : ℝ) * (∑ j : Fin n, t j.castSucc) - (n : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have htot : ∑ j : Fin (n + 1), t j = 1 := t.2.2
      rw [Fin.sum_univ_castSucc] at htot
      have herase := Finset.add_sum_erase Finset.univ (fun j : Fin n => (n + 1 : ℝ) * t j.castSucc - 1)
        (Finset.mem_univ ilast)
      have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1val, one_mul]
      nlinarith
    · have hne1 : i.castSucc ≠ ilast.castSucc := fun h => hi (Fin.castSucc_injective _ h)
      have hne2 : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      change _ = (n + 1 : ℝ) * t (Equiv.swap ilast.castSucc (Fin.last n) i.castSucc) - 1
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hM1_pT : ∀ v : Fin n → ℝ, pT hn0 (M 1 v) = pT hn0 v := fun v => by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have hsum_v : ∑ j : Fin n, v j = v ilast + ∑ j ∈ Finset.univ.erase ilast, v j :=
      (Finset.add_sum_erase Finset.univ v (Finset.mem_univ ilast)).symm
    have hsum_Mv : ∑ j : Fin n, M 1 v j = -v ilast := by
      rw [← Finset.add_sum_erase Finset.univ (M 1 v) (Finset.mem_univ ilast)]
      have h1 : M 1 v ilast = -(∑ j ∈ Finset.univ.erase ilast, v j + v ilast) := by
        simp [M] <;> ring
      have h2 : ∑ j ∈ Finset.univ.erase ilast, M 1 v j = ∑ j ∈ Finset.univ.erase ilast, v j :=
        Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      rw [h1, h2]; ring
    have hneg_ilast : -(M 1 v ilast) = ∑ j : Fin n, v j := by
      rw [hsum_v]
      simp [M, add_comm]
    have hle : ∀ u : Fin n → ℝ, pT hn0 (M 1 u) ≤ pT hn0 u := fun u => by
      unfold pT
      rw [max_le_iff]
      constructor
      · rw [Finset.sup'_le_iff]
        intro j _
        by_cases hj : j = ilast
        · subst hj
          have : -(M 1 u ilast) = ∑ r : Fin n, u r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast)]
            simp [M, add_comm]
          rw [this]; exact le_max_right _ _
        · have : M 1 u j = u j := if_neg hj
          rw [this]; exact le_trans (Finset.le_sup' (fun r => -u r) (Finset.mem_univ j)) (le_max_left _ _)
      · have hsum_Mu : ∑ r : Fin n, M 1 u r = -u ilast := by
          rw [← Finset.add_sum_erase Finset.univ (M 1 u) (Finset.mem_univ ilast)]
          have h1 : M 1 u ilast = -(∑ r ∈ Finset.univ.erase ilast, u r + u ilast) := by simp [M] <;> ring
          have h2 : ∑ r ∈ Finset.univ.erase ilast, M 1 u r = ∑ r ∈ Finset.univ.erase ilast, u r :=
            Finset.sum_congr rfl fun r hr => if_neg (Finset.ne_of_mem_erase hr)
          rw [h1, h2]; ring
        rw [hsum_Mu]
        exact le_trans (Finset.le_sup' (fun r => -u r) (Finset.mem_univ ilast)) (le_max_left _ _)
    exact le_antisymm (hle v) (by simpa [hM_invol 1 v] using hle (M 1 v))
  have hM1_smul : ∀ (c : ℝ) (v : Fin n → ℝ), M 1 (c • v) = c • M 1 v := by
    intro c v; ext i; dsimp only [M, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1val, one_mul, ← Finset.mul_sum]; ring
    · rfl
  -- Homotopy connecting boxRefl ilast to e ∘ swap ∘ e⁻¹
  unfold phiOf
  rw [HomotopyGroup.inv_spec (i := ilast), ← genLoop_boxRefl_eq_symmAt ilast (toGenLoop hn0 f hf)]
  symm
  apply Quotient.sound
  refine ⟨⟨⟨⟨fun p => f (e.symm (Nbox (p.1, (boxEquivCube n).symm p.2))),
    f.continuous.comp (e.continuous_invFun.comp (Nbox.continuous.comp
      (Continuous.prodMk continuous_fst ((boxEquivCube n).continuous_invFun.comp continuous_snd))))⟩,
    fun u => by
      change f (e.symm (Nbox (0, (boxEquivCube n).symm u))) =
        f (e.symm ((boxEquivCube n).symm (boxEquivCube n (boxRefl ilast ((boxEquivCube n).symm u)))))
      rw [Homeomorph.symm_apply_apply]
      congr 2; ext i
      let w : Fin n → ℝ := fun j => (((boxEquivCube n).symm u) j : ℝ)
      have hM0 : M 0 w = fun j => (boxRefl ilast ((boxEquivCube n).symm u) j : ℝ) := by
        funext j
        by_cases hj : j = ilast
        · subst j
          simp [M, boxRefl, w]
        · simp [M, boxRefl, w, hj]
      have hpB0 : pB hn0 (M 0 w) = pB hn0 w := by
        haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
        unfold pB
        refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_
        dsimp only [M]; split_ifs with hj <;> simp [abs_neg, hj]
      change N (0, w) i = (boxRefl ilast ((boxEquivCube n).symm u) i : ℝ)
      dsimp only [N]
      split_ifs with h
      · have hw0 : w = 0 := (pB_eq_zero_iff hn0 w).mp h
        rw [← congrFun hM0 i, hw0]
        simp [M]
      · rw [hpB0, div_self h, one_smul, hM0],
    fun u => by
      change f (e.symm (Nbox (1, (boxEquivCube n).symm u))) =
        f (permSimplex (Equiv.swap ilast.castSucc (Fin.last n)) (e.symm ((boxEquivCube n).symm u)))
      congr 1
      apply e.injective
      rw [e.apply_symm_apply]
      let x := (boxEquivCube n).symm u
      let w : Fin n → ℝ := fun j => (x j : ℝ)
      ext i
      change N (1, w) i = vecToBoxVec hn0 (toVec (permSimplex (Equiv.swap ilast.castSucc (Fin.last n)) (e.symm x))) i
      rw [← hM1_toVec]
      have htv : toVec (e.symm x) = boxVecToVec hn0 w := by
        change toVec ⟨fromVec (boxVecToVec hn0 w), _⟩ = boxVecToVec hn0 w
        exact toVec_fromVec _ _
      rw [htv]
      by_cases hw : pB hn0 w = 0
      · have hw0 : w = 0 := (pB_eq_zero_iff hn0 w).mp hw
        have hbv0 : boxVecToVec hn0 w = 0 := by
          rw [hw0]; simp [boxVecToVec, (pT_eq_zero_iff hn0 0).mpr rfl]
        have hM0 : M 1 (boxVecToVec hn0 w) = 0 := by rw [hbv0]; ext j; simp [M]
        rw [hM0]
        simp [N, vecToBoxVec, hw, (pB_eq_zero_iff hn0 0).mpr rfl]
      · have hpt_ne : pT hn0 w ≠ 0 := by
          intro h; exact hw ((pB_eq_zero_iff hn0 w).mpr ((pT_eq_zero_iff hn0 w).mp h))
        have hpb_pos : 0 < pB hn0 w := lt_of_le_of_ne (pB_nonneg hn0 w) (Ne.symm hw)
        have hpt_pos : 0 < pT hn0 w := lt_of_le_of_ne (pT_nonneg hn0 w) (Ne.symm hpt_ne)
        let c : ℝ := pB hn0 w / pT hn0 w
        have hc_pos : 0 < c := div_pos hpb_pos hpt_pos
        have hbv : boxVecToVec hn0 w = c • w := if_neg hpt_ne
        rw [hbv, hM1_smul]
        have hMne : pB hn0 (M 1 w) ≠ 0 := hM_pB_ne 1 w hw
        have hMpos : 0 < pB hn0 (M 1 w) := lt_of_le_of_ne (pB_nonneg hn0 _) (Ne.symm hMne)
        have h1 : pB hn0 (c • M 1 w) = c * pB hn0 (M 1 w) := pB_smul hn0 (le_of_lt hc_pos) _
        have h2 : pT hn0 (c • M 1 w) = pB hn0 w := by
          rw [pT_smul hn0 (le_of_lt hc_pos), hM1_pT]
          exact div_mul_cancel₀ _ hpt_ne
        dsimp only [N, vecToBoxVec]
        rw [if_neg hw, if_neg (by rw [h1]; positivity), h1, h2, smul_smul]
        have hsc : pB hn0 w / (c * pB hn0 (M 1 w)) * c = pB hn0 w / pB hn0 (M 1 w) := by
          field_simp [ne_of_gt hc_pos, hMne]
        rw [hsc]⟩, ?_⟩⟩
  intro s u hu
  let x := (boxEquivCube n).symm u
  let w : Fin n → ℝ := fun j => (x j : ℝ)
  have hx_bd : pB hn0 w = 1 := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have hbd : ∃ i : Fin n, |(x i : ℝ)| = 1 := by
      rw [← boxEquivCube_mem_boundary]; simpa [x] using hu
    apply le_antisymm
    · unfold pB; rw [Finset.sup'_le_iff]; intro j _; exact abs_le.mpr (x j).2
    · obtain ⟨i, hi⟩ := hbd; rw [← hi]; exact abs_le_pB hn0 w i
  have hN_bd : ∃ i : Fin n, |(Nbox (s, x) i : ℝ)| = 1 := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have hpB1 : pB hn0 (N (s, w)) = 1 := by rw [hN_pB, hx_bd]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n))
      (fun j => |N (s, w) j|)
    exact ⟨i, by change |N (s, w) i| = 1; rw [← hi]; exact hpB1⟩
  have hL : f (e.symm (Nbox (s, x))) = x₀ := by
    apply hf
    rw [← simplexEquivBox_boundary_iff hn0]
    simpa [e] using hN_bd
  have hR : (GenLoop.symmAt ilast (toGenLoop hn0 f hf)) u = x₀ :=
    (GenLoop.symmAt ilast (toGenLoop hn0 f hf)).2 u hu
  rw [← genLoop_boxRefl_eq_symmAt ilast (toGenLoop hn0 f hf)] at hR
  exact hL.trans hR.symm

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma phiOf_cyclePerm_symm {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)] :
    ∀ (k : ℕ) (hk : k ≤ n) (f : C(Δ n, X))
      (hf : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f t = x₀),
      phiOf (by omega : 0 < n)
        (f.comp ⟨(permSimplex (cyclePerm k hk)).symm, (permSimplex (cyclePerm k hk)).continuous_invFun⟩)
        (fun t ⟨m, hm⟩ => hf _ ⟨cyclePerm k hk m, by
          change t ((cyclePerm k hk).symm (cyclePerm k hk m)) = 0
          simpa using hm⟩) =
      (phiOf (by omega : 0 < n) f hf) ^ ((-1 : ℤ) ^ k) := by
  intro k
  induction k with
  | zero =>
    intro hk f hf
    simp only [pow_zero, zpow_one]
    rfl
  | succ k ih =>
    intro hk f hf
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    let f' : C(Δ n, X) := f.comp ⟨(permSimplex (cyclePerm k (Nat.le_of_succ_le hk))).symm,
      (permSimplex (cyclePerm k (Nat.le_of_succ_le hk))).continuous_invFun⟩
    have hf' : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f' t = x₀ := fun t ⟨m, hm⟩ =>
      hf _ ⟨cyclePerm k (Nat.le_of_succ_le hk) m, by
        change t ((cyclePerm k (Nat.le_of_succ_le hk)).symm (cyclePerm k (Nat.le_of_succ_le hk) m)) = 0
        simpa using hm⟩
    have hcomp : f.comp ⟨(permSimplex (cyclePerm (k + 1) hk)).symm, (permSimplex (cyclePerm (k + 1) hk)).continuous_invFun⟩ =
        f'.comp ⟨permSimplex sw, (permSimplex sw).continuous_toFun⟩ := by
      ext t
      change f ((permSimplex (cyclePerm k (Nat.le_of_succ_le hk) * sw)).symm t) =
        f ((permSimplex (cyclePerm k (Nat.le_of_succ_le hk))).symm (permSimplex sw t))
      congr 1
    have hsw_bd : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) →
        (f'.comp ⟨permSimplex sw, (permSimplex sw).continuous_toFun⟩) t = x₀ := by
      rintro t ⟨j, hj⟩
      apply hf' (permSimplex sw t)
      exact ⟨sw.symm j, by change t (sw (sw.symm j)) = 0; simpa using hj⟩
    have hswap_eq : phiOf (by omega : 0 < n)
        (f'.comp ⟨permSimplex sw, (permSimplex sw).continuous_toFun⟩) hsw_bd =
        (phiOf (by omega : 0 < n) f' hf')⁻¹ := by
      by_cases hkn : k + 1 < n
      · let j₁ : Fin n := ⟨k, by omega⟩
        let j₂ : Fin n := ⟨k + 1, hkn⟩
        have hsw_eq : sw = Equiv.swap j₁.castSucc j₂.castSucc := rfl
        have hne : j₁ ≠ j₂ := fun h => by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
        simpa only [hsw_eq] using phiOf_swap_lt hn j₁ j₂ hne f' hf'
      · have hkeq : k = n - 1 := by omega
        let ilast : Fin n := ⟨n - 1, by omega⟩
        have hsw_eq : sw = Equiv.swap ilast.castSucc (Fin.last n) := by
          dsimp only [sw, ilast, Fin.last, Fin.castSucc]
          congr 1 <;> apply Fin.ext <;> dsimp <;> omega
        simpa only [hsw_eq] using phiOf_swap_last hn f' hf'
    have hih := ih (Nat.le_of_succ_le hk) f hf
    have hpow : ((-1 : ℤ) ^ (k + 1)) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
    rw [hpow, zpow_neg, ← hih, ← hswap_eq]
    congr 1

end MiracleLemma

-- Final assembly: region additivity, Miracle Lemma, and H1 theorem

section FinalAssembly

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma exists_distinct_interior_cube_points {n : ℕ} (hn : 2 ≤ n) :
    let hn0 : 0 < n := by omega
    let i0 : Fin n := ⟨0, hn0⟩
    ∃ q : Fin (n + 1) → (Fin n → unitInterval),
      (∀ k : Fin (n + 1),
        let p := (simplexEquivCube hn0).symm (q k)
        0 < p k ∧ ∀ j : Fin (n + 1), j ≠ k → p k < p j) ∧
      (∀ k : Fin (n + 1), 0 < (q k i0 : ℝ) ∧ (q k i0 : ℝ) < 1) ∧
      Function.Injective (fun k : Fin (n + 1) => (q k i0 : ℝ)) := by
  intro hn0 i0
  let e := simplexEquivCube hn0
  let openReg (k : Fin (n + 1)) : Set (Δ n) :=
    setOf (fun t : Δ n => 0 < t k ∧ ∀ j : Fin (n + 1), j ≠ k → t k < t j)
  have hopen : ∀ k : Fin (n + 1), IsOpen (openReg k) := fun k => by
    have h1 : IsOpen (setOf (fun t : Δ n => 0 < t k)) :=
      isOpen_lt continuous_const ((continuous_apply k).comp continuous_subtype_val)
    have h2 : IsOpen (⋂ j ∈ (Finset.univ.erase k : Finset (Fin (n + 1))), setOf (fun t : Δ n => t k < t j)) :=
      isOpen_biInter_finset fun j _ =>
        isOpen_lt ((continuous_apply k).comp continuous_subtype_val)
          ((continuous_apply j).comp continuous_subtype_val)
    convert h1.inter h2 using 1
    ext t; simp [openReg]; rfl
  have hnonempty : ∀ k : Fin (n + 1), (openReg k).Nonempty := fun k => by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    let t : Δ n := ⟨fun j => if j = k then 1 / (2 * (n + 1 : ℝ))
        else (2 * (n : ℝ) + 1) / (2 * (n : ℝ) * (n + 1 : ℝ)),
      fun j => by dsimp only; split_ifs <;> positivity,
      by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
        have herase : ∑ j ∈ Finset.univ.erase k,
            (if j = k then 1 / (2 * (n + 1 : ℝ))
             else (2 * (n : ℝ) + 1) / (2 * (n : ℝ) * (n + 1 : ℝ))) =
            (n : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) * (n + 1 : ℝ))) := by
          calc ∑ j ∈ Finset.univ.erase k, _
              = ∑ _j ∈ Finset.univ.erase k, ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) * (n + 1 : ℝ))) :=
                Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
            _ = _ := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [herase]
        field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]; ring⟩
    refine ⟨t, ?_, ?_⟩
    · change 0 < (if k = k then _ else _); rw [if_pos rfl]; positivity
    · intro j hjk
      change (if k = k then _ else _) < (if j = k then _ else _)
      rw [if_pos rfl, if_neg hjk]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  -- Every nonempty open set in Fin n → unitInterval avoiding boundary has infinitely many 0-th coords
  have hpick : ∀ (k : Fin (n + 1)) (F : Finset ℝ),
      ∃ u : Fin n → unitInterval, e.symm u ∈ openReg k ∧
        (0 < (u i0 : ℝ) ∧ (u i0 : ℝ) < 1) ∧ (u i0 : ℝ) ∉ F := by
    intro k F
    obtain ⟨p0, hp0⟩ := hnonempty k
    let u0 := e p0
    have hu0_nbd : u0 ∉ Cube.boundary (Fin n) := by
      rw [simplexEquivCube_boundary_iff hn0]
      rintro ⟨j, hj⟩
      by_cases hjk : j = k
      · subst hjk; linarith [hp0.1]
      · linarith [hp0.1, hp0.2 j hjk]
    have hu0_0 : 0 < (u0 i0 : ℝ) ∧ (u0 i0 : ℝ) < 1 := by
      constructor
      · exact lt_of_le_of_ne (u0 i0).2.1 (fun h => hu0_nbd ⟨i0, Or.inl (Subtype.ext h.symm)⟩)
      · exact lt_of_le_of_ne (u0 i0).2.2 (fun h => hu0_nbd ⟨i0, Or.inr (Subtype.ext h)⟩)
    have hUopen : IsOpen (e.symm ⁻¹' openReg k) := (hopen k).preimage e.continuous_invFun
    have hu0_mem : u0 ∈ e.symm ⁻¹' openReg k := by simpa [u0] using hp0
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUopen u0 hu0_mem
    let l : ℝ := max 0 ((u0 i0 : ℝ) - δ)
    let r : ℝ := min 1 ((u0 i0 : ℝ) + δ)
    have hlr : l < r := by
      dsimp only [l, r]
      exact max_lt (lt_min zero_lt_one (by linarith [hu0_0.1]))
        (lt_min (by linarith [hu0_0.2]) (by linarith))
    have hinf : (Set.Ioo l r).Infinite := Set.Ioo_infinite hlr
    obtain ⟨x, hxIoo, hxF⟩ := (hinf.diff F.finite_toSet).nonempty
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hxIoo.1),
       le_of_lt (lt_of_lt_of_le hxIoo.2 (min_le_left _ _))⟩
    let u : Fin n → unitInterval := Function.update u0 i0 ⟨x, hx_mem⟩
    have hu_ball : u ∈ Metric.ball u0 δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
      intro j
      by_cases hj : j = i0
      · subst j
        simp only [u, Function.update_self]
        change dist x (u0 i0 : ℝ) < δ
        rw [Real.dist_eq, abs_lt]
        constructor
        · linarith [lt_of_le_of_lt (le_max_right 0 ((u0 i0 : ℝ) - δ)) hxIoo.1]
        · linarith [lt_of_lt_of_le hxIoo.2 (min_le_right 1 ((u0 i0 : ℝ) + δ))]
      · simp [u, Function.update_of_ne hj, hδpos]
    refine ⟨u, hball hu_ball, ?_, ?_⟩
    · simp only [u, Function.update_self]
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hxIoo.1, lt_of_lt_of_le hxIoo.2 (min_le_left _ _)⟩
    · simp only [u, Function.update_self]
      exact hxF
  -- Build q inductively on m ≤ n + 1
  have hbuild : ∀ (m : ℕ) (hm : m ≤ n + 1),
      ∃ q : Fin m → (Fin n → unitInterval),
        (∀ j : Fin m, e.symm (q j) ∈ openReg ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) ∧
        (∀ j : Fin m, 0 < (q j i0 : ℝ) ∧ (q j i0 : ℝ) < 1) ∧
        Function.Injective (fun j : Fin m => (q j i0 : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨qPrev, hreg, h01, hinj⟩ := ih (Nat.le_of_succ_le hm)
      let F : Finset ℝ := Finset.univ.image (fun j : Fin m => (qPrev j i0 : ℝ))
      obtain ⟨uNew, huReg, hu01, huF⟩ := hpick ⟨m, by omega⟩ F
      refine ⟨Fin.snoc qPrev uNew, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using huReg
        · intro j'; simpa [Fin.snoc_castSucc] using hreg j'
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using hu01
        · intro j'; simpa [Fin.snoc_castSucc] using h01 j'
      · intro j₁ j₂
        refine Fin.lastCases ?_ (fun a => ?_) j₁
        · refine Fin.lastCases ?_ (fun b => ?_) j₂
          · intro _; rfl
          · intro heq
            exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact huF (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, heq.symm⟩)
        · refine Fin.lastCases ?_ (fun b => ?_) j₂
          · intro heq
            exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact huF (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq⟩)
          · intro heq
            simp only [Fin.snoc_castSucc] at heq
            exact congrArg Fin.castSucc (hinj heq)
  obtain ⟨q, hreg, h01, hinj⟩ := hbuild (n + 1) le_rfl
  exact ⟨q, fun k => hreg k, h01, hinj⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma miracle_lemma {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)] (τ : C(Δ (n + 1), X))
    (hτ : ∀ t : Δ (n + 1), inSkel n t → τ t = x₀) :
    let hn0 : 0 < n := by omega
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      Additive.ofMul (phiOf hn0 (τ.comp (faceMap i))
        (fun t ht => hτ _ ((inSkel_faceMap n i t).mpr ((inSkel_iff_bd t).mpr ht)))) = 0 := by
  intro hn0
  let i0 : Fin n := ⟨0, hn0⟩
  let e := simplexEquivCube hn0
  let g : C(Δ n, X) := τ.comp (hornMap n)
  have hg_bd : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → g t = x₀ := fun t ht => by
    change τ (hornMap n t) = x₀
    rw [hornMap_eq_faceMap_zero_of_bd ht]
    exact hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))
  -- g vanishes on region k₁ ∩ region k₂ for k₁ ≠ k₂
  have hg_overlap : ∀ (k₁ k₂ : Fin (n + 1)) (t : Δ n),
      k₁ ≠ k₂ → t ∈ region k₁ → t ∈ region k₂ → g t = x₀ := by
    intro k₁ k₂ t hne hk₁ hk₂
    change (∀ j : Fin (n + 1), t k₁ ≤ t j) at hk₁
    change (∀ j : Fin (n + 1), t k₂ ≤ t j) at hk₂
    have heq : t k₁ = t k₂ := le_antisymm (hk₁ k₂) (hk₂ k₁)
    have hmin1 : minCoord t = t k₁ := le_antisymm (minCoord_le t k₁) (by
      unfold minCoord
      have : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => -t j) ≤ -t k₁ := by
        rw [Finset.sup'_le_iff]; intro j _; linarith [hk₁ j]
      linarith)
    have hz1 : hornMap n t k₁.succ = 0 := by
      change t k₁ - minCoord t = 0; linarith
    have hz2 : hornMap n t k₂.succ = 0 := by
      change t k₂ - minCoord t = 0; linarith
    apply hτ (hornMap n t)
    unfold inSkel
    have hsub : Finset.univ.filter (fun j : Fin (n + 2) => hornMap n t j ≠ 0) ⊆
        (Finset.univ.erase k₁.succ).erase k₂.succ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hz2),
        Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hz1), Finset.mem_univ j⟩⟩
    have hne' : k₂.succ ≠ k₁.succ := fun h => hne (Fin.succ_injective _ h).symm
    calc (Finset.univ.filter (fun j : Fin (n + 2) => hornMap n t j ≠ 0)).card
        ≤ ((Finset.univ.erase k₁.succ).erase k₂.succ).card := Finset.card_le_card hsub
      _ = n := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
  -- Define g_k supported on region k
  classical
  let gk (k : Fin (n + 1)) : C(Δ n, X) :=
    ⟨fun t => if t ∈ region k then g t else x₀, by
      let A : Fin (n + 1) → Set (Δ n) := region
      refine continuous_of_closed_cover (A := A) ?_ ?_ ?_
      · intro j
        change IsClosed (region j)
        have heq : region j = ⋂ r : Fin (n + 1), setOf (fun t : Δ n => t j ≤ t r) := by ext t; simp only [Set.mem_iInter]; rfl
        rw [heq]
        exact isClosed_iInter fun r =>
          isClosed_le ((continuous_apply j).comp continuous_subtype_val)
            ((continuous_apply r).comp continuous_subtype_val)
      · ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨j, hj⟩ := exists_eq_minCoord t
        exact ⟨j, fun r => hj ▸ minCoord_le t r⟩
      · intro j
        rw [continuousOn_iff_continuous_domRestrict]
        by_cases hjk : j = k
        · subst hjk
          have heq : (region j).domRestrict (fun t => if t ∈ region j then g t else x₀) =
              fun t => g t.1 := by ext t; simp [Set.domRestrict, t.2]
          rw [heq]; exact g.continuous.comp continuous_subtype_val
        · have heq : (region j).domRestrict (fun t => if t ∈ region k then g t else x₀) =
              fun _ => x₀ := by
            ext t; dsimp [Set.domRestrict]
            split_ifs with hk
            · exact hg_overlap k j t.1 (Ne.symm hjk) hk t.2
            · rfl
          rw [heq]; exact continuous_const⟩
  have hgk_bd : ∀ k : Fin (n + 1), ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → gk k t = x₀ := by
    intro k t ht
    change (if t ∈ region k then g t else x₀) = x₀
    split_ifs
    · exact hg_bd t ht
    · rfl
  -- Step 1: phiOf g = ∏ k, phiOf (gk k)
  have hadd : phiOf hn0 g hg_bd = ∏ k : Fin (n + 1), phiOf hn0 (gk k) (hgk_bd k) := by
    obtain ⟨q, hqReg, hq01, hqInj⟩ := exists_distinct_interior_cube_points hn
    -- Pick ε > 0 separating the 0-th coords of q k and staying in (0, 1)
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧
        (∀ k : Fin (n + 1), 0 < (q k i0 : ℝ) - ε ∧ (q k i0 : ℝ) + ε < 1) ∧
        (∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → 2 * ε < |(q k₁ i0 : ℝ) - (q k₂ i0 : ℝ)|) := by
      let S1 : Finset ℝ := Finset.univ.image (fun k : Fin (n + 1) => min (q k i0 : ℝ) (1 - (q k i0 : ℝ)))
      let pairs : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      let S2 : Finset ℝ := pairs.image (fun p => |(q p.1 i0 : ℝ) - (q p.2 i0 : ℝ)| / 3)
      have hS1_ne : S1.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
      have hS2_ne : S2.Nonempty := by
        haveI : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        obtain ⟨x, y, hxy⟩ := exists_pair_ne (Fin (n + 1))
        exact Finset.Nonempty.image ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩ _
      let ε := min ((S1.inf' hS1_ne id) / 2) (S2.inf' hS2_ne id)
      have hS1_pos : 0 < S1.inf' hS1_ne id := by
        rw [Finset.lt_inf'_iff]; intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact lt_min (hq01 k).1 (by linarith [(hq01 k).2])
      have hS2_pos : 0 < S2.inf' hS2_ne id := by
        rw [Finset.lt_inf'_iff]; intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hne' : (q p.1 i0 : ℝ) ≠ (q p.2 i0 : ℝ) := fun h => hne (hqInj h)
        have hpos : 0 < |(q p.1 i0 : ℝ) - (q p.2 i0 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne')
        exact div_pos hpos (by norm_num)
      refine ⟨ε, lt_min (by linarith) hS2_pos, ?_, ?_⟩
      · intro k
        have hle : ε ≤ min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) / 2 := by
          have hm : min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) ∈ S1 :=
            Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
          have hmin := Finset.inf'_le (f := id) hm
          change S1.inf' hS1_ne id ≤ min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) at hmin
          have hε1 : ε ≤ S1.inf' hS1_ne id / 2 := min_le_left _ _
          linarith
        have hm1 : min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) ≤ (q k i0 : ℝ) := min_le_left _ _
        have hm2 : min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) ≤ 1 - (q k i0 : ℝ) := min_le_right _ _
        have hpos : 0 < min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) := lt_min (hq01 k).1 (by linarith [(hq01 k).2])
        constructor <;> linarith
      · intro k₁ k₂ hne
        have hmem : |(q k₁ i0 : ℝ) - (q k₂ i0 : ℝ)| / 3 ∈ S2 :=
          Finset.mem_image.mpr ⟨(k₁, k₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
        have hle : ε ≤ |(q k₁ i0 : ℝ) - (q k₂ i0 : ℝ)| / 3 :=
          le_trans (min_le_right _ _) (Finset.inf'_le (f := id) hmem)
        have hpos : 0 < |(q k₁ i0 : ℝ) - (q k₂ i0 : ℝ)| :=
          abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (hqInj h)))
        linarith
    obtain ⟨ε, hεpos, hε01, hεsep⟩ := hε_ex
    -- Inverse of akMap k on region k
    let akInv (k : Fin (n + 1)) (t : Δ n) (ht : t ∈ region k) : Δ n :=
      (permSimplex (cyclePerm k.val (Nat.le_of_lt_succ k.isLt))).symm
        ⟨fun j => if j = k then (n + 1 : ℝ) * t k else t j - t k,
         fun j => by
           change ∀ r : Fin (n + 1), t k ≤ t r at ht
           dsimp only
           split_ifs
           · exact mul_nonneg (by positivity) (t.2.1 k)
           · exact sub_nonneg.mpr (ht j),
         by
           rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
           have herase : ∑ j ∈ Finset.univ.erase k,
               (if j = k then (n + 1 : ℝ) * t k else t j - t k) =
               (∑ j ∈ Finset.univ.erase k, t j) - (n : ℝ) * t k := by
             calc ∑ j ∈ Finset.univ.erase k, _
                 = ∑ j ∈ Finset.univ.erase k, (t j - t k) :=
                   Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
               _ = (∑ j ∈ Finset.univ.erase k, t j) - ∑ _j ∈ Finset.univ.erase k, t k :=
                   Finset.sum_sub_distrib _ _
               _ = _ := by
                   rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                     Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
           rw [herase]
           have htot : ∑ j : Fin (n + 1), t j = 1 := t.2.2
           rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
           linarith⟩
    have hak_inv : ∀ (k : Fin (n + 1)) (t : Δ n) (ht : t ∈ region k), akMap k (akInv k t ht) = t := by
      intro k t ht
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      change bkMap k 0 (permSimplex _ ((permSimplex _).symm _)) = t
      rw [Homeomorph.apply_symm_apply]
      ext j
      change (if j = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) *
          (if k = k then (n + 1 : ℝ) * t k else t k - t k)
        else (if j = k then (n + 1 : ℝ) * t k else t j - t k) +
          ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * (if k = k then (n + 1 : ℝ) * t k else t k - t k)) = t j
      rw [if_pos rfl]
      split_ifs with hjk
      · subst j; field_simp [hn1] <;> ring
      · field_simp [hn1] <;> ring
    -- Interior point u_k := akInv k (e.symm (q k)) and shrink radius λ_k
    have huk_data : ∀ k : Fin (n + 1),
        let p := e.symm (q k)
        have hp_reg : p ∈ region k := by
          change ∀ j : Fin (n + 1), p k ≤ p j
          intro j
          by_cases hjk : j = k
          · rw [hjk]
          · exact le_of_lt ((hqReg k).2 j hjk)
        let uk := akInv k p hp_reg
        (∀ j : Fin (n + 1), 0 < uk j) ∧
        ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
          ∀ u : Δ n, dist u uk < lam → dist (e (akMap k u)) (q k) < ε := by
      intro k p hp_reg uk
      have huk_pos : ∀ j : Fin (n + 1), 0 < uk j := fun j => by
        let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
        change 0 < (if π.symm j = k then (n + 1 : ℝ) * p k else p (π.symm j) - p k)
        split_ifs with h
        · exact mul_pos (by positivity) (hqReg k).1
        · linarith [(hqReg k).2 (π.symm j) h]
      refine ⟨huk_pos, ?_⟩
      have hcont : Continuous (fun u : Δ n => e (akMap k u)) :=
        e.continuous_toFun.comp (akMap k).continuous
      obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := uk)) ε hεpos
      refine ⟨min 1 δ, lt_min zero_lt_one hδpos, min_le_left _ _, fun u hu => ?_⟩
      have hqeq : e (akMap k uk) = q k := by rw [hak_inv k p hp_reg, e.apply_symm_apply]
      rw [← hqeq]
      exact hball (lt_of_lt_of_le hu (min_le_right _ _))
    let uk (k : Fin (n + 1)) : Δ n :=
      akInv k (e.symm (q k)) (by
        change ∀ j : Fin (n + 1), e.symm (q k) k ≤ e.symm (q k) j
        intro j
        by_cases h : j = k
        · rw [h]
        · exact le_of_lt ((hqReg k).2 j h))
    let huk_pos (k : Fin (n + 1)) : ∀ j : Fin (n + 1), 0 < uk k j := (huk_data k).1
    let lam (k : Fin (n + 1)) : ℝ := Classical.choose (huk_data k).2
    have hlam_spec (k : Fin (n + 1)) : 0 < lam k ∧ lam k ≤ 1 ∧
        ∀ u : Δ n, dist u (uk k) < lam k → dist (e (akMap k u)) (q k) < ε :=
      Classical.choose_spec (huk_data k).2
    -- Simultaneous radial expansion E : unitInterval × Δ n → Δ n
    let expAt (k : Fin (n + 1)) (s : unitInterval) (t : Δ n) (ht : t ∈ region k) : Δ n :=
      akMap k (expandSimplex (uk k) (huk_pos k) (lam k) (hlam_spec k).1 (hlam_spec k).2.1
        (s, akInv k t ht))
    have hexp_overlap : ∀ (k : Fin (n + 1)) (s : unitInterval) (t : Δ n) (ht : t ∈ region k),
        ((∃ j : Fin (n + 1), t j = 0) ∨ (∃ k' : Fin (n + 1), k' ≠ k ∧ t ∈ region k')) →
        expAt k s t ht = t := by
      intro k s t ht hbd
      have hinv_bd : ∃ j : Fin (n + 1), akInv k t ht j = 0 := by
        let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
        rcases hbd with ⟨j, hj⟩ | ⟨k', hk'ne, hk'reg⟩
        · have htk : t k = 0 := le_antisymm (hj ▸ ht j) (t.2.1 k)
          refine ⟨π k, ?_⟩
          change (if π.symm (π k) = k then (n + 1 : ℝ) * t k else _) = 0
          simp [htk]
        · have hle1 : t k' ≤ t k := (show ∀ r, t k' ≤ t r from hk'reg) k
          have hle2 : t k ≤ t k' := (show ∀ r, t k ≤ t r from ht) k'
          have heq : t k' = t k := le_antisymm hle1 hle2
          refine ⟨π k', ?_⟩
          change (if π.symm (π k') = k then _ else t (π.symm (π k')) - t k) = 0
          rw [Equiv.symm_apply_apply, if_neg hk'ne, heq, sub_self]
      dsimp only [expAt]
      rw [expandSimplex_bd (uk k) (huk_pos k) (lam k) (hlam_spec k).1 (hlam_spec k).2.1 s hinv_bd,
        hak_inv k t ht]
    have hcover : ∀ t : Δ n, ∃ k : Fin (n + 1), t ∈ region k := fun t => by
      obtain ⟨k, hk⟩ := exists_eq_minCoord t
      exact ⟨k, fun j => hk ▸ minCoord_le t j⟩
    let pick (t : Δ n) := Classical.choose (hcover t)
    have hpick : ∀ t : Δ n, t ∈ region (pick t) := fun t => Classical.choose_spec (hcover t)
    let Efun : unitInterval × Δ n → Δ n := fun p => expAt (pick p.2) p.1 p.2 (hpick p.2)
    have hEfun_eq : ∀ (k : Fin (n + 1)) (s : unitInterval) (t : Δ n) (ht : t ∈ region k),
        Efun (s, t) = expAt k s t ht := by
      intro k s t ht
      change expAt (pick t) s t (hpick t) = expAt k s t ht
      by_cases hkk : k = pick t
      · subst k; rfl
      · rw [hexp_overlap (pick t) s t (hpick t) (Or.inr ⟨k, hkk, ht⟩),
            hexp_overlap k s t ht (Or.inr ⟨pick t, Ne.symm hkk, hpick t⟩)]
    have hE_cont : Continuous Efun := by
      refine continuous_of_closed_cover
        (A := fun k : Fin (n + 1) => setOf (fun p : unitInterval × Δ n => p.2 ∈ region k)) ?_ ?_ ?_
      · intro k
        have heq : setOf (fun p : unitInterval × Δ n => p.2 ∈ region k) =
            ⋂ r : Fin (n + 1), setOf (fun p : unitInterval × Δ n => p.2 k ≤ p.2 r) := by ext p; simp only [Set.mem_iInter]; rfl
        rw [heq]
        exact isClosed_iInter fun r =>
          isClosed_le ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))
            ((continuous_apply r).comp (continuous_subtype_val.comp continuous_snd))
      · ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨k, hk⟩ := exists_eq_minCoord p.2
        exact ⟨k, fun j => hk ▸ minCoord_le p.2 j⟩
      · intro k
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (setOf (fun p : unitInterval × Δ n => p.2 ∈ region k)).domRestrict Efun =
            fun p => expAt k p.1.1 p.1.2 p.2 := by
          funext p; exact hEfun_eq k p.1.1 p.1.2 p.2
        rw [heq]
        refine (akMap k).continuous.comp
          ((expandSimplex (uk k) (huk_pos k) (lam k) (hlam_spec k).1 (hlam_spec k).2.1).continuous.comp
            (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_))
        refine (permSimplex (cyclePerm k.val (Nat.le_of_lt_succ k.isLt))).continuous_invFun.comp
          (Continuous.subtype_mk (continuous_pi fun j => by
            split_ifs
            · exact continuous_const.mul ((continuous_apply k).comp
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
            · exact ((continuous_apply j).comp
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).sub
                ((continuous_apply k).comp
                  (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))) _)
    let E : C(unitInterval × Δ n, Δ n) := ⟨Efun, hE_cont⟩
    have hE0 : ∀ t : Δ n, E (0, t) = t := fun t => by
      obtain ⟨k, hk⟩ := exists_eq_minCoord t
      have ht : t ∈ region k := fun j => hk ▸ minCoord_le t j
      change Efun (0, t) = t
      rw [hEfun_eq k 0 t ht]
      dsimp only [expAt]
      rw [expandSimplex_zero, hak_inv k t ht]
    have hEbd : ∀ (s : unitInterval) (t : Δ n), (∃ j : Fin (n + 1), t j = 0) → E (s, t) = t := by
      intro s t hbd
      obtain ⟨k, hk⟩ := exists_eq_minCoord t
      have ht : t ∈ region k := fun j => hk ▸ minCoord_le t j
      change Efun (s, t) = t
      rw [hEfun_eq k s t ht]
      exact hexp_overlap k s t ht (Or.inl hbd)
    -- Define g' := g ∘ E(1, -) and gk' k := gk k ∘ E(1, -)
    let g' : C(Δ n, X) := ⟨fun t => g (E (1, t)), g.continuous.comp (E.continuous.comp (Continuous.prodMk continuous_const continuous_id))⟩
    have hg'_bd : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → g' t = x₀ := fun t ht => by
      change g (E (1, t)) = x₀; rw [hEbd 1 t ht]; exact hg_bd t ht
    let gk' (k : Fin (n + 1)) : C(Δ n, X) :=
      ⟨fun t => gk k (E (1, t)), (gk k).continuous.comp (E.continuous.comp (Continuous.prodMk continuous_const continuous_id))⟩
    have hgk'_bd : ∀ k : Fin (n + 1), ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → gk' k t = x₀ := fun k t ht => by
      change gk k (E (1, t)) = x₀; rw [hEbd 1 t ht]; exact hgk_bd k t ht
    have hg_hom : phiOf hn0 g hg_bd = phiOf hn0 g' hg'_bd :=
      phiOf_eq_of_homotopy hn0 hg_bd hg'_bd (g.comp E)
        (fun t => by change g (E (0, t)) = g t; rw [hE0])
        (fun _ => rfl)
        (fun s t ht => by change g (E (s, t)) = x₀; rw [hEbd s t ht]; exact hg_bd t ht)
    have hgk_hom : ∀ k : Fin (n + 1), phiOf hn0 (gk k) (hgk_bd k) = phiOf hn0 (gk' k) (hgk'_bd k) := fun k =>
      phiOf_eq_of_homotopy hn0 (hgk_bd k) (hgk'_bd k) ((gk k).comp E)
        (fun t => by change gk k (E (0, t)) = gk k t; rw [hE0])
        (fun _ => rfl)
        (fun s t ht => by change gk k (E (s, t)) = x₀; rw [hEbd s t ht]; exact hgk_bd k t ht)
    -- Support property of g' and gk' on slabs [q k i0 - ε, q k i0 + ε]
    let a (k : Fin (n + 1)) : ℝ := (q k i0 : ℝ) - ε
    let b (k : Fin (n + 1)) : ℝ := (q k i0 : ℝ) + ε
    have hg'_zero_outside : ∀ (k : Fin (n + 1)) (t : Δ n) (ht : t ∈ region k),
        ¬ (a k < (e t i0 : ℝ) ∧ (e t i0 : ℝ) < b k) → g' t = x₀ := by
      intro k t ht hout
      have hdist_ge : lam k ≤ dist (akInv k t ht) (uk k) := by
        by_contra hlt
        push Not at hlt
        have hde := (hlam_spec k).2.2 (akInv k t ht) hlt
        rw [hak_inv k t ht] at hde
        have hcoord : |(e t i0 : ℝ) - (q k i0 : ℝ)| < ε := by
          have hd := lt_of_le_of_lt (dist_le_pi_dist (e t) (q k) i0) hde
          change dist (e t i0 : ℝ) (q k i0 : ℝ) < ε at hd
          rw [Real.dist_eq] at hd
          exact hd
        have habs := abs_lt.mp hcoord
        exact hout ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
      obtain ⟨j, hj⟩ := expandSimplex_one_bd_of_dist_ge (uk k) (huk_pos k) (lam k)
        (hlam_spec k).1 (hlam_spec k).2.1 hdist_ge
      change g (Efun (1, t)) = x₀
      rw [hEfun_eq k 1 t ht]
      dsimp only [expAt]
      change τ (hornMap n (akMap k _)) = x₀
      rw [hornMap_akMap]
      exact hτ _ ((inSkel_faceMap n k.succ _).mpr ((inSkel_iff_bd _).mpr ⟨j, hj⟩))
    have hdisj_ab : ∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → b k₁ < a k₂ ∨ b k₂ < a k₁ := by
      intro k₁ k₂ hne
      have hsep := hεsep k₁ k₂ hne
      rcases le_total (q k₁ i0 : ℝ) (q k₂ i0 : ℝ) with h | h
      · left; rw [abs_of_nonpos (by linarith)] at hsep; dsimp [a, b]; linarith
      · right; rw [abs_of_nonneg (by linarith)] at hsep; dsimp [a, b]; linarith
    have hprod := prod_of_disjoint_slabs hn (Finset.univ : Finset (Fin (n + 1))) a b
      (fun k _ => ⟨(hε01 k).1, by dsimp [a, b]; linarith, (hε01 k).2⟩)
      (fun k₁ _ k₂ _ hne => hdisj_ab k₁ k₂ hne)
      (toGenLoop hn0 g' hg'_bd)
      (fun u hu => by
        let t := e.symm u
        obtain ⟨k, hk⟩ := exists_eq_minCoord t
        have ht : t ∈ region k := fun j => hk ▸ minCoord_le t j
        have hout := hu k (Finset.mem_univ k)
        rw [show u = e t from (e.apply_symm_apply u).symm] at hout
        exact hg'_zero_outside k t ht hout)
      (fun k => toGenLoop hn0 (gk' k) (hgk'_bd k))
      (fun k _ u => by
        let t := e.symm u
        have hu_eq : e t = u := e.apply_symm_apply u
        change gk k (Efun (1, t)) = if a k ≤ (u i0 : ℝ) ∧ (u i0 : ℝ) ≤ b k then g' t else x₀
        obtain ⟨j, hj⟩ := exists_eq_minCoord t
        have htj : t ∈ region j := fun r => hj ▸ minCoord_le t r
        have hEj : Efun (1, t) ∈ region j := by
          rw [hEfun_eq j 1 t htj]; exact akMap_mem_region j _
        by_cases hjk : j = k
        · subst hjk
          change (if Efun (1, t) ∈ region j then g (Efun (1, t)) else x₀) = _
          rw [if_pos hEj]
          split_ifs with hslab
          · rfl
          · exact hg'_zero_outside j t htj (fun h => hslab ⟨le_of_lt (hu_eq ▸ h.1), le_of_lt (hu_eq ▸ h.2)⟩)
        · have hL : gk k (Efun (1, t)) = x₀ := by
            change (if Efun (1, t) ∈ region k then g (Efun (1, t)) else x₀) = x₀
            split_ifs with hk'
            · exact hg_overlap k j (Efun (1, t)) (Ne.symm hjk) hk' hEj
            · rfl
          rw [hL]
          split_ifs with hslab
          · symm
            refine hg'_zero_outside j t htj ?_
            intro h
            rw [hu_eq] at h
            rcases hdisj_ab k j (Ne.symm hjk) with hlt | hlt
            · linarith [hslab.2, h.1]
            · linarith [hslab.1, h.2]
          · rfl)
    rw [hg_hom]
    simp_rw [hgk_hom]
    exact hprod
  -- Step 2: phiOf (gk k) = (phiOf (τ ∘ faceMap k.succ)) ^ ((-1)^k)
  have hterm : ∀ k : Fin (n + 1),
      phiOf hn0 (gk k) (hgk_bd k) =
      (phiOf hn0 (τ.comp (faceMap k.succ))
        (fun t ht => hτ _ ((inSkel_faceMap n k.succ t).mpr ((inSkel_iff_bd t).mpr ht)))) ^
        ((-1 : ℤ) ^ k.val) := by
    intro k
    let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
    let f_k : C(Δ n, X) := (τ.comp (faceMap k.succ)).comp
      ⟨(permSimplex π).symm, (permSimplex π).continuous_invFun⟩
    have hf_k : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f_k t = x₀ := fun t ⟨m, hm⟩ =>
      hτ _ ((inSkel_faceMap n k.succ _).mpr ((inSkel_iff_bd _).mpr ⟨π m, by
        change t (π.symm (π m)) = 0; simpa using hm⟩))
    have hbk : phiOf hn0 (gk k) (hgk_bd k) = phiOf hn0 f_k hf_k := by
      refine phiOf_bkMap_zero hn0 k f_k hf_k (gk k) ?_ ?_ (hgk_bd k)
      · intro u
        have hmem : bkMap k 0 u ∈ region k := by
          have : bkMap k 0 u = akMap k ((permSimplex π).symm u) := by
            change bkMap k 0 u = bkMap k 0 (permSimplex π ((permSimplex π).symm u))
            rw [Homeomorph.apply_symm_apply]
          rw [this]; exact akMap_mem_region k _
        change (if bkMap k 0 u ∈ region k then τ (hornMap n (bkMap k 0 u)) else x₀) = f_k u
        rw [if_pos hmem]
        have heq : bkMap k 0 u = akMap k ((permSimplex π).symm u) := by
          change bkMap k 0 u = bkMap k 0 (permSimplex π ((permSimplex π).symm u))
          rw [Homeomorph.apply_symm_apply]
        rw [heq, hornMap_akMap]
        rfl
      · intro t ht
        change (if t ∈ region k then g t else x₀) = x₀
        rw [if_neg ht]
    rw [hbk]
    exact phiOf_cyclePerm_symm hn k.val (Nat.le_of_lt_succ k.isLt) (τ.comp (faceMap k.succ)) _
  -- Step 3: combine into alternating sum = 0 in Additive (π_n X x₀)
  have hprod_eq : phiOf hn0 (τ.comp (faceMap 0))
      (fun t ht => hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))) =
      ∏ k : Fin (n + 1),
        (phiOf hn0 (τ.comp (faceMap k.succ))
          (fun t ht => hτ _ ((inSkel_faceMap n k.succ t).mpr ((inSkel_iff_bd t).mpr ht)))) ^
          ((-1 : ℤ) ^ k.val) := by
    rw [phiOf_faceMap_zero_eq_hornMap hn0 τ hτ, hadd]
    exact Finset.prod_congr rfl fun k _ => hterm k
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ]
  have hsum_add : Additive.ofMul (phiOf hn0 (τ.comp (faceMap 0))
      (fun t ht => hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht)))) =
      ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val •
        Additive.ofMul (phiOf hn0 (τ.comp (faceMap k.succ))
          (fun t ht => hτ _ ((inSkel_faceMap n k.succ t).mpr ((inSkel_iff_bd t).mpr ht)))) := by
    rw [hprod_eq, ofMul_prod]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ofMul_zpow _ _
  rw [hsum_add, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  rw [pow_succ, mul_neg_one, neg_zsmul, add_neg_cancel]

-- Final Theorem: H1
set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
theorem h1_proved :
    ∀ (X : Type) [TopologicalSpace X] (x₀ : X) (n : ℕ),
      2 ≤ n →
      PathConnectedSpace X →
      (∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (HomotopyGroup.Pi k X x₀)) →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) →
      Subsingleton (HomotopyGroup.Pi n X x₀) := by
  intro X _ x₀ n hn hpc hpi hzero
  have hn0 : 0 < n := by omega
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨D⟩ := exists_defFamily x₀ n (by omega) hpc hpi (n + 1)
  let r_n (σ : C(Δ n, X)) : C(Δ n, X) :=
    ⟨fun t => D.H n (Nat.le_succ n) σ (t, 1),
     (D.H n (Nat.le_succ n) σ).continuous.comp (Continuous.prodMk continuous_id continuous_const)⟩
  let r_np1 (τ : C(Δ (n + 1), X)) : C(Δ (n + 1), X) :=
    ⟨fun t => D.H (n + 1) le_rfl τ (t, 1),
     (D.H (n + 1) le_rfl τ).continuous.comp (Continuous.prodMk continuous_id continuous_const)⟩
  have hr_n_bd : ∀ σ : C(Δ n, X), ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → r_n σ t = x₀ :=
    fun σ t ht => D.at_one n (Nat.le_succ n) σ t ((inSkel_iff_bd t).mpr ht)
  have hr_np1_skel : ∀ τ : C(Δ (n + 1), X), ∀ t : Δ (n + 1), inSkel n t → r_np1 τ t = x₀ :=
    fun τ t ht => D.at_one (n + 1) le_rfl τ t ht
  have hr_face : ∀ (τ : C(Δ (n + 1), X)) (i : Fin (n + 2)),
      r_n (τ.comp (faceMap i)) = (r_np1 τ).comp (faceMap i) := fun τ i => by
    ext t
    exact (D.face_compat n le_rfl τ i t 1).symm
  have hr_n_id : ∀ σ : C(Δ n, X), (∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ t = x₀) →
      r_n σ = σ := fun σ hσ => by
    ext t
    exact D.const_of_skel n (Nat.le_succ n) σ (fun u hu => hσ u ((inSkel_iff_bd u).mp hu)) t 1
  let Φ (σ : C(Δ n, X)) : HomotopyGroup.Pi n X x₀ := phiOf hn0 (r_n σ) (hr_n_bd σ)
  have hΦ_eq : ∀ (σ : C(Δ n, X)) (hσ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ t = x₀),
      Φ σ = phiOf hn0 σ hσ := fun σ hσ => by
    dsimp only [Φ]
    have heq := hr_n_id σ hσ
    congr 1
  have hmiracle : ∀ τ : C(Δ (n + 1), X),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Additive.ofMul (Φ (r_n (τ.comp (faceMap i)))) = 0 := by
    intro τ
    have hm := miracle_lemma hn (r_np1 τ) (hr_np1_skel τ)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hm
    congr 2
    rw [hr_face τ i]
    exact hΦ_eq ((r_np1 τ).comp (faceMap i)) _
  -- Show every element a ∈ π_n(X, x₀) equals 1
  have hall_one : ∀ a : HomotopyGroup.Pi n X x₀, a = 1 := by
    intro a
    refine Quotient.inductionOn a fun f => ?_
    let σ_f : C(Δ n, X) := f.1.comp ⟨simplexEquivCube hn0, (simplexEquivCube hn0).continuous_toFun⟩
    let c_n : C(Δ n, X) := ContinuousMap.const (Δ n) x₀
    have hσ_f : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ_f t = x₀ := fun t ht =>
      f.2 _ ((simplexEquivCube_boundary_iff hn0 t).mpr ht)
    have hc_n : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → c_n t = x₀ := fun _ _ => rfl
    have hbridge := homology_vanishing_bridge X x₀ n hn hzero r_n Φ hmiracle σ_f c_n (by
      intro m hm i
      subst hm
      ext t
      have hbd : ∃ j : Fin (m + 2), faceMap i t j = 0 := ⟨i, faceMap_apply_self i t⟩
      exact hσ_f (faceMap i t) hbd)
    rw [hr_n_id σ_f hσ_f, hr_n_id c_n hc_n, hΦ_eq σ_f hσ_f, hΦ_eq c_n hc_n, phiOf_const hn0] at hbridge
    have hσ_loop : phiOf hn0 σ_f hσ_f = ⟦f⟧ := by
      dsimp only [phiOf]
      congr 1
      ext u
      change f ((simplexEquivCube hn0) ((simplexEquivCube hn0).symm u)) = f u
      rw [Homeomorph.apply_symm_apply]
    rw [hσ_loop, ofMul_one, sub_zero] at hbridge
    exact Additive.ofMul.injective hbridge
  exact ⟨fun a b => (hall_one a).trans (hall_one b).symm⟩

end FinalAssembly

end OMA.P_mo_361723_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_361723_R1_H3_R1.H1 :=
  OMA.P_mo_361723_R1_H3_R1_H1.h1_proved
