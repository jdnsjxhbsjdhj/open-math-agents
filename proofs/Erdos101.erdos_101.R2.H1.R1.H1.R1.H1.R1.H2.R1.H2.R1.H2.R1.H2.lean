import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2 via anchor averaging.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro V E _ T left right a hinj η hη hbound
  let P : E × E → Prop := fun p =>
    ∃ f ∈ T, ∃ g ∈ T,
      left f = left p.1 ∧ right f = right p.2 ∧
      left g = left p.2 ∧ right g = right p.1 ∧ a p.2 * a p.1 = a f * a g
  letI : DecidablePred P := fun _ => Classical.propDecidable _
  let R := (T.product T).filter P
  by_cases hV0 : Fintype.card V = 0
  · refine ⟨∅, empty_subset T, ?_, fun _ => 1, fun _ => 1, by simp⟩
    simp [hV0]
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hV0
  have hTcard_le : T.card ≤ Fintype.card V ^ 2 := by
    calc
      T.card = (T.image (fun e => (left e, right e))).card :=
        (card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (V × V) := card_le_univ _
      _ = Fintype.card V ^ 2 := by simp [Fintype.card_prod, pow_two]
  have hTne : T.Nonempty := by
    by_contra hTe
    rw [not_nonempty_iff_eq_empty] at hTe
    have hR0 : R.card = 0 := by simp [R, hTe]
    change η * (Fintype.card V : ℝ) ^ 4 ≤ (R.card : ℝ) at hbound
    rw [hR0, Nat.cast_zero] at hbound
    have hpos : (0 : ℝ) < η * (Fintype.card V : ℝ) ^ 4 := by positivity
    linarith
  let Uf : E → Finset E := fun e0 => T.filter (fun e => P (e0, e))
  have hR_sum : R.card = ∑ e0 ∈ T, (Uf e0).card := by
    have hbij : R.card = (T.sigma Uf).card := by
      refine card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        have ⟨hpT, hP⟩ := mem_filter.mp hp
        have ⟨hp1, hp2⟩ := mem_product.mp hpT
        rw [mem_sigma]
        exact ⟨hp1, mem_filter.mpr ⟨hp2, hP⟩⟩
      · intro p1 _ p2 _ heq
        exact Prod.ext (congrArg Sigma.fst heq)
          (by simpa using congrArg Sigma.snd heq)
      · intro q hq
        rw [mem_sigma] at hq
        obtain ⟨hq1, hq2⟩ := hq
        rw [mem_filter] at hq2
        refine ⟨(q.1, q.2), ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq1, hq2.1⟩, hq2.2⟩
    rw [hbij, card_sigma]
  obtain ⟨e0, he0T, he0max⟩ := exists_max_image T (fun e0 => (Uf e0).card) hTne
  have hR_le : R.card ≤ T.card * (Uf e0).card := by
    rw [hR_sum]
    calc
      ∑ x ∈ T, (Uf x).card ≤ ∑ _x ∈ T, (Uf e0).card := sum_le_sum he0max
      _ = T.card * (Uf e0).card := by simp
  have hU_bound : η * (Fintype.card V : ℝ) ^ 2 ≤ (Uf e0).card := by
    have hTreal : (T.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast hTcard_le
    have hRreal : (R.card : ℝ) ≤ (T.card : ℝ) * (Uf e0).card := by
      exact_mod_cast hR_le
    change η * (Fintype.card V : ℝ) ^ 4 ≤ (R.card : ℝ) at hbound
    have hmul : η * (Fintype.card V : ℝ) ^ 4 ≤
        (Fintype.card V : ℝ) ^ 2 * (Uf e0).card := by
      calc
        η * (Fintype.card V : ℝ) ^ 4 ≤ (R.card : ℝ) := hbound
        _ ≤ (T.card : ℝ) * (Uf e0).card := hRreal
        _ ≤ (Fintype.card V : ℝ) ^ 2 * (Uf e0).card :=
          mul_le_mul_of_nonneg_right hTreal (Nat.cast_nonneg _)
    have hV2 : 0 < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hVpos
    nlinarith
  let A : V → ℝˣ := fun x =>
    if h : ∃ g ∈ T, left g = x ∧ right g = right e0 then a h.choose else 1
  let B : V → ℝˣ := fun y =>
    if h : ∃ f ∈ T, left f = left e0 ∧ right f = y then
      (a h.choose)⁻¹ * a e0 else 1
  refine ⟨Uf e0, filter_subset _ T, hU_bound, A, B, ?_⟩
  intro e he
  rcases (mem_filter.mp he).2 with
    ⟨f, hfT, g, hgT, hfl, hfr, hgl, hgr, hgain⟩
  have hExG : ∃ g' ∈ T, left g' = left e ∧ right g' = right e0 :=
    ⟨g, hgT, hgl, hgr⟩
  have hExF : ∃ f' ∈ T, left f' = left e0 ∧ right f' = right e :=
    ⟨f, hfT, hfl, hfr⟩
  have hg_eq : hExG.choose = g := by
    obtain ⟨hg'T, hg'l, hg'r⟩ := hExG.choose_spec
    exact hinj hg'T hgT (Prod.ext (hg'l.trans hgl.symm) (hg'r.trans hgr.symm))
  have hf_eq : hExF.choose = f := by
    obtain ⟨hf'T, hf'l, hf'r⟩ := hExF.choose_spec
    exact hinj hf'T hfT (Prod.ext (hf'l.trans hfl.symm) (hf'r.trans hfr.symm))
  simp only [A, B, dif_pos hExG, dif_pos hExF, hg_eq, hf_eq]
  calc
    a g = (a f)⁻¹ * (a f * a g) := by rw [inv_mul_cancel_left]
    _ = (a f)⁻¹ * (a e * a e0) := by rw [← hgain]
    _ = (a f)⁻¹ * a e0 * a e := by rw [mul_comm (a e) (a e0), mul_assoc]
