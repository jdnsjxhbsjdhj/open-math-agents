import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @bigdegenenergy
open OMA.S_mo_106971
open scoped Topology unitInterval

namespace OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1

noncomputable section

local instance : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.sup' hs (fun i => f i a)) := by
  classical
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

private def rho {m : ℕ} (u : Fin (m + 1) → ℝ) : ℝ :=
  (m + 2 : ℝ) * max (Finset.univ.sup' Finset.univ_nonempty (fun i => -u i))
    (∑ i : Fin (m + 1), u i)

private lemma continuous_rho {m : ℕ} : Continuous (rho (m := m)) := by
  unfold rho
  refine continuous_const.mul (Continuous.max ?_ ?_)
  · exact continuous_finset_sup' Finset.univ_nonempty fun i _ =>
      (continuous_apply i).neg
  · exact continuous_finsetSum Finset.univ fun i _ => continuous_apply i

private lemma rho_neg_le {m : ℕ} (u : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (m + 2 : ℝ) * (-u i) ≤ rho u := by
  unfold rho
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact le_trans (Finset.le_sup' (f := fun j => -u j) (Finset.mem_univ i)) (le_max_left _ _)

private lemma rho_sum_le {m : ℕ} (u : Fin (m + 1) → ℝ) :
    (m + 2 : ℝ) * (∑ i : Fin (m + 1), u i) ≤ rho u := by
  unfold rho
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

private lemma rho_nonneg {m : ℕ} (u : Fin (m + 1) → ℝ) : 0 ≤ rho u := by
  have hsum : ∑ i : Fin (m + 1), (m + 2 : ℝ) * (-u i) ≤
      ∑ _i : Fin (m + 1), rho u :=
    Finset.sum_le_sum fun i _ => rho_neg_le u i
  have h1 : (m + 2 : ℝ) * (-∑ i : Fin (m + 1), u i) ≤ (m + 1 : ℝ) * rho u := by
    simpa [Finset.mul_sum, Finset.sum_neg_distrib, mul_neg] using hsum
  have h2 : (m + 2 : ℝ) * (∑ i : Fin (m + 1), u i) ≤ rho u := rho_sum_le u
  have h3 : 0 ≤ (m + 2 : ℝ) * rho u := by linarith
  have hm : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  nlinarith

private lemma norm_le_rho {m : ℕ} (u : Fin (m + 1) → ℝ) :
    (m + 2 : ℝ) * ‖u‖ ≤ (m + 1 : ℝ) * rho u := by
  have hrho : 0 ≤ rho u := rho_nonneg u
  have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have hcoord : ∀ i : Fin (m + 1), (m + 2 : ℝ) * |u i| ≤ (m + 1 : ℝ) * rho u := by
    intro i
    rw [← abs_of_pos hm2, ← abs_mul, abs_le]
    constructor
    · have hneg := rho_neg_le u i
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      nlinarith
    · have herase : ∑ j ∈ Finset.univ.erase i, (m + 2 : ℝ) * (-u j) ≤
          ∑ _j ∈ Finset.univ.erase i, rho u :=
        Finset.sum_le_sum fun j _ => rho_neg_le u j
      have hcard : ((Finset.univ.erase i).card : ℝ) = (m : ℝ) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have h1 : -((m + 2 : ℝ) * (∑ j : Fin (m + 1), u j - u i)) ≤ (m : ℝ) * rho u := by
        simpa [← Finset.mul_sum, Finset.sum_neg_distrib, mul_neg, hcard] using herase
      have h2 : (m + 2 : ℝ) * (∑ j : Fin (m + 1), u j) ≤ rho u := rho_sum_le u
      linarith
  have hpi : ‖u‖ ≤ ((m + 1 : ℝ) * rho u) / (m + 2 : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [le_div_iff₀ hm2, Real.norm_eq_abs, mul_comm]
    exact hcoord i
  rwa [le_div_iff₀ hm2, mul_comm] at hpi

private lemma rho_le_norm {m : ℕ} (u : Fin (m + 1) → ℝ) :
    rho u ≤ (m + 1 : ℝ) * (m + 2 : ℝ) * ‖u‖ := by
  have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hnorm : 0 ≤ ‖u‖ := norm_nonneg u
  unfold rho
  have hleft : Finset.univ.sup' Finset.univ_nonempty (fun i => -u i) ≤ (m + 1 : ℝ) * ‖u‖ := by
    refine Finset.sup'_le _ _ fun i _ => ?_
    have hi : |u i| ≤ ‖u‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
    have hneg : -u i ≤ |u i| := neg_le_abs (u i)
    nlinarith
  have hright : ∑ i : Fin (m + 1), u i ≤ (m + 1 : ℝ) * ‖u‖ := by
    calc ∑ i : Fin (m + 1), u i
        ≤ ∑ i : Fin (m + 1), |u i| := Finset.sum_le_sum fun i _ => le_abs_self (u i)
      _ ≤ ∑ _i : Fin (m + 1), ‖u‖ := Finset.sum_le_sum fun i _ => by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
      _ = (m + 1 : ℝ) * ‖u‖ := by simp
  have hmax : max (Finset.univ.sup' Finset.univ_nonempty (fun i => -u i))
      (∑ i : Fin (m + 1), u i) ≤ (m + 1 : ℝ) * ‖u‖ := max_le hleft hright
  have := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ (m + 2 : ℝ))
  linarith

private lemma rho_pos_of_ne_zero {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : u ≠ 0) :
    0 < rho u := by
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h := norm_le_rho u
  have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  nlinarith

private lemma rho_zero {m : ℕ} : rho (m := m) 0 = 0 := by
  unfold rho
  simp

private lemma rho_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin (m + 1) → ℝ) :
    rho (c • u) = c * rho u := by
  unfold rho
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => -(c • u) i) =
      c * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => -u i) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      change -(c * u i) ≤ _
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun j => -u j) (Finset.mem_univ i)) hc
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (m + 1) => -u j)
      rw [hi, mul_neg]
      exact Finset.le_sup' (f := fun j => -(c • u) j) (Finset.mem_univ i)
  have hsum : ∑ i : Fin (m + 1), (c • u) i = c * ∑ i : Fin (m + 1), u i := by
    simp [Finset.mul_sum]
  rw [hsup, hsum, ← mul_max_of_nonneg _ _ hc]
  ring

private def psi {m : ℕ} (u : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  if u = 0 then 0 else (‖u‖ / rho u) • u

private def psiInv {m : ℕ} (w : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  if w = 0 then 0 else (rho w / ‖w‖) • w

private lemma rho_psi {m : ℕ} (u : Fin (m + 1) → ℝ) : rho (psi u) = ‖u‖ := by
  unfold psi
  split_ifs with hu
  · subst hu; simp [rho_zero]
  · have hr : 0 < rho u := rho_pos_of_ne_zero hu
    have hc : 0 ≤ ‖u‖ / rho u := div_nonneg (norm_nonneg u) hr.le
    rw [rho_smul hc, div_mul_cancel₀ _ hr.ne']

private lemma norm_psiInv {m : ℕ} (w : Fin (m + 1) → ℝ) : ‖psiInv w‖ = rho w := by
  unfold psiInv
  split_ifs with hw
  · subst hw; simp [rho_zero]
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hr : 0 ≤ rho w := rho_nonneg w
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hn.le), div_mul_cancel₀ _ hn.ne']

private lemma norm_psi_le {m : ℕ} (u : Fin (m + 1) → ℝ) : ‖psi u‖ ≤ ‖u‖ := by
  unfold psi
  split_ifs with hu
  · simp
  · have hr : 0 < rho u := rho_pos_of_ne_zero hu
    have hratio : ‖u‖ / rho u ≤ 1 := by
      rw [div_le_one hr]
      have h := norm_le_rho u
      have hm1 : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
      nlinarith [rho_nonneg u, norm_nonneg u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg u) hr.le)]
    exact mul_le_of_le_one_left (norm_nonneg u) hratio

private lemma psiInv_psi {m : ℕ} (u : Fin (m + 1) → ℝ) : psiInv (psi u) = u := by
  by_cases hu : u = 0
  · subst hu; simp [psi, psiInv]
  · have hr : 0 < rho u := rho_pos_of_ne_zero hu
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hpsi_ne : psi u ≠ 0 := by
      intro h
      have := rho_psi u
      rw [h, rho_zero] at this
      exact hn.ne' this.symm
    have hnorm_psi : ‖psi u‖ = (‖u‖ / rho u) * ‖u‖ := by
      simp only [psi, hu, ↓reduceIte, norm_smul, Real.norm_of_nonneg (div_nonneg hn.le hr.le)]
    simp only [psiInv, hpsi_ne, ↓reduceIte, rho_psi, hnorm_psi]
    simp only [psi, hu, ↓reduceIte, smul_smul]
    have hfac : ‖u‖ / (‖u‖ / rho u * ‖u‖) * (‖u‖ / rho u) = 1 := by
      field_simp [hn.ne', hr.ne']
    rw [hfac, one_smul]

private lemma psi_psiInv {m : ℕ} (w : Fin (m + 1) → ℝ) : psi (psiInv w) = w := by
  by_cases hw : w = 0
  · subst hw; simp [psi, psiInv]
  · have hr : 0 < rho w := rho_pos_of_ne_zero hw
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hinv_ne : psiInv w ≠ 0 := by
      intro h
      have := norm_psiInv w
      rw [h, norm_zero] at this
      exact hr.ne this
    have hrho_inv : rho (psiInv w) = (rho w / ‖w‖) * rho w := by
      simp only [psiInv, hw, ↓reduceIte]
      exact rho_smul (div_nonneg hr.le hn.le) w
    simp only [psi, hinv_ne, ↓reduceIte, norm_psiInv, hrho_inv]
    simp only [psiInv, hw, ↓reduceIte, smul_smul]
    have hfac : rho w / (rho w / ‖w‖ * rho w) * (rho w / ‖w‖) = 1 := by
      field_simp [hn.ne', hr.ne']
    rw [hfac, one_smul]

private lemma continuous_psi {m : ℕ} : Continuous (psi (m := m)) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun v hv => ?_⟩
    simp only [psi, ↓reduceIte, dist_zero_right] at hv ⊢
    exact lt_of_le_of_lt (norm_psi_le v) hv
  · have hcont : ContinuousAt (fun v : Fin (m + 1) → ℝ => (‖v‖ / rho v) • v) u :=
      (continuous_norm.continuousAt.div continuous_rho.continuousAt
        (rho_pos_of_ne_zero hu).ne').smul continuous_id.continuousAt
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hu] with v hv
    simp [psi, hv]

private lemma continuous_psiInv {m : ℕ} : Continuous (psiInv (m := m)) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hC : (0 : ℝ) < (m + 1 : ℝ) * (m + 2 : ℝ) := by positivity
    refine ⟨ε / ((m + 1 : ℝ) * (m + 2 : ℝ)), div_pos hε hC, fun v hv => ?_⟩
    have h0 : psiInv (m := m) 0 = 0 := by simp [psiInv]
    rw [h0, dist_zero_right, norm_psiInv]
    rw [dist_zero_right] at hv
    calc rho v ≤ (m + 1 : ℝ) * (m + 2 : ℝ) * ‖v‖ := rho_le_norm v
      _ < (m + 1 : ℝ) * (m + 2 : ℝ) * (ε / ((m + 1 : ℝ) * (m + 2 : ℝ))) :=
        mul_lt_mul_of_pos_left hv hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  · have hcont : ContinuousAt (fun v : Fin (m + 1) → ℝ => (rho v / ‖v‖) • v) w :=
      (continuous_rho.continuousAt.div continuous_norm.continuousAt
        (norm_pos_iff.mpr hw).ne').smul continuous_id.continuousAt
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv
    simp [psiInv, hv]

private def toCentered {m : ℕ} (t : I^Fin (m + 1)) : Fin (m + 1) → ℝ :=
  fun i => 2 * (t i : ℝ) - 1

private lemma norm_toCentered_le_one {m : ℕ} (t : I^Fin (m + 1)) : ‖toCentered t‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have h0 : (0 : ℝ) ≤ (t i : ℝ) := (t i).2.1
  have h1 : (t i : ℝ) ≤ 1 := (t i).2.2
  dsimp [toCentered]
  constructor <;> linarith

private lemma mem_boundary_iff_norm_toCentered {m : ℕ} (t : I^Fin (m + 1)) :
    t ∈ Cube.boundary (Fin (m + 1)) ↔ ‖toCentered t‖ = 1 := by
  change (∃ i : Fin (m + 1), t i = 0 ∨ t i = 1) ↔ ‖toCentered t‖ = 1
  constructor
  · rintro ⟨i, hi⟩
    apply le_antisymm (norm_toCentered_le_one t)
    have hle : |toCentered t i| ≤ ‖toCentered t‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (toCentered t) i
    rcases hi with h0 | h1
    · have : toCentered t i = -1 := by simp [toCentered, h0]
      rw [this, abs_neg, abs_one] at hle; exact hle
    · have : toCentered t i = 1 := by simp [toCentered, h1]; ring
      rw [this, abs_one] at hle; exact hle
  · intro hnorm
    by_contra hnb
    have hnb' : ∀ i : Fin (m + 1), t i ≠ 0 ∧ t i ≠ 1 := fun i =>
      not_or.mp (not_exists.mp hnb i)
    have hlt : ∀ i : Fin (m + 1), ‖toCentered t i‖ < 1 := by
      intro i
      rw [Real.norm_eq_abs, abs_lt]
      have h0 : (0 : ℝ) < (t i : ℝ) := lt_of_le_of_ne (t i).2.1 (fun h => (hnb' i).1 (Subtype.ext h.symm))
      have h1 : (t i : ℝ) < 1 := lt_of_le_of_ne (t i).2.2 (fun h => (hnb' i).2 (Subtype.ext h))
      dsimp [toCentered]
      constructor <;> linarith
    have hlt' : ‖toCentered t‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      exact hlt
    linarith

private def fromCentered {m : ℕ} (u : Fin (m + 1) → ℝ) (hu : ‖u‖ ≤ 1) : I^Fin (m + 1) :=
  fun i => ⟨(u i + 1) / 2, by
    have hi : |u i| ≤ 1 := by
      have := norm_le_pi_norm u i
      rw [Real.norm_eq_abs] at this
      exact this.trans hu
    rw [abs_le] at hi
    constructor <;> linarith⟩

private def fromSimplex {m : ℕ} (y : Delta (m + 1)) : Fin (m + 1) → ℝ :=
  fun i => y.val i.castSucc - 1 / (m + 2 : ℝ)

private lemma rho_fromSimplex_le_one {m : ℕ} (y : Delta (m + 1)) :
    rho (fromSimplex y) ≤ 1 := by
  have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  unfold rho
  rw [← le_div_iff₀' hm2]
  refine max_le ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ => ?_
    dsimp [fromSimplex]
    have hy : 0 ≤ y.val i.castSucc := y.property.1 i.castSucc
    linarith
  · have hsum : ∑ i : Fin (m + 1), y.val i.castSucc + y.val (Fin.last (m + 1)) = 1 := by
      simpa only [Fin.sum_univ_castSucc] using y.property.2
    have hlast : 0 ≤ y.val (Fin.last (m + 1)) := y.property.1 (Fin.last (m + 1))
    dsimp [fromSimplex]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ((m + 1 : ℕ) : ℝ) * (1 / (m + 2 : ℝ)) + 1 / (m + 2 : ℝ) = 1 := by
      push_cast
      field_simp [hm2.ne']
      ring
    linarith

private def toSimplex {m : ℕ} (w : Fin (m + 1) → ℝ) (hw : rho w ≤ 1) : Delta (m + 1) :=
  ⟨Fin.snoc (fun i : Fin (m + 1) => w i + 1 / (m + 2 : ℝ))
      (1 / (m + 2 : ℝ) - ∑ i : Fin (m + 1), w i), by
    have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
    constructor
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]
        have h := rho_sum_le w
        have h' : (m + 2 : ℝ) * (∑ i : Fin (m + 1), w i) ≤ 1 := h.trans hw
        have : ∑ i : Fin (m + 1), w i ≤ 1 / (m + 2 : ℝ) := by
          rw [le_div_iff₀' hm2]; exact h'
        linarith
      · rw [Fin.snoc_castSucc]
        have h := rho_neg_le w i
        have h' : (m + 2 : ℝ) * (-w i) ≤ 1 := h.trans hw
        have : -w i ≤ 1 / (m + 2 : ℝ) := by
          rw [le_div_iff₀' hm2]; exact h'
        linarith
    · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp only [Fin.snoc_castSucc, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hm2.ne']
      ring⟩

private lemma toSimplex_zero_iff {m : ℕ} (w : Fin (m + 1) → ℝ) (hw : rho w ≤ 1) :
    (∃ j : Fin (m + 2), (toSimplex w hw).val j = 0) ↔ rho w = 1 := by
  have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  constructor
  · rintro ⟨j, hj⟩
    apply le_antisymm hw
    refine Fin.lastCases (fun h => ?_) (fun i h => ?_) j hj
    · simp only [toSimplex, Fin.snoc_last] at h
      have h1 : (m + 2 : ℝ) * (∑ i : Fin (m + 1), w i) = 1 := by
        have : ∑ i : Fin (m + 1), w i = 1 / (m + 2 : ℝ) := by linarith
        rw [this, mul_one_div_cancel hm2.ne']
      linarith [rho_sum_le w]
    · simp only [toSimplex, Fin.snoc_castSucc] at h
      have h1 : (m + 2 : ℝ) * (-w i) = 1 := by
        have : -w i = 1 / (m + 2 : ℝ) := by linarith
        rw [this, mul_one_div_cancel hm2.ne']
      linarith [rho_neg_le w i]
  · intro hr
    unfold rho at hr
    rcases max_choice (Finset.univ.sup' Finset.univ_nonempty (fun i => -w i))
        (∑ i : Fin (m + 1), w i) with hmax | hmax
    · rw [hmax] at hr
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (m + 1) => -w j)
      rw [hi] at hr
      refine ⟨i.castSucc, ?_⟩
      simp only [toSimplex, Fin.snoc_castSucc]
      have : -w i = 1 / (m + 2 : ℝ) := by
        rw [eq_div_iff hm2.ne']; linarith
      linarith
    · rw [hmax] at hr
      refine ⟨Fin.last (m + 1), ?_⟩
      simp only [toSimplex, Fin.snoc_last]
      have : ∑ i : Fin (m + 1), w i = 1 / (m + 2 : ℝ) := by
        rw [eq_div_iff hm2.ne']; linarith
      linarith

private lemma fromSimplex_toSimplex {m : ℕ} (w : Fin (m + 1) → ℝ) (hw : rho w ≤ 1) :
    fromSimplex (toSimplex w hw) = w := by
  ext i
  simp only [fromSimplex, toSimplex, Fin.snoc_castSucc, add_sub_cancel_right]

private def cubeToSimplex {m : ℕ} : (I^Fin (m + 1)) ≃ₜ Delta (m + 1) where
  toFun t := toSimplex (psi (toCentered t)) (by rw [rho_psi]; exact norm_toCentered_le_one t)
  invFun y := fromCentered (psiInv (fromSimplex y)) (by rw [norm_psiInv]; exact rho_fromSimplex_le_one y)
  left_inv t := by
    ext i
    change (psiInv (fromSimplex (toSimplex (psi (toCentered t)) _)) i + 1) / 2 = (t i : ℝ)
    rw [fromSimplex_toSimplex, psiInv_psi]
    dsimp [toCentered]
    ring
  right_inv y := by
    apply Subtype.ext
    ext j
    have hcenter : toCentered (fromCentered (psiInv (fromSimplex y))
        (by rw [norm_psiInv]; exact rho_fromSimplex_le_one y)) = psiInv (fromSimplex y) := by
      ext i
      simp only [toCentered, fromCentered]
      ring
    simp only [toSimplex, hcenter, psi_psiInv]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      dsimp [fromSimplex]
      have hsum : ∑ i : Fin (m + 1), y.val i.castSucc + y.val (Fin.last (m + 1)) = 1 := by
        simpa only [Fin.sum_univ_castSucc] using y.property.2
      have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : ((m + 1 : ℕ) : ℝ) * (1 / (m + 2 : ℝ)) + 1 / (m + 2 : ℝ) = 1 := by
        push_cast; field_simp [hm2.ne']; ring
      linarith
    · rw [Fin.snoc_castSucc]
      dsimp [fromSimplex]
      ring
  continuous_toFun := by
    have hpsi : Continuous fun t : I^Fin (m + 1) => psi (toCentered t) :=
      continuous_psi.comp (continuous_pi fun i =>
        (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact continuous_const.sub (continuous_finsetSum Finset.univ fun i _ =>
        (continuous_apply i).comp hpsi)
    · simp only [Fin.snoc_castSucc]
      exact ((continuous_apply i).comp hpsi).add continuous_const
  continuous_invFun := by
    have hinv : Continuous fun y : Delta (m + 1) => psiInv (fromSimplex y) :=
      continuous_psiInv.comp (continuous_pi fun i =>
        ((continuous_apply i.castSucc).comp continuous_subtype_val).sub continuous_const)
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (((continuous_apply i).comp hinv).add continuous_const).div_const 2

private lemma cubeToSimplex_boundary {m : ℕ} (t : I^Fin (m + 1)) :
    t ∈ Cube.boundary (Fin (m + 1)) ↔ ∃ j : Fin (m + 2), (cubeToSimplex t).val j = 0 := by
  rw [mem_boundary_iff_norm_toCentered, ← rho_psi (toCentered t)]
  exact (toSimplex_zero_iff (psi (toCentered t))
    (by rw [rho_psi]; exact norm_toCentered_le_one t)).symm

private lemma map_succAbove_apply_self {m : ℕ} (j : Fin (m + 2)) (s : Delta m) :
    (stdSimplex.map (Fin.succAboveOrderEmb j).toOrderHom s).val j = 0 := by
  change FunOnFinite.linearMap ℝ ℝ (Fin.succAboveOrderEmb j) s.val j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAboveOrderEmb_apply] at hk
  exact absurd hk (j.succAbove_ne k)

private lemma map_succAbove_eq {m : ℕ} (y : Delta (m + 1)) (j : Fin (m + 2)) (hj : y.val j = 0) :
    ∃ s : Delta m, stdSimplex.map (Fin.succAboveOrderEmb j).toOrderHom s = y := by
  refine ⟨⟨fun k => y.val (j.succAbove k), fun k => y.property.1 _, ?_⟩, ?_⟩
  · have hsum := Fin.sum_univ_succAbove y.val j
    rw [y.property.2, hj, zero_add] at hsum
    exact hsum.symm
  · apply Subtype.ext
    ext i
    change FunOnFinite.linearMap ℝ ℝ (Fin.succAboveOrderEmb j) (fun k => y.val (j.succAbove k)) i = y.val i
    rw [FunOnFinite.linearMap_apply_apply]
    by_cases hij : i = j
    · subst hij
      rw [hj]
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAboveOrderEmb_apply] at hk
      exact absurd hk (i.succAbove_ne k)
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      have hfilt : Finset.univ.filter (fun x : Fin (m + 1) => Fin.succAboveOrderEmb j x = j.succAbove k) = {k} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.succAboveOrderEmb_apply]
        exact j.succAbove_right_injective.eq_iff
      rw [hfilt, Finset.sum_singleton]

private lemma map_const_zero {m : ℕ} (s : Delta m) :
    stdSimplex.map (⟨fun _ : Fin (m + 1) => (0 : Fin 1), fun _ _ _ => le_rfl⟩ : Fin (m + 1) →o Fin 1) s =
      ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩ := by
  apply Subtype.ext
  ext i
  rw [Fin.eq_zero i]
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (m + 1) => (0 : Fin 1)) s.val 0 = 1
  rw [FunOnFinite.linearMap_apply_apply]
  simpa using s.property.2

private abbrev SingCells (X : Type) [TopologicalSpace X] : Type :=
  Σ k : ℕ, Σ _ : C(Delta k, X), Delta k

private abbrev SingRel (X : Type) [TopologicalSpace X] (a b : SingCells X) : Prop :=
  ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : C(Delta k, X)) (t : Delta m),
    a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
    b = ⟨k, u, stdSimplex.map f t⟩

private abbrev SingReal (X : Type) [TopologicalSpace X] : Type := Quot (SingRel X)

private def t0 : Delta 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

private def singBase (X : Type) [TopologicalSpace X] (x0 : X) : SingReal X :=
  Quot.mk (SingRel X) ⟨0, ContinuousMap.const _ x0, t0⟩

private def singEv (X : Type) [TopologicalSpace X] : C(SingReal X, X) :=
  ⟨Quot.lift (fun c : SingCells X => c.2.1 c.2.2) (by
    rintro _ _ ⟨_, _, _, _, _, rfl, rfl⟩
    rfl),
    continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u => u.continuous)⟩

private abbrev PathSpace (X : Type) [TopologicalSpace X] (x0 : X) : Type :=
  {γ : C(I, X) // γ 0 = x0}

private abbrev LoopSpace (X : Type) [TopologicalSpace X] (x0 : X) : Type :=
  {γ : C(I, X) // γ 0 = x0 ∧ γ 1 = x0}

private lemma map_vertex_const {k : ℕ} (j : Fin (k + 1)) :
    stdSimplex.map (⟨fun _ : Fin 1 => j, fun _ _ _ => le_rfl⟩ : Fin 1 →o Fin (k + 1)) t0 =
      stdSimplex.vertex j := by
  have ht0 : t0 = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := by
    apply Subtype.ext; ext i; rw [Fin.eq_zero i]; simp [t0]
  rw [ht0, stdSimplex.map_vertex]
  rfl

private lemma quot_vertex_eq {X : Type} [TopologicalSpace X] {k : ℕ} (u : C(Delta k, X))
    (j : Fin (k + 1)) :
    Quot.mk (SingRel X) ⟨k, u, stdSimplex.vertex j⟩ = singBase X (u (stdSimplex.vertex j)) := by
  let fj : Fin 1 →o Fin (k + 1) := ⟨fun _ => j, fun _ _ _ => le_rfl⟩
  have hmap : stdSimplex.map fj t0 = stdSimplex.vertex j := map_vertex_const j
  have huf : (⟨fun s => u (stdSimplex.map fj s), u.continuous.comp (stdSimplex.continuous_map fj)⟩ :
      C(Delta 0, X)) = ContinuousMap.const _ (u (stdSimplex.vertex j)) := by
    apply ContinuousMap.ext
    intro s
    have hs : s = t0 := by
      apply Subtype.ext
      ext i
      rw [Fin.eq_zero i]
      have hsum := s.property.2
      simp at hsum
      exact hsum
    rw [hs]
    change u (stdSimplex.map fj t0) = u (stdSimplex.vertex j)
    rw [hmap]
  have hrel : SingRel X ⟨0, ContinuousMap.const _ (u (stdSimplex.vertex j)), t0⟩
      ⟨k, u, stdSimplex.vertex j⟩ := by
    refine ⟨0, k, fj, u, t0, ?_, hmap.symm ▸ rfl⟩
    exact congrArg (fun u' : C(Delta 0, X) => (⟨0, u', t0⟩ : SingCells X)) huf.symm
  exact (Quot.sound hrel).symm

private def halfLeft (s : I) : I :=
  ⟨min 1 (2 * (s : ℝ)), ⟨le_min zero_le_one (by linarith [s.2.1]), min_le_left _ _⟩⟩

private def halfRight (s : I) : I :=
  ⟨max 0 (2 * (s : ℝ) - 1), ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩⟩

private lemma continuous_piecewise_half {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (f g : C(I × A, Y)) (hmatch : ∀ a, f (1, a) = g (0, a)) :
    Continuous (fun p : I × A =>
      if (p.1 : ℝ) ≤ (1 : ℝ) / 2 then f (halfLeft p.1, p.2) else g (halfRight p.1, p.2)) := by
  let s1 : Set (I × A) := {p | (p.1 : ℝ) ≤ (1 : ℝ) / 2}
  let s2 : Set (I × A) := {p | (1 : ℝ) / 2 ≤ (p.1 : ℝ)}
  have hs1 : IsClosed s1 := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hs2 : IsClosed s2 := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have hunion : s1 ∪ s2 = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true, s1, s2, Set.mem_setOf_eq]
    exact le_total _ _
  let F1 : C(I × A, Y) := f.comp ((ContinuousMap.mk (fun p : I × A => halfLeft p.1)
    (Continuous.subtype_mk (continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))) _)).prodMk ContinuousMap.snd)
  let F2 : C(I × A, Y) := g.comp ((ContinuousMap.mk (fun p : I × A => halfRight p.1)
    (Continuous.subtype_mk (continuous_const.max ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)) _)).prodMk ContinuousMap.snd)
  have hcont1 : ContinuousOn (fun p : I × A =>
      if (p.1 : ℝ) ≤ (1 : ℝ) / 2 then F1 p else F2 p) s1 :=
    F1.continuous.continuousOn.congr fun p hp => if_pos hp
  have hcont2 : ContinuousOn (fun p : I × A =>
      if (p.1 : ℝ) ≤ (1 : ℝ) / 2 then F1 p else F2 p) s2 := by
    refine F2.continuous.continuousOn.congr fun p hp => ?_
    by_cases hle : (p.1 : ℝ) ≤ (1 : ℝ) / 2
    · rw [if_pos hle]
      have heq : (p.1 : ℝ) = (1 : ℝ) / 2 := le_antisymm hle hp
      have h1 : halfLeft p.1 = 1 := by
        apply Subtype.ext; change min 1 (2 * (p.1 : ℝ)) = 1; rw [heq]; norm_num
      have h0 : halfRight p.1 = 0 := by
        apply Subtype.ext; change max 0 (2 * (p.1 : ℝ) - 1) = 0; rw [heq]; norm_num
      change f (halfLeft p.1, p.2) = g (halfRight p.1, p.2)
      rw [h1, h0]
      exact hmatch p.2
    · rw [if_neg hle]
  rw [← continuousOn_univ, ← hunion]
  exact hcont1.union_of_isClosed hcont2 hs1 hs2

private def stretch (τ s : I) : I :=
  ⟨min 1 ((1 + (τ : ℝ)) * (s : ℝ)),
    ⟨le_min zero_le_one (mul_nonneg (by linarith [τ.2.1]) s.2.1), min_le_left _ _⟩⟩

private lemma continuous_stretch : Continuous (fun p : I × I => stretch p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.min
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))

private lemma stretch_zero_left (s : I) : stretch 0 s = s := by
  apply Subtype.ext
  change min 1 ((1 + (0 : ℝ)) * (s : ℝ)) = (s : ℝ)
  simp [s.2.2]

private lemma stretch_zero_right (τ : I) : stretch τ 0 = 0 := by
  apply Subtype.ext
  change min 1 ((1 + (τ : ℝ)) * (0 : ℝ)) = 0
  simp

private lemma stretch_one_right (τ : I) : stretch τ 1 = 1 := by
  apply Subtype.ext
  change min 1 ((1 + (τ : ℝ)) * (1 : ℝ)) = 1
  simp [τ.2.1]

private lemma ev_reflects_null_zero {X : Type} [TopologicalSpace X] (x0 : X)
    (g : GenLoop (Fin 0) (SingReal X) (singBase X x0))
    (hnull : ((singEv X).comp g.val).HomotopicRel (ContinuousMap.const _ x0) (Cube.boundary (Fin 0))) :
    g.val.HomotopicRel (ContinuousMap.const _ (singBase X x0)) (Cube.boundary (Fin 0)) := by
  obtain ⟨F⟩ := hnull
  let pt0 : I^Fin 0 := fun i => i.elim0
  have hpt : ∀ t : I^Fin 0, t = pt0 := fun t => funext fun i => i.elim0
  let z : SingReal X := g.val pt0
  have hz : ∃ P : C(I, SingReal X), P 0 = z ∧ P 1 = singBase X x0 := by
    have hFz : F (0, pt0) = singEv X z := F.toHomotopy.apply_zero pt0
    have hFx0 : F (1, pt0) = x0 := F.toHomotopy.apply_one pt0
    revert hFz
    refine Quot.inductionOn z ?_
    intro c hFz
    rcases c with ⟨k, u, t⟩
    let v0 : Delta k := stdSimplex.vertex 0
    let seg : C(I, Delta k) :=
      ⟨fun s => ⟨fun i => (1 - (s : ℝ)) * t.val i + (s : ℝ) * v0.val i, by
        constructor
        · intro i
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (t.property.1 i))
            (mul_nonneg s.2.1 (v0.property.1 i))
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, t.property.2, v0.property.2]
          ring⟩,
        by
          refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
          exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)⟩
    have hseg0 : seg 0 = t := by
      apply Subtype.ext; ext i; change (1 - (0 : ℝ)) * t.val i + (0 : ℝ) * v0.val i = t.val i; ring
    have hseg1 : seg 1 = v0 := by
      apply Subtype.ext; ext i; change (1 - (1 : ℝ)) * t.val i + (1 : ℝ) * v0.val i = v0.val i; ring
    let P1 : C(I × Unit, SingReal X) :=
      ⟨fun p => Quot.mk (SingRel X) ⟨k, u, seg p.1⟩, by
        refine continuous_quot_mk.comp ?_
        change Continuous fun p : I × Unit => (⟨k, u, seg p.1⟩ : SingCells X)
        exact continuous_sigmaMk.comp ((continuous_sigmaMk (i := u)).comp (seg.continuous.comp continuous_fst))⟩
    let revPath : C(I × Unit, X) :=
      ⟨fun p => u (seg (unitInterval.symm p.1)),
        u.continuous.comp (seg.continuous.comp (unitInterval.continuous_symm.comp continuous_fst))⟩
    let endPath : C(I × Unit, X) :=
      ⟨fun p => F (p.1, pt0), F.toHomotopy.toContinuousMap.continuous.comp (continuous_fst.prodMk continuous_const)⟩
    have hmatchX : ∀ a : Unit, revPath (1, a) = endPath (0, a) := by
      intro _
      change u (seg (unitInterval.symm 1)) = F (0, pt0)
      rw [unitInterval.symm_one, hseg0, hFz]
      rfl
    let δ : C(I, X) :=
      ⟨fun s =>
        if (s : ℝ) ≤ (1 : ℝ) / 2 then revPath (halfLeft s, ()) else endPath (halfRight s, ()),
        (continuous_piecewise_half revPath endPath hmatchX).comp (continuous_id.prodMk continuous_const)⟩
    have hδ0 : δ 0 = u v0 := by
      have hle : ((0 : I) : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
      change (if ((0 : I) : ℝ) ≤ (1 : ℝ) / 2 then _ else _) = u v0
      rw [if_pos hle]
      have h0 : halfLeft 0 = 0 := by apply Subtype.ext; change min 1 (2 * (0 : ℝ)) = 0; norm_num
      change u (seg (unitInterval.symm (halfLeft 0))) = u v0
      rw [h0, unitInterval.symm_zero, hseg1]
    have hδ1 : δ 1 = x0 := by
      have hnot : ¬ ((1 : I) : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
      change (if ((1 : I) : ℝ) ≤ (1 : ℝ) / 2 then _ else _) = x0
      rw [if_neg hnot]
      have h1 : halfRight 1 = 1 := by apply Subtype.ext; change max 0 (2 * (1 : ℝ) - 1) = 1; norm_num
      change F (halfRight 1, pt0) = x0
      rw [h1]
      exact hFx0
    let w : C(Delta 1, X) :=
      ⟨fun y => δ ⟨y.val 1, y.property.1 1, stdSimplex.le_one y 1⟩,
        δ.continuous.comp (Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _)⟩
    let edgePt : C(I, Delta 1) :=
      ⟨fun s => ⟨fun j => if j = 0 then 1 - (s : ℝ) else (s : ℝ), by
        constructor
        · intro j; dsimp only; split_ifs; exact sub_nonneg.mpr s.2.2; exact s.2.1
        · rw [Fin.sum_univ_two]; simp⟩, by
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        split_ifs
        · exact continuous_const.sub continuous_subtype_val
        · exact continuous_subtype_val⟩
    have hedge0 : edgePt 0 = stdSimplex.vertex 0 := by
      apply Subtype.ext; ext j; fin_cases j <;> simp [edgePt, stdSimplex.vertex]
    have hedge1 : edgePt 1 = stdSimplex.vertex 1 := by
      apply Subtype.ext; ext j; fin_cases j <;> simp [edgePt, stdSimplex.vertex]
    have hw0 : w (stdSimplex.vertex 0) = u v0 := by
      let y0 : Delta 1 := stdSimplex.vertex 0
      have h0 : (⟨y0.val 1, y0.property.1 1, stdSimplex.le_one y0 1⟩ : I) = 0 := by
        apply Subtype.ext; simp [y0, stdSimplex.vertex]
      change δ ⟨y0.val 1, y0.property.1 1, stdSimplex.le_one y0 1⟩ = u v0
      rw [h0, hδ0]
    have hw1 : w (stdSimplex.vertex 1) = x0 := by
      let y1 : Delta 1 := stdSimplex.vertex 1
      have h1 : (⟨y1.val 1, y1.property.1 1, stdSimplex.le_one y1 1⟩ : I) = 1 := by
        apply Subtype.ext; simp [y1, stdSimplex.vertex]
      change δ ⟨y1.val 1, y1.property.1 1, stdSimplex.le_one y1 1⟩ = x0
      rw [h1, hδ1]
    let P2 : C(I × Unit, SingReal X) :=
      ⟨fun p => Quot.mk (SingRel X) ⟨1, w, edgePt p.1⟩, by
        refine continuous_quot_mk.comp ?_
        change Continuous fun p : I × Unit => (⟨1, w, edgePt p.1⟩ : SingCells X)
        exact continuous_sigmaMk.comp ((continuous_sigmaMk (i := w)).comp (edgePt.continuous.comp continuous_fst))⟩
    have hmatchT : ∀ a : Unit, P1 (1, a) = P2 (0, a) := by
      intro _
      change Quot.mk (SingRel X) ⟨k, u, seg 1⟩ = Quot.mk (SingRel X) ⟨1, w, edgePt 0⟩
      rw [hseg1, hedge0, quot_vertex_eq, quot_vertex_eq, hw0]
    refine ⟨⟨fun s =>
      if (s : ℝ) ≤ (1 : ℝ) / 2 then P1 (halfLeft s, ()) else P2 (halfRight s, ()),
      (continuous_piecewise_half P1 P2 hmatchT).comp (continuous_id.prodMk continuous_const)⟩, ?_, ?_⟩
    · have hle : ((0 : I) : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
      change (if ((0 : I) : ℝ) ≤ (1 : ℝ) / 2 then _ else _) = _
      rw [if_pos hle]
      have h0 : halfLeft 0 = 0 := by apply Subtype.ext; change min 1 (2 * (0 : ℝ)) = 0; norm_num
      change Quot.mk (SingRel X) ⟨k, u, seg (halfLeft 0)⟩ = _
      rw [h0, hseg0]
    · have hnot : ¬ ((1 : I) : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
      change (if ((1 : I) : ℝ) ≤ (1 : ℝ) / 2 then _ else _) = _
      rw [if_neg hnot]
      have h1 : halfRight 1 = 1 := by apply Subtype.ext; change max 0 (2 * (1 : ℝ) - 1) = 1; norm_num
      change Quot.mk (SingRel X) ⟨1, w, edgePt (halfRight 1)⟩ = _
      rw [h1, hedge1, quot_vertex_eq, hw1]
  obtain ⟨P, hP0, hP1⟩ := hz
  refine ⟨{
    toHomotopy := ⟨⟨fun p => P p.1, P.continuous.comp continuous_fst⟩,
      fun t => by rw [hpt t]; exact hP0,
      fun _ => hP1⟩
    prop' := fun _ _ ht => by
      rcases ht with ⟨i, _⟩
      exact i.elim0 }⟩

private lemma cons_mem_boundary {n : ℕ} {p : I × (I^Fin n)} :
    Fin.cons (α := fun _ : Fin (n + 1) => I) p.1 p.2 ∈ Cube.boundary (Fin (n + 1)) ↔
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary (Fin n) := by
  change (∃ i : Fin (n + 1), Fin.cons (α := fun _ : Fin (n + 1) => I) p.1 p.2 i = 0 ∨
    Fin.cons (α := fun _ : Fin (n + 1) => I) p.1 p.2 i = 1) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.cases (fun h => ?_) (fun j h => ?_) i hi
    · exact (Fin.cons_zero _ _ ▸ h).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr ⟨j, by simpa only [Fin.cons_succ] using h⟩)
  · rintro (h | h | ⟨j, hj⟩)
    · exact ⟨0, Or.inl (by simpa only [Fin.cons_zero])⟩
    · exact ⟨0, Or.inr (by simpa only [Fin.cons_zero])⟩
    · exact ⟨j.succ, by simpa only [Fin.cons_succ]⟩

private def cubeSplit (n : ℕ) : (I^Fin (n + 1)) ≃ₜ I × (I^Fin n) where
  toFun t := (t 0, Fin.tail t)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := by
    apply Prod.ext
    · exact Fin.cons_zero (α := fun _ : Fin (n + 1) => I) p.1 p.2
    · exact Fin.tail_cons (α := fun _ : Fin (n + 1) => I) p.1 p.2
  continuous_toFun := (continuous_apply 0).prodMk <|
    continuous_pi fun i => continuous_apply i.succ
  continuous_invFun := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using continuous_fst
    · simpa only [Fin.cons_succ] using (show Continuous fun p : I × (I^Fin n) => p.2 j
        from (continuous_apply j).comp continuous_snd)

private lemma postcomp_transAt {N X Y : Type} [DecidableEq N] [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (i : N) (p q : GenLoop N X x) :
    let fp : GenLoop N Y y := ⟨f.comp p.val, fun t ht => (congrArg f (GenLoop.boundary p t ht)).trans hf⟩
    let fq : GenLoop N Y y := ⟨f.comp q.val, fun t ht => (congrArg f (GenLoop.boundary q t ht)).trans hf⟩
    f.comp (GenLoop.transAt i p q).val = (GenLoop.transAt i fp fq).val := by
  intro fp fq
  apply ContinuousMap.ext
  intro t
  change f (GenLoop.transAt i p q t) = GenLoop.transAt i fp fq t
  simp_rw [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

private lemma postcomp_symmAt {N X Y : Type} [DecidableEq N] [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (i : N) (p : GenLoop N X x) :
    let fp : GenLoop N Y y := ⟨f.comp p.val, fun t ht => (congrArg f (GenLoop.boundary p t ht)).trans hf⟩
    f.comp (GenLoop.symmAt i p).val = (GenLoop.symmAt i fp).val := by
  intro fp
  apply ContinuousMap.ext
  intro t
  change f (GenLoop.symmAt i p t) = GenLoop.symmAt i fp t
  simp_rw [GenLoop.symmAt, GenLoop.coe_copy]
  rfl

/-- Contractibility of the singular realization of the based path space: every based cube loop is null-homotopic. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (x0 : X) (n : ℕ),
    let PX := {γ : C(I, X) // γ 0 = x0}
    let p0 : PX := ⟨ContinuousMap.const I x0, rfl⟩
    let rel (a b : Σ k : ℕ, Σ _ : C(Delta k, PX), Delta k) : Prop :=
      ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : C(Delta k, PX)) (t : Delta m),
        a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
        b = ⟨k, u, stdSimplex.map f t⟩
    let TP := Quot rel
    let y0P : TP := Quot.mk rel ⟨0, ContinuousMap.const _ p0,
      ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
    ∀ g : GenLoop (Fin n) TP y0P,
      g.val.HomotopicRel (ContinuousMap.const _ y0P) (Cube.boundary (Fin n))

/-- The singular realization of the based loop space is homeomorphic to the fiber of the path-endpoint realization over the basepoint. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (x0 : X),
    let PX := {γ : C(I, X) // γ 0 = x0}
    let ΩX := {γ : C(I, X) // γ 0 = x0 ∧ γ 1 = x0}
    let rel (Y : Type) [TopologicalSpace Y] (a b : Σ k : ℕ, Σ _ : C(Delta k, Y), Delta k) : Prop :=
      ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : C(Delta k, Y)) (t : Delta m),
        a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
        b = ⟨k, u, stdSimplex.map f t⟩
    let lift {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (φ : C(A, B)) :
        C(Quot (rel A), Quot (rel B)) :=
      ⟨Quot.map (fun c => ⟨c.1, φ.comp c.2.1, c.2.2⟩) (by
        rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
        exact ⟨m, k, f, φ.comp u, t, rfl, rfl⟩),
        continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
          change Continuous fun t : Delta k => (⟨k, φ.comp u, t⟩ : Σ k, Σ _ : C(Delta k, B), Delta k)
          exact continuous_sigmaMk.comp (continuous_sigmaMk (i := φ.comp u)))⟩
    let pEnd : C(PX, X) :=
      ⟨fun γ => γ.val 1, (continuous_eval_const (1 : I)).comp continuous_subtype_val⟩
    let iΩ : C(ΩX, PX) := ⟨fun γ => ⟨γ.val, γ.property.1⟩, continuous_subtype_val.subtype_mk _⟩
    let y0X : Quot (rel X) :=
      Quot.mk (rel X) ⟨0, ContinuousMap.const _ x0, ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
    ∃ e : Quot (rel ΩX) ≃ₜ {z : Quot (rel PX) // lift pEnd z = y0X},
      ∀ z, (e z).val = lift iΩ z

/-- Relative cube homotopy lifting for the singular realization of the path-endpoint fibration. -/
def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (x0 : X) (n : ℕ),
    let PX := {γ : C(I, X) // γ 0 = x0}
    let rel (Y : Type) [TopologicalSpace Y] (a b : Σ k : ℕ, Σ _ : C(Delta k, Y), Delta k) : Prop :=
      ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : C(Delta k, Y)) (t : Delta m),
        a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
        b = ⟨k, u, stdSimplex.map f t⟩
    let pEnd : C(PX, X) :=
      ⟨fun γ => γ.val 1, (continuous_eval_const (1 : I)).comp continuous_subtype_val⟩
    let q : C(Quot (rel PX), Quot (rel X)) :=
      ⟨Quot.map (fun c => ⟨c.1, pEnd.comp c.2.1, c.2.2⟩) (by
        rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
        exact ⟨m, k, f, pEnd.comp u, t, rfl, rfl⟩),
        continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
          change Continuous fun t : Delta k => (⟨k, pEnd.comp u, t⟩ : Σ k, Σ _ : C(Delta k, X), Delta k)
          exact continuous_sigmaMk.comp (continuous_sigmaMk (i := pEnd.comp u)))⟩
    ∀ (g : C(I^Fin n, Quot (rel PX))) (h : C(I × (I^Fin n), Quot (rel X))),
      (∀ t, h (0, t) = q (g t)) →
      (∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = q (g t)) →
      ∃ l : C(I × (I^Fin n), Quot (rel PX)),
        (∀ t, l (0, t) = g t) ∧
        (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
        (∀ s t, q (l (s, t)) = h (s, t))

theorem main : H1 → H2 → H3 → OMA.R_mo_106971_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3
  have ev_reflects_null :
      ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (x0 : X)
        (g : GenLoop (Fin n) (SingReal X) (singBase X x0)),
        ((singEv X).comp g.val).HomotopicRel (ContinuousMap.const _ x0) (Cube.boundary (Fin n)) →
        g.val.HomotopicRel (ContinuousMap.const _ (singBase X x0)) (Cube.boundary (Fin n)) := by
    intro n
    induction n with
    | zero =>
      intro X _ x0 g hnull
      exact ev_reflects_null_zero x0 g hnull
    | succ n ih =>
      intro X _ x0 g hnull
      let PX := PathSpace X x0
      let ΩX := LoopSpace X x0
      let p0 : PX := ⟨ContinuousMap.const I x0, rfl⟩
      let ω0 : ΩX := ⟨ContinuousMap.const I x0, rfl, rfl⟩
      let pEnd : C(PX, X) :=
        ⟨fun γ => γ.val 1, (continuous_eval_const (1 : I)).comp continuous_subtype_val⟩
      let iΩ : C(ΩX, PX) :=
        ⟨fun γ => ⟨γ.val, γ.property.1⟩, continuous_subtype_val.subtype_mk _⟩
      let q : C(SingReal PX, SingReal X) :=
        ⟨Quot.map (fun c : SingCells PX => (⟨c.1, pEnd.comp c.2.1, c.2.2⟩ : SingCells X)) (by
          rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
          exact ⟨m, k, f, pEnd.comp u, t, rfl, rfl⟩),
          continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
            change Continuous fun t : Delta k => (⟨k, pEnd.comp u, t⟩ : SingCells X)
            exact continuous_sigmaMk.comp (continuous_sigmaMk (i := pEnd.comp u)))⟩
      let incl : C(SingReal ΩX, SingReal PX) :=
        ⟨Quot.map (fun c : SingCells ΩX => (⟨c.1, iΩ.comp c.2.1, c.2.2⟩ : SingCells PX)) (by
          rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
          exact ⟨m, k, f, iΩ.comp u, t, rfl, rfl⟩),
          continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
            change Continuous fun t : Delta k => (⟨k, iΩ.comp u, t⟩ : SingCells PX)
            exact continuous_sigmaMk.comp (continuous_sigmaMk (i := iΩ.comp u)))⟩
      have hq_base : q (singBase PX p0) = singBase X x0 :=
        congrArg (fun u' : C(Delta 0, X) => Quot.mk (SingRel X) ⟨0, u', t0⟩)
          (ContinuousMap.ext fun _ => rfl)
      have hincl_base : incl (singBase ΩX ω0) = singBase PX p0 :=
        congrArg (fun u' : C(Delta 0, PX) => Quot.mk (SingRel PX) ⟨0, u', t0⟩)
          (ContinuousMap.ext fun _ => rfl)
      have hq_ev : ∀ z : SingReal PX, singEv X (q z) = pEnd (singEv PX z) := by
        intro z
        refine Quot.inductionOn z fun c => rfl
      have hincl_ev : ∀ z : SingReal ΩX, singEv PX (incl z) = iΩ (singEv ΩX z) := by
        intro z
        refine Quot.inductionOn z fun c => rfl
      let split := cubeSplit n
      let H : C(I × (I^Fin n), SingReal X) := g.val.comp ⟨split.symm, split.symm.continuous⟩
      have hH0 : ∀ t : I^Fin n, H (0, t) = singBase X x0 := fun t =>
        GenLoop.boundary g (split.symm (0, t)) (cons_mem_boundary.mpr (Or.inl rfl))
      have hH1 : ∀ t : I^Fin n, H (1, t) = singBase X x0 := fun t =>
        GenLoop.boundary g (split.symm (1, t)) (cons_mem_boundary.mpr (Or.inr (Or.inl rfl)))
      have hHbd : ∀ s t, t ∈ Cube.boundary (Fin n) → H (s, t) = singBase X x0 := fun s t ht =>
        GenLoop.boundary g (split.symm (s, t)) (cons_mem_boundary.mpr (Or.inr (Or.inr ht)))
      have hlift := h3 X x0 n
      dsimp only at hlift
      obtain ⟨L, hL0, hLbd, hLq⟩ := hlift (ContinuousMap.const _ (singBase PX p0)) H
        (fun t => (hH0 t).trans hq_base.symm)
        (fun s t ht => (hHbd s t ht).trans hq_base.symm)
      have hfib := h2 X x0
      dsimp only at hfib
      obtain ⟨e, he⟩ := hfib
      let L1 : C(I^Fin n, {z : SingReal PX // q z = singBase X x0}) :=
        ⟨fun t => ⟨L (1, t), (hLq 1 t).trans (hH1 t)⟩,
          (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
      have hbase_e : e (singBase ΩX ω0) = ⟨singBase PX p0, hq_base⟩ := by
        apply Subtype.ext
        exact (he (singBase ΩX ω0)).trans hincl_base
      have hbase_esymm : e.symm ⟨singBase PX p0, hq_base⟩ = singBase ΩX ω0 :=
        (congrArg e.symm hbase_e).symm.trans (e.symm_apply_apply (singBase ΩX ω0))
      let wMap : C(I^Fin n, SingReal ΩX) := (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp L1
      have hwBd : ∀ t ∈ Cube.boundary (Fin n), wMap t = singBase ΩX ω0 := fun t ht =>
        (congrArg e.symm (Subtype.ext (hLbd 1 t ht))).trans hbase_esymm
      let w : GenLoop (Fin n) (SingReal ΩX) (singBase ΩX ω0) := ⟨wMap, hwBd⟩
      have hwNullEv : ((singEv ΩX).comp w.val).HomotopicRel (ContinuousMap.const _ ω0)
          (Cube.boundary (Fin n)) := by
        obtain ⟨F⟩ := hnull
        let ΛMap : C(I × (I^Fin n), C(I, X)) :=
          ⟨fun p => (singEv PX (L p)).val,
            continuous_subtype_val.comp ((singEv PX).continuous.comp L.continuous)⟩
        let Λ : C((I × (I^Fin n)) × I, X) := ContinuousMap.uncurry ΛMap
        let Λ1 : C(I × (I × (I^Fin n)), X) :=
          ⟨fun p => Λ (p.2, p.1), Λ.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
        let F1 : C(I × (I × (I^Fin n)), X) :=
          ⟨fun p => F (p.1, split.symm p.2),
            F.toHomotopy.toContinuousMap.continuous.comp
              (continuous_fst.prodMk (split.symm.continuous.comp continuous_snd))⟩
        have hmatchΛ : ∀ a : I × (I^Fin n), Λ1 (1, a) = F1 (0, a) := by
          intro a
          change (singEv PX (L a)).val 1 = F (0, split.symm a)
          have h1' : (singEv PX (L a)).val 1 = singEv X (q (L a)) := (hq_ev (L a)).symm
          rw [h1', hLq a.1 a.2]
          exact (F.toHomotopy.apply_zero (split.symm a)).symm
        let Mraw : I × (I × (I^Fin n)) → X := fun p =>
          if (p.1 : ℝ) ≤ (1 : ℝ) / 2 then Λ1 (halfLeft p.1, p.2) else F1 (halfRight p.1, p.2)
        have hMraw_cont : Continuous Mraw := continuous_piecewise_half Λ1 F1 hmatchΛ
        have hM0 : ∀ (s : I) (t : I^Fin n), Mraw (0, (s, t)) = x0 := by
          intro s t
          have hle : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
          dsimp [Mraw]
          rw [if_pos hle]
          have h0 : halfLeft 0 = 0 := by
            apply Subtype.ext; change min 1 (2 * (0 : ℝ)) = 0; norm_num
          change (singEv PX (L (s, t))).val (halfLeft 0) = x0
          rw [h0]
          exact (singEv PX (L (s, t))).property
        have hM1 : ∀ (s : I) (t : I^Fin n), Mraw (1, (s, t)) = x0 := by
          intro s t
          have hnot : ¬ ((1 : ℝ) ≤ (1 : ℝ) / 2) := by norm_num
          dsimp [Mraw]
          rw [if_neg hnot]
          have h1' : halfRight 1 = 1 := by
            apply Subtype.ext; change max 0 (2 * (1 : ℝ) - 1) = 1; norm_num
          change F (halfRight 1, split.symm (s, t)) = x0
          rw [h1']
          exact F.toHomotopy.apply_one _
        let G1Map : I × (I^Fin n) → ΩX := fun p =>
          ⟨⟨fun r => Mraw (r, (unitInterval.symm p.1, p.2)),
            hMraw_cont.comp (continuous_id.prodMk continuous_const)⟩,
            hM0 (unitInterval.symm p.1) p.2, hM1 (unitInterval.symm p.1) p.2⟩
        have hG1_cont : Continuous G1Map := by
          refine Continuous.subtype_mk ?_ _
          apply ContinuousMap.continuous_of_continuous_uncurry
          exact hMraw_cont.comp (continuous_snd.prodMk
            ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_fst)))
        have hev_w : ∀ t : I^Fin n, (singEv PX (L (1, t))).val = (singEv ΩX (w.val t)).val := by
          intro t
          have heq : L (1, t) = incl (w.val t) :=
            (congrArg Subtype.val (e.apply_symm_apply (L1 t))).symm.trans (he (w.val t))
          exact (congrArg (fun z => (singEv PX z).val) heq).trans
            (congrArg Subtype.val (hincl_ev (w.val t)))
        let G0Map : I × (I^Fin n) → ΩX := fun p =>
          ⟨⟨fun r => (singEv ΩX (w.val p.2)).val (stretch p.1 r),
            (singEv ΩX (w.val p.2)).val.continuous.comp
              (continuous_stretch.comp (continuous_const.prodMk continuous_id))⟩,
            (congrArg (singEv ΩX (w.val p.2)).val (stretch_zero_right p.1)).trans
              (singEv ΩX (w.val p.2)).property.1,
            (congrArg (singEv ΩX (w.val p.2)).val (stretch_one_right p.1)).trans
              (singEv ΩX (w.val p.2)).property.2⟩
        have hG0_cont : Continuous G0Map := by
          refine Continuous.subtype_mk ?_ _
          apply ContinuousMap.continuous_of_continuous_uncurry
          have hev_uncurry : Continuous (fun q : (I^Fin n) × I => (singEv ΩX (w.val q.1)).val q.2) :=
            (ContinuousMap.uncurry ⟨fun t => (singEv ΩX (w.val t)).val,
              continuous_subtype_val.comp ((singEv ΩX).continuous.comp w.val.continuous)⟩).continuous
          exact hev_uncurry.comp ((continuous_snd.comp continuous_fst).prodMk
            (continuous_stretch.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
        have hG0_0 : ∀ t, G0Map (0, t) = singEv ΩX (w.val t) := by
          intro t; apply Subtype.ext; apply ContinuousMap.ext; intro r
          change (singEv ΩX (w.val t)).val (stretch 0 r) = _
          rw [stretch_zero_left]
        have hG0_1 : ∀ t, G0Map (1, t) = G1Map (0, t) := by
          intro t; apply Subtype.ext; apply ContinuousMap.ext; intro r
          change (singEv ΩX (w.val t)).val (stretch 1 r) = Mraw (r, (unitInterval.symm 0, t))
          rw [unitInterval.symm_zero]
          dsimp [Mraw]
          by_cases hr : (r : ℝ) ≤ (1 : ℝ) / 2
          · rw [if_pos hr]
            have hst : stretch 1 r = halfLeft r := by
              apply Subtype.ext; change min 1 ((1 + (1 : ℝ)) * (r : ℝ)) = min 1 (2 * (r : ℝ)); ring_nf
            change (singEv ΩX (w.val t)).val (stretch 1 r) = (singEv PX (L (1, t))).val (halfLeft r)
            rw [hst, hev_w t]
          · rw [if_neg hr]
            have hst1 : stretch 1 r = 1 := by
              apply Subtype.ext
              change min 1 ((1 + (1 : ℝ)) * (r : ℝ)) = 1
              exact min_eq_left (by linarith)
            have hmem : split.symm (1, t) ∈ Cube.boundary (Fin (n + 1)) :=
              cons_mem_boundary.mpr (Or.inr (Or.inl rfl))
            exact ((congrArg (singEv ΩX (w.val t)).val hst1).trans (singEv ΩX (w.val t)).property.2).trans
              ((F.prop' (halfRight r) _ hmem).trans (congrArg (singEv X) (GenLoop.boundary g _ hmem))).symm
        have hG0_bd : ∀ s t, t ∈ Cube.boundary (Fin n) → G0Map (s, t) = singEv ΩX (w.val t) := by
          intro s t ht
          apply Subtype.ext; apply ContinuousMap.ext; intro r
          have hwbd : w.val t = singBase ΩX ω0 := GenLoop.boundary w t ht
          change (singEv ΩX (w.val t)).val (stretch s r) = (singEv ΩX (w.val t)).val r
          rw [hwbd]
          rfl
        have hG1_1 : ∀ t, G1Map (1, t) = ω0 := by
          intro t; apply Subtype.ext; apply ContinuousMap.ext; intro r
          change Mraw (r, (unitInterval.symm 1, t)) = x0
          rw [unitInterval.symm_one]
          dsimp [Mraw]
          by_cases hr : (r : ℝ) ≤ (1 : ℝ) / 2
          · rw [if_pos hr]
            change (singEv PX (L (0, t))).val _ = x0
            rw [hL0 t]
            rfl
          · rw [if_neg hr]
            have hmem : split.symm (0, t) ∈ Cube.boundary (Fin (n + 1)) :=
              cons_mem_boundary.mpr (Or.inl rfl)
            exact (F.prop' _ _ hmem).trans (congrArg (singEv X) (GenLoop.boundary g _ hmem))
        have hG1_bd : ∀ s t, t ∈ Cube.boundary (Fin n) → G1Map (s, t) = G1Map (0, t) := by
          intro s t ht
          apply Subtype.ext; apply ContinuousMap.ext; intro r
          have hval : ∀ s' : I, Mraw (r, (s', t)) = x0 := by
            intro s'
            dsimp [Mraw]
            by_cases hr : (r : ℝ) ≤ (1 : ℝ) / 2
            · rw [if_pos hr]
              change (singEv PX (L (s', t))).val _ = x0
              rw [hLbd s' t ht]
              rfl
            · rw [if_neg hr]
              have hmem : split.symm (s', t) ∈ Cube.boundary (Fin (n + 1)) :=
                cons_mem_boundary.mpr (Or.inr (Or.inr ht))
              exact (F.prop' _ _ hmem).trans (congrArg (singEv X) (GenLoop.boundary g _ hmem))
          change Mraw (r, (unitInterval.symm s, t)) = Mraw (r, (unitInterval.symm 0, t))
          rw [hval, hval]
        have hstep0 : ((singEv ΩX).comp w.val).HomotopicRel
            ⟨fun t => G1Map (0, t), hG1_cont.comp (continuous_const.prodMk continuous_id)⟩
            (Cube.boundary (Fin n)) :=
          ⟨{ toHomotopy := ⟨⟨G0Map, hG0_cont⟩, hG0_0, hG0_1⟩, prop' := hG0_bd }⟩
        have hstep1 : (⟨fun t => G1Map (0, t), hG1_cont.comp (continuous_const.prodMk continuous_id)⟩ :
            C(I^Fin n, ΩX)).HomotopicRel (ContinuousMap.const _ ω0) (Cube.boundary (Fin n)) :=
          ⟨{ toHomotopy := ⟨⟨G1Map, hG1_cont⟩, fun _ => rfl, hG1_1⟩, prop' := hG1_bd }⟩
        exact hstep0.trans hstep1
      have hwNull : w.val.HomotopicRel (ContinuousMap.const _ (singBase ΩX ω0)) (Cube.boundary (Fin n)) :=
        ih ΩX ω0 w hwNullEv
      obtain ⟨Kw⟩ := hwNull
      let K : C(I × (I^Fin n), SingReal PX) := incl.comp Kw.toHomotopy.toContinuousMap
      have hK0 : ∀ t, K (0, t) = L (1, t) := fun t =>
        (congrArg incl (Kw.toHomotopy.apply_zero t)).trans
          ((he (w.val t)).symm.trans (congrArg Subtype.val (e.apply_symm_apply (L1 t))))
      have hK1 : ∀ t, K (1, t) = singBase PX p0 := fun t =>
        (congrArg incl (Kw.toHomotopy.apply_one t)).trans hincl_base
      have hKbd : ∀ s t, t ∈ Cube.boundary (Fin n) → K (s, t) = singBase PX p0 := fun s t ht =>
        (congrArg incl ((Kw.prop' s t ht).trans (GenLoop.boundary w t ht))).trans hincl_base
      have hKq : ∀ s t, q (K (s, t)) = singBase X x0 := fun s t =>
        (congrArg q (he (Kw (s, t))).symm).trans (e (Kw (s, t))).property
      let LclosedMap : C(I × (I^Fin n), SingReal PX) :=
        ⟨fun p =>
          if (p.1 : ℝ) ≤ (1 : ℝ) / 2 then L (halfLeft p.1, p.2) else K (halfRight p.1, p.2),
          continuous_piecewise_half L K (fun t => (hK0 t).symm)⟩
      let LloopMap : C(I^Fin (n + 1), SingReal PX) :=
        LclosedMap.comp ⟨split, split.continuous⟩
      have hLloopBd : ∀ t ∈ Cube.boundary (Fin (n + 1)), LloopMap t = singBase PX p0 := by
        intro t ht
        let p := split t
        have hp : split.symm p ∈ Cube.boundary (Fin (n + 1)) := by
          simpa only [p, Homeomorph.symm_apply_apply] using ht
        change LclosedMap p = singBase PX p0
        rcases cons_mem_boundary.mp hp with h0 | h1' | hbd
        · have hle : (p.1 : ℝ) ≤ (1 : ℝ) / 2 := by rw [h0]; norm_num
          dsimp [LclosedMap]; rw [if_pos hle]
          have h0' : halfLeft p.1 = 0 := by
            apply Subtype.ext; change min 1 (2 * (p.1 : ℝ)) = 0; rw [h0]; norm_num
          rw [h0']; exact hL0 p.2
        · have hnot : ¬ (p.1 : ℝ) ≤ (1 : ℝ) / 2 := by rw [h1']; norm_num
          dsimp [LclosedMap]; rw [if_neg hnot]
          have h1'' : halfRight p.1 = 1 := by
            apply Subtype.ext; change max 0 (2 * (p.1 : ℝ) - 1) = 1; rw [h1']; norm_num
          rw [h1'']; exact hK1 p.2
        · dsimp [LclosedMap]
          split_ifs
          · exact hLbd _ p.2 hbd
          · exact hKbd _ p.2 hbd
      let Lloop : GenLoop (Fin (n + 1)) (SingReal PX) (singBase PX p0) := ⟨LloopMap, hLloopBd⟩
      have hLloopNull : Lloop.val.HomotopicRel (ContinuousMap.const _ (singBase PX p0))
          (Cube.boundary (Fin (n + 1))) := h1 X x0 (n + 1) Lloop
      have hqLloopNull : (q.comp Lloop.val).HomotopicRel (ContinuousMap.const _ (singBase X x0))
          (Cube.boundary (Fin (n + 1))) := by
        obtain ⟨F⟩ := hLloopNull.comp_continuousMap q
        exact ⟨F.cast rfl (ContinuousMap.ext fun _ => hq_base)⟩
      let SMap : C(I × (I^Fin (n + 1)), SingReal X) :=
        ⟨fun p => H (stretch p.1 (split p.2).1, (split p.2).2),
          H.continuous.comp ((continuous_stretch.comp
            (continuous_fst.prodMk (continuous_fst.comp (split.continuous.comp continuous_snd)))).prodMk
            (continuous_snd.comp (split.continuous.comp continuous_snd)))⟩
      have hS0 : ∀ t, SMap (0, t) = g.val t := by
        intro t
        change H (stretch 0 (split t).1, (split t).2) = g.val t
        rw [stretch_zero_left]
        change g.val (split.symm (split t)) = g.val t
        rw [split.symm_apply_apply]
      have hS1 : ∀ t, SMap (1, t) = q (Lloop.val t) := by
        intro t
        let p := split t
        change H (stretch 1 p.1, p.2) = q (LclosedMap p)
        dsimp [LclosedMap]
        by_cases hp : (p.1 : ℝ) ≤ (1 : ℝ) / 2
        · rw [if_pos hp, hLq]
          have hst : stretch 1 p.1 = halfLeft p.1 := by
            apply Subtype.ext; change min 1 ((1 + (1 : ℝ)) * (p.1 : ℝ)) = min 1 (2 * (p.1 : ℝ)); ring_nf
          rw [hst]
        · rw [if_neg hp, hKq]
          have hst1 : stretch 1 p.1 = 1 := by
            apply Subtype.ext; change min 1 ((1 + (1 : ℝ)) * (p.1 : ℝ)) = 1
            exact min_eq_left (by linarith)
          rw [hst1, hH1]
      have hSbd : ∀ s t, t ∈ Cube.boundary (Fin (n + 1)) → SMap (s, t) = g.val t := by
        intro s t ht
        let p := split t
        have hp : split.symm p ∈ Cube.boundary (Fin (n + 1)) := by
          simpa only [p, Homeomorph.symm_apply_apply] using ht
        have hgbd : g.val t = singBase X x0 := GenLoop.boundary g t ht
        rw [hgbd]
        change H (stretch s p.1, p.2) = singBase X x0
        rcases cons_mem_boundary.mp hp with h0 | h1' | hbd
        · rw [h0, stretch_zero_right, hH0]
        · rw [h1', stretch_one_right, hH1]
        · exact hHbd _ p.2 hbd
      have hg_to_qL : g.val.HomotopicRel (q.comp Lloop.val) (Cube.boundary (Fin (n + 1))) :=
        ⟨{ toHomotopy := ⟨SMap, hS0, hS1⟩, prop' := hSbd }⟩
      exact hg_to_qL.trans hqLloopNull
  unfold OMA.R_mo_106971_R1_H1_R1_H3_R1.H1
  dsimp only
  intro n hn g
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  let φ : (I^Fin (m + 1)) ≃ₜ Delta (m + 1) := cubeToSimplex
  let ev : C(SingReal TOP, TOP) := singEv TOP
  let u : Family (m + 1) := (ev.comp g.val).comp ⟨φ.symm, φ.symm.continuous⟩
  have huBd : ∀ s : Delta (m + 1), (∃ j : Fin (m + 2), s.val j = 0) → u s = Homeomorph.refl E := by
    intro s hs
    have hbd : φ.symm s ∈ Cube.boundary (Fin (m + 1)) := by
      rw [cubeToSimplex_boundary]
      simpa only [φ, Homeomorph.apply_symm_apply] using hs
    have hgbd : g.val (φ.symm s) = singBase TOP (Homeomorph.refl E) := GenLoop.boundary g _ hbd
    change ev (g.val (φ.symm s)) = Homeomorph.refl E
    rw [hgbd]
    rfl
  let gSingleMap : C(I^Fin (m + 1), SingReal TOP) :=
    ⟨fun t => Quot.mk (SingRel TOP) ⟨m + 1, u, φ t⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp
        ((continuous_sigmaMk (i := u)).comp φ.continuous))⟩
  have hgSingleBd : ∀ t ∈ Cube.boundary (Fin (m + 1)),
      gSingleMap t = singBase TOP (Homeomorph.refl E) := by
    intro t ht
    obtain ⟨j, hj⟩ := (cubeToSimplex_boundary t).mp ht
    obtain ⟨s, hs⟩ := map_succAbove_eq (φ t) j hj
    let face : Fin (m + 1) →o Fin (m + 2) := (Fin.succAboveOrderEmb j).toOrderHom
    let uFace : Family m :=
      ⟨fun z => u (stdSimplex.map face z), u.continuous.comp (stdSimplex.continuous_map face)⟩
    have hstep1 : Quot.mk (SingRel TOP) ⟨m + 1, u, φ t⟩ = Quot.mk (SingRel TOP) ⟨m, uFace, s⟩ := by
      rw [← hs]
      exact (Quot.sound ⟨m, m + 1, face, u, s, rfl, rfl⟩).symm
    have huFace : uFace = ContinuousMap.const _ (Homeomorph.refl E) :=
      ContinuousMap.ext fun z => huBd _ ⟨j, map_succAbove_apply_self j z⟩
    let c0 : Fin (m + 1) →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    have hstep2 : Quot.mk (SingRel TOP) ⟨m, uFace, s⟩ = singBase TOP (Homeomorph.refl E) := by
      rw [huFace]
      refine Quot.sound ⟨m, 0, c0, ContinuousMap.const _ (Homeomorph.refl E), s, ?_, ?_⟩
      · exact congrArg (fun u' : Family m => (⟨m, u', s⟩ : SingCells TOP))
          (ContinuousMap.ext fun _ => rfl)
      · rw [map_const_zero]; rfl
    exact hstep1.trans hstep2
  let gSingle : GenLoop (Fin (m + 1)) (SingReal TOP) (singBase TOP (Homeomorph.refl E)) :=
    ⟨gSingleMap, hgSingleBd⟩
  let gDiff : GenLoop (Fin (m + 1)) (SingReal TOP) (singBase TOP (Homeomorph.refl E)) :=
    GenLoop.transAt (0 : Fin (m + 1)) (GenLoop.symmAt (0 : Fin (m + 1)) gSingle) g
  have hevSingle : ev.comp gSingle.val = ev.comp g.val :=
    ContinuousMap.ext fun t => congrArg (ev.comp g.val) (φ.symm_apply_apply t)
  have hevDiffNull : (ev.comp gDiff.val).HomotopicRel
      (ContinuousMap.const _ (Homeomorph.refl E)) (Cube.boundary (Fin (m + 1))) := by
    let evg : GenLoop (Fin (m + 1)) TOP (Homeomorph.refl E) :=
      ⟨ev.comp g.val, fun t ht => congrArg ev (GenLoop.boundary g t ht)⟩
    let evs : GenLoop (Fin (m + 1)) TOP (Homeomorph.refl E) :=
      ⟨ev.comp gSingle.val, fun t ht => congrArg ev (GenLoop.boundary gSingle t ht)⟩
    have heq_ev : evs = evg := Subtype.ext hevSingle
    have hcomp1 : ev.comp gDiff.val =
        (GenLoop.transAt (0 : Fin (m + 1)) (GenLoop.symmAt (0 : Fin (m + 1)) evs) evg).val := by
      have h1' := postcomp_transAt (y := Homeomorph.refl E) ev rfl (0 : Fin (m + 1))
        (GenLoop.symmAt (0 : Fin (m + 1)) gSingle) g
      have h2' := postcomp_symmAt (y := Homeomorph.refl E) ev rfl (0 : Fin (m + 1)) gSingle
      refine h1'.trans ?_
      have hsym : (⟨ev.comp (GenLoop.symmAt (0 : Fin (m + 1)) gSingle).val,
          fun t ht => (congrArg ev (GenLoop.boundary (GenLoop.symmAt (0 : Fin (m + 1)) gSingle) t ht)).trans rfl⟩ :
          GenLoop (Fin (m + 1)) TOP (Homeomorph.refl E)) =
          GenLoop.symmAt (0 : Fin (m + 1)) evs := Subtype.ext h2'
      exact congrArg (fun a => (GenLoop.transAt (0 : Fin (m + 1)) a evg).val) hsym
    rw [hcomp1, heq_ev]
    let xev : HomotopyGroup (Fin (m + 1)) TOP (Homeomorph.refl E) := ⟦evg⟧
    let yev : HomotopyGroup (Fin (m + 1)) TOP (Homeomorph.refl E) := ⟦GenLoop.symmAt (0 : Fin (m + 1)) evg⟧
    have hgrp : (⟦GenLoop.transAt (0 : Fin (m + 1)) (GenLoop.symmAt (0 : Fin (m + 1)) evg) evg⟧ :
        HomotopyGroup (Fin (m + 1)) TOP (Homeomorph.refl E)) = ⟦GenLoop.const⟧ := by
      have hmul : xev * yev = ⟦GenLoop.transAt (0 : Fin (m + 1)) (GenLoop.symmAt (0 : Fin (m + 1)) evg) evg⟧ :=
        HomotopyGroup.mul_spec (i := (0 : Fin (m + 1)))
      have hinv : xev⁻¹ = yev := HomotopyGroup.inv_spec (i := (0 : Fin (m + 1)))
      rw [← hmul, ← hinv, mul_inv_cancel, HomotopyGroup.one_def]
    exact Quotient.exact hgrp
  have hgDiffNull : gDiff.val.HomotopicRel
      (ContinuousMap.const _ (singBase TOP (Homeomorph.refl E))) (Cube.boundary (Fin (m + 1))) :=
    ev_reflects_null (m + 1) TOP (Homeomorph.refl E) gDiff hevDiffNull
  let xg : HomotopyGroup (Fin (m + 1)) (SingReal TOP) (singBase TOP (Homeomorph.refl E)) := ⟦g⟧
  let xs : HomotopyGroup (Fin (m + 1)) (SingReal TOP) (singBase TOP (Homeomorph.refl E)) := ⟦gSingle⟧
  let ys : HomotopyGroup (Fin (m + 1)) (SingReal TOP) (singBase TOP (Homeomorph.refl E)) :=
    ⟦GenLoop.symmAt (0 : Fin (m + 1)) gSingle⟧
  have hgrpT : xg = xs := by
    apply eq_of_mul_inv_eq_one
    have hinv : xs⁻¹ = ys := HomotopyGroup.inv_spec (i := (0 : Fin (m + 1)))
    have hmul : xg * ys = ⟦gDiff⟧ := HomotopyGroup.mul_spec (i := (0 : Fin (m + 1)))
    rw [hinv, hmul, HomotopyGroup.one_def]
    exact Quotient.sound hgDiffNull
  refine ⟨u, φ, cubeToSimplex_boundary, huBd, ?_⟩
  exact Quotient.exact hgrpT

end

end OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1
