import OMAReductions.R_mo_106971_R1_H1_R1
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

open OMA.S_mo_106971
open scoped Topology unitInterval

namespace OMA.P_mo_106971_R1_H1_R1_H2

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

end

end OMA.P_mo_106971_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1.H2 := by
  classical
  let _ : TopologicalSpace OMA.S_mo_106971.TOP := OMA.S_mo_106971.instTopologicalSpaceTOP
  unfold OMA.R_mo_106971_R1_H1_R1.H2
  dsimp only
  intro n hn f
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  let φ : (I^Fin (m + 1)) ≃ₜ OMA.S_mo_106971.Delta (m + 1) :=
    OMA.P_mo_106971_R1_H1_R1_H2.cubeToSimplex
  let u : OMA.S_mo_106971.Family (m + 1) := f.val.comp ⟨φ.symm, φ.symm.continuous⟩
  let r : OMA.S_mo_106971.Cells → OMA.S_mo_106971.Cells → Prop := fun a b =>
    ∃ (m' k : ℕ) (f' : Fin (m' + 1) →o Fin (k + 1)) (u' : OMA.S_mo_106971.Family k)
      (t : OMA.S_mo_106971.Delta m'),
      a = ⟨m', ⟨fun s => u' (stdSimplex.map f' s), u'.continuous.comp (stdSimplex.continuous_map f')⟩, t⟩ ∧
      b = ⟨k, u', stdSimplex.map f' t⟩
  let y0 : Quot r := Quot.mk r ⟨0, ContinuousMap.const _ (Homeomorph.refl OMA.S_mo_106971.E),
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  let gMap : C(I^Fin (m + 1), Quot r) :=
    ⟨fun t => Quot.mk r ⟨m + 1, u, φ t⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp
        ((continuous_sigmaMk (i := u)).comp φ.continuous))⟩
  have hgBd : ∀ t ∈ Cube.boundary (Fin (m + 1)), gMap t = y0 := by
    intro t ht
    obtain ⟨j, hj⟩ := (OMA.P_mo_106971_R1_H1_R1_H2.cubeToSimplex_boundary t).mp ht
    obtain ⟨s, hs⟩ := OMA.P_mo_106971_R1_H1_R1_H2.map_succAbove_eq (φ t) j hj
    let face : Fin (m + 1) →o Fin (m + 2) := (Fin.succAboveOrderEmb j).toOrderHom
    let uFace : OMA.S_mo_106971.Family m :=
      ⟨fun z => u (stdSimplex.map face z), u.continuous.comp (stdSimplex.continuous_map face)⟩
    have hstep1 : Quot.mk r ⟨m + 1, u, φ t⟩ = Quot.mk r ⟨m, uFace, s⟩ := by
      rw [← hs]
      exact (Quot.sound ⟨m, m + 1, face, u, s, rfl, rfl⟩).symm
    have huFace : uFace = ContinuousMap.const _ (Homeomorph.refl OMA.S_mo_106971.E) := by
      apply ContinuousMap.ext
      intro z
      have hz0 : (stdSimplex.map face z).val j = 0 :=
        OMA.P_mo_106971_R1_H1_R1_H2.map_succAbove_apply_self j z
      have hbd : φ.symm (stdSimplex.map face z) ∈ Cube.boundary (Fin (m + 1)) := by
        rw [OMA.P_mo_106971_R1_H1_R1_H2.cubeToSimplex_boundary]
        refine ⟨j, ?_⟩
        change (φ (φ.symm (stdSimplex.map face z))).val j = 0
        simpa only [Homeomorph.apply_symm_apply] using hz0
      exact GenLoop.boundary f _ hbd
    let c0 : Fin (m + 1) →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    have hstep2 : Quot.mk r ⟨m, uFace, s⟩ = y0 := by
      rw [huFace]
      have hrel : r ⟨m, ContinuousMap.const _ (Homeomorph.refl OMA.S_mo_106971.E), s⟩
          ⟨0, ContinuousMap.const _ (Homeomorph.refl OMA.S_mo_106971.E),
            ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩ := by
        refine ⟨m, 0, c0, ContinuousMap.const _ (Homeomorph.refl OMA.S_mo_106971.E), s, ?_, ?_⟩
        · exact congrArg (fun u' : OMA.S_mo_106971.Family m =>
            (⟨m, u', s⟩ : OMA.S_mo_106971.Cells)) (ContinuousMap.ext fun _ => rfl)
        · rw [OMA.P_mo_106971_R1_H1_R1_H2.map_const_zero]
      exact Quot.sound hrel
    exact hstep1.trans hstep2
  refine ⟨⟨gMap, hgBd⟩, ?_⟩
  have heq :
      (⟨Quot.lift (fun c : OMA.S_mo_106971.Cells => c.2.1 c.2.2) (by
        rintro _ _ ⟨_, _, _, _, _, rfl, rfl⟩
        rfl),
        continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u' => u'.continuous)⟩ :
        C(Quot r, OMA.S_mo_106971.TOP)).comp gMap = f.val :=
    ContinuousMap.ext fun t => congrArg f.val (φ.symm_apply_apply t)
  rw [heq]
  exact ContinuousMap.HomotopicRel.refl f.val
