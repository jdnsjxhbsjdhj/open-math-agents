import OMAReductions.R_mo_508456_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_508456_R1_H2_R1_H2

open Set

def Stage (x : ℕ → ℕ) (k : ℕ) : Set ℝ :=
  {a | ∃ n : ℕ, ∃ l r : ℝ, k ≤ n ∧ 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
    (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
    (k : ℝ) < (n : ℝ) * (r - l)}

def cell (q j : ℕ) : Set ℝ := Ioo (j / q : ℝ) (j.succ / q)

-- If the scaled point lies between `c + r / q` and `c + 1 + l / q`, its fractional part avoids
-- the open window `(l / q, r / q)`: otherwise the floor would sit strictly between `c` and `c + 1`.
theorem gap {y : ℝ} {q l r : ℕ} (c : ℤ) (hq : (0 : ℝ) < q) (h1 : c * q + r ≤ y * q)
    (h2 : y * q ≤ (c + 1) * q + l) : y - ⌊y⌋ ∉ Ioo (l / q : ℝ) (r / q) := fun ⟨h3, h4⟩ ↦ by
  rw [div_lt_iff₀ hq] at h3
  rw [lt_div_iff₀ hq] at h4
  have : c < ⌊y⌋ := by exact_mod_cast (by nlinarith : (c : ℝ) < ⌊y⌋)
  have : ⌊y⌋ < c + 1 := by exact_mod_cast (by nlinarith : (⌊y⌋ : ℝ) < c + 1)
  omega

-- During one parameter cell, the residue advances by at most the frequency.
theorem cell_stage (x : ℕ → ℕ) {k q j : ℕ} (hq : 0 < q) :
    (∃ n l r : ℕ, k ≤ n ∧ l < r ∧ r ≤ q ∧ k * q < n * (r - l) ∧
      ∀ i < n, let s := (j * x i) % q; s + x i ≤ l ∨ (r ≤ s ∧ s + x i ≤ q + l)) →
    cell q j ⊆ Stage x k := by
  rintro ⟨n, l, r, hn, hlr, hrq, hg, ht⟩ a ⟨ha, hb⟩
  have hQ : (0 : ℝ) < q := by positivity
  have hR : (r : ℝ) ≤ q := by exact_mod_cast hrq
  rw [div_lt_iff₀ hQ] at ha
  rw [lt_div_iff₀ hQ, Nat.cast_succ] at hb
  refine ⟨n, l / q, r / q, hn, by positivity, (by gcongr),
    (div_le_one hQ).2 hR, fun i hi ↦ ?_, ?_⟩
  · have e : ((j * x i % q : ℕ) : ℝ) + q * (j * x i / q : ℕ) = j * x i := by
      exact_mod_cast Nat.mod_add_div ..
    have p1 := mul_le_mul_of_nonneg_right ha.le (x i).cast_nonneg
    have p2 := mul_le_mul_of_nonneg_right hb.le (x i).cast_nonneg
    generalize j * x i / q = t at e
    rcases ht i hi with h | ⟨h, h'⟩
    · have h : ((j * x i % q : ℕ) : ℝ) + x i ≤ l := by exact_mod_cast h
      exact gap (t - 1) hQ
        (by push_cast; linarith [(j * x i % q).cast_nonneg (α := ℝ)]) (by push_cast; linarith)
    · have h : (r : ℝ) ≤ (j * x i % q : ℕ) := by exact_mod_cast h
      have h' : ((j * x i % q : ℕ) : ℝ) + x i ≤ q + l := by exact_mod_cast h'
      exact gap t hQ (by push_cast; linarith) (by push_cast; linarith)
  · rw [← sub_div, ← mul_div_assoc, lt_div_iff₀ hQ, ← Nat.cast_sub hlr.le]
    exact_mod_cast hg

end OMA.P_mo_508456_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_508456_R1_H2_R1.H2 := by
  open MeasureTheory Set OMA.R_mo_508456_R1_H2_R1 OMA.P_mo_508456_R1_H2_R1_H2 in
  intro x m hm hc
  change 0 < volume ({a : ℝ | ∀ k, a ∈ Stage x k} ∩ Ioc 0 1)
  simp_rw [ofPred_forall, ofPred_mem_eq, iInter_inter]
  rw [Antitone.measure_iInter (s := fun k ↦ Stage x k ∩ Ioc 0 1)
    fun k j h a ⟨⟨n, l, r, hn, h1, h2, h3, h4, h5⟩, h6⟩ ↦
      ⟨⟨n, l, r, h.trans hn, h1, h2, h3, h4, (Nat.cast_le.2 h).trans_lt h5⟩, h6⟩]
  · refine (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1 / m)).trans_le (le_iInf fun k ↦ ?_)
    obtain ⟨q, hq, A, hcard, hA⟩ := hc k
    have hQ : (0 : ℝ) < q := by positivity
    -- The cells of the certified parameters lie in the stage and in (0, 1].
    refine le_trans ?_ (measure_mono (iUnion₂_subset fun j hj a h ↦ ⟨cell_stage x hq (hA j hj) h,
      lt_of_le_of_lt (by positivity) h.1, h.2.le.trans ((div_le_one hQ).2 (by exact_mod_cast j.2))⟩))
    rw [measure_biUnion_finset (f := fun j : Fin q ↦ cell q j) (fun i _ j _ h ↦
      (Nat.mono_cast.div_const q.cast_nonneg).pairwise_disjoint_on_Ioo_succ (Fin.val_injective.ne h))
      fun _ _ ↦ measurableSet_Ioo]
    simp_rw [cell, Real.volume_Ioo, Nat.cast_succ, add_div, add_sub_cancel_left, Finset.sum_const,
      ← ENNReal.ofReal_nsmul]
    exact ENNReal.ofReal_le_ofReal (by
      rw [nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 hm) hQ]; norm_cast; linarith)
  · exact fun k ↦ ((measurable_stage x k).inter measurableSet_Ioc).nullMeasurableSet
  exact ⟨0, ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne⟩
