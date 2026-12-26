import OMAStatements.S_mo_253573
import Mathlib

open OMA.S_mo_253573 in
theorem OMA_Helpers.geom (w : ℕ) (hw : 1 ≤ w) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ w) * geomSeries w = 1 := by
  ext d
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geomSeries, PowerSeries.coeff_mk]
  by_cases h : w ≤ d
  · have h0 : d ≠ 0 := by omega
    have h2 : w ∣ d - w ↔ w ∣ d := (Nat.dvd_sub_iff_left h (dvd_refl w))
    simp [h, h0, h2]
  · by_cases h0 : d = 0
    · subst h0; simp; omega
    · have : ¬ w ∣ d := fun h' => h (Nat.le_of_dvd (by omega) h')
      simp [h, h0, this]

open OMA.S_mo_253573 in
theorem OMA_Helpers.wps {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i) :
    (∏ i : Fin m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)) * wpsSeries w = 1 := by
  rw [wpsSeries, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => OMA_Helpers.geom _ (hw i)

open OMA.S_mo_253573 in
theorem OMA_Helpers.cnt {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 1 ≤ w i) :
    PowerSeries.coeff d (wpsSeries w) = (weightedCount w d : ℤ) := by
  classical
  rw [wpsSeries, PowerSeries.coeff_prod, weightedCount]
  simp only [geomSeries, PowerSeries.coeff_mk, Finset.prod_ite_zero, Finset.prod_const_one]
  rw [Finset.sum_boole, ← Nat.card_eq_finsetCard]
  congr 1
  refine Nat.card_congr ⟨fun l => ⟨fun i => l.1 i / w i, ?_⟩, fun e => ⟨Finsupp.equivFunOnFinite.symm fun i => w i * e.1 i, ?_⟩, ?_, ?_⟩
  · have h := l.2
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at h
    exact (Finset.sum_congr rfl fun i hi => Nat.mul_div_cancel' (h.2 i hi)).trans h.1.1
  · simp [Finset.mem_finsuppAntidiag, e.2]
  · intro l
    have h := l.2
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at h
    ext i
    simpa using Nat.mul_div_cancel' (h.2 i (Finset.mem_univ i))
  · intro e
    ext i
    simpa using Nat.mul_div_cancel_left (e.1 i) (hw i)

open OMA.S_mo_253573 in
theorem OMA_Helpers.ones (m d : ℕ) (hm : 1 ≤ m) :
    weightedCount (fun _ : Fin m => 1) d = (d + m - 1).choose (m - 1) := by
  classical
  have h : weightedCount (fun _ : Fin m => 1) d = Fintype.card (Sym (Fin m) d) := by
    rw [weightedCount, ← Nat.card_eq_fintype_card]
    simp only [one_mul]
    exact Nat.card_congr (Sym.equivNatSumOfFintype (Fin m) d).symm
  rw [h, Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm m d]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_253573.main := by
  refine ⟨OMA_Helpers.geom, fun w hw => OMA_Helpers.wps w hw, fun w deg hw => ?_,
    fun w d hw => OMA_Helpers.cnt w d hw, OMA_Helpers.ones⟩
  rw [OMA.S_mo_253573.ciSeries, mul_left_comm, OMA_Helpers.wps w hw, mul_one]
