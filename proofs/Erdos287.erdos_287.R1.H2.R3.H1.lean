import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3

-- Step Erdos287.erdos_287.R1.H2.R3.H1: hypothesis H1 of reduction Erdos287.erdos_287.R1.H2.R3
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos287.erdos_287.R3.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos287.erdos_287.R3.lean

/-!
# Small-Maximum Exclusion (`s (k - 1) ≤ 37`) for Erdős Problem 287

Proves `OMA.R_Erdos287_erdos_287_R1_H2_R3.H1`: every strictly increasing finite sequence
`1 < s 0 < … < s (k - 1) ≤ 37` with `∑ 1 / s i = 1` has maximum gap at least `3`.
-/

namespace OMA.P_Erdos287_erdos_287_R1_H2_R3_H1

open Erdos287

/-- The sum over any sublist of the interval is bounded by its harmonic sum. -/
private lemma harmonic_window (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1) :
    2718 * (s ⟨0, by omega⟩ - 1) < 1000 * s ⟨k - 1, by omega⟩ := by
  let a := s ⟨0, by omega⟩ - 1
  let b := s ⟨k - 1, by omega⟩
  have ha : 0 < a := by unfold a; omega
  have bounds (i : Fin k) : a < s i ∧ s i ≤ b := by
    have hmin := hs.monotone
      (show (⟨0, by omega⟩ : Fin k) ≤ i from Fin.le_def.mpr (Nat.zero_le _))
    have hmax := hs.monotone
      (show i ≤ (⟨k - 1, by omega⟩ : Fin k) from Fin.le_def.mpr (by change i.val ≤ k - 1; omega))
    unfold a b
    omega
  have hab : a ≤ b := by
    have := bounds ⟨0, by omega⟩
    omega
  let t : Fin k → ℕ := fun i => s i - 1
  have inj : Function.Injective t := by
    intro i j hij
    apply hs.injective
    have hi := bounds i
    have hj := bounds j
    unfold t at hij
    omega
  have sub : Finset.univ.image t ⊆ Finset.Ico a b := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    have hi := bounds i
    rw [Finset.mem_Ico]
    unfold t
    omega
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let g : ℕ → ℝ := fun n => Real.log (n : ℝ)
  have hlog : 1 ≤ g b - g a := by
    calc
      1 = ∑ i : Fin k, f (t i) := by
        rw [← hsum]
        apply Finset.sum_congr rfl
        intro i _
        have hi := bounds i
        have he : (t i).succ = s i := by unfold t; omega
        unfold f
        rw [← Nat.cast_succ, he]
      _ = ∑ n ∈ Finset.univ.image t, f n := (Finset.sum_image inj.injOn).symm
      _ ≤ ∑ n ∈ Finset.Ico a b, f n :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold f; positivity)
      _ ≤ ∑ n ∈ Finset.Ico a b, (g (n + 1) - g n) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn0 : 0 < n := ha.trans_le (Finset.mem_Ico.mp hn).1
        have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
        unfold f g
        rw [Nat.cast_add, Nat.cast_one,
          ← Real.log_div (by positivity : (n : ℝ) + 1 ≠ 0) hnR.ne']
        refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
        rw [inv_div]
        apply le_of_eq
        field_simp
        ring
      _ = g b - g a := by
        rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
        ring
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (ha.trans_le hab)
  change 1 ≤ Real.log (b : ℝ) - Real.log (a : ℝ) at hlog
  rw [← Real.log_div hbR.ne' haR.ne'] at hlog
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hbR haR)] at he
  have hnum : (2718 : ℝ) / 1000 < (b : ℝ) / a :=
    lt_of_lt_of_le (lt_trans (by norm_num) Real.exp_one_gt_d9) he
  have hmul := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000) haR).mp hnum
  rw [mul_comm (b : ℝ)] at hmul
  change 2718 * a < 1000 * b
  exact_mod_cast hmul

/-- Clearing denominators. If every term divides `L`, the unit fraction identity
becomes `∑ L / s i = L` in the natural numbers. -/
private lemma natsum {k : ℕ} (s : Fin k → ℕ) (L : ℕ) (hdiv : ∀ i, s i ∣ L) (hpos : ∀ i, 1 ≤ s i)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1) : ∑ i : Fin k, L / s i = L := by
  have hterm : ∀ i : Fin k, ((L / s i : ℕ) : ℝ) = (L : ℝ) * (1 / (s i : ℝ)) := by
    intro i
    have h1 := hpos i
    have hne : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_div (hdiv i) hne]
    ring
  have h : ((∑ i : Fin k, L / s i : ℕ) : ℝ) = (L : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ i : Fin k, ((L / s i : ℕ) : ℝ)
        = ∑ i : Fin k, (L : ℝ) * (1 / (s i : ℝ)) := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = (L : ℝ) * ∑ i : Fin k, 1 / (s i : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (L : ℝ) := by rw [hsum, mul_one]
  exact_mod_cast h

/-- Exclusion of one value by modular divisibility. -/
private lemma excl {k : ℕ} (s : Fin k → ℕ) (hinj : Function.Injective s) (L B q m : ℕ)
    (hnat : ∑ i : Fin k, L / s i = L) (hpos : ∀ i, 1 ≤ s i) (hB : ∀ i, s i ≤ B)
    (hmL : m ∣ L) (hm : ∀ n, 1 ≤ n → n ≤ B → n ≠ q → m ∣ L / n) (hq : ¬ m ∣ L / q)
    (i : Fin k) : s i ≠ q := by
  intro hi
  apply hq
  have hsplit : L / s i + ∑ j ∈ Finset.univ.erase i, L / s j = ∑ j : Fin k, L / s j :=
    Finset.add_sum_erase Finset.univ (fun j : Fin k => L / s j) (Finset.mem_univ i)
  have hrest : m ∣ ∑ j ∈ Finset.univ.erase i, L / s j := by
    apply Finset.dvd_sum
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    apply hm (s j) (hpos j) (hB j)
    intro hjq
    exact hne (hinj (hjq.trans hi.symm))
  have htot : m ∣ L / s i + ∑ j ∈ Finset.univ.erase i, L / s j := by
    rw [hsplit, hnat]
    exact hmL
  rw [hi] at htot
  exact (Nat.dvd_add_iff_left hrest).mpr htot

/-- Every number from 1 to 37 divides `lcm(1, …, 37) = 5342931457063200`. -/
private lemma dvd_big (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 37) : n ∣ 5342931457063200 := by
  interval_cases n <;> norm_num

end OMA.P_Erdos287_erdos_287_R1_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R1_H2_R3.H1 := by
  intro k hk s hs h0 hsum hb
  by_contra hgap
  have hlast : ∀ i : Fin k, s i ≤ s ⟨k - 1, by omega⟩ := by
    intro i
    apply hs.monotone
    rw [Fin.le_def]
    have hi := i.isLt
    change i.val ≤ k - 1
    omega
  have hfirst : ∀ i : Fin k, s ⟨0, by omega⟩ ≤ s i := by
    intro i
    apply hs.monotone
    rw [Fin.le_def]
    exact Nat.zero_le _
  have hpos : ∀ i : Fin k, 1 ≤ s i := by
    intro i
    have hi := hfirst i
    omega
  have hinj := hs.injective
  have hw := OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.harmonic_window k hk s hs h0 hsum
  have hnat := OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.natsum s 5342931457063200
    (fun i => OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.dvd_big (s i) (hpos i) ((hlast i).trans hb))
    hpos hsum
  have e32 : ∀ i : Fin k, s i ≠ 32 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 37 32 2
      hnat hpos (fun i => (hlast i).trans hb) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e31 : ∀ i : Fin k, s i ≠ 31 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 37 31 31
      hnat hpos (fun i => (hlast i).trans hb) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have b30 : s ⟨k - 1, by omega⟩ ≤ 30 := by
    by_contra hcon
    have hl := e31 ⟨k - 1, by omega⟩
    exact hgap (OMA.R_Erdos287_erdos_287_R1_H2_R3.cross_pair k hk s 31 (by omega) (by omega)
      (fun i hi => by have ha := e31 i; have hc := e32 i; omega))
  have e16 : ∀ i : Fin k, s i ≠ 16 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 30 16 4
      hnat hpos (fun i => (hlast i).trans b30) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e17 : ∀ i : Fin k, s i ≠ 17 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 30 17 17
      hnat hpos (fun i => (hlast i).trans b30) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have b15 : s ⟨k - 1, by omega⟩ ≤ 15 := by
    by_contra hcon
    have hl := e16 ⟨k - 1, by omega⟩
    exact hgap (OMA.R_Erdos287_erdos_287_R1_H2_R3.cross_pair k hk s 16 (by omega) (by omega)
      (fun i hi => by have ha := e16 i; have hc := e17 i; omega))
  have e8 : ∀ i : Fin k, s i ≠ 8 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 15 8 8
      hnat hpos (fun i => (hlast i).trans b15) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e9 : ∀ i : Fin k, s i ≠ 9 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 15 9 9
      hnat hpos (fun i => (hlast i).trans b15) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have b7 : s ⟨k - 1, by omega⟩ ≤ 7 := by
    by_contra hcon
    have hl := e8 ⟨k - 1, by omega⟩
    exact hgap (OMA.R_Erdos287_erdos_287_R1_H2_R3.cross_pair k hk s 8 (by omega) (by omega)
      (fun i hi => by have ha := e8 i; have hc := e9 i; omega))
  have e4 : ∀ i : Fin k, s i ≠ 4 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 7 4 16
      hnat hpos (fun i => (hlast i).trans b7) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e5 : ∀ i : Fin k, s i ≠ 5 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 7 5 25
      hnat hpos (fun i => (hlast i).trans b7) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have b3 : s ⟨k - 1, by omega⟩ ≤ 3 := by
    by_contra hcon
    have hl := e4 ⟨k - 1, by omega⟩
    exact hgap (OMA.R_Erdos287_erdos_287_R1_H2_R3.cross_pair k hk s 4 (by omega) (by omega)
      (fun i hi => by have ha := e4 i; have hc := e5 i; omega))
  have e2 : ∀ i : Fin k, s i ≠ 2 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 3 2 32
      hnat hpos (fun i => (hlast i).trans b3) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e3 : ∀ i : Fin k, s i ≠ 3 :=
    OMA.P_Erdos287_erdos_287_R1_H2_R3_H1.excl s hinj 5342931457063200 3 3 27
      hnat hpos (fun i => (hlast i).trans b3) (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have hz2 := e2 ⟨0, by omega⟩
  have hz3 := e3 ⟨0, by omega⟩
  have hzl := hfirst ⟨k - 1, by omega⟩
  omega
