import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @NotoriousPyro

/- Reduce the global agreeing-pair balance to uniform one-sided estimates
for every prime digit position. The main proof evaluates the off-diagonal
sums and derives the registered arithmetic from those estimates. -/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Finset
open scoped BigOperators

/-- Eventual uniform lower estimates for both bit values at every position. -/
def H1 : Prop :=
  let count := fun (j i : ℕ) (b : Bool) =>
    (((2*2^j).primesBelow \ (2^j).primesBelow).filter
      (fun p : ℕ => p.testBit i = b)).card
  let expected := fun j : ℕ => (2:ℝ)^j / (2 * Real.log (2*(2:ℝ)^j))
  ∃ J : ℕ, ∀ j ≥ J, ∀ i, 0 < i → i < j → ∀ b : Bool,
    0 < expected j ∧
    (2 : ℕ) ≤ count j i b ∧
    99 * expected j ≤ 100 * (count j i b : ℝ)

/-- Eventual uniform upper estimates for both bit values at every position. -/
def H2 : Prop :=
  let count := fun (j i : ℕ) (b : Bool) =>
    (((2*2^j).primesBelow \ (2^j).primesBelow).filter
      (fun p : ℕ => p.testBit i = b)).card
  let expected := fun j : ℕ => (2:ℝ)^j / (2 * Real.log (2*(2:ℝ)^j))
  ∃ J : ℕ, ∀ j ≥ J, ∀ i, 0 < i → i < j → ∀ b : Bool,
    100 * (count j i b : ℝ) ≤ 101 * expected j

lemma bool_partition (s : Finset ℕ) (i : ℕ) :
    (s.filter fun p => p.testBit i = false).card +
      (s.filter fun p => p.testBit i = true).card = s.card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := s)
    (fun p => p.testBit i = false)
  have hnot : (s.filter fun p => ¬ p.testBit i = false) =
      (s.filter fun p => p.testBit i = true) := by
    ext p
    cases hp : p.testBit i <;> simp [hp]
  rw [hnot] at h
  exact h

private lemma offDiag_sum_general (s : Finset ℕ) (i : ℕ) (c : ℕ → ℤ) :
    (∑ z ∈ s.offDiag,
      if z.1.testBit i = z.2.testBit i then c z.1 else 0) =
      (∑ a ∈ s.filter (fun p => p.testBit i = false), c a) *
          ((s.filter fun p => p.testBit i = false).card : ℤ) +
        (∑ a ∈ s.filter (fun p => p.testBit i = true), c a) *
          ((s.filter fun p => p.testBit i = true).card : ℤ) -
        ∑ a ∈ s, c a := by
  classical
  set F := s.filter (fun p => p.testBit i = false) with hF
  set T := s.filter (fun p => p.testBit i = true) with hT
  let f : ℕ × ℕ → ℤ := fun z =>
    if z.1.testBit i = z.2.testBit i then c z.1 else 0
  change (∑ z ∈ s.offDiag, f z) =
    (∑ a ∈ F, c a) * (F.card : ℤ) + (∑ a ∈ T, c a) * (T.card : ℤ) -
      ∑ a ∈ s, c a
  have inner (a : ℕ) :
      (∑ b ∈ s, if a.testBit i = b.testBit i then c a else 0) =
        c a * (if a.testBit i then (T.card : ℤ) else (F.card : ℤ)) := by
    rw [← Finset.sum_filter]
    have hfilter : s.filter (fun b => a.testBit i = b.testBit i) =
        if a.testBit i then T else F := by
      ext b
      cases ha : a.testBit i <;> cases hb : b.testBit i <;>
        simp [ha, hb, F, T]
    rw [hfilter]
    cases ha : a.testBit i <;> simp [ha, nsmul_eq_mul, mul_comm]
  have hprod : (∑ z ∈ s ×ˢ s, f z) =
      (∑ a ∈ F, c a) * (F.card : ℤ) + (∑ a ∈ T, c a) * (T.card : ℤ) := by
    rw [Finset.sum_product]
    change (∑ a ∈ s, ∑ b ∈ s, if a.testBit i = b.testBit i then c a else 0) = _
    calc
      _ = ∑ a ∈ s, c a * (if a.testBit i then (T.card : ℤ) else (F.card : ℤ)) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact inner a
      _ = _ := by
        have hsplit := Finset.sum_filter_add_sum_filter_not s
          (fun a => a.testBit i = false)
          (fun a => c a * (if a.testBit i then (T.card : ℤ) else (F.card : ℤ)))
        have hnot : (s.filter fun a => ¬ a.testBit i = false) = T := by
          ext a
          cases ha : a.testBit i <;> simp [ha, T]
        rw [hnot] at hsplit
        have hFs : (∑ a ∈ F, c a * (if a.testBit i then (T.card : ℤ) else (F.card : ℤ))) =
            (∑ a ∈ F, c a) * (F.card : ℤ) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          have ha' := (Finset.mem_filter.mp ha).2
          simp [ha', F] at ha' ⊢
        have hTs : (∑ a ∈ T, c a * (if a.testBit i then (T.card : ℤ) else (F.card : ℤ))) =
            (∑ a ∈ T, c a) * (T.card : ℤ) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          have ha' := (Finset.mem_filter.mp ha).2
          simp [ha', T] at ha' ⊢
        rw [← hsplit, hFs, hTs]
  have hdiag : (∑ z ∈ s.diag, f z) = ∑ a ∈ s, c a := by
    simp [f, Finset.diag, Finset.sum_map]
  have hsubset : s.diag ⊆ s ×ˢ s := by
    intro z hz
    rw [Finset.mem_diag] at hz
    rw [Finset.mem_product]
    exact ⟨hz.1, hz.2 ▸ hz.1⟩
  have hsum : (∑ z ∈ (s ×ˢ s) \ s.diag, f z) + (∑ z ∈ s.diag, f z) =
      ∑ z ∈ s ×ˢ s, f z := Finset.sum_sdiff hsubset
  rw [Finset.product_sdiff_diag, hprod, hdiag] at hsum
  linarith

private lemma offDiag_signed (s : Finset ℕ) (i : ℕ) :
    (∑ z ∈ s.offDiag,
      if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0) =
      ((s.filter fun p => p.testBit i = false).card : ℤ) *
          (((s.filter fun p => p.testBit i = false).card : ℤ) - 1) -
        ((s.filter fun p => p.testBit i = true).card : ℤ) *
          (((s.filter fun p => p.testBit i = true).card : ℤ) - 1) := by
  classical
  set F := s.filter (fun p => p.testBit i = false) with hF
  set T := s.filter (fun p => p.testBit i = true) with hT
  have h := offDiag_sum_general s i (fun a => if a.testBit i then -1 else 1)
  change (∑ z ∈ s.offDiag,
      if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0) =
    (F.card : ℤ) * ((F.card : ℤ) - 1) - (T.card : ℤ) * ((T.card : ℤ) - 1)
  have hFs : (∑ a ∈ F, if a.testBit i then (-1 : ℤ) else 1) = (F.card : ℤ) := by
    calc
      _ = ∑ _a ∈ F, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := (Finset.mem_filter.mp ha).2
        simp [ha', F] at ha' ⊢
      _ = _ := by simp
  have hTs : (∑ a ∈ T, if a.testBit i then (-1 : ℤ) else 1) = -(T.card : ℤ) := by
    calc
      _ = ∑ _a ∈ T, (-1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := (Finset.mem_filter.mp ha).2
        simp [ha', T] at ha' ⊢
      _ = _ := by simp [nsmul_eq_mul]
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun a => a.testBit i = false) (fun a => if a.testBit i then (-1 : ℤ) else 1)
  have hnot : (s.filter fun a => ¬ a.testBit i = false) = T := by
    ext a
    cases ha : a.testBit i <;> simp [ha, T]
  rw [hnot, hFs, hTs] at hsplit
  rw [← hF, ← hT] at h
  rw [hFs, hTs, ← hsplit] at h
  refine h.trans ?_
  ring

private lemma offDiag_abs (s : Finset ℕ) (i : ℕ) :
    (∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0|) =
      ((s.filter fun p => p.testBit i = false).card : ℤ) *
          (((s.filter fun p => p.testBit i = false).card : ℤ) - 1) +
        ((s.filter fun p => p.testBit i = true).card : ℤ) *
          (((s.filter fun p => p.testBit i = true).card : ℤ) - 1) := by
  classical
  set F := s.filter (fun p => p.testBit i = false) with hF
  set T := s.filter (fun p => p.testBit i = true) with hT
  change (∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0|) =
    (F.card : ℤ) * ((F.card : ℤ) - 1) + (T.card : ℤ) * ((T.card : ℤ) - 1)
  calc
    _ = ∑ z ∈ s.offDiag,
        if z.1.testBit i = z.2.testBit i then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      by_cases h : z.1.testBit i = z.2.testBit i
      · cases h₁ : z.1.testBit i <;> cases h₂ : z.2.testBit i <;>
          simp [h, h₁, h₂]
      · simp [h]
    _ = (F.card : ℤ) * (F.card : ℤ) + (T.card : ℤ) * (T.card : ℤ) -
        (s.card : ℤ) := by
      have h := offDiag_sum_general s i (fun _ => 1)
      rw [← hF, ← hT] at h
      simpa using h
    _ = _ := by
      have hcard := bool_partition s i
      change F.card + T.card = s.card at hcard
      have hcardZ : (s.card : ℤ) = (F.card : ℤ) + (T.card : ℤ) := by
        exact_mod_cast hcard.symm
      rw [hcardZ]
      ring

private lemma offDiag_card_cast (s : Finset ℕ) (hs : 4 ≤ s.card) :
    (s.offDiag.card : ℤ) = (s.card : ℤ) * ((s.card : ℤ) - 1) := by
  have hle : s.card ≤ s.card * s.card := by
    calc
      s.card ≤ 4 * s.card := by omega
      _ ≤ s.card * s.card := Nat.mul_le_mul_right s.card hs
  rw [Finset.offDiag_card, Nat.cast_sub hle]
  push_cast
  ring

private lemma ordered_ratio (x y : ℝ) (hr : 99 * x ≤ 101 * y)
    (hx : 2 ≤ x) (hy : 2 ≤ y) :
    9 * (x * (x - 1)) ≤ 11 * (y * (y - 1)) := by
  have hx' : x ≤ (101 / 99) * y := by nlinarith
  have hx1 : x - 1 ≤ (101 / 99) * y - 1 := by nlinarith
  have hprod : x * (x - 1) ≤ ((101 / 99) * y) * ((101 / 99) * y - 1) := by
    apply mul_le_mul hx' hx1 (by linarith) (by nlinarith)
  have hy0 : 0 ≤ y := by linarith
  have hfactor : 0 ≤ (1778 / 1089) * y - 20 / 11 := by nlinarith
  have hpoly : 9 * ((101 / 99) * y) * ((101 / 99) * y - 1) ≤
      11 * (y * (y - 1)) := by
    nlinarith [mul_nonneg hy0 hfactor]
  nlinarith [hprod, hpoly]

private lemma abs_bound_of_ratios {a b : ℝ}
    (h₁ : 9 * a ≤ 11 * b) (h₂ : 9 * b ≤ 11 * a) :
    10 * |a - b| ≤ a + b := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    nlinarith

theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨J, hlower⟩ ⟨K, hupper⟩
  refine ⟨max (max J K) 2, ?_⟩
  intro j hj
  have hjJ : J ≤ j := le_trans (le_trans (le_max_left J K) (le_max_left _ _)) hj
  have hjK : K ≤ j := le_trans (le_trans (le_max_right J K) (le_max_left _ _)) hj
  have hj2 : 2 ≤ j := le_trans (le_max_right _ _) hj
  let s : Finset ℕ := (2*2^j).primesBelow \ (2^j).primesBelow
  let i : ℕ := j / 2
  let E : ℝ := (2:ℝ)^j / (2 * Real.log (2*(2:ℝ)^j))
  let F := s.filter (fun p => p.testBit i = false)
  let T := s.filter (fun p => p.testBit i = true)
  let x := F.card
  let y := T.card
  have hi0 : 0 < i := by dsimp [i]; omega
  have hij : i < j := by dsimp [i]; omega
  obtain ⟨hE, hx2, hxlo⟩ := hlower j hjJ i hi0 hij false
  obtain ⟨_, hy2, hylo⟩ := hlower j hjJ i hi0 hij true
  have hxhi := hupper j hjK i hi0 hij false
  have hyhi := hupper j hjK i hi0 hij true
  change 0 < E at hE
  change 2 ≤ x at hx2
  change 2 ≤ y at hy2
  change 99 * E ≤ 100 * (x : ℝ) at hxlo
  change 99 * E ≤ 100 * (y : ℝ) at hylo
  change 100 * (x : ℝ) ≤ 101 * E at hxhi
  change 100 * (y : ℝ) ≤ 101 * E at hyhi
  have hcard : x + y = s.card := by
    simpa [x, y, F, T] using bool_partition s i
  have hs4 : 4 ≤ s.card := by omega
  have hA : (∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0|) =
      (x : ℤ) * ((x : ℤ) - 1) + (y : ℤ) * ((y : ℤ) - 1) := by
    simpa [x, y, F, T] using offDiag_abs s i
  have hS : (∑ z ∈ s.offDiag,
      if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0) =
      (x : ℤ) * ((x : ℤ) - 1) - (y : ℤ) * ((y : ℤ) - 1) := by
    simpa [x, y, F, T] using offDiag_signed s i
  have hP : (s.offDiag.card : ℤ) =
      ((x : ℤ) + (y : ℤ)) * (((x : ℤ) + (y : ℤ)) - 1) := by
    rw [offDiag_card_cast s hs4, ← hcard]
    push_cast
    ring
  have hx2Z : (2 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx2
  have hy2Z : (2 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy2
  have hApos : 0 < ∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0| := by
    rw [hA]
    exact add_pos (mul_pos (by omega) (by omega)) (mul_pos (by omega) (by omega))
  have hPbound : (s.offDiag.card : ℤ) ≤ 3 * (∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0|) := by
    rw [hP, hA]
    nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ)),
      mul_nonneg (show 0 ≤ (x : ℤ) by omega) (show 0 ≤ (x : ℤ) - 2 by omega),
      mul_nonneg (show 0 ≤ (y : ℤ) by omega) (show 0 ≤ (y : ℤ) - 2 by omega)]
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
  have hE0 : 0 ≤ E := hE.le
  have hxy99 : 99 * (x : ℝ) ≤ 101 * (y : ℝ) := by
    nlinarith [hE0, hxhi, hylo]
  have hyx99 : 99 * (y : ℝ) ≤ 101 * (x : ℝ) := by
    nlinarith [hE0, hyhi, hxlo]
  have hratio1 : 9 * ((x : ℝ) * ((x : ℝ) - 1)) ≤
      11 * ((y : ℝ) * ((y : ℝ) - 1)) :=
    ordered_ratio (x : ℝ) (y : ℝ) hxy99 hx2R hy2R
  have hratio2 : 9 * ((y : ℝ) * ((y : ℝ) - 1)) ≤
      11 * ((x : ℝ) * ((x : ℝ) - 1)) :=
    ordered_ratio (y : ℝ) (x : ℝ) hyx99 hy2R hx2R
  have hreal : 10 * |(x : ℝ) * ((x : ℝ) - 1) - (y : ℝ) * ((y : ℝ) - 1)| ≤
      (x : ℝ) * ((x : ℝ) - 1) + (y : ℝ) * ((y : ℝ) - 1) :=
    abs_bound_of_ratios hratio1 hratio2
  have hSbound : 10 * |∑ z ∈ s.offDiag,
      if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0| ≤
      ∑ z ∈ s.offDiag,
        |if z.1.testBit i = z.2.testBit i then
          (if z.1.testBit i then -1 else 1) else 0| := by
    rw [hS, hA]
    exact_mod_cast hreal
  refine ⟨?_, ?_, ?_⟩
  · exact hApos
  · exact hPbound
  · exact hSbound

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
