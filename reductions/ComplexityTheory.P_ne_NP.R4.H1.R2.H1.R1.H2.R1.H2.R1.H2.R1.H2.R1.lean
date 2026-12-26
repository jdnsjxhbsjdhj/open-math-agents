import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @NotoriousPyro

/- Reduce the product-window key-count bound to independent one-sided
prime-digit lower estimates. The main proof bounds the keys by their
residue range and evaluates the off-diagonal absolute sum. -/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped BigOperators

/-- Eventual lower estimates for the false bit class at every position. -/
def H1 : Prop :=
  let count := fun (j i : ℕ) =>
    (((2*2^j).primesBelow \ (2^j).primesBelow).filter
      (fun p : ℕ => p.testBit i = false)).card
  let expected := fun j : ℕ => (2:ℝ)^j / (2 * Real.log (2*(2:ℝ)^j))
  ∃ J : ℕ, ∀ j ≥ J, ∀ i, 0 < i → i < j →
    100 * (2:ℝ)^(j/2) ≤ expected j ∧
    (2 : ℕ) ≤ count j i ∧
    99 * expected j ≤ 100 * (count j i : ℝ)

/-- Eventual lower estimates for the true bit class at every position. -/
def H2 : Prop :=
  let count := fun (j i : ℕ) =>
    (((2*2^j).primesBelow \ (2^j).primesBelow).filter
      (fun p : ℕ => p.testBit i = true)).card
  let expected := fun j : ℕ => (2:ℝ)^j / (2 * Real.log (2*(2:ℝ)^j))
  ∃ J : ℕ, ∀ j ≥ J, ∀ i, 0 < i → i < j →
    100 * (2:ℝ)^(j/2) ≤ expected j ∧
    (2 : ℕ) ≤ count j i ∧
    99 * expected j ≤ 100 * (count j i : ℝ)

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

theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨J, hfalse⟩ ⟨K, htrue⟩
  refine ⟨max (max J K) 2, ?_⟩
  intro j hj r w _hrw hw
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
  let keys := (s.offDiag).image (fun z => z.1*z.2 / 2^r % 2^w)
  have hi0 : 0 < i := by dsimp [i]; omega
  have hij : i < j := by dsimp [i]; omega
  obtain ⟨hGrow, hx2, hxlo⟩ := hfalse j hjJ i hi0 hij
  obtain ⟨_, hy2, hylo⟩ := htrue j hjK i hi0 hij
  change 100 * (2:ℝ)^(j/2) ≤ E at hGrow
  change 2 ≤ x at hx2
  change 2 ≤ y at hy2
  change 99 * E ≤ 100 * (x : ℝ) at hxlo
  change 99 * E ≤ 100 * (y : ℝ) at hylo
  have hkeys : keys ⊆ Finset.range (2^w) := by
    intro z hz
    rw [Finset.mem_range]
    rcases Finset.mem_image.mp hz with ⟨p, _hp, rfl⟩
    exact Nat.mod_lt _ (by positivity)
  have hKeyNat : keys.card ≤ 2^w := by
    have h := Finset.card_le_card hkeys
    simpa using h
  have hpowNat : 2^w ≤ 2^(j/2) := Nat.pow_le_pow_right (by omega) hw
  have hKeyPow : keys.card ≤ 2^(j/2) := hKeyNat.trans hpowNat
  have hKeyR : (keys.card : ℝ) ≤ (2:ℝ)^(j/2) := by
    exact_mod_cast hKeyPow
  have hA : (∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then -1 else 1) else 0|) =
      (x : ℤ) * ((x : ℤ) - 1) + (y : ℤ) * ((y : ℤ) - 1) := by
    simpa [x, y, F, T] using offDiag_abs s i
  have hx99 : 99 * (2:ℝ)^(j/2) ≤ (x : ℝ) := by
    nlinarith [hGrow, hxlo]
  have hy99 : 99 * (2:ℝ)^(j/2) ≤ (y : ℝ) := by
    nlinarith [hGrow, hylo]
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
  have hxprod : (x : ℝ) ≤ (x : ℝ) * ((x : ℝ) - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ (x : ℝ) by linarith)
      (show 0 ≤ (x : ℝ) - 2 by linarith)]
  have hyprod : (y : ℝ) ≤ (y : ℝ) * ((y : ℝ) - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ (y : ℝ) by linarith)
      (show 0 ≤ (y : ℝ) - 2 by linarith)]
  have hKey100 : 100 * (keys.card : ℝ) ≤ 100 * (2:ℝ)^(j/2) := by
    nlinarith [hKeyR]
  have hFinalR : 100 * (keys.card : ℝ) ≤
      (x : ℝ) * ((x : ℝ) - 1) + (y : ℝ) * ((y : ℝ) - 1) := by
    nlinarith [hxprod, hyprod, hx99, hy99, hKey100]
  have hFinalZ : 100 * (keys.card : ℤ) ≤
      (x : ℤ) * ((x : ℤ) - 1) + (y : ℤ) * ((y : ℤ) - 1) := by
    exact_mod_cast hFinalR
  change 100 * (keys.card : ℤ) ≤ ∑ z ∈ s.offDiag,
    |if z.1.testBit i = z.2.testBit i then
      (if z.1.testBit i then -1 else 1) else 0|
  rw [hA]
  exact hFinalZ

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
