import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped BigOperators

/-- Global agreeing-pair balance at the center position. -/
def H1 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let sigma := fun (i : ℕ) (z : ℕ × ℕ) =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let A := fun j i => ∑ z ∈ pairs j, |sigma i z|
  let S := fun j i => ∑ z ∈ pairs j, sigma i z
  ∃ J : ℕ, ∀ j ≥ J,
    0 < A j (j/2) ∧
    ((pairs j).card : ℤ) ≤ 3 * A j (j/2) ∧
    10 * |S j (j/2)| ≤ A j (j/2)

/-- Every allowed product-window key has many agreeing pairs at the center. -/
def H2 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let sigma := fun (i : ℕ) (z : ℕ × ℕ) =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let A := fun j i => ∑ z ∈ pairs j, |sigma i z|
  let keys := fun j r w => (pairs j).image (fun z => z.1*z.2 / 2^r % 2^w)
  ∃ J : ℕ, ∀ j ≥ J, ∀ r w : ℕ, r+w ≤ 2*j+2 → w ≤ j/2 →
    100 * ((keys j r w).card : ℤ) ≤ A j (j/2)

/-- Random-scale signed second moment of the product-window fibers. -/
def H3 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let sigma := fun (i : ℕ) (z : ℕ × ℕ) =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let A := fun j i => ∑ z ∈ pairs j, |sigma i z|
  let S := fun j i => ∑ z ∈ pairs j, sigma i z
  let keys := fun j r w => (pairs j).image (fun z => z.1*z.2 / 2^r % 2^w)
  let Q := fun j i r w => ∑ k ∈ keys j r w,
    (∑ z ∈ pairs j with z.1*z.2 / 2^r % 2^w = k, sigma i z)^2
  ∃ J : ℕ, ∀ j ≥ J, ∀ r w : ℕ, r+w ≤ 2*j+2 → w ≤ j/2 →
    ((keys j r w).card : ℤ) * Q j (j/2) r w ≤
      2 * (((keys j r w).card : ℤ) * A j (j/2) + S j (j/2)^2)

lemma two_mul_min_eq_sub_abs (a b : ℤ) : 2 * min a b = a + b - |a-b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    omega
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    omega

lemma sum_abs_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, |f i|)^2 ≤ (s.card : ℤ) * ∑ i ∈ s, f i^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |f i|) (fun _ => 1)
  simpa [sq_abs, mul_comm] using h

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  rcases h1 with ⟨J1, h1⟩
  rcases h2 with ⟨J2, h2⟩
  rcases h3 with ⟨J3, h3⟩
  refine ⟨max J1 (max J2 J3), ?_⟩
  intro j hj
  have hj1 : J1 ≤ j := by omega
  have hj2 : J2 ≤ j := by omega
  have hj3 : J3 ≤ j := by omega
  rcases h1 j hj1 with ⟨hA0', hCard', hS'⟩
  refine ⟨j/2, by omega, by omega, ?_⟩
  intro r w hrw hw read
  classical
  let P := ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let i := j/2
  let key := fun z : ℕ × ℕ => z.1*z.2 / 2^r % 2^w
  let sigma := fun z : ℕ × ℕ =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let keys := P.image key
  let d := fun k => ∑ z ∈ P with key z = k, sigma z
  let A : ℤ := ∑ z ∈ P, |sigma z|
  let S : ℤ := ∑ z ∈ P, sigma z
  let K : ℤ := (keys.card : ℤ)
  let Q : ℤ := ∑ k ∈ keys, (d k)^2
  let B : ℤ := ∑ k ∈ keys, |d k|
  have hA0 : 0 < A := by simpa [A, P, sigma, i] using hA0'
  have hCard : (P.card : ℤ) ≤ 3 * A := by simpa [A, P, sigma, i] using hCard'
  have hS : 10 * |S| ≤ A := by simpa [A, S, P, sigma, i] using hS'
  have hK : 100 * K ≤ A := by
    simpa [A, K, keys, P, key, sigma, i] using h2 j hj2 r w hrw hw
  have hQ : K * Q ≤ 2 * (K * A + S^2) := by
    simpa [A, S, K, Q, d, keys, P, key, sigma, i] using h3 j hj3 r w hrw hw
  have hA_nonneg : 0 ≤ A := le_of_lt hA0
  have hB_nonneg : 0 ≤ B := by
    unfold B
    exact Finset.sum_nonneg fun k hk => abs_nonneg (d k)
  have hmaps : ∀ z ∈ P, key z ∈ keys := by
    intro z hz
    exact Finset.mem_image_of_mem key hz
  have hA_sum : A = ∑ k ∈ keys, ∑ z ∈ P with key z = k, |sigma z| := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps (fun z => |sigma z|)).symm
  have hS_sq : 100 * S^2 ≤ A^2 := by
    have hfactor : 0 ≤ (A - 10*|S|) * (A + 10*|S|) :=
      mul_nonneg (sub_nonneg.mpr hS)
        (add_nonneg hA_nonneg (mul_nonneg (by norm_num) (abs_nonneg S)))
    nlinarith [sq_abs S]
  have hKA : 100 * K * A ≤ A^2 := by
    have hmul := mul_le_mul_of_nonneg_right hK hA_nonneg
    nlinarith
  have hKQ : 100 * (K * Q) ≤ 4 * A^2 := by
    have hmul := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℤ) ≤ 100)
    nlinarith [hKA, hS_sq]
  have hCauchy : B^2 ≤ K * Q := by
    simpa [B, Q, K, mul_comm] using sum_abs_sq_le_card_mul_sum_sq keys d
  have hBsq : 100 * B^2 ≤ 4 * A^2 := by
    have hmul := mul_le_mul_of_nonneg_left hCauchy (by norm_num : (0 : ℤ) ≤ 100)
    nlinarith [hmul, hKQ]
  have hB : 5 * B ≤ A := by
    by_contra! hcontra
    have hpos : 0 < 10*B - 2*A := by omega
    have hsum : 0 < 10*B + 2*A := by
      have h10B : 0 ≤ 10*B := mul_nonneg (by norm_num) hB_nonneg
      have h2A : 0 < 2*A := mul_pos (by norm_num) hA0
      omega
    have hprod := mul_pos hpos hsum
    nlinarith
  let fiber := fun k => P.filter (fun z => key z = k)
  let zero := fun k => ((fiber k).filter
    (fun z => z.1.testBit i = false ∧ z.2.testBit i = false)).card
  let one := fun k => ((fiber k).filter
    (fun z => z.1.testBit i = true ∧ z.2.testBit i = true)).card
  let Emin : ℤ := ∑ k ∈ keys, min (zero k : ℤ) (one k : ℤ)
  let errorPred := fun z : ℕ × ℕ =>
    z.1.testBit i = z.2.testBit i ∧ read (key z) ≠ z.1.testBit i
  let errorFiber := fun k => (fiber k).filter errorPred
  let E : ℤ := ((P.filter errorPred).card : ℤ)
  have hzero (k : ℕ) : (zero k : ℤ) = ∑ z ∈ fiber k, if sigma z = 1 then 1 else 0 := by
    simp only [zero]
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro z hz
    cases h1 : z.1.testBit i <;> cases h2 : z.2.testBit i <;> simp [sigma, h1, h2]
  have hone (k : ℕ) : (one k : ℤ) = ∑ z ∈ fiber k, if sigma z = -1 then 1 else 0 := by
    simp only [one]
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro z hz
    cases h1 : z.1.testBit i <;> cases h2 : z.2.testBit i <;> simp [sigma, h1, h2]
  have hd (k : ℕ) : d k = (zero k : ℤ) - one k := by
    rw [hzero, hone]
    unfold d
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    cases h1 : z.1.testBit i <;> cases h2 : z.2.testBit i <;> simp [sigma, h1, h2]
  have hA_fiber : A = ∑ k ∈ keys, ((zero k : ℤ) + one k) := by
    rw [hA_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hzero, hone, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    cases h1 : z.1.testBit i <;> cases h2 : z.2.testBit i <;> simp [sigma, h1, h2]
  have hEmin : 2 * Emin = A - B := by
    simp only [Emin, Finset.mul_sum]
    rw [hA_fiber]
    unfold B
    simp_rw [hd]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact two_mul_min_eq_sub_abs _ _
  have hmapsError : (P.filter errorPred : Set (ℕ × ℕ)).MapsTo key keys := by
    intro z hz
    exact Finset.mem_image_of_mem key (Finset.mem_of_mem_filter z hz)
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := P.filter errorPred) (t := keys) (f := key) hmapsError
  have hE_fiber : E = ∑ k ∈ keys, ((errorFiber k).card : ℤ) := by
    unfold E
    rw [hcard]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    have hset : (P.filter errorPred).filter (fun z => key z = k) = errorFiber k := by
      ext z
      simp only [errorFiber, fiber, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp, he⟩, hkz⟩
        exact ⟨⟨hp, hkz⟩, he⟩
      · rintro ⟨⟨hp, hkz⟩, he⟩
        exact ⟨⟨hp, he⟩, hkz⟩
    exact congrArg (fun s : Finset (ℕ × ℕ) => (s.card : ℤ)) hset
  have herr (k : ℕ) : min (zero k : ℤ) (one k : ℤ) ≤ ((errorFiber k).card : ℤ) := by
    by_cases hk : read k = false
    · have hsub : (fiber k).filter
          (fun z => z.1.testBit i = true ∧ z.2.testBit i = true) ⊆ errorFiber k := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzfiber, hztrue⟩
        change z ∈ (fiber k).filter errorPred
        refine Finset.mem_filter.mpr ⟨hzfiber, ?_⟩
        have hkey : key z = k := (Finset.mem_filter.mp hzfiber).2
        simp only [errorPred]
        rw [hkey]
        rcases hztrue with ⟨hleft, hright⟩
        refine ⟨?_, ?_⟩
        · rw [hleft, hright]
        · rw [hk, hleft]
          decide
      have hone_le : (one k : ℤ) ≤ ((errorFiber k).card : ℤ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact (min_le_right _ _).trans hone_le
    · have hktrue : read k = true := by
        have h : ∀ b : Bool, b ≠ false → b = true := by decide
        exact h (read k) hk
      have hsub : (fiber k).filter
          (fun z => z.1.testBit i = false ∧ z.2.testBit i = false) ⊆ errorFiber k := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzfiber, hzfalse⟩
        change z ∈ (fiber k).filter errorPred
        refine Finset.mem_filter.mpr ⟨hzfiber, ?_⟩
        have hkey : key z = k := (Finset.mem_filter.mp hzfiber).2
        simp only [errorPred]
        rw [hkey]
        rcases hzfalse with ⟨hleft, hright⟩
        refine ⟨?_, ?_⟩
        · rw [hleft, hright]
        · rw [hktrue, hleft]
          decide
      have hzero_le : (zero k : ℤ) ≤ ((errorFiber k).card : ℤ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact (min_le_left _ _).trans hzero_le
  have hEmin_le_E : Emin ≤ E := by
    rw [hE_fiber]
    exact Finset.sum_le_sum (fun k hk => herr k)
  have hE5 : 5 * Emin ≥ 2 * A := by linarith only [hEmin, hB]
  have hE5' : 5 * E ≥ 2 * A := by linarith only [hEmin_le_E, hE5]
  have hfinal : (P.card : ℤ) ≤ 9 * E := by linarith only [hCard, hE5', hA_nonneg]
  change P.card ≤ 9 * (P.filter errorPred).card
  apply (Nat.cast_le (α := ℤ)).mp
  push_cast
  exact hfinal

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
