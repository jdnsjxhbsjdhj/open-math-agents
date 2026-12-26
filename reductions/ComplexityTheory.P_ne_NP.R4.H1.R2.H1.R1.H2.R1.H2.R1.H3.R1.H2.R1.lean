import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @NotoriousPyro

/- Reduce prime-pair growth to one-sided dyadic prime-count estimates and
independent exponential growth. The main proof evaluates the finite-set
difference and off-diagonal cardinality. -/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- Eventual lower estimate for primes below twice the dyadic endpoint. -/
def H1 : Prop :=
  let scale := fun j : ℕ => 2^j / (j+1)
  ∃ J : ℕ, ∀ j ≥ J,
    2 * scale j ≤ (2*2^j).primesBelow.card

/-- Eventual upper estimate for primes below the dyadic endpoint. -/
def H2 : Prop :=
  let scale := fun j : ℕ => 2^j / (j+1)
  ∃ J : ℕ, ∀ j ≥ J,
    2 * (2^j).primesBelow.card ≤ 3 * scale j

/-- The dyadic scale eventually dominates every fixed polynomial. -/
def H3 : Prop :=
  let scale := fun j : ℕ => 2^j / (j+1)
  ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    2 * (18 * n^d + 1) < scale (n/2)

theorem main : H1 → H2 → H3 →
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1.H2
  simp only
  rintro ⟨J, hT⟩ ⟨K, hB⟩ hgrowth
  intro d
  rcases hgrowth d with ⟨N, hN⟩
  refine ⟨max N (2 * max J K + 2), ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnJK : 2 * max J K + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hJmax : J ≤ max J K := le_max_left _ _
  have hKmax : K ≤ max J K := le_max_right _ _
  have hjJ : J ≤ n/2 := by omega
  have hjK : K ≤ n/2 := by omega
  let j := n/2
  let s := 2^j / (j+1)
  let T := (2*2^j).primesBelow.card
  let B := (2^j).primesBelow.card
  let u : Finset ℕ := (2*2^j).primesBelow
  let v : Finset ℕ := (2^j).primesBelow
  let p := (u \ v).card
  have hT' := hT (n/2) hjJ
  have hB' := hB (n/2) hjK
  have hN' := hN n hnN
  change 2 * s ≤ T at hT'
  change 2 * B ≤ 3 * s at hB'
  change 2 * (18 * n^d + 1) < s at hN'
  have hpow : 2^j ≤ 2*2^j := by omega
  have hsubset : v ⊆ u := by
    intro q hq
    exact Nat.primesBelow_mono hpow hq
  have hBT : B ≤ T := by
    change v.card ≤ u.card
    exact Finset.card_le_card hsubset
  have hp : p = T - B := by
    change (u \ v).card = u.card - v.card
    exact Finset.card_sdiff_of_subset hsubset
  have hs : s ≤ 2 * p := by omega
  have hAp : 18 * n^d + 1 < p := by omega
  have hp2 : 2 ≤ p := by omega
  have hsquare : p + p ≤ p * p := by nlinarith
  have hple : p ≤ p * p - p := by omega
  have hAlt : 18 * n^d < p := by omega
  change 18 * n^d < (u \ v).offDiag.card
  rw [Finset.offDiag_card]
  change 18 * n^d < p * p - p
  exact hAlt.trans_le hple

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
