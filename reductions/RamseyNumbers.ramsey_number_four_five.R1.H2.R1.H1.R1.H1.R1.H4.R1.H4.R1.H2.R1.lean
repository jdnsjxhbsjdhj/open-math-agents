import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2

/-!
# Degree-one regime (`a = 8`): split by `∑_{M8} deg_{M8} ∈ {20, 22, 24}`
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-- `a = 8` with `∑_{M8} deg_{M8} = 20` and `8 ≤ G.degree u` on `R`. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (R.filter (G.Adj 0)).card = 8 →
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
    (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 20 →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
    False

/-- `a = 8` with `∑_{M8} deg_{M8} = 22` and `7 ≤ G.degree u` on `R`. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (R.filter (G.Adj 0)).card = 8 →
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
    (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 22 →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
    False

/-- `a = 8` with `∑_{M8} deg_{M8} = 24` and `7 ≤ G.degree u` on `R`. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (R.filter (G.Adj 0)).card = 8 →
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
    (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 24 →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
    False

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha hcrossL hM8deg hcases hdegR hcrossR hR8 h01le3
  rcases hcases with h20 | h22 | h24
  · have hcross8 : ∀ u ∈ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val),
        2 ≤ ((Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ∧
        ((Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ≤ 8 ∧
        8 ≤ G.degree u ∧ G.degree u ≤ 13 :=
      fun u hu => ⟨(hcrossR u hu).1, (hcrossR u hu).2.1, hR8 h20 u hu, (hcrossR u hu).2.2.2⟩
    exact @h1 G _ hK4 hI5 noTri outR h01 h0M hdegL ha hcrossL hM8deg h20 hdegR hcross8 h01le3
  · exact @h2 G _ hK4 hI5 noTri outR h01 h0M hdegL ha hcrossL hM8deg h22 hdegR hcrossR h01le3
  · exact @h3 G _ hK4 hI5 noTri outR h01 h0M hdegL ha hcrossL hM8deg h24 hdegR hcrossR h01le3

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
