import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1
import Mathlib

/-! Restrict the cluster graph to its core and trim the retained clusters. -/

-- Credit: @bigdegenenergy

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H1

open OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1

private theorem card_cast_le {n : ℕ} (s : Finset (Fin n)) : (s.card : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)

private theorem regular_trim {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    {P Q A B : Finset α} {a d η : ℝ}
    (hAa : A ⊆ P) (hBa : B ⊆ Q)
    (hA : (P.card : ℝ) ≤ 2 * (A.card : ℝ))
    (hB : (Q.card : ℝ) ≤ 2 * (B.card : ℝ))
    (ha : 0 ≤ a) (haη : 2 * a ≤ η) (had : a ≤ d)
    (hunif : G.IsUniform a P Q) (hd : 2 * d ≤ (G.edgeDensity P Q : ℝ)) :
    G.IsUniform η A B ∧ d ≤ (G.edgeDensity A B : ℝ) := by
  have hPa := mul_le_mul_of_nonneg_right hA ha
  have hQa := mul_le_mul_of_nonneg_right hB ha
  have hdens : (G.edgeDensity P Q : ℝ) ≤ 1 := by
    exact_mod_cast G.edgeDensity_le_one P Q
  have haone : 2 * a ≤ 1 := by linarith only [had, hd, hdens]
  have hbigA : (P.card : ℝ) * a ≤ (A.card : ℝ) := by
    have haA := mul_le_mul_of_nonneg_left haone (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
    nlinarith only [hPa, haA]
  have hbigB : (Q.card : ℝ) * a ≤ (B.card : ℝ) := by
    have haB := mul_le_mul_of_nonneg_left haone (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
    nlinarith only [hQa, haB]
  have hbase := hunif hAa hBa hbigA hbigB
  refine ⟨?_, ?_⟩
  · intro S hS T hT hsizeS hsizeT
    have hSA := mul_le_mul_of_nonneg_left haη (Nat.cast_nonneg A.card)
    have hTB := mul_le_mul_of_nonneg_left haη (Nat.cast_nonneg B.card)
    have hh := hunif (hS.trans hAa) (hT.trans hBa)
      (show (P.card : ℝ) * a ≤ (S.card : ℝ) by nlinarith only [hsizeS, hPa, hSA])
      (show (Q.card : ℝ) * a ≤ (T.card : ℝ) by nlinarith only [hsizeT, hQa, hTB])
    have htri := abs_sub_le (G.edgeDensity S T : ℝ) (G.edgeDensity P Q : ℝ)
      (G.edgeDensity A B : ℝ)
    rw [abs_sub_comm (G.edgeDensity P Q : ℝ) (G.edgeDensity A B : ℝ)] at htri
    linarith only [htri, hh, hbase, haη]
  · have hlow := (abs_lt.mp hbase).1
    linarith only [hd, hlow, had]

private theorem trim : H1 := by
  intro ε d δ η n t H instH P R U he hemax hd hdmax hδ hδmax hη ht hm hlarge
    hP hcard hreg hU hdeg hind
  classical
  let m := n / t
  let r := U.card
  have hmP : ∀ i, m ≤ (P i).card := fun i => (hcard i).1
  choose B hBsub hBcard using fun i => Finset.exists_subset_card_eq (hmP i)
  have hBtwice : ∀ i, ((P i).card : ℝ) ≤ 2 * ((B i).card : ℝ) := by
    intro i
    have hh : (P i).card ≤ 2 * (B i).card := by
      rw [hBcard]
      have hh := (hcard i).2
      change (P i).card ≤ m + 1 at hh
      change 1 ≤ m at hm
      omega
    exact_mod_cast hh
  let e : Fin r ≃ {i : Fin t // i ∈ U} :=
    Fintype.equivOfCardEq (by simp [r])
  let p : Fin r → Fin t := fun i => (e i).val
  have hp : Function.Injective p := fun _ _ hh => e.injective (Subtype.ext hh)
  have hpU : ∀ i, p i ∈ U := fun i => (e i).property
  let V : Fin r → Finset (Fin n) := fun i => B (p i)
  let Q := R.comap p
  have hrle : (r : ℝ) ≤ (t : ℝ) := card_cast_le U
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hmnon : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have htd : (1 / 2 : ℝ) ≤ 1 - δ / 4 := by linarith only [hemax, hδmax]
  have htr : (t : ℝ) ≤ 2 * (r : ℝ) := by
    have hh := (mul_le_mul_of_nonneg_right htd htpos.le).trans hU
    linarith only [hh]
  have hprod : (t : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.mul_div_le n t
  have hrem : (n : ℝ) < (t : ℝ) * (m : ℝ) + (t : ℝ) := by
    have hmod := Nat.mod_lt n (show 0 < t by omega)
    have hdiv : t * m + n % t = n := Nat.div_add_mod n t
    have hh : n < t * m + t := by omega
    exact_mod_cast hh
  have htn : (t : ℝ) ≤ δ / 4 * (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hlarge htpos.le
    have hq := mul_le_mul_of_nonneg_left hprod hδ.le
    nlinarith only [hh, hq]
  refine ⟨r, V, Q, by exact_mod_cast htr, by exact_mod_cast hrle, ?_⟩
  refine ⟨?_, fun i => hBcard (p i), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hP (fun hh => hij (hp hh))).mono (hBsub _) (hBsub _)
  · have hh := mul_le_mul_of_nonneg_right hU hmnon
    have hq := mul_le_mul_of_nonneg_left hprod (show 0 ≤ δ / 4 by positivity)
    have hδn := mul_nonneg hδ.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith only [hh, hq, htn, hrem, hδn]
  · intro i j hij
    obtain ⟨hunif, hdense⟩ := hreg (p i) (p j) hij
    have hamin : 0 ≤ min (d / 2) (η / 2) := le_min (by positivity) (by positivity)
    have hminη : 2 * min (d / 2) (η / 2) ≤ η := by
      linarith only [min_le_right (d / 2) (η / 2)]
    have hmind : min (d / 2) (η / 2) ≤ d := by
      linarith only [min_le_left (d / 2) (η / 2), hd]
    exact regular_trim H (hBsub _) (hBsub _) (hBtwice _) (hBtwice _) hamin hminη hmind
      hunif hdense
  · intro i
    obtain ⟨N, hN, hNdeg⟩ := hdeg (p i) (hpU i)
    let J : Finset (Fin r) := Finset.univ.filter fun j => p j ∈ N
    have himg : J.image p = N ∩ U := by
      ext x
      simp only [Finset.mem_image, Finset.mem_inter, J, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hj, hpU j⟩
      · rintro ⟨hN, hU⟩
        let j := e.symm ⟨x, hU⟩
        have hj : p j = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hU⟩)
        exact ⟨j, hj.symm ▸ hN, hj⟩
    have hJcard : (J.card : ℝ) = ((N ∩ U).card : ℝ) := by
      rw [← himg, Finset.card_image_of_injective _ hp]
    have hsum : (N.card : ℝ) + (r : ℝ) ≤ (t : ℝ) + ((N ∩ U).card : ℝ) := by
      have hsum_eq : ((N ∪ U).card : ℝ) + ((N ∩ U).card : ℝ) = (N.card : ℝ) + (r : ℝ) := by
        exact_mod_cast Finset.card_union_add_card_inter N U
      linarith only [hsum_eq, card_cast_le (N ∪ U)]
    have hNcoef : 0 ≤ 3 / 4 - 2 * d - δ := by linarith only [hdmax, hδmax, hemax]
    refine ⟨J, fun j hj => hN (p j) (Finset.mem_filter.mp hj).2, ?_⟩
    calc
      (3 / 4 - 2 * d - δ) * (r : ℝ) ≤ (3 / 4 - 2 * d - δ) * (t : ℝ) :=
        mul_le_mul_of_nonneg_left hrle hNcoef
      _ ≤ (J.card : ℝ) := by
        have hδt := mul_nonneg hδ.le htpos.le
        nlinarith only [hU, hNdeg, hsum, hJcard, hδt]
  · intro I hI
    have hindep : ∀ i ∈ I.image p, ∀ j ∈ I.image p, ¬ R.Adj i j := by
      intro i hi j hj
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
      exact hI i' hi' j' hj'
    have hh := hind (I.image p) hindep
    rw [Finset.card_image_of_injective _ hp] at hh
    have hc : 0 ≤ 1 / 4 - ε / 4 := by linarith only [hemax]
    calc
      (I.card : ℝ) < (1 / 4 - ε / 2) * (t : ℝ) := hh
      _ ≤ (1 / 4 - ε / 4) * ((1 - δ / 4) * (t : ℝ)) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ htpos.le
        nlinarith only [he.le, hδmax, mul_nonneg he.le hδ.le]
      _ ≤ (1 / 4 - ε / 4) * (r : ℝ) := mul_le_mul_of_nonneg_left hU hc

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H1

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1.H1 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H1.trim
