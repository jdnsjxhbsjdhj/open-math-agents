import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1
open Polynomial Finset

theorem list_prod_eq_fin_prod {α R : Type*} [CommRing R] (f : α → R) :
    ∀ (l : List α), (l.map f).prod = ∏ i : Fin l.length, f (l.get i)
  | [] => by simp
  | a :: t => by
    rw [List.map_cons, List.prod_cons, list_prod_eq_fin_prod f t]
    exact (Fin.prod_univ_succ (fun i : Fin (t.length + 1) => f ((a :: t).get i))).symm

theorem monic_int_split_of_rat_splits :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  classical
  intro m P hPmonic hPdeg hsplit
  let PQ : Polynomial ℚ := P.map (Int.castRingHom ℚ)
  have hPQ_monic : PQ.Monic := hPmonic.map (Int.castRingHom ℚ)
  have hPQ_deg : PQ.natDegree = m := by
    dsimp [PQ]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPdeg]
  have hPQ_eq : PQ = (PQ.roots.map fun r => (X - C r : Polynomial ℚ)).prod :=
    hsplit.eq_prod_roots_of_monic hPQ_monic
  have hcard : PQ.roots.card = m := by
    rw [← hsplit.natDegree_eq_card_roots, hPQ_deg]
  let l : List ℚ := PQ.roots.toList
  have hl : (l : Multiset ℚ) = PQ.roots := Multiset.coe_toList PQ.roots
  have hlen : l.length = m := by
    have hc : (l : Multiset ℚ).card = l.length := Multiset.coe_card l
    rw [← hc, hl, hcard]
  have hint : ∀ r ∈ PQ.roots, ∃ z : ℤ, (z : ℚ) = r := by
    intro r hr
    have hroot : PQ.IsRoot r := (Polynomial.mem_roots hPQ_monic.ne_zero).mp hr
    have haeval : Polynomial.aeval r P = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      simpa [PQ] using hroot
    obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hPmonic haeval
    exact ⟨z, by simpa using hz.symm⟩
  have hl_mem : ∀ i : Fin m, l.get (i.cast hlen.symm) ∈ PQ.roots := by
    intro i
    rw [← hl]
    exact Multiset.mem_coe.mpr (List.get_mem l (i.cast hlen.symm))
  let y : Fin m → ℤ := fun i => Classical.choose (hint (l.get (i.cast hlen.symm)) (hl_mem i))
  have hy_spec : ∀ i : Fin m, (y i : ℚ) = l.get (i.cast hlen.symm) := fun i =>
    Classical.choose_spec (hint (l.get (i.cast hlen.symm)) (hl_mem i))
  refine ⟨y, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hmap_rhs : (∏ i : Fin m, (X - C (y i)) : Polynomial ℤ).map (Int.castRingHom ℚ) =
      ∏ i : Fin m, (X - C (y i : ℚ)) := by
    simp [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]
  rw [hmap_rhs]
  change PQ = ∏ i : Fin m, (X - C (y i : ℚ))
  rw [hPQ_eq, ← hl, Multiset.map_coe, Multiset.prod_coe, list_prod_eq_fin_prod]
  rw [← Fin.prod_congr' (fun j : Fin l.length => (X - C (l.get j) : Polynomial ℚ)) hlen.symm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hy_spec i]

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1.monic_int_split_of_rat_splits
