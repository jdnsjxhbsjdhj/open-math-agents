import OMAReductions.R_mo_336798_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

open OMA.S_mo_336798

namespace OMA.P_mo_336798_R1_H1

private def reconstruct (c : Fin 3 → Fin 3 → Prop × Prop) (p : Fin 3 → Prop × Prop) :
    Fin 3 → Fin 3 → Fin 3 → Prop × Prop :=
  fun i j k =>
    if j = i then
      if k = i then (True, False) else p k
    else
      if k = i then p j else c j k

private lemma update_color_eq {n : ℕ} (G : SimpleGraph (Fin n)) (t : Triple n) (v : Fin n) :
    (fun i => initialColor G (Function.update t i v)) =
      reconstruct (initialColor G t) (fun j => (v = t j, G.Adj v (t j))) := by
  funext i j k
  simp only [initialColor, reconstruct]
  by_cases hj : j = i
  · subst hj
    by_cases hk : k = j
    · subst hk
      simp only [↓reduceIte, Function.update_self, eq_self_iff_true]
      exact Prod.ext rfl (propext ⟨fun h => (G.loopless.irrefl v h).elim, False.elim⟩)
    · simp only [↓reduceIte, hk, Function.update_self, Function.update_of_ne hk]
  · by_cases hk : k = i
    · subst hk
      simp only [hj, ↓reduceIte, Function.update_self, Function.update_of_ne hj]
      exact Prod.ext (propext eq_comm) (propext (G.adj_comm (t j) v))
    · simp only [hj, hk, ↓reduceIte, Function.update_of_ne hj, Function.update_of_ne hk]

private lemma count_map_univ {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (p : β) :
    Multiset.count p ((Finset.univ : Finset α).val.map f) = {v : α | f v = p}.ncard := by
  classical
  rw [Multiset.count, Multiset.countP_map, Set.ncard_eq_toFinset_card']
  change (Finset.univ.filter fun v : α => p = f v).card = _
  congr 1
  ext v
  simp [eq_comm]

end OMA.P_mo_336798_R1_H1

theorem OMA.solution : OMA.R_mo_336798_R1.H1 := by
  classical
  intro n G hprof a b hcol
  have hmap : ∀ t : Triple n,
      replacementColors G t =
        ((Finset.univ : Finset (Fin n)).val.map (fun v j => (v = t j, G.Adj v (t j)))).map
          (OMA.P_mo_336798_R1_H1.reconstruct (initialColor G t)) := by
    intro t
    rw [replacementColors, Multiset.map_map]
    refine Multiset.map_congr rfl ?_
    intro v _
    exact OMA.P_mo_336798_R1_H1.update_color_eq G t v
  rw [hmap a, hmap b, hcol]
  congr 1
  ext p
  rw [OMA.P_mo_336798_R1_H1.count_map_univ, OMA.P_mo_336798_R1_H1.count_map_univ]
  exact hprof a b hcol p
