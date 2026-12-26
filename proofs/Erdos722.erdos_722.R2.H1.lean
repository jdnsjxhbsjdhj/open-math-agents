import OMAReductions.R_Erdos722_erdos_722_R2

/-! # Binary projective Steiner triple systems -/

-- Credit: @bigdegenenergy

open Finset
open scoped BigOperators

private theorem binaryDesign {G P : Type*} [AddCommGroup G] [Fintype P] [DecidableEq P]
    (self : ∀ u : G, u + u = 0) (e : P ≃ {u : G // u ≠ 0}) :
    ∃ H : Finset (Finset P), H.IsBlockDesign 2 3 := by
  classical
  let f : P → G := fun p => (e p).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hn (p : P) : f p ≠ 0 := (e p).property
  let H : Finset (Finset P) := (univ.powersetCard 3).filter (fun B => (∑ p ∈ B, f p) = 0)
  have memH (B : Finset P) : B ∈ H ↔ B.card = 3 ∧ (∑ p ∈ B, f p) = 0 := by
    simp [H, mem_powersetCard]
  refine ⟨H, fun B hB => ((memH B).mp hB).1, ?_⟩
  intro S hS
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS
  have hs : f a + f b ≠ 0 := by
    intro h
    exact hab (hf (add_left_cancel (h.trans (self (f a)).symm)).symm)
  let c := e.symm ⟨f a + f b, hs⟩
  have hc : f c = f a + f b := congrArg Subtype.val (e.apply_symm_apply _)
  have hca : c ≠ a := by
    intro h
    have hh : f a + f b = f a + 0 := by simpa [h] using hc.symm
    exact hn b (add_left_cancel hh)
  have hcb : c ≠ b := by
    intro h
    have hh : f a + f b = 0 + f b := by simpa [h] using hc.symm
    exact hn a (add_right_cancel hh)
  have hcm : c ∉ ({a, b} : Finset P) := by simp [hca, hcb]
  have hbm : a ∉ ({b} : Finset P) := by simp [hab]
  have sumPair : (∑ p ∈ ({a, b} : Finset P), f p) = f a + f b := by
    rw [sum_insert hbm, sum_singleton]
  have sumBlock : (∑ p ∈ insert c ({a, b} : Finset P), f p) = 0 := by
    rw [sum_insert hcm, sumPair, ← hc, self]
  refine ⟨insert c {a, b}, ⟨(memH _).mpr ⟨?_, sumBlock⟩, subset_insert _ _⟩, ?_⟩
  · rw [card_insert_of_notMem hcm, hS]
  · intro B hB
    obtain ⟨hcard, hsum⟩ := (memH B).mp hB.1
    obtain ⟨d, hdm, rfl⟩ := exists_eq_insert_iff.mpr
      ⟨hB.2, by rw [hS, hcard]⟩
    rw [sum_insert hdm, sumPair] at hsum
    have hdc : d = c := hf (add_right_cancel (hsum.trans (by rw [← hc, self])))
    rw [hdc]

theorem OMA.solution : OMA.R_Erdos722_erdos_722_R2.H1 := by
  classical
  intro m _
  let G := Fin m → ZMod 2
  have hc : Fintype.card {u : G // u ≠ 0} = 2 ^ m - 1 := by
    rw [Fintype.card_subtype_compl (fun u : G => u = 0), Fintype.card_subtype_eq]
    simp [G, ZMod.card]
  refine binaryDesign (G := G) (fun u => ?_) (Fintype.equivFinOfCardEq hc).symm
  funext i
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (u i)
