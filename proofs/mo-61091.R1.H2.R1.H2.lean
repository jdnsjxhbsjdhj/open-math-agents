import OMAReductions.R_mo_61091_R1_H2_R1
import Mathlib

/-!
# Bipartite edge allocation for bounded induced-edge graphs

Pick an integer `k > L` and give every edge `(s, t)` the slots `{s, t} × [0, k)`. A finite set
`S` of edges lies inside `F × F`, where `F` is the set of endpoints of `S`, so it has at most
`|F| * k` elements, while the slots of `S` cover `F × [0, k)`. Hall's marriage theorem for
arbitrary index types (in Mathlib) then gives an injective choice of slots. An edge goes to its
left endpoint `s` when its slot lies over `s`, and otherwise to its right endpoint. Every vertex
owns only `k` slots, so it receives at most `k` edges on either side.
-/

section
open Finset

theorem OMA.solution : OMA.R_mo_61091_R1_H2_R1.H2 := by
  intro X E L hL hb
  classical
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hL.ne
  obtain ⟨f, _, _⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun e : {p : X × X // E p.1 p.2} => {e.1.1, e.1.2} ×ˢ range k).1 fun S => by
    have h := hb (S.biUnion fun e => {e.1.1, e.1.2})
    grw [hk.le, ← sum_product', sum_boole, ← card_range k] at h
    norm_cast at h
    exact (card_le_card_of_injOn (·.1) (fun _ _ => by grind) fun _ _ _ _ _ => by grind).trans
      (h.trans (card_product _ _ ▸ card_le_card (by grind)))
  let g s t := if h : E s t then f ⟨(s, t), h⟩ else (t, k)
  refine ⟨fun s t => (g s t).1 = s, k, by simp, ?_, ?_⟩ <;> simp <;>
    exact fun a _ => (card_le_card_of_injOn (fun x => if (g a x).1 = a then g a x else g x a)
      (t := {a} ×ˢ range k) (fun _ _ => by grind) fun _ _ _ _ _ => by grind).trans (by simp)

end
