import OMAReductions.R_mo_423115_R1_H2_R1
import Mathlib

/-!
Threshold deletion for the item-picking game. The optional-pass argument
and the top-item reduction are due to Zian Yan and Yuanhongde Wang:
https://github.com/zianyan233/mo-open-problems-notes/blob/main/mo-423115/report.md
The registered game statement is by @tatashbar.

Their insertion bound is run here directly on the compulsory game, with the
thresholds built in. Suppose a board has at least `t` items with `α ≤ a i` and
at least `t` items with `β ≤ b i`. Inserting an item `j` then raises the value
with `t` picks left by at most `max (a j - α) 0` and lowers it by at most
`max (b j - β) 0`. The induction step compares the two boards pick by pick; the
pick of `j` itself is matched by the pick of an item above the mover's
threshold. Items below both thresholds can therefore be deleted one by one.
-/

namespace PickingKernel

open OMA.S_mo_423115

theorem er {n t : ℕ} {p : Fin n → Prop} [DecidablePred p] {X : Finset (Fin n)}
    (h : t + 1 ≤ (X.filter p).card) (i : Fin n) : t ≤ ((X.erase i).filter p).card := by
  rw [Finset.filter_erase]
  have := Finset.pred_card_le_card_erase (s := X.filter p) (a := i)
  omega

theorem ins {n : ℕ} (a b : Fin n → ℚ) (α β : ℚ) (t : ℕ) (X : Finset (Fin n))
    (ha : t ≤ (X.filter fun i => 0 ≤ a i - α).card)
    (hb : t ≤ (X.filter fun i => 0 ≤ b i - β).card) (j : Fin n) (hj : j ∉ X) :
    value a b t X - max (b j - β) 0 ≤ value a b t (insert j X) ∧
      value a b t (insert j X) ≤ value a b t X + max (a j - α) 0 := by
  induction t generalizing X j with
  | zero => simp [value]
  | succ t ih =>
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (t.succ_pos.trans_le ha)
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (t.succ_pos.trans_le hb)
    rw [Finset.mem_filter] at hk hl
    have hX : X.Nonempty := ⟨k, hk.1⟩
    -- the bound for deleting a single item of `X`
    have h (m) (hm : m ∈ X) := Finset.insert_erase hm ▸ ih _ (er ha m) (er hb m) m (by simp)
    -- the bound for the subgames after a common first pick `i`
    have e (i) (hi : i ∈ X) := Finset.erase_insert_of_ne (hi.ne_of_notMem hj).symm ▸
      ih _ (er ha i) (er hb i) j (by simp [hj])
    simp only [value, dif_pos hX, dif_pos (Finset.insert_nonempty j X), Finset.sup'_insert hX,
      Finset.inf'_insert hX, Finset.erase_insert hj]
    split_ifs
    · exact ⟨le_sup_of_le_right (sub_le_iff_le_add.2 (Finset.sup'_le _ _ fun i hi =>
          sub_le_iff_le_add.1 (Finset.le_sup'_of_le _ hi (by linarith [(e i hi).1])))),
        sup_le (sub_le_iff_le_add.1 (Finset.le_sup'_of_le _ hk.1
          (by linarith [(h k hk.1).2, le_max_left (a j - α) 0, max_eq_left hk.2])))
          (Finset.sup'_le _ _ fun i hi =>
            sub_le_iff_le_add.1 (Finset.le_sup'_of_le _ hi (by linarith [(e i hi).2])))⟩
    · exact ⟨le_inf (sub_le_iff_le_add.2 (Finset.inf'_le_of_le _ hl.1
          (by linarith [(h l hl.1).1, le_max_left (b j - β) 0, max_eq_left hl.2])))
          (Finset.le_inf' _ _ fun i hi =>
            sub_le_iff_le_add.2 (Finset.inf'_le_of_le _ hi (by linarith [(e i hi).1]))),
        inf_le_of_right_le (sub_le_iff_le_add.1 (Finset.le_inf' _ _ fun i hi =>
          sub_le_iff_le_add.2 (Finset.inf'_le_of_le _ hi (by linarith [(e i hi).2]))))⟩

end PickingKernel

theorem OMA.solution : OMA.R_mo_423115_R1_H2_R1.H1 := by
  intro n a b t S U α β hUS ha hb hout
  rw [← Finset.union_eq_left.2 hUS]
  clear hUS
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h := ih fun x hx => hout x (Finset.mem_insert_of_mem hx)
    rw [Finset.insert_union]
    by_cases hU : i ∈ U
    · rwa [Finset.insert_eq_of_mem (Finset.mem_union_right _ hU)]
    have h2 := hout i (Finset.mem_insert_self i S) hU
    have h3 := PickingKernel.ins a b α β t (S ∪ U)
      (ha.trans (by gcongr; simp)) (hb.trans (by gcongr; simp))
      i (by simp [hi, hU])
    linarith [h3.1, h3.2, max_eq_right h2.1, max_eq_right h2.2]
