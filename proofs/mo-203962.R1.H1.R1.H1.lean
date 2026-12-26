import OMAReductions.R_mo_203962_R1_H1_R1

-- Credit: @aren209

/-!
Two-row Ferrers diagrams (`D.colLen 0 = 2`, `m = D.rowLen 0 ≥ 2`, `n = D.rowLen 1 ≤ m`).
Integral coloring (`d = 1`): row 1 column `j` gets color `j`, row 0 column `j` gets
`j + 1` (or `0` in the last column). Color `i` is used `[i < m] + [i < n]` times.
Cut witnesses: `k ≤ n` uses `(2, 0)`, `n < k ≤ m` uses `(1, 0)`, `m < k` uses `(0, 0)`.
-/

namespace OMA.Mo203962Leaf

/-- The color of the cell `x` (row `x.1`, column `x.2`). -/
def col (m : ℕ) (x : ℕ × ℕ) : ℕ :=
  if x.1 = 0 then (if x.2 + 1 < m then x.2 + 1 else 0) else x.2

lemma col_zero (m j : ℕ) : col m (0, j) = if j + 1 < m then j + 1 else 0 := by
  simp [col]

lemma col_one (m j : ℕ) : col m (1, j) = j := by
  simp [col]

lemma cells_eq (D : YoungDiagram) (hc : D.colLen 0 = 2) {m n : ℕ}
    (hm : D.rowLen 0 = m) (hn : D.rowLen 1 = n) :
    D.cells = ({0} ×ˢ Finset.range m) ∪ ({1} ×ˢ Finset.range n) := by
  subst hm hn
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_range]
  constructor
  · intro h
    have hi : i < D.colLen j := YoungDiagram.mem_iff_lt_colLen.mp h
    have hle := D.colLen_anti 0 j (Nat.zero_le _)
    have hj : j < D.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr ⟨rfl, hj⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact YoungDiagram.mem_iff_lt_rowLen.mpr h

lemma cell_cases {D : YoungDiagram} (hc : D.colLen 0 = 2) {m n : ℕ}
    (hm : D.rowLen 0 = m) (hn : D.rowLen 1 = n) (a : D.cells) :
    (a.val.1 = 0 ∧ a.val.2 < m) ∨ (a.val.1 = 1 ∧ a.val.2 < n) := by
  have h : a.val ∈ ({0} ×ˢ Finset.range m) ∪ ({1} ×ˢ Finset.range n) := by
    rw [← cells_eq D hc hm hn]
    exact a.2
  simpa only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_range] using h

lemma sum_cells {D : YoungDiagram} (hc : D.colLen 0 = 2) {m n : ℕ}
    (hm : D.rowLen 0 = m) (hn : D.rowLen 1 = n) (f : ℕ × ℕ → ℕ) :
    ∑ a : D.cells, f a.val =
      ∑ j ∈ Finset.range m, f (0, j) + ∑ j ∈ Finset.range n, f (1, j) := by
  rw [Finset.sum_coe_sort D.cells f, cells_eq D hc hm hn, Finset.sum_union,
    Finset.sum_product, Finset.sum_product, Finset.sum_singleton, Finset.sum_singleton]
  rw [Finset.disjoint_left]
  rintro ⟨x1, x2⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
  have e1 := h1.1
  have e2 := h2.1
  omega

lemma ncard_cut {D : YoungDiagram} (hc : D.colLen 0 = 2) {m n : ℕ}
    (hm : D.rowLen 0 = m) (hn : D.rowLen 1 = n) (r s : ℕ) :
    ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard =
      ∑ j ∈ Finset.range m, (if r ≤ 0 ∧ s ≤ j then 1 else 0) +
        ∑ j ∈ Finset.range n, (if r ≤ 1 ∧ s ≤ j then 1 else 0) := by
  classical
  calc _ = ∑ a : D.cells, (if r ≤ a.val.1 ∧ s ≤ a.val.2 then 1 else 0) := by
          simp [Set.ncard_eq_toFinset_card', Finset.sum_boole]
    _ = _ := sum_cells hc hm hn (fun x => if r ≤ x.1 ∧ s ≤ x.2 then 1 else 0)

lemma filter_count_le_one {D : YoungDiagram} (c g : D.cells → ℕ) (t i : ℕ)
    (hinj : ∀ a b : D.cells, g a = g b → c a = c b → a = b) :
    ∑ a ∈ Finset.univ.filter (fun a : D.cells => g a = t), (if c a = i then 1 else 0) ≤ 1 := by
  rw [← Finset.card_filter]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hinj a b (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm)

lemma ind_eq (P : ℕ → Prop) [DecidablePred P] (m x0 : ℕ) (h : ∀ y < m, (P y ↔ y = x0)) :
    ∑ j ∈ Finset.range m, (if P j then 1 else 0) = if x0 < m then 1 else 0 := by
  rw [Finset.sum_congr rfl (g := fun j => if j = x0 then 1 else 0) (fun y hy => by
    have hh := h y (Finset.mem_range.mp hy)
    by_cases hp : P y
    · rw [if_pos hp, if_pos (hh.mp hp)]
    · rw [if_neg hp, if_neg (fun e => hp (hh.mpr e))])]
  simp

lemma shift_count (m c : ℕ) (hm : 1 ≤ m) (hc : c < m) :
    ∑ j ∈ Finset.range m, (if (if j + 1 < m then j + 1 else 0) = c then 1 else 0) = 1 := by
  rw [ind_eq (fun j => (if j + 1 < m then j + 1 else 0) = c) m
    (if c = 0 then m - 1 else c - 1) (fun y hy => by
      show (if y + 1 < m then y + 1 else 0) = c ↔ y = if c = 0 then m - 1 else c - 1
      split_ifs <;> constructor <;> intro hh <;> omega)]
  split_ifs <;> omega

lemma sum_lt (k m : ℕ) : ∑ i ∈ Finset.range k, (if i < m then 1 else 0) = min k m := by
  rw [← Finset.card_filter]
  have h : (Finset.range k).filter (fun i => i < m) = Finset.range (min k m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  rw [h, Finset.card_range]

theorem two_row (D : YoungDiagram) (hc : D.colLen 0 = 2) {m n : ℕ}
    (hm : D.rowLen 0 = m) (hn : D.rowLen 1 = n) (hm2 : 2 ≤ m) (hnm : n ≤ m) :
    ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i := by
  have hrow : ∀ a b : D.cells, a.val.1 = b.val.1 → col m a.val = col m b.val → a = b := by
    intro a b h1 h2
    apply Subtype.ext
    have ha := cell_cases hc hm hn a
    have hb := cell_cases hc hm hn b
    unfold col at h2
    split_ifs at h2 <;> exact Prod.ext (by omega) (by omega)
  have hcol : ∀ a b : D.cells, a.val.2 = b.val.2 → col m a.val = col m b.val → a = b := by
    intro a b h1 h2
    apply Subtype.ext
    have ha := cell_cases hc hm hn a
    have hb := cell_cases hc hm hn b
    unfold col at h2
    split_ifs at h2 <;> exact Prod.ext (by omega) (by omega)
  refine ⟨m, 1, fun i => (if i < m then 1 else 0) + (if i < n then 1 else 0), Nat.one_pos,
    ?_, ?_, ⟨fun a i => if col m a.val = i.val then 1 else 0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    show (if j < m then 1 else 0) + (if j < n then 1 else 0) ≤
      (if i < m then 1 else 0) + (if i < n then 1 else 0)
    split_ifs <;> omega
  · intro i hi
    show (if i < m then 1 else 0) + (if i < n then 1 else 0) = 0
    rw [if_neg (by omega), if_neg (by omega)]
  · intro a
    have hlt : col m a.val < m := by
      have := cell_cases hc hm hn a
      unfold col
      split_ifs <;> omega
    rw [Fin.sum_univ_eq_sum_range (fun i => if col m a.val = i then 1 else 0) m]
    simp [hlt]
  · intro r i
    exact filter_count_le_one (fun a => col m a.val) (fun a => a.val.1) r i.val hrow
  · intro s i
    exact filter_count_le_one (fun a => col m a.val) (fun a => a.val.2) s i.val hcol
  · intro i
    have hi := i.isLt
    rw [sum_cells hc hm hn (fun x => if col m x = i.val then 1 else 0)]
    simp only [col_zero, col_one]
    rw [shift_count m i.val (by omega) hi]
    have e2 : ∑ j ∈ Finset.range n, (if j = i.val then 1 else 0) =
        if i.val < n then 1 else 0 := by simp
    rw [e2, if_pos hi, one_mul]
  · intro k
    have hS : ∑ i ∈ Finset.range k, ((if i < m then 1 else 0) + (if i < n then 1 else 0)) =
        min k m + min k n := by
      rw [Finset.sum_add_distrib, sum_lt, sum_lt]
    by_cases hkn : k ≤ n
    · refine ⟨2, 0, ?_⟩
      have h0 : ({a : D.cells | 2 ≤ a.val.1 ∧ 0 ≤ a.val.2} : Set D.cells).ncard = 0 := by
        rw [ncard_cut hc hm hn]
        simp
      rw [h0, hS, Nat.min_eq_left (le_trans hkn hnm), Nat.min_eq_left hkn]
      omega
    · by_cases hkm : k ≤ m
      · refine ⟨1, 0, ?_⟩
        have h0 : ({a : D.cells | 1 ≤ a.val.1 ∧ 0 ≤ a.val.2} : Set D.cells).ncard = n := by
          rw [ncard_cut hc hm hn]
          simp
        rw [h0, hS, Nat.min_eq_left hkm, Nat.min_eq_right (by omega : n ≤ k)]
        omega
      · refine ⟨0, 0, ?_⟩
        have h0 : ({a : D.cells | 0 ≤ a.val.1 ∧ 0 ≤ a.val.2} : Set D.cells).ncard = m + n := by
          rw [ncard_cut hc hm hn]
          simp
        rw [h0, hS, Nat.min_eq_right (by omega : m ≤ k), Nat.min_eq_right (by omega : n ≤ k)]
        omega

end OMA.Mo203962Leaf

theorem OMA.solution : OMA.R_mo_203962_R1_H1_R1.H1 := by
  intro D hc hr
  obtain ⟨m, hm⟩ : ∃ m, D.rowLen 0 = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, D.rowLen 1 = n := ⟨_, rfl⟩
  have hnm : n ≤ m := by
    rw [← hm, ← hn]
    exact D.rowLen_anti 0 1 (by norm_num)
  exact OMA.Mo203962Leaf.two_row D hc hm hn (by omega) hnm
