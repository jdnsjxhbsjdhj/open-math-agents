import OMAReductions.R_arxiv_2608_03281_R1

-- Reduction arxiv-2608.03281.R1.H1.R2 of step arxiv-2608.03281.R1.H1
-- Credit: @erubboli

namespace OMA.R_arxiv_2608_03281_R1_H1_R2

/-!
A localized form of Pak–Soskin, arXiv:2608.03281, Proposition 4.1.
Rather than require that the maximum occur for just one first-factor
size across *all* triples of a given total size, we only compare triples
with the very same outer diagram and row-by-row sums. Meeting and joining
can only decrease the first size; balancing a nested pair can only increase
it. Equality in both comparisons forces nesting and horizontal separation.
Simultaneous transposition supplies vertical separation as well.

H1, H2 and H4 are classical LR identities/inequalities (equations (2.1),
(2.2) and conjugation symmetry in the paper), to be proved for the given
tableau definition. H3 is the open numerical input, not claimed here.
-/

open OMA.S_arxiv_2608_03281 YoungDiagram

/-- Lam–Postnikov–Pylyavskyy lattice inequality. -/
def H1 : Prop := ∀ a b c : YoungDiagram, lr a b c ≤ lr (a ⊓ b) (a ⊔ b) c

/-- Okounkov averaging inequality, only for a nested pair. -/
def H2 : Prop := ∀ a b c u v : YoungDiagram, a ≤ b →
    (∀ i, u.rowLen i = (a.rowLen i + b.rowLen i) / 2) →
    (∀ i, v.rowLen i = (a.rowLen i + b.rowLen i + 1) / 2) →
    lr a b c ≤ lr u v c

/-- No tie at different first sizes within one fixed outer and row-sum class. -/
def H3 : Prop := ∀ (n : ℕ) (a b c u v : YoungDiagram), 16 ≤ n →
    IsMaximizer n a b c → IsMaximizer n u v c →
    (∀ i, a.rowLen i + b.rowLen i = u.rowLen i + v.rowLen i) → a.card = u.card

/-- Simultaneous conjugation symmetry. -/
def H4 : Prop := ∀ a b c : YoungDiagram, lr a b c = lr a.transpose b.transpose c.transpose

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/38ee921c80bc358fad9f8f075bef242da13f42dc/reductions/arxiv-2608.03281.R1.H1.R1.lean#L42-L207 (via LTS Wiki)
-- Credit: @pmaster (nonvanishing and containment lemmas through lr_ne_zero_of_isMaximizer).
/-- A box in row `i` of a Young diagram forces at least `i + 1` boxes. -/
theorem row_lt_card {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) : i < μ.card := by
  have hsub : (Finset.range (i + 1)).image (fun k : ℕ => (k, j)) ⊆ μ.cells := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact (YoungDiagram.mem_cells _).mpr
      (μ.up_left_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) le_rfl h)
  have hcard : ((Finset.range (i + 1)).image (fun k : ℕ => (k, j))).card = i + 1 := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).1), Finset.card_range]
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact Nat.lt_of_succ_le hle

/-- In a Littlewood-Richardson tableau, a box with label `v` lies in a row of index at least `v`. -/
theorem label_le_row {a b c : YoungDiagram} {T : Filling c a}
    (hT : IsLittlewoodRichardsonTableau b T) (v : ℕ) :
    ∀ x : SkewBox c a, (T x).val = v → v ≤ x.val.1 := by
  classical
  obtain ⟨hrow, -, -, hlat⟩ := hT
  induction v with
  | zero => exact fun x _ => Nat.zero_le _
  | succ i ih =>
    intro x hx
    have hi : i + 1 < c.card := by
      have h0 := (T x).isLt
      omega
    have hpos : 0 < prefixCount T x (i + 1) := by
      unfold prefixCount
      exact Finset.card_pos.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, le_rfl⟩, hx⟩⟩
    have hpos' : 0 < prefixCount T x i := lt_of_lt_of_le hpos (hlat x i hi)
    unfold prefixCount at hpos'
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos'
    obtain ⟨-, hpre, hyv⟩ := Finset.mem_filter.mp hy
    rcases hpre with hlt | ⟨heq, hcol⟩
    · have h1 := ih y hyv
      omega
    · exfalso
      rcases Nat.eq_or_lt_of_le hcol with hc | hc
      · have hxy : x = y := Subtype.ext (Prod.ext heq.symm hc)
        rw [hxy] at hx
        omega
      · have h2 : (T x).val ≤ (T y).val := Fin.le_def.mp (hrow x y heq.symm hc)
        omega

/-- The content of a Littlewood-Richardson tableau is contained in its outer shape. -/
theorem content_le_of_tableau {a b c : YoungDiagram} {T : Filling c a}
    (hT : IsLittlewoodRichardsonTableau b T) (hcard : b.card ≤ c.card) : b ≤ c := by
  have hlab := label_le_row hT
  obtain ⟨-, hcol, hcont, -⟩ := hT
  refine SetLike.le_def.mpr ?_
  rintro ⟨i, j⟩ hx
  have hi : i < c.card := lt_of_lt_of_le (row_lt_card hx) hcard
  have key : ∀ s : Finset (SkewBox c a), (∀ x ∈ s, T x = ⟨i, hi⟩) → s.card ≤ c.rowLen i := by
    intro s hs
    rw [← Finset.card_range (c.rowLen i)]
    refine Finset.card_le_card_of_injOn (fun x => x.val.2) ?_ ?_
    · intro x hx0
      have hxs : x ∈ s := hx0
      have hmem : (x.val.1, x.val.2) ∈ c :=
        (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
      have hrow : i ≤ x.val.1 := hlab i x (congrArg Fin.val (hs x hxs))
      have h2 : (i, x.val.2) ∈ c := c.up_left_mem hrow le_rfl hmem
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp h2))
    · intro x hx0 y hy0 hxy
      have hxs : x ∈ s := hx0
      have hys : y ∈ s := hy0
      have hxy' : x.val.2 = y.val.2 := hxy
      rcases Nat.lt_trichotomy x.val.1 y.val.1 with h | h | h
      · have h4 := hcol x y hxy' h
        rw [hs x hxs, hs y hys] at h4
        exact absurd h4 (lt_irrefl _)
      · exact Subtype.ext (Prod.ext h hxy')
      · have h4 := hcol y x hxy'.symm h
        rw [hs x hxs, hs y hys] at h4
        exact absurd h4 (lt_irrefl _)
  have hlen : b.rowLen i ≤ c.rowLen i :=
    (hcont ⟨i, hi⟩).symm.le.trans (key _ (fun x hx0 => (Finset.mem_filter.mp hx0).2))
  exact YoungDiagram.mem_iff_lt_rowLen.mpr
    (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hx) hlen)

/-- A nonzero Littlewood-Richardson coefficient `lr a b c` forces `b ≤ c`. -/
theorem content_le_of_lr_ne_zero {a b c : YoungDiagram} (h : lr a b c ≠ 0) : b ≤ c := by
  classical
  unfold lr at h
  split_ifs at h with hc
  · obtain ⟨T, hT⟩ := Finset.card_ne_zero.mp h
    exact content_le_of_tableau (Finset.mem_filter.mp hT).2 (by have := hc.2; omega)
  · exact absurd rfl h

/-- Counting through a map of cells: an injection on cells from `s` into `t`. -/
theorem card_le_of_cell_map {c a : YoungDiagram} (s t : Finset (SkewBox c a))
    (f : ℕ × ℕ → ℕ × ℕ) (hmaps : ∀ x ∈ s, ∃ y ∈ t, y.val = f x.val)
    (hinj : ∀ x ∈ s, ∀ x' ∈ s, f x.val = f x'.val → x = x') : s.card ≤ t.card := by
  calc s.card = (s.image fun x => f x.val).card :=
        (Finset.card_image_of_injOn (fun x hx x' hx' h => hinj x hx x' hx' h)).symm
    _ ≤ (t.image Subtype.val).card := Finset.card_le_card (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨y, hy, hyx⟩ := hmaps x hx
        exact Finset.mem_image.mpr ⟨y, hy, hyx⟩)
    _ ≤ t.card := Finset.card_image_le

/-- The filling of a straight shape `c` by row indices is a Littlewood-Richardson tableau of
content `c`, so `lr ⊥ c c` is not zero. -/
theorem lr_bot_self_ne_zero (c : YoungDiagram) : lr ⊥ c c ≠ 0 := by
  classical
  have hmem' : ∀ x : SkewBox c ⊥, x.val ∈ c := fun x =>
    (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
  have hmem : ∀ x : SkewBox c ⊥, (x.val.1, x.val.2) ∈ c := fun x => hmem' x
  have hnot : ∀ p : ℕ × ℕ, p ∉ (⊥ : YoungDiagram).cells := by
    intro p
    rw [YoungDiagram.cells_bot]
    simp
  have hcard : (⊥ : YoungDiagram).card + c.card = c.card := by
    show (⊥ : YoungDiagram).cells.card + c.cells.card = c.cells.card
    rw [YoungDiagram.cells_bot, Finset.card_empty, Nat.zero_add]
  unfold lr
  rw [if_pos ⟨bot_le, hcard⟩]
  refine Finset.card_ne_zero.mpr ⟨fun x => ⟨x.val.1, row_lt_card (hmem x)⟩, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · intro x y h _
    exact Fin.le_def.mpr (le_of_eq h)
  · intro x y _ h
    exact Fin.lt_def.mpr h
  · intro i
    rw [YoungDiagram.rowLen_eq_card]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact YoungDiagram.mem_row_iff.mpr
        ⟨hmem' x, congrArg Fin.val (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro cell hcell
      obtain ⟨hc1, hc2⟩ := YoungDiagram.mem_row_iff.mp hcell
      exact ⟨⟨cell, Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hc1, hnot cell⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hc2⟩, rfl⟩
  · intro last i _
    unfold prefixCount
    refine card_le_of_cell_map _ _ (fun p => (p.1 - 1, p.2)) ?_ ?_
    · intro x hx
      obtain ⟨-, hpre, hv⟩ := Finset.mem_filter.mp hx
      have hv' : x.val.1 = i + 1 := hv
      have hy : (x.val.1 - 1, x.val.2) ∈ c := c.up_left_mem (Nat.sub_le _ _) le_rfl (hmem x)
      refine ⟨⟨(x.val.1 - 1, x.val.2),
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hy, hnot _⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_, ?_⟩, rfl⟩
      · show x.val.1 - 1 < last.val.1
        rcases hpre with h | ⟨h, -⟩ <;> omega
      · show x.val.1 - 1 = i
        omega
    · intro x hx x' hx' h
      have hv : x.val.1 = i + 1 := (Finset.mem_filter.mp hx).2.2
      have hv' : x'.val.1 = i + 1 := (Finset.mem_filter.mp hx').2.2
      exact Subtype.ext (Prod.ext (hv.trans hv'.symm) (Prod.mk.inj h).2)

/-- The maximum is positive, so a maximizer has a nonzero coefficient. -/
theorem lr_ne_zero_of_isMaximizer {n : ℕ} {a b c : YoungDiagram} (h : IsMaximizer n a b c) :
    lr a b c ≠ 0 := by
  obtain ⟨⟨-, -, hc⟩, hmax⟩ := h
  have hb0 : (⊥ : YoungDiagram).card = 0 := by
    show (⊥ : YoungDiagram).cells.card = 0
    rw [YoungDiagram.cells_bot, Finset.card_empty]
  have h1 := hmax ⊥ c c ⟨by omega, by omega, hc⟩
  have h2 := lr_bot_self_ne_zero c
  omega

lemma row_mono {a b : YoungDiagram} (h : a ≤ b) (i : ℕ) : a.rowLen i ≤ b.rowLen i := by
  by_contra! hlt
  have hm : (i,b.rowLen i) ∈ a := mem_iff_lt_rowLen.mpr hlt
  exact (lt_irrefl _) (mem_iff_lt_rowLen.mp (h hm))

lemma le_of_rows {a b : YoungDiagram} (h : ∀ i, a.rowLen i ≤ b.rowLen i) : a ≤ b := by
  rintro ⟨i,j⟩ hx
  exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hx).trans_le (h i))

lemma eq_of_card {a b : YoungDiagram} (h : a ≤ b) (hc : a.card = b.card) : a = b :=
  YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr h) hc.ge)

/-- Truncate rows of a bounding diagram to prescribed nonincreasing lengths. -/
lemma realize (b : YoungDiagram) (f : ℕ → ℕ) (h : Antitone f) (hb : ∀ i, f i ≤ b.rowLen i) :
    ∃ u : YoungDiagram, ∀ i, u.rowLen i = f i := by
  let u : YoungDiagram := {
    cells := b.cells.filter fun x => x.2 < f x.1
    isLowerSet := by
      intro x y hxy hy
      obtain ⟨hy,hl⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨b.isLowerSet hxy hy,
        lt_of_le_of_lt hxy.2 (lt_of_lt_of_le hl (h hxy.1))⟩ }
  refine ⟨u, fun i => ?_⟩
  have hmem (j : ℕ) : j < u.rowLen i ↔ j < f i := by
    rw [← mem_iff_lt_rowLen, ← mem_cells]
    simp only [u, Finset.mem_filter, mem_cells, mem_iff_lt_rowLen]
    exact ⟨And.right, fun hj => ⟨hj.trans_le (hb i),hj⟩⟩
  have := hmem (f i)
  have := hmem (u.rowLen i)
  omega

lemma sum_lattice (a b : YoungDiagram) (i : ℕ) :
    a.rowLen i + b.rowLen i = (a ⊓ b).rowLen i + (a ⊔ b).rowLen i := by
  have hinf (j : ℕ) : j < (a ⊓ b).rowLen i ↔ j < a.rowLen i ∧ j < b.rowLen i := by
    simp only [← mem_iff_lt_rowLen, mem_inf]
  have hsup (j : ℕ) : j < (a ⊔ b).rowLen i ↔ j < a.rowLen i ∨ j < b.rowLen i := by
    simp only [← mem_iff_lt_rowLen, mem_sup]
  have := hinf ((a ⊓ b).rowLen i)
  have := hsup ((a ⊔ b).rowLen i)
  have := hinf (a.rowLen i)
  have := hinf (b.rowLen i)
  have := hsup (a.rowLen i)
  have := hsup (b.rowLen i)
  omega

/-- Nonzero LR forces the size equality, so no summation of row lengths is needed. -/
lemma transfer {n : ℕ} {a b c u v : YoungDiagram} (hm : IsMaximizer n a b c)
    (huv : u ≤ v) (h : lr a b c ≤ lr u v c) : IsMaximizer n u v c := by
  have hpos := lr_ne_zero_of_isMaximizer hm
  have hsum : u.card + v.card = c.card := by
    by_contra hn
    have hz : lr u v c = 0 := by simp [lr, hn]
    omega
  exact ⟨⟨Finset.card_le_card (cells_subset_iff.mpr huv), hsum.trans hm.1.2.2,hm.1.2.2⟩,
    fun x y z he => (hm.2 x y z he).trans h⟩

lemma nest (hl : H1) (hu : H3) {n : ℕ} {a b c : YoungDiagram} (hn : 16 ≤ n)
    (hm : IsMaximizer n a b c) : a ≤ b := by
  have ht := transfer hm (inf_le_left.trans le_sup_left) (hl a b c)
  have he := hu n a b c _ _ hn hm ht (sum_lattice a b)
  exact inf_eq_left.mp (eq_of_card inf_le_left he.symm)

lemma unit_gap (ha : H2) (hu : H3) {n : ℕ} {a b c : YoungDiagram} (hn : 16 ≤ n)
    (hm : IsMaximizer n a b c) (hab : a ≤ b) (i : ℕ) : b.rowLen i ≤ a.rowLen i + 1 := by
  have half (k : ℕ) (hk : k ≤ 1) : ∃ u : YoungDiagram,
      ∀ j, u.rowLen j = (a.rowLen j + b.rowLen j + k) / 2 := by
    apply realize b
    · intro r s hrs
      have := a.rowLen_anti r s hrs
      have := b.rowLen_anti r s hrs
      dsimp
      omega
    · intro j
      have := row_mono hab j
      omega
  obtain ⟨u,hu0⟩ := half 0 (by decide)
  obtain ⟨v,hv⟩ := half 1 le_rfl
  simp only [Nat.add_zero] at hu0
  have hau : a ≤ u := le_of_rows fun j => by
    rw [hu0]
    have := row_mono hab j
    omega
  have huv : u ≤ v := le_of_rows fun j => by rw [hu0,hv]; omega
  have ht := transfer hm huv (ha a b c u v hab hu0 hv)
  have he := hu n a b c _ _ hn hm ht (fun j => by rw [hu0,hv]; omega)
  have eq := hu0 i
  rw [← eq_of_card hau he] at eq
  omega

lemma transpose_max (hs : H4) {n : ℕ} {a b c : YoungDiagram} (hm : IsMaximizer n a b c) :
    IsMaximizer n a.transpose b.transpose c.transpose := by
  have hcard (x : YoungDiagram) : x.transpose.card = x.card := by
    simp [YoungDiagram.card, transpose, Equiv.finsetCongr_apply]
  have flip {x y z : YoungDiagram} (h : Eligible n x y z) :
      Eligible n x.transpose y.transpose z.transpose := by simpa only [Eligible,hcard] using h
  refine ⟨flip hm.1, fun x y z he => ?_⟩
  rw [← hs a b c, hs x y z]
  exact hm.2 _ _ _ (flip he)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_03281_R1.H1 := by
  intro hl ha hu hs n a b c hn hm
  have hab := nest hl hu hn hm
  refine ⟨hab,content_le_of_lr_ne_zero (lr_ne_zero_of_isMaximizer hm),?_⟩
  intro i j _ hnot
  constructor
  · intro h
    have h1 : (j,i) ∉ a.transpose := by simpa using hnot
    have h2 : (j,i+1) ∈ b.transpose := by simpa using h
    rw [mem_iff_lt_rowLen] at h1 h2
    have := unit_gap ha hu hn (transpose_max hs hm) (transpose_le_iff.mpr hab) j
    omega
  · intro h
    rw [mem_iff_lt_rowLen] at hnot h
    have := unit_gap ha hu hn hm hab i
    omega

end OMA.R_arxiv_2608_03281_R1_H1_R2
