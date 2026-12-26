import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The upper degree estimate from the expected loss of a star and a fourth moment bound.
We expose the edges that can hit the star first, then expose the outside edges that can
block a selected local attacker. This keeps both parts of the deviation estimate sparse. -/

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H2

open Finset
open scoped BigOperators Classical
noncomputable section

private def star {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α) (tags : α → Finset ι)
    (v : ι) : Finset α :=
  E.filter (fun e ↦ v ∈ tags e)

private def IsLinear {α ι : Type} [DecidableEq ι] (E : Finset α) (tags : α → Finset ι) : Prop :=
  (∀ e ∈ E, (tags e).card = 4) ∧
    ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ((tags e) ∩ (tags f)).card ≤ 1

private def Isolated {α ι : Type} (tags : α → Finset ι) (S : Finset α) (e : α) : Prop :=
  e ∈ S ∧ ∀ f ∈ S, f ≠ e → Disjoint (tags e) (tags f)

private def Hit {α ι : Type} [DecidableEq ι] (tags : α → Finset ι)
    (v : ι) (S : Finset α) (e : α) : Prop :=
  ∃ f, Isolated tags S f ∧ ¬ Disjoint ((tags e).erase v) (tags f)

private def loss {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (v : ι) (S : Finset α) : ℝ :=
  ((star E tags v).filter (Hit tags v S)).card

private def weight {α : Type} (E S : Finset α) (p : ℝ) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

private def mean {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (v : ι) (p : ℝ) : ℝ :=
  ∑ S ∈ E.powerset, weight E S p * loss E tags v S

private def Regular {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α) (tags : α → Finset ι)
    (V : Finset ι) (D Δ : ℝ) : Prop :=
  (∀ e ∈ E, tags e ⊆ V) ∧
    ∀ v ∈ V, D - Δ ≤ ((star E tags v).card : ℝ) ∧
      ((star E tags v).card : ℝ) ≤ D + Δ

/-- Expected loss from a star, excluding coverage through its own center. -/
private def H1 : Prop :=
  ∀ {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (V : Finset ι) (v : ι) (D Δ δ : ℝ),
    IsLinear E tags → Regular E tags V D Δ → v ∈ V →
    0 < δ → δ ≤ 1 / 10000 → 1 ≤ δ * D → 0 ≤ Δ → 10 * Δ ≤ D →
    3 * δ * (1 - Δ / D) * ((star E tags v).card : ℝ) - 100 * δ ^ 2 * D ≤
      mean E tags v (δ / D)

/-- Fourth centered moment for the number of covered star edges. -/
private def H2 : Prop :=
  ∀ {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (V : Finset ι) (v : ι) (D Δ δ : ℝ),
    IsLinear E tags → Regular E tags V D Δ → v ∈ V →
    0 < δ → δ ≤ 1 / 10000 → 1 ≤ δ * D → 0 ≤ Δ → 10 * Δ ≤ D →
    ∑ S ∈ E.powerset, weight E S (δ / D) *
      (loss E tags v S - mean E tags v (δ / D)) ^ 4 ≤
        10 ^ 10 * δ ^ 2 * D ^ 2

section

private def upper (D Δ δ : ℝ) : ℝ :=
  D * (1 - 3 * δ) + (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D)

private theorem concentrate {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (h₁ : H1) (h₂ : H2) (E : Finset α) (tags : α → Finset ι) (V : Finset ι)
    (D Δ δ : ℝ) (n : ℕ) (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10000) (hlarge : 1 ≤ δ * D)
    (hΔ : 0 ≤ Δ) (hDΔ : 10 * Δ ≤ D)
    (hsize : (V.card : ℝ) ≤ 4 * n) (hscale : 10 ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2)
    (B : Finset (Finset α)) (hB : B ⊆ E.powerset)
    (hbad : ∀ S ∈ B, ∃ v ∈ V,
      upper D Δ δ < ((star E tags v).card : ℝ) - loss E tags v S) :
    ∑ S ∈ B, weight E S (δ / D) ≤ 1 / 8 := by
  classical
  have hD : 0 < D := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hn]
  have hp : 0 ≤ δ / D := by positivity
  have hD1 : 1 ≤ D := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left hn.le hδ.le
    linarith
  have hp1 : δ / D ≤ 1 := (div_le_one hD).2 (by linarith)
  let t : ℝ := 1000 * δ ^ 2 * D
  have ht : 0 < t := by dsimp [t]; positivity
  have hw (S : Finset α) : 0 ≤ weight E S (δ / D) :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  let q := fun v S ↦ weight E S (δ / D) *
    (loss E tags v S - mean E tags v (δ / D)) ^ 4
  have hq (v : ι) (S : Finset α) : 0 ≤ q v S := by
    exact mul_nonneg (hw S) (by positivity)
  have hcoeff : 0 ≤ 1 - 3 * δ * (1 - Δ / D) := by
    have hdiv : 0 ≤ Δ / D := div_nonneg hΔ hD.le
    have := mul_nonneg (show 0 ≤ 3 * δ by positivity) hdiv
    linarith
  have hidentity : (D + Δ) * (1 - 3 * δ * (1 - Δ / D)) =
      D * (1 - 3 * δ) + Δ * (1 + 3 * δ * (Δ / D)) := by
    field_simp
    <;> ring
  have hone (S : Finset α) (hS : S ∈ B) : t ^ 4 * weight E S (δ / D) ≤
      ∑ v ∈ V, q v S := by
    obtain ⟨v, hv, hvbad⟩ := hbad S hS
    have hm := h₁ E tags V v D Δ δ hlin hreg hv hδ hδhi hlarge hΔ hDΔ
    have hd := mul_le_mul_of_nonneg_right (hreg.2 v hv).2 hcoeff
    rw [hidentity] at hd
    have hlose : t ≤ mean E tags v (δ / D) - loss E tags v S := by
      unfold upper at hvbad
      dsimp [t]
      linarith
    have hpow := pow_le_pow_left₀ ht.le hlose 4
    have hsign : (mean E tags v (δ / D) - loss E tags v S) ^ 4 =
        (loss E tags v S - mean E tags v (δ / D)) ^ 4 := by ring
    rw [hsign] at hpow
    calc
      _ ≤ q v S := by
        unfold q
        rw [mul_comm (t ^ 4)]
        exact mul_le_mul_of_nonneg_left hpow (hw S)
      _ ≤ ∑ v ∈ V, q v S := single_le_sum (fun u _ ↦ hq u S) hv
  have hsum : t ^ 4 * (∑ S ∈ B, weight E S (δ / D)) ≤
      (V.card : ℝ) * (10 ^ 10 * δ ^ 2 * D ^ 2) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ S ∈ B, ∑ v ∈ V, q v S := sum_le_sum hone
      _ = ∑ v ∈ V, ∑ S ∈ B, q v S := sum_comm
      _ ≤ ∑ _v ∈ V, 10 ^ 10 * δ ^ 2 * D ^ 2 := by
        refine sum_le_sum fun v hv ↦ ?_
        exact (sum_le_sum_of_subset_of_nonneg hB (fun S _ _ ↦ hq v S)).trans
          (h₂ E tags V v D Δ δ hlin hreg hv hδ hδhi hlarge hΔ hDΔ)
      _ = _ := by simp
  have hbound : (V.card : ℝ) * (10 ^ 10 * δ ^ 2 * D ^ 2) ≤ t ^ 4 * (1 / 8) := by
    have hsize' := mul_le_mul_of_nonneg_right hsize
      (show 0 ≤ 10 ^ 10 * δ ^ 2 * D ^ 2 by positivity)
    have hscale' := mul_le_mul_of_nonneg_right hscale
      (show 0 ≤ δ ^ 2 * D ^ 2 by positivity)
    dsimp [t]
    nlinarith only [hsize', hscale', show 0 ≤ δ ^ 8 * D ^ 4 by positivity]
  exact le_of_mul_le_mul_left (hsum.trans hbound) (by positivity : 0 < t ^ 4)

private abbrev Cell (n : ℕ) := Fin n × Fin n
private abbrev Vertex (n : ℕ) := Fin n ⊕ (Fin n ⊕ (ZMod n ⊕ ZMod n))

private def row {n : ℕ} (r : Fin n) : Vertex n := Sum.inl r
private def col {n : ℕ} (c : Fin n) : Vertex n := Sum.inr (Sum.inl c)
private def minus {n : ℕ} (d : ZMod n) : Vertex n := Sum.inr (Sum.inr (Sum.inl d))
private def plus {n : ℕ} (d : ZMod n) : Vertex n := Sum.inr (Sum.inr (Sum.inr d))

private abbrev dm {n : ℕ} (e : Cell n) : ZMod n := (e.2.val : ZMod n) - (e.1.val : ZMod n)
private abbrev dp {n : ℕ} (e : Cell n) : ZMod n := (e.2.val : ZMod n) + (e.1.val : ZMod n)

private def coord {n : ℕ} (e : Cell n) (i : Fin 4) : Vertex n :=
  ![row e.1, col e.2, minus (dm e), plus (dp e)] i

private def boardTags {n : ℕ} (e : Cell n) : Finset (Vertex n) :=
  {row e.1, col e.2, minus (dm e), plus (dp e)}

private theorem mem_boardTags {n : ℕ} {e : Cell n} {v : Vertex n} :
    v ∈ boardTags e ↔ ∃ i, coord e i = v := by
  constructor
  · intro hv
    simp only [boardTags, mem_insert, mem_singleton] at hv
    rcases hv with h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [coord, boardTags]

private theorem coord_index {n : ℕ} {e f : Cell n} {i j : Fin 4}
    (h : coord e i = coord f j) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | simp [coord, row, col, minus, plus] at h

private theorem finCast_inj {n : ℕ} {x y : Fin n}
    (h : (x.val : ZMod n) = (y.val : ZMod n)) : x = y := by
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt]
    using congrArg ZMod.val h

private theorem coord_pair {n : ℕ} (hn : Odd n) {e f : Cell n}
    {i j : Fin 4} (hij : i ≠ j) (hi : coord e i = coord f i)
    (hj : coord e j = coord f j) : e = f := by
  have rc (hr : e.1 = f.1) (hc : e.2 = f.2) : e = f := Prod.ext hr hc
  have rm (hr : e.1 = f.1) (hm : dm e = dm f) : e = f := by
    apply rc hr
    apply finCast_inj
    simpa [dm, hr] using hm
  have rp (hr : e.1 = f.1) (hp : dp e = dp f) : e = f := by
    apply rc hr
    apply finCast_inj
    simpa [dp, hr] using hp
  have cm (hc : e.2 = f.2) (hm : dm e = dm f) : e = f := by
    apply rc ?_ hc
    apply finCast_inj
    simpa [dm, hc] using hm
  have cp (hc : e.2 = f.2) (hp : dp e = dp f) : e = f := by
    apply rc ?_ hc
    apply finCast_inj
    simpa [dp, hc] using hp
  have mp (hm : dm e = dm f) (hp : dp e = dp f) : e = f := by
    apply rm ?_ hm
    apply finCast_inj
    have htwo : IsUnit (2 : ZMod n) := by
      simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 n).2 hn.coprime_two_left
    apply htwo.mul_right_inj.mp
    unfold dm at hm
    unfold dp at hp
    linear_combination hp - hm
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | simp [coord, row, col, minus, plus] at hi hj
      first | exact rc hi hj | exact rm hi hj | exact rp hi hj | exact cm hi hj |
        exact cp hi hj | exact mp hi hj | exact rc hj hi | exact rm hj hi |
        exact rp hj hi | exact cm hj hi | exact cp hj hi | exact mp hj hi

private theorem boardLinear {n : ℕ} (hn : Odd n) (E : Finset (Cell n)) :
    IsLinear E boardTags := by
  constructor
  · intro e _
    simp [boardTags, row, col, minus, plus, card_insert_of_notMem]
  · intro e _ f _ hef
    apply card_le_one_iff.mpr
    intro v w hv hw
    obtain ⟨i, hi⟩ := mem_boardTags.mp (mem_inter.mp hv).1
    obtain ⟨j, hj⟩ := mem_boardTags.mp (mem_inter.mp hv).2
    obtain ⟨k, hk⟩ := mem_boardTags.mp (mem_inter.mp hw).1
    obtain ⟨l, hl⟩ := mem_boardTags.mp (mem_inter.mp hw).2
    have hij := coord_index (hi.trans hj.symm)
    have hkl := coord_index (hk.trans hl.symm)
    subst j
    subst l
    have hik : i = k := by
      by_contra hne
      exact hef (coord_pair hn hne (hi.trans hj.symm) (hk.trans hl.symm))
    subst k
    exact hi.symm.trans hk

private abbrev avail {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (e : Cell n) : Prop :=
  e.1 ∉ R ∧ e.2 ∉ C ∧ dm e ∉ M ∧ dp e ∉ P

private def available {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Vertex n → Prop
  | .inl r => r ∉ R
  | .inr (.inl c) => c ∉ C
  | .inr (.inr (.inl d)) => d ∉ M
  | .inr (.inr (.inr d)) => d ∉ P

private def alive {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Finset (Vertex n) :=
  univ.filter (available R C M P)

private def edges {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Finset (Cell n) :=
  univ.filter (avail R C M P)

private theorem mem_alive {n : ℕ} [NeZero n] {R C : Finset (Fin n)} {M P : Finset (ZMod n)}
    {v : Vertex n} : v ∈ alive R C M P ↔ available R C M P v := by
  simp [alive]

private theorem mem_edges {n : ℕ} {R C : Finset (Fin n)} {M P : Finset (ZMod n)}
    {e : Cell n} : e ∈ edges R C M P ↔ avail R C M P e := by
  simp [edges]

private theorem mem_edges_iff {n : ℕ} [NeZero n] {R C : Finset (Fin n)} {M P : Finset (ZMod n)}
    {e : Cell n} : e ∈ edges R C M P ↔ boardTags e ⊆ alive R C M P := by
  rw [mem_edges]
  simp [boardTags, insert_subset_iff, mem_alive, avail, available, row, col, minus, plus]

private theorem mem_star {α ι : Type} [DecidableEq α] [DecidableEq ι] {E : Finset α}
    {tags : α → Finset ι} {v : ι} {e : α} :
    e ∈ star E tags v ↔ e ∈ E ∧ v ∈ tags e := by
  simp [star]

private theorem card_row {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (r : Fin n) :
    (star (edges R C M P) boardTags (row r)).card =
      (univ.filter fun c : Fin n ↦ avail R C M P (r, c)).card := by
  classical
  refine card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp [mem_star, mem_edges, boardTags, row, col, minus, plus] at h
    rcases h with ⟨h, rfl⟩
    simpa using h
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' hd
    simp [mem_star, mem_edges, boardTags, row, col, minus, plus] at h h'
    exact Prod.ext (h.2.symm.trans h'.2) hd
  · intro c hc
    refine ⟨(r, c), ?_, rfl⟩
    simpa [mem_star, mem_edges, boardTags, row, col, minus, plus] using hc

private theorem card_col {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (c : Fin n) :
    (star (edges R C M P) boardTags (col c)).card =
      (univ.filter fun r : Fin n ↦ avail R C M P (r, c)).card := by
  classical
  refine card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp [mem_star, mem_edges, boardTags, row, col, minus, plus] at h
    rcases h with ⟨h, rfl⟩
    simpa using h
  · rintro ⟨a, b⟩ h ⟨r, d⟩ h' hd
    simp [mem_star, mem_edges, boardTags, row, col, minus, plus] at h h'
    exact Prod.ext hd (h.2.symm.trans h'.2)
  · intro r hr
    refine ⟨(r, c), ?_, rfl⟩
    simpa [mem_star, mem_edges, boardTags, row, col, minus, plus] using hr

private theorem card_minus {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (d : ZMod n) :
    (star (edges R C M P) boardTags (minus d)).card =
      (univ.filter fun e : Cell n ↦ avail R C M P e ∧ dm e = d).card := by
  classical
  congr 1
  ext e
  simp [mem_star, mem_edges, boardTags, row, col, minus, plus, eq_comm]

private theorem card_plus {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (d : ZMod n) :
    (star (edges R C M P) boardTags (plus d)).card =
      (univ.filter fun e : Cell n ↦ avail R C M P e ∧ dp e = d).card := by
  classical
  congr 1
  ext e
  simp [mem_star, mem_edges, boardTags, row, col, minus, plus, eq_comm]

private def Deg {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (lo hi : ℝ) : Prop :=
  open Classical in
  (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ avail R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ avail R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ x ∉ M, let d := ((univ.filter fun e : Cell n ↦ avail R C M P e ∧ dm e = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ u ∉ P, let d := ((univ.filter fun e : Cell n ↦ avail R C M P e ∧ dp e = u).card : ℝ); lo ≤ d ∧ d ≤ hi)

private theorem deg_iff {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (lo hi : ℝ) : Deg R C M P lo hi ↔
      ∀ v ∈ alive R C M P, lo ≤ ((star (edges R C M P) boardTags v).card : ℝ) ∧
        ((star (edges R C M P) boardTags v).card : ℝ) ≤ hi := by
  constructor
  · rintro ⟨hr, hc, hm, hp⟩ (r | c | d | d) hv
    · rw [show (Sum.inl r : Vertex n) = row r from rfl, card_row]
      exact hr r (mem_alive.mp hv)
    · rw [show (Sum.inr (Sum.inl c) : Vertex n) = col c from rfl, card_col]
      exact hc c (mem_alive.mp hv)
    · rw [show (Sum.inr (Sum.inr (Sum.inl d)) : Vertex n) = minus d from rfl, card_minus]
      exact hm d (mem_alive.mp hv)
    · rw [show (Sum.inr (Sum.inr (Sum.inr d)) : Vertex n) = plus d from rfl, card_plus]
      exact hp d (mem_alive.mp hv)
  · intro h
    exact ⟨fun r hr ↦ by simpa only [card_row] using h (row r) (mem_alive.mpr hr),
      fun c hc ↦ by simpa only [card_col] using h (col c) (mem_alive.mpr hc),
      fun d hd ↦ by simpa only [card_minus] using h (minus d) (mem_alive.mpr hd),
      fun d hd ↦ by simpa only [card_plus] using h (plus d) (mem_alive.mpr hd)⟩

private def isoQueens {n : ℕ} (S : Finset (Cell n)) : Finset (Cell n) :=
  S.filter fun e ↦ ∀ f ∈ S, f ≠ e →
    e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧ dm e ≠ dm f ∧ dp e ≠ dp f

private theorem mem_isoQueens {n : ℕ} {S : Finset (Cell n)} {e : Cell n} :
    e ∈ isoQueens S ↔ Isolated boardTags S e := by
  simp [isoQueens, Isolated, boardTags, row, col, minus, plus]
  grind

private theorem not_mem_image_iff {α β : Type} [DecidableEq β] {S : Finset α}
    {f : α → β} {x : β} :
    x ∉ S.image f ↔ ∀ e ∈ S, f e ≠ x := by
  simp [mem_image]

private theorem alive_update {n : ℕ} [NeZero n]
    (R C : Finset (Fin n)) (M P : Finset (ZMod n)) (S : Finset (Cell n))
    (v : Vertex n) :
    v ∈ alive (R ∪ (isoQueens S).image Prod.fst) (C ∪ (isoQueens S).image Prod.snd)
      (M ∪ (isoQueens S).image dm) (P ∪ (isoQueens S).image dp) ↔
        v ∈ alive R C M P ∧ ∀ e, Isolated boardTags S e → v ∉ boardTags e := by
  rcases v with r | c | d | d <;>
    simp only [mem_alive, available, mem_union, not_or, not_mem_image_iff, ← mem_isoQueens] <;>
      simp [boardTags, row, col, minus, plus, ne_comm]

private theorem edge_update {n : ℕ} [NeZero n]
    (R C : Finset (Fin n)) (M P : Finset (ZMod n)) (S : Finset (Cell n))
    (v : Vertex n)
    (hv : ∀ e, Isolated boardTags S e → v ∉ boardTags e) :
    star (edges (R ∪ (isoQueens S).image Prod.fst) (C ∪ (isoQueens S).image Prod.snd)
      (M ∪ (isoQueens S).image dm) (P ∪ (isoQueens S).image dp)) boardTags v =
        (star (edges R C M P) boardTags v).filter (fun e ↦ ¬ Hit boardTags v S e) := by
  ext e
  simp only [mem_filter, mem_star, mem_edges_iff, subset_iff, alive_update]
  constructor
  · rintro ⟨h, he⟩
    refine ⟨⟨fun x hx ↦ (h hx).1, he⟩, ?_⟩
    rintro ⟨f, hf, hd⟩
    exact hd (disjoint_left.mpr fun x hx hxf ↦
      (h (mem_erase.mp hx).2).2 f hf hxf)
  · rintro ⟨⟨h, he⟩, hn⟩
    refine ⟨fun x hx ↦ ⟨h hx, ?_⟩, he⟩
    intro f hf hxf
    by_cases hxv : x = v
    · exact hv f hf (hxv ▸ hxf)
    exact hn ⟨f, hf, fun hd ↦ (disjoint_left.mp hd) (mem_erase.mpr ⟨hxv, hx⟩) hxf⟩

private theorem loss_update {n : ℕ} [NeZero n]
    (R C : Finset (Fin n)) (M P : Finset (ZMod n)) (S : Finset (Cell n))
    (v : Vertex n)
    (hv : ∀ e, Isolated boardTags S e → v ∉ boardTags e) :
    ((star (edges (R ∪ (isoQueens S).image Prod.fst) (C ∪ (isoQueens S).image Prod.snd)
      (M ∪ (isoQueens S).image dm) (P ∪ (isoQueens S).image dp)) boardTags v).card : ℝ) =
      ((star (edges R C M P) boardTags v).card : ℝ) - loss (edges R C M P) boardTags v S := by
  rw [edge_update R C M P S v hv]
  unfold loss
  have h := card_filter_add_card_filter_not (s := star (edges R C M P) boardTags v)
    (Hit boardTags v S)
  have hcast := congrArg (fun k : ℕ ↦ (k : ℝ)) h
  push_cast at hcast
  linarith

private theorem combine : H1 → H2 → OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n m R C M P D Δ δ
  dsimp only
  intro hn hm hR hC hM hP hδ hδhi hΔ hDΔ hDn hscale hdeg B hB hbad
  have hnpos : 0 < n := by omega
  letI : NeZero n := ⟨hnpos.ne'⟩
  have hD : 0 ≤ D := by linarith
  have hδ4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
  have hlarge : 1 ≤ δ * D := by
    have hpow : δ ^ 6 * D ^ 2 ≤ (δ * D) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right hδ4 (show 0 ≤ (δ * D) ^ 2 by positivity)
      nlinarith only [hh]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    by_contra! hc
    have hsq := mul_le_mul_of_nonneg_right hc.le (mul_nonneg hδ.le hD)
    nlinarith only [hscale, hpow, hn1, hsq, hc]
  have hreg : Regular (edges R C M P) boardTags (alive R C M P) D Δ :=
    ⟨fun _ he ↦ mem_edges_iff.mp he, (deg_iff R C M P _ _).mp hdeg⟩
  have hsize : ((alive R C M P).card : ℝ) ≤ 4 * n := by
    have hcard : (alive R C M P).card ≤ (univ : Finset (Vertex n)).card :=
      card_le_card (subset_univ _)
    rw [card_univ] at hcard
    simp only [Vertex, Fintype.card_sum, Fintype.card_fin, ZMod.card] at hcard
    have hh : (alive R C M P).card ≤ 4 * n := by omega
    exact_mod_cast hh
  change ∑ S ∈ B, weight (edges R C M P) S (δ / D) ≤ 1 / 8
  refine concentrate h₁ h₂ (edges R C M P) boardTags (alive R C M P)
    D Δ δ n (boardLinear hn _) hreg hδ hδhi hlarge hΔ hDΔ hsize hscale B hB ?_
  intro S hS
  let R' := R ∪ (isoQueens S).image Prod.fst
  let C' := C ∪ (isoQueens S).image Prod.snd
  let M' := M ∪ (isoQueens S).image dm
  let P' := P ∪ (isoQueens S).image dp
  have hb : ¬ Deg R' C' M' P' 0 (upper D Δ δ) := hbad S hS
  rw [deg_iff] at hb
  push Not at hb
  obtain ⟨v, hv, hvbad⟩ := hb
  have hdeg' : upper D Δ δ <
      ((star (edges R' C' M' P') boardTags v).card : ℝ) := by
    have hnneg : 0 ≤ ((star (edges R' C' M' P') boardTags v).card : ℝ) := by positivity
    exact hvbad hnneg
  have hv' := (alive_update R C M P S v).mp hv
  exact ⟨v, hv'.1, loss_update R C M P S v hv'.2 ▸ hdeg'⟩


private def attackers {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (v : ι) (f : α) : Finset α :=
  E.filter fun e ↦ ¬ Disjoint ((tags f).erase v) (tags e)

private def blockers {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (e : α) : Finset α :=
  (E.erase e).filter (fun g ↦ ¬ Disjoint (tags e) (tags g))

private theorem blockers_size {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} {V : Finset ι} {D Δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ) {e : α} (he : e ∈ E) :
    ((blockers E tags e).card : ℝ) ≤ 4 * (D + Δ) := by
  have hsub : blockers E tags e ⊆ (tags e).biUnion (star E tags) := by
    intro g hg
    obtain ⟨hg, h⟩ := mem_filter.mp hg
    obtain ⟨x, hx, hxg⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_of_mem_erase hg, hxg⟩⟩
  calc
    _ ≤ ∑ x ∈ tags e, ((star E tags x).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _x ∈ tags e, (D + Δ) :=
      sum_le_sum fun x hx ↦ (hreg.2 x (hreg.1 e he hx)).2
    _ = _ := by simp [hlin.1 e he] <;> ring

private theorem attackers_size {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} {V : Finset ι} {D Δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    {v : ι} {f : α} (hf : f ∈ star E tags v) :
    3 * (D - Δ) - 2 ≤ ((attackers E tags v f).card : ℝ) ∧
      ((attackers E tags v f).card : ℝ) ≤ 3 * (D + Δ) - 2 := by
  have hf' := mem_filter.mp hf
  let U := (tags f).erase v
  have hU : U.card = 3 := by
    dsimp [U]
    rw [card_erase_of_mem hf'.2, hlin.1 f hf'.1]
  let L := fun x ↦ (star E tags x).erase f
  have hdisj : (U : Set ι).PairwiseDisjoint L := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun e hxe hye ↦ ?_
    obtain ⟨hne, hxe⟩ := mem_erase.mp hxe
    have hye' := mem_filter.mp (mem_of_mem_erase hye)
    have hcl := hlin.2 f hf'.1 e hye'.1 (Ne.symm hne)
    exact hxy (card_le_one_iff.mp hcl
      (mem_inter.mpr ⟨mem_of_mem_erase hx, (mem_filter.mp hxe).2⟩)
      (mem_inter.mpr ⟨mem_of_mem_erase hy, hye'.2⟩))
  have hnot : f ∉ U.biUnion L := by
    intro h
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp h
    exact (mem_erase.mp hx).1 rfl
  have hA : attackers E tags v f = insert f (U.biUnion L) := by
    ext e
    simp only [attackers, mem_filter, not_disjoint_iff, mem_insert, mem_biUnion]
    constructor
    · rintro ⟨he, x, hx, hxe⟩
      by_cases h : e = f
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, mem_erase.mpr ⟨h, mem_filter.mpr ⟨he, hxe⟩⟩⟩
    · rintro (rfl | ⟨x, hx, hxe⟩)
      · obtain ⟨x, hx⟩ : U.Nonempty := card_pos.mp (by omega)
        exact ⟨hf'.1, x, hx, mem_of_mem_erase hx⟩
      · exact ⟨(mem_filter.mp (mem_of_mem_erase hxe)).1, x, hx, (mem_filter.mp (mem_of_mem_erase hxe)).2⟩
  have hL (x : ι) (hx : x ∈ U) :
      ((L x).card : ℝ) + 1 = ((star E tags x).card : ℝ) := by
    have hfstar : f ∈ star E tags x := mem_filter.mpr ⟨hf'.1, mem_of_mem_erase hx⟩
    exact_mod_cast card_erase_add_one hfstar
  have hlo : ∑ _x ∈ U, (D - Δ - 1) ≤ ∑ x ∈ U, ((L x).card : ℝ) := by
    refine sum_le_sum fun x hx ↦ ?_
    have h := (hreg.2 x (hreg.1 f hf'.1 (mem_of_mem_erase hx))).1
    linarith [hL x hx]
  have hhi : ∑ x ∈ U, ((L x).card : ℝ) ≤ ∑ _x ∈ U, (D + Δ - 1) := by
    refine sum_le_sum fun x hx ↦ ?_
    have h := (hreg.2 x (hreg.1 f hf'.1 (mem_of_mem_erase hx))).2
    linarith [hL x hx]
  rw [hA, card_insert_of_notMem hnot, card_biUnion hdisj]
  push_cast
  simp only [sum_const, nsmul_eq_mul, hU, Nat.cast_ofNat] at hlo hhi
  constructor <;> linarith

private theorem forced_weight {α : Type} [DecidableEq α] {E F : Finset α}
    {e : α} (he : e ∈ E) (heF : e ∉ F) (hFE : F ⊆ E) (p : ℝ) :
    (∑ S ∈ E.powerset.filter (fun S ↦ e ∈ S ∧ Disjoint F S), weight E S p) =
      p * (1 - p) ^ F.card := by
  let Q := E \ insert e F
  have hins : insert e F ⊆ E := insert_subset_iff.mpr ⟨he, hFE⟩
  have hQC : Q.card + (F.card + 1) = E.card := by
    dsimp [Q]
    rw [card_sdiff_of_subset hins, ← card_insert_of_notMem heF]
    exact Nat.sub_add_cancel (card_le_card hins)
  have hnot {S : Finset α} (hS : S ∈ Q.powerset) : e ∉ S := by
    intro heS
    exact (mem_sdiff.mp (mem_powerset.mp hS heS)).2 (mem_insert_self _ _)
  have hsum : (∑ S ∈ Q.powerset,
      (p * (1 - p) ^ F.card) * weight Q S p) =
        ∑ S ∈ E.powerset.filter (fun S ↦ e ∈ S ∧ Disjoint F S), weight E S p := by
    refine sum_bij (fun S _ ↦ insert e S) ?_ ?_ ?_ ?_
    · intro S hS
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
        ⟨he, (mem_powerset.mp hS).trans sdiff_subset⟩), mem_insert_self _ _, ?_⟩
      refine disjoint_left.mpr fun x hx hxS ↦ ?_
      rcases mem_insert.mp hxS with rfl | hxS
      · exact heF hx
      · exact (mem_sdiff.mp (mem_powerset.mp hS hxS)).2 (mem_insert_of_mem hx)
    · intro S hS T hT eq
      have h := congrArg (fun U : Finset α ↦ U.erase e) eq
      simpa only [erase_insert (hnot hS), erase_insert (hnot hT)] using h
    · intro T hT
      obtain ⟨hTE, heT, hFT⟩ := mem_filter.mp hT
      refine ⟨T.erase e, mem_powerset.mpr ?_, insert_erase heT⟩
      intro x hx
      obtain ⟨hne, hxT⟩ := mem_erase.mp hx
      exact mem_sdiff.mpr ⟨mem_powerset.mp hTE hxT, fun hi ↦
        (mem_insert.mp hi).elim hne (fun hF ↦ disjoint_left.mp hFT hF hxT)⟩
    · intro S hS
      have hle := card_le_card (mem_powerset.mp hS)
      have hexp : E.card - (S.card + 1) = F.card + (Q.card - S.card) := by omega
      rw [weight, weight, card_insert_of_notMem (hnot hS), hexp, pow_succ, pow_add]
      ring
  rw [← hsum, ← mul_sum]
  have htotal : ∑ S ∈ Q.powerset, weight Q S p = 1 := by
    simp only [weight, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]
  rw [htotal, mul_one]

private theorem attack_prob {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} {V : Finset ι} {D Δ δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10000) (hD : 1 ≤ D) (hDΔ : 10 * Δ ≤ D)
    {v : ι} {f : α} (hf : f ∈ star E tags v) :
    (δ / D) * (3 * (D - Δ) - 2) - 36 * δ ^ 2 ≤
      ∑ S ∈ E.powerset, weight E S (δ / D) * (if Hit tags v S f then 1 else 0) := by
  let p := δ / D
  have hDp : 0 < D := by linarith
  have hp : 0 ≤ p := div_nonneg hδ.le hDp.le
  have hp1 : p ≤ 1 := (div_le_one hDp).2 (by linarith)
  have hpD : p * D = δ := div_mul_cancel₀ δ hDp.ne'
  have hw (S : Finset α) : 0 ≤ weight E S p :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  let A := attackers E tags v f
  let F := fun e ↦ A.erase e ∪ blockers E tags e
  let good := fun e (S : Finset α) ↦ e ∈ S ∧ Disjoint (F e) S
  have hA (e : α) (he : e ∈ A) : e ∈ E := (mem_filter.mp he).1
  have hA4 : (A.card : ℝ) ≤ 4 * D := by
    have h := (attackers_size hlin hreg hf).2
    dsimp [A]
    linarith
  have hFsize (e : α) (he : e ∈ A) : ((F e).card : ℝ) ≤ 9 * D := by
    have hc : ((F e).card : ℝ) ≤ ((A.erase e).card : ℝ) + ((blockers E tags e).card : ℝ) := by
      exact_mod_cast card_union_le (A.erase e) (blockers E tags e)
    have hb := blockers_size hlin hreg (hA e he)
    have hd : ((A.erase e).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast card_le_card (erase_subset e A)
    linarith
  have hgoodHit (S : Finset α) (hS : S ∈ E.powerset) (e : α) (he : e ∈ A)
      (hg : good e S) : Hit tags v S f := by
    refine ⟨e, ⟨hg.1, ?_⟩, (mem_filter.mp he).2⟩
    intro g hgS hne
    by_contra hn
    have hblock : g ∈ blockers E tags e := mem_filter.mpr
      ⟨mem_erase.mpr ⟨hne, mem_powerset.mp hS hgS⟩, hn⟩
    exact (disjoint_left.mp hg.2) (mem_union_right _ hblock) hgS
  have hunique (S : Finset α) {e a : α} (he : good e S) (ha : a ∈ A) (hga : good a S) :
      a = e := by
    by_contra hne
    exact (disjoint_left.mp he.2) (mem_union_left _ (mem_erase.mpr ⟨hne, ha⟩)) hga.1
  have hind (S : Finset α) (hs : S ∈ E.powerset) :
      (∑ e ∈ A, if good e S then weight E S p else 0) ≤
        weight E S p * (if Hit tags v S f then 1 else 0) := by
    by_cases hex : ∃ e ∈ A, good e S
    · obtain ⟨e, he, hge⟩ := hex
      rw [sum_eq_single_of_mem e he, if_pos hge, if_pos (hgoodHit S hs e he hge), mul_one]
      intro a ha hne
      exact if_neg fun hga ↦ hne (hunique S hge ha hga)
    · push Not at hex
      rw [sum_eq_zero fun e he ↦ if_neg (hex e he)]
      split_ifs <;> simp [hw S]
  have hbound (e : α) (he : e ∈ A) :
      p * (1 - 9 * δ) ≤ ∑ S ∈ E.powerset, if good e S then weight E S p else 0 := by
    have hnot : e ∉ F e := by simp [F, blockers]
    have hsub : F e ⊆ E := by
      intro g hg
      rcases mem_union.mp hg with hg | hg
      · exact hA g (mem_of_mem_erase hg)
      · exact mem_of_mem_erase (mem_filter.mp hg).1
    rw [← sum_filter, forced_weight (hA e he) hnot hsub]
    apply mul_le_mul_of_nonneg_left _ hp
    have bern : 1 - ((F e).card : ℝ) * p ≤ (1 - p) ^ (F e).card := by
      simpa only [sub_eq_add_neg, mul_neg] using
        (one_add_mul_le_pow (a := -p) (show -2 ≤ -p by linarith) (F e).card)
    have hh := mul_le_mul_of_nonneg_right (hFsize e he) hp
    have hh' : (9 * D) * p = 9 * δ := by linarith [hpD]
    rw [hh'] at hh
    exact (by linarith : 1 - 9 * δ ≤ 1 - ((F e).card : ℝ) * p).trans bern
  have hpre : p * (3 * (D - Δ) - 2) - 36 * δ ^ 2 ≤
      (A.card : ℝ) * (p * (1 - 9 * δ)) := by
    have hlow := mul_le_mul_of_nonneg_left (attackers_size hlin hreg hf).1 hp
    have hhi := mul_le_mul_of_nonneg_right hA4 (show 0 ≤ p * (9 * δ) by positivity)
    have heq : (4 * D) * (p * (9 * δ)) = 36 * δ ^ 2 := by
      calc
        _ = 36 * δ * (p * D) := by ring
        _ = _ := by rw [hpD]; ring
    rw [heq] at hhi
    change p * (3 * (D - Δ) - 2) ≤ p * (A.card : ℝ) at hlow
    nlinarith only [hlow, hhi]
  calc
    _ ≤ (A.card : ℝ) * (p * (1 - 9 * δ)) := hpre
    _ = ∑ _e ∈ A, p * (1 - 9 * δ) := by simp
    _ ≤ ∑ e ∈ A, ∑ S ∈ E.powerset, if good e S then weight E S p else 0 :=
      sum_le_sum hbound
    _ = ∑ S ∈ E.powerset, ∑ e ∈ A, if good e S then weight E S p else 0 := sum_comm
    _ ≤ _ := sum_le_sum hind

private theorem expected_loss {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (V : Finset ι) (v : ι) (D Δ δ : ℝ)
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ) (hv : v ∈ V)
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10000) (hlarge : 1 ≤ δ * D)
    (_hΔ : 0 ≤ Δ) (hDΔ : 10 * Δ ≤ D) :
    3 * δ * (1 - Δ / D) * ((star E tags v).card : ℝ) - 100 * δ ^ 2 * D ≤
      mean E tags v (δ / D) := by
  let p := δ / D
  have hD : 1 ≤ D := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_left hc.le hδ.le
    linarith
  have hDp : 0 < D := by linarith
  have hpD : p * D = δ := div_mul_cancel₀ δ hDp.ne'
  have hp : 0 ≤ p := div_nonneg hδ.le hDp.le
  let T := star E tags v
  have hT : (T.card : ℝ) ≤ 2 * D := by
    have h := (hreg.2 v hv).2
    change ((star E tags v).card : ℝ) ≤ 2 * D
    linarith
  have hstep : (T.card : ℝ) * (p * (3 * (D - Δ) - 2) - 36 * δ ^ 2) ≤ mean E tags v p := by
    unfold mean
    rw [← nsmul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ f ∈ T, ∑ S ∈ E.powerset,
          weight E S p * (if Hit tags v S f then 1 else 0) :=
        sum_le_sum fun f hf ↦ attack_prob hlin hreg hδ hδhi hD hDΔ hf
      _ = ∑ S ∈ E.powerset, ∑ f ∈ T, weight E S p * (if Hit tags v S f then 1 else 0) :=
        sum_comm
      _ = _ := by
        refine sum_congr rfl fun S _ ↦ ?_
        rw [← mul_sum]
        congr 1
        simp only [loss, T, card_filter, Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]
  have hfirst : 3 * δ * (1 - Δ / D) = p * (3 * (D - Δ)) := by
    dsimp [p]
    field_simp
    <;> ring
  have hT1 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * p by positivity)
  have hT2 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 36 * δ ^ 2 by positivity)
  have hδD := mul_le_mul_of_nonneg_left hlarge hδ.le
  rw [hfirst]
  change p * (3 * (D - Δ)) * (T.card : ℝ) - 100 * δ ^ 2 * D ≤ mean E tags v p
  nlinarith only [hstep, hT1, hT2, hδD, hpD, show 0 ≤ δ ^ 2 * D by positivity]


private def iso {α ι : Type} (tags : α → Finset ι) (S : Finset α) : Finset α :=
  S.filter (Isolated tags S)

private theorem mem_iso {α ι : Type} {tags : α → Finset ι} {S : Finset α} {e : α} :
    e ∈ iso tags S ↔ Isolated tags S e := by
  simp only [iso, mem_filter, Isolated, and_self_left]

private theorem iso_pair {α ι : Type} {tags : α → Finset ι} {S : Finset α} {e f : α}
    (he : e ∈ iso tags S) (hf : f ∈ iso tags S) (hne : f ≠ e) :
    Disjoint (tags e) (tags f) :=
  (mem_iso.mp he).2 f (mem_iso.mp hf).1 hne

private def hitsBy {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (v : ι) (g : α) : Finset α :=
  (star E tags v).filter (fun f ↦ ¬ Disjoint ((tags f).erase v) (tags g))

private theorem hitsBy_card {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} (hlin : IsLinear E tags)
    (v : ι) {g : α} (hg : g ∈ E) : (hitsBy E tags v g).card ≤ 4 := by
  let F := fun x ↦ if x = v then (∅ : Finset α) else star (star E tags v) tags x
  have hsub : hitsBy E tags v g ⊆ (tags g).biUnion F := by
    intro f hf
    obtain ⟨hfv, hfd⟩ := mem_filter.mp hf
    obtain ⟨x, hx, hxg⟩ := not_disjoint_iff.mp hfd
    obtain ⟨hne, hxf⟩ := mem_erase.mp hx
    exact mem_biUnion.mpr ⟨x, hxg, by simp only [F, if_neg hne, mem_star, hfv, hxf, and_self]⟩
  have hF (x : ι) : (F x).card ≤ 1 := by
    by_cases hx : x = v
    · simp [F, hx]
    simp only [F, if_neg hx]
    apply card_le_one_iff.mpr
    intro e f he hf
    obtain ⟨heT, hex⟩ := mem_star.mp he
    obtain ⟨heE, hev⟩ := mem_star.mp heT
    obtain ⟨hfT, hfx⟩ := mem_star.mp hf
    obtain ⟨hfE, hfv⟩ := mem_star.mp hfT
    by_contra hne
    exact hx (card_le_one_iff.mp (hlin.2 e heE f hfE hne)
      (mem_inter.mpr ⟨hex, hfx⟩) (mem_inter.mpr ⟨hev, hfv⟩))
  have h := (card_le_card hsub).trans
    (card_biUnion_le_card_mul (tags g) F 1 (fun x _ ↦ hF x))
  simpa only [hlin.1 g hg, mul_one] using h

private theorem iso_insert_cases {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {tags : α → Finset ι} {S : Finset α} {a : α} (ha : a ∉ S) {g : α} :
    Isolated tags (insert a S) g ↔
      (g = a ∧ (∀ f ∈ S, Disjoint (tags a) (tags f))) ∨
        (Isolated tags S g ∧ Disjoint (tags g) (tags a)) := by
  constructor
  · intro hg
    rcases mem_insert.mp hg.1 with rfl | hgS
    · exact Or.inl ⟨rfl, fun f hf ↦ hg.2 f (mem_insert_of_mem hf)
        (fun hfa ↦ ha (hfa ▸ hf))⟩
    · exact Or.inr ⟨⟨hgS, fun f hf hne ↦ hg.2 f (mem_insert_of_mem hf) hne⟩,
        hg.2 a (mem_insert_self _ _) (fun h ↦ ha (h ▸ hgS))⟩
  · rintro (⟨rfl, h⟩ | ⟨hg, hga⟩)
    · refine ⟨mem_insert_self _ _, fun f hf hne ↦ ?_⟩
      exact h f ((mem_insert.mp hf).resolve_left hne)
    · refine ⟨mem_insert_of_mem hg.1, fun f hf hne ↦ ?_⟩
      rcases mem_insert.mp hf with rfl | hf
      · exact hga
      · exact hg.2 f hf hne

private theorem isolated_conflicts_card {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} (hlin : IsLinear E tags)
    (S : Finset α) {a : α} (ha : a ∈ E) :
    ((iso tags S).filter fun g ↦ ¬ Disjoint (tags g) (tags a)).card ≤ 4 := by
  let F := fun x ↦ star (iso tags S) tags x
  have hsub : (iso tags S).filter (fun g ↦ ¬ Disjoint (tags g) (tags a)) ⊆
      (tags a).biUnion F := by
    intro g hg
    obtain ⟨hgs, hg⟩ := mem_filter.mp hg
    obtain ⟨x, hxg, hxa⟩ := not_disjoint_iff.mp hg
    exact mem_biUnion.mpr ⟨x, hxa, mem_star.mpr ⟨hgs, hxg⟩⟩
  have hF (x : ι) : (F x).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro g f hg hf
    obtain ⟨hg, hxg⟩ := mem_star.mp hg
    obtain ⟨hf, hxf⟩ := mem_star.mp hf
    by_contra h
    exact disjoint_left.mp (iso_pair hg hf (Ne.symm h)) hxg hxf
  have h := (card_le_card hsub).trans
    (card_biUnion_le_card_mul (tags a) F 1 (fun x _ ↦ hF x))
  simpa only [hlin.1 a ha, mul_one] using h

private theorem loss_flip {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} (hlin : IsLinear E tags)
    (v : ι) (S : Finset α) (hS : S ⊆ E) (a : α) (haE : a ∈ E) (haS : a ∉ S) :
    |loss E tags v (insert a S) - loss E tags v S| ≤ 16 := by
  let T := star E tags v
  let W₀ := T.filter (Hit tags v S)
  let W₁ := T.filter (Hit tags v (insert a S))
  change |(W₁.card : ℝ) - (W₀.card : ℝ)| ≤ 16
  have h₁ : W₁ ⊆ W₀ ∪ hitsBy E tags v a := by
    intro f h
    obtain ⟨hf, g, hg, hc⟩ := mem_filter.mp h
    rcases (iso_insert_cases haS).mp hg with ⟨rfl, _⟩ | ⟨hg, _⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hf, hc⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hf, g, hg, hc⟩)
  let K := (iso tags S).filter fun g ↦ ¬ Disjoint (tags g) (tags a)
  have h₂ : W₀ ⊆ W₁ ∪ K.biUnion (hitsBy E tags v) := by
    intro f h
    obtain ⟨hf, g, hg, hc⟩ := mem_filter.mp h
    by_cases hd : Disjoint (tags g) (tags a)
    · exact mem_union_left _ (mem_filter.mpr ⟨hf, g, (iso_insert_cases haS).mpr (Or.inr ⟨hg, hd⟩), hc⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨g, mem_filter.mpr ⟨mem_iso.mpr hg, hd⟩, mem_filter.mpr ⟨hf, hc⟩⟩)
  have hK : K.card ≤ 4 := isolated_conflicts_card hlin S haE
  have hKU : (K.biUnion (hitsBy E tags v)).card ≤ 16 :=
    (card_biUnion_le_card_mul K _ 4 fun g hg ↦
      hitsBy_card hlin v (hS (mem_iso.mp (mem_filter.mp hg).1).1)).trans
      (by omega)
  have hb₁ : W₁.card ≤ W₀.card + 4 := by
    have h := (card_le_card h₁).trans (card_union_le W₀ _)
    have hh := hitsBy_card hlin v haE
    omega
  have hb₀ : W₀.card ≤ W₁.card + 16 := by
    have h := (card_le_card h₂).trans (card_union_le W₁ _)
    omega
  have hc₁ : (W₁.card : ℝ) ≤ (W₀.card : ℝ) + 4 := by exact_mod_cast hb₁
  have hc₀ : (W₀.card : ℝ) ≤ (W₁.card : ℝ) + 16 := by exact_mod_cast hb₀
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def relevant {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (v : ι) : Finset α :=
  (star E tags v).biUnion (attackers E tags v)

private theorem relevant_subset {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (v : ι) :
    relevant E tags v ⊆ E := by
  intro e he
  obtain ⟨f, _, hef⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hef).1

private theorem relevant_size {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} {V : Finset ι} {v : ι} {D Δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    (hv : v ∈ V) (hDΔ : 10 * Δ ≤ D) (hD : 0 ≤ D) :
    ((relevant E tags v).card : ℝ) ≤ 4 * D ^ 2 := by
  have hun : ((relevant E tags v).card : ℝ) ≤
      ∑ f ∈ star E tags v, ((attackers E tags v f).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := star E tags v) (t := attackers E tags v))
  have hsum : (∑ f ∈ star E tags v, ((attackers E tags v f).card : ℝ)) ≤
      ((star E tags v).card : ℝ) * (33 / 10 * D) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun f hf ↦ ?_
    have h := (attackers_size hlin hreg hf).2
    linarith
  have hprod : ((star E tags v).card : ℝ) * (33 / 10 * D) ≤ 4 * D ^ 2 := by
    have h : ((star E tags v).card : ℝ) ≤ 11 / 10 * D := by linarith [(hreg.2 v hv).2]
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 33 / 10 * D by positivity)
    nlinarith only [hh, sq_nonneg D]
  exact hun.trans (hsum.trans hprod)

private def influence {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (B R : Finset α) (tags : α → Finset ι) : Finset α :=
  (iso tags R).biUnion fun e ↦ B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)

private theorem influence_subset {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (B R : Finset α) (tags : α → Finset ι) : influence B R tags ⊆ B := by
  intro g hg
  obtain ⟨e, _, he⟩ := mem_biUnion.mp hg
  exact (mem_filter.mp he).1

private theorem influence_size {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E B R : Finset α} {tags : α → Finset ι} {V : Finset ι} {D Δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    (hB : B ⊆ E) (hR : R ⊆ E) (hDΔ : 10 * Δ ≤ D) (hD : 0 ≤ D) :
    ((influence B R tags).card : ℝ) ≤ 5 * D * (R.card : ℝ) := by
  have h₁ : ((influence B R tags).card : ℝ) ≤
      ∑ e ∈ iso tags R, ((B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := iso tags R)
      (t := fun e ↦ B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)))
  have h₂ : (∑ e ∈ iso tags R, ((B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)).card : ℝ)) ≤
      ((iso tags R).card : ℝ) * (5 * D) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun e he ↦ ?_
    have heE := hR (mem_iso.mp he).1
    have hsub : (B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)) ⊆
        (tags e).biUnion (star E tags) := by
      intro g hg
      obtain ⟨hg, hng⟩ := mem_filter.mp hg
      obtain ⟨x, hx, hxg⟩ := not_disjoint_iff.mp hng
      exact mem_biUnion.mpr ⟨x, hx, mem_star.mpr ⟨hB hg, hxg⟩⟩
    have hc : (((B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)).card : ℕ) : ℝ) ≤
        ∑ x ∈ tags e, ((star E tags x).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have hsum : (∑ x ∈ tags e, ((star E tags x).card : ℝ)) ≤ 4 * (D + Δ) := by
      calc
        _ ≤ ∑ _x ∈ tags e, (D + Δ) := sum_le_sum fun x hx ↦ (hreg.2 x (hreg.1 e heE hx)).2
        _ = _ := by simp [hlin.1 e heE]; ring
    linarith
  have h₃ : ((iso tags R).card : ℝ) ≤ (R.card : ℝ) := by
    exact_mod_cast card_filter_le R (Isolated tags R)
  calc
    _ ≤ ((iso tags R).card : ℝ) * (5 * D) := h₁.trans h₂
    _ ≤ (R.card : ℝ) * (5 * D) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by ring

private theorem loss_restrict {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E R O : Finset α} {tags : α → Finset ι} {v : ι}
    (hR : R ⊆ relevant E tags v) (hO : O ⊆ E \ relevant E tags v) :
    loss E tags v (R ∪ O) =
      loss E tags v (R ∪ (O ∩ influence (E \ relevant E tags v) R tags)) := by
  let J := influence (E \ relevant E tags v) R tags
  have sub : R ∪ (O ∩ J) ⊆ R ∪ O := union_subset_union_right inter_subset_left
  have hOE : O ⊆ E := hO.trans sdiff_subset
  have hRE : R ⊆ E := hR.trans (relevant_subset E tags v)
  have hitIn (f e : α) (hf : f ∈ star E tags v) (he : e ∈ R ∪ O)
      (hc : ¬ Disjoint ((tags f).erase v) (tags e)) : e ∈ R := by
    rcases mem_union.mp he with he | he
    · exact he
    · have heA : e ∈ relevant E tags v :=
        mem_biUnion.mpr ⟨f, hf, mem_filter.mpr ⟨hOE he, hc⟩⟩
      exact ((mem_sdiff.mp (hO he)).2 heA).elim
  unfold loss
  congr 2
  ext f
  simp only [mem_filter]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · rintro ⟨e, he, hc⟩
    have heR := hitIn f e hf he.1 hc
    exact ⟨e, ⟨mem_union_left _ heR, fun g hg hge ↦ he.2 g (sub hg) hge⟩, hc⟩
  · rintro ⟨e, he, hc⟩
    have heR := hitIn f e hf (sub he.1) hc
    refine ⟨e, ⟨mem_union_left _ heR, ?_⟩, hc⟩
    intro g hg hge
    by_contra hng
    have heIso : e ∈ iso tags R :=
      mem_iso.mpr ⟨heR, fun z hz hze ↦ he.2 z (mem_union_left _ hz) hze⟩
    rcases mem_union.mp hg with hg | hg
    · exact hng (he.2 g (mem_union_left _ hg) hge)
    · have hgJ : g ∈ J := mem_biUnion.mpr ⟨e, heIso, mem_filter.mpr ⟨hO hg, hng⟩⟩
      exact hng (he.2 g (mem_union_right _ (mem_inter.mpr ⟨hg, hgJ⟩)) hge)


private def w {α : Type} (E S : Finset α) (p : ℝ) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

private def avg {α : Type} (E : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ E.powerset, w E S p * f S

private theorem avg_const {α : Type} (E : Finset α) (p c : ℝ) :
    avg E p (fun _ ↦ c) = c := by
  unfold avg w
  rw [← sum_mul, sum_pow_mul_eq_add_pow]
  simp

private theorem avg_mono {α : Type} {E : Finset α} {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset α → ℝ}
    (h : ∀ S ⊆ E, f S ≤ g S) : avg E p f ≤ avg E p g := by
  exact sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _))

private theorem avg_add {α : Type} (E : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    avg E p (fun S ↦ f S + g S) = avg E p f + avg E p g := by
  simp only [avg, mul_add, sum_add_distrib]

private theorem avg_insert {α : Type} [DecidableEq α] {E : Finset α} {a : α}
    (ha : a ∉ E) (p : ℝ) (f : Finset α → ℝ) :
    avg (insert a E) p f =
      (1 - p) * avg E p f + p * avg E p (fun S ↦ f (insert a S)) := by
  unfold avg
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS ↦ ?_
    have hs := card_le_card (mem_powerset.mp hS)
    have hsub : E.card + 1 - S.card = E.card - S.card + 1 := by omega
    rw [w, w, card_insert_of_notMem ha, hsub, pow_succ]
    ring
  · refine sum_congr rfl fun S hS ↦ ?_
    have has : a ∉ S := fun h ↦ ha (mem_powerset.mp hS h)
    rw [w, w, card_insert_of_notMem ha, card_insert_of_notMem has,
      Nat.add_sub_add_right, pow_succ]
    ring

private def Flip {α : Type} [DecidableEq α] (E : Finset α)
    (f : Finset α → ℝ) (L : ℝ) : Prop :=
  ∀ S ⊆ E, ∀ a ∈ E, a ∉ S → |f (insert a S) - f S| ≤ L

private theorem step_bounds (p g a L : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hL : 0 ≤ L) (hg : |g| ≤ L) :
    let d₀ := -p * g
    let d₁ := (1 - p) * g
    (1 - p) * (a + d₀) ^ 2 + p * (a + d₁) ^ 2 ≤ a ^ 2 + p * L ^ 2 ∧
      (1 - p) * (a + d₀) ^ 4 + p * (a + d₁) ^ 4 ≤
        a ^ 4 + (8 * a ^ 2 + 3 * L ^ 2) * (p * L ^ 2) := by
  dsimp only
  let x := -p * g
  let y := (1 - p) * g
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hx : |x| ≤ L := by
    rw [show x = (-p) * g from rfl, abs_mul, abs_neg, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left hg hp).trans (mul_le_of_le_one_left hL hp1)
  have hy : |y| ≤ L := by
    rw [show y = (1 - p) * g from rfl, abs_mul, abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left hg hq).trans (mul_le_of_le_one_left hL (by linarith))
  have hcenter : (1 - p) * x + p * y = 0 := by dsimp [x, y]; ring
  have hvar : (1 - p) * x ^ 2 + p * y ^ 2 ≤ p * L ^ 2 := by
    calc
      _ = p * (1 - p) * g ^ 2 := by dsimp [x, y]; ring
      _ ≤ p * (1 - p) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hq)
        rw [← sq_abs g]
        exact pow_le_pow_left₀ (abs_nonneg g) hg 2
      _ ≤ _ := by
        have h := mul_le_of_le_one_right (show 0 ≤ p * L ^ 2 by positivity)
          (show 1 - p ≤ 1 by linarith)
        nlinarith only [h]
  change (1 - p) * (a + x) ^ 2 + p * (a + y) ^ 2 ≤ a ^ 2 + p * L ^ 2 ∧
    (1 - p) * (a + x) ^ 4 + p * (a + y) ^ 4 ≤
      a ^ 4 + (8 * a ^ 2 + 3 * L ^ 2) * (p * L ^ 2)
  constructor
  · have h := congrArg (fun z : ℝ ↦ 2 * a * z) hcenter
    nlinarith only [h, hvar]
  · have shift (d : ℝ) (hd : |d| ≤ L) :
        (a + d) ^ 4 ≤ a ^ 4 + 4 * a ^ 3 * d + (8 * a ^ 2 + 3 * L ^ 2) * d ^ 2 := by
      have hds : d ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs d]
        exact pow_le_pow_left₀ (abs_nonneg d) hd 2
      have h₁ := mul_le_mul_of_nonneg_right hds (sq_nonneg d)
      have h₂ : 0 ≤ d ^ 2 * (a - d) ^ 2 := by positivity
      nlinarith only [h₁, h₂]
    have h₀ := mul_le_mul_of_nonneg_left (shift x hx) hq
    have h₁ := mul_le_mul_of_nonneg_left (shift y hy) hp
    have h₂ := congrArg (fun z : ℝ ↦ 4 * a ^ 3 * z) hcenter
    have h₃ := mul_le_mul_of_nonneg_left hvar
      (show 0 ≤ 8 * a ^ 2 + 3 * L ^ 2 by positivity)
    nlinarith only [h₀, h₁, h₂, h₃]

private theorem offsetFourth {α : Type} [DecidableEq α] (E : Finset α) (p L : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hL : 0 ≤ L)
    (f : Finset α → ℝ) (hflip : Flip E f L) (a : ℝ) :
    avg E p (fun S ↦ (a + (f S - avg E p f)) ^ 4) ≤
      a ^ 4 + 8 * ((E.card : ℝ) * p) * L ^ 2 * a ^ 2 +
        (4 * ((E.card : ℝ) * p) ^ 2 + 3 * ((E.card : ℝ) * p)) * L ^ 4 := by
  induction E using Finset.induction_on generalizing f a with
  | empty =>
      simp [avg, w]
  | insert e E he ih =>
      let f₁ := fun S ↦ f (insert e S)
      let m₀ := avg E p f
      let m₁ := avg E p f₁
      let g := m₁ - m₀
      let x := -p * g
      let y := (1 - p) * g
      have hsub (S : Finset α) (hs : S ⊆ E) : S ⊆ insert e E :=
        hs.trans (subset_insert _ _)
      have hflip₀ : Flip E f L := fun S hs b hb hbs ↦
        hflip S (hsub S hs) b (mem_insert_of_mem hb) hbs
      have hflip₁ : Flip E f₁ L := by
        intro S hs b hb hbs
        have hbe : b ≠ e := fun eq ↦ he (eq ▸ hb)
        simpa only [f₁, insert_comm e b] using
          hflip (insert e S) (insert_subset_iff.mpr ⟨mem_insert_self _ _, hsub S hs⟩)
            b (mem_insert_of_mem hb) (by simp [hbe, hbs])
      have hg : |g| ≤ L := by
        have hdiff (S : Finset α) (hs : S ⊆ E) :
            |f₁ S - f S| ≤ L := hflip S (hsub S hs) e (mem_insert_self _ _) (fun h ↦ he (hs h))
        have h₁ : m₁ ≤ m₀ + L := by
          rw [show m₀ + L = avg E p (fun S ↦ f S + L) by rw [avg_add, avg_const]]
          exact avg_mono hp hp1 (fun S hs ↦ by linarith [(abs_le.mp (hdiff S hs)).2])
        have h₀ : m₀ ≤ m₁ + L := by
          rw [show m₁ + L = avg E p (fun S ↦ f₁ S + L) by rw [avg_add, avg_const]]
          exact avg_mono hp hp1 (fun S hs ↦ by linarith [(abs_le.mp (hdiff S hs)).1])
        exact abs_le.mpr ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
      have hmain := avg_insert he p f
      have h₀ : (fun S ↦ a + (f S - avg (insert e E) p f)) =
          fun S ↦ a + x + (f S - m₀) := by
        funext S
        rw [hmain]
        dsimp [x, g, m₀, m₁, f₁]
        ring
      have h₁ : (fun S ↦ a + (f (insert e S) - avg (insert e E) p f)) =
          fun S ↦ a + y + (f₁ S - m₁) := by
        funext S
        rw [hmain]
        dsimp [y, g, m₀, m₁, f₁]
        ring
      rw [avg_insert he, ← show
          (fun S ↦ (a + x + (f S - m₀)) ^ 4) =
            (fun S ↦ (a + (f S - avg (insert e E) p f)) ^ 4) from
          congrArg (fun φ : Finset α → ℝ ↦ fun S ↦ (φ S) ^ 4) h₀.symm,
        ← show (fun S ↦ (a + y + (f₁ S - m₁)) ^ 4) =
            (fun S ↦ (a + (f (insert e S) - avg (insert e E) p f)) ^ 4) from
          congrArg (fun φ : Finset α → ℝ ↦ fun S ↦ (φ S) ^ 4) h₁.symm,
        card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
      have h₀' := mul_le_mul_of_nonneg_left (ih f hflip₀ (a + x)) (sub_nonneg.mpr hp1)
      have h₁' := mul_le_mul_of_nonneg_left (ih f₁ hflip₁ (a + y)) hp
      have hb := step_bounds p g a L hp hp1 hL hg
      change (1 - p) * (a + x) ^ 2 + p * (a + y) ^ 2 ≤ _ ∧
        (1 - p) * (a + x) ^ 4 + p * (a + y) ^ 4 ≤ _ at hb
      have hb₂ := mul_le_mul_of_nonneg_left hb.1
        (show 0 ≤ 8 * ((E.card : ℝ) * p) * L ^ 2 by positivity)
      nlinarith only [h₀', h₁', hb₂, hb.2, show 0 ≤ p ^ 2 * L ^ 4 by positivity]

private theorem avg_mul {α : Type} (E : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    avg E p (fun S ↦ c * f S) = c * avg E p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem avg_congr {α : Type} (E : Finset α) (p : ℝ) {f g : Finset α → ℝ}
    (h : ∀ S ⊆ E, f S = g S) : avg E p f = avg E p g := by
  exact sum_congr rfl fun S hs ↦ by rw [h S (mem_powerset.mp hs)]

private theorem avg_union {α : Type} [DecidableEq α] (A B : Finset α)
    (hAB : Disjoint A B) (p : ℝ) (f : Finset α → ℝ) :
    avg (A ∪ B) p f =
      avg A p (fun R ↦ avg B p (fun O ↦ f (R ∪ O))) := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
      simp [avg, w]
  | insert a A ha ih =>
      have haB : a ∉ B := disjoint_left.mp hAB (mem_insert_self _ _)
      have hAB' : Disjoint A B := hAB.mono_left (subset_insert _ _)
      have haU : a ∉ A ∪ B := by simp [ha, haB]
      simp only [insert_union, avg_insert haU, avg_insert ha, ih hAB']

private theorem avg_restrict {α : Type} [DecidableEq α] {B J : Finset α}
    (hJ : J ⊆ B) (p : ℝ) (f : Finset α → ℝ)
    (hf : ∀ O ⊆ B, f O = f (O ∩ J)) :
    avg B p f = avg J p f := by
  have hB := union_sdiff_of_subset hJ
  have hdis : Disjoint J (B \ J) := disjoint_left.mpr fun x hx hj ↦ (mem_sdiff.mp hj).2 hx
  conv_lhs => rw [← hB, avg_union J (B \ J) hdis]
  refine avg_congr J p fun R hR ↦ ?_
  calc
    _ = avg (B \ J) p (fun _ ↦ f R) := by
      refine avg_congr (B \ J) p fun O hO ↦ ?_
      have hsub : R ∪ O ⊆ B := union_subset (hR.trans hJ) (hO.trans sdiff_subset)
      rw [hf _ hsub]
      congr 1
      ext e
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨he | he, hj⟩
        · exact he
        · exact ((mem_sdiff.mp (hO he)).2 hj).elim
      · exact fun he ↦ ⟨Or.inl he, hR he⟩
    _ = _ := avg_const _ _ _

private theorem avg_card {α : Type} [DecidableEq α] (E : Finset α) (p : ℝ) :
    avg E p (fun S ↦ (S.card : ℝ)) = (E.card : ℝ) * p := by
  induction E using Finset.induction_on with
  | empty => simp [avg, w]
  | insert e E he ih =>
      have h₁ : avg E p (fun S ↦ ((insert e S).card : ℝ)) =
          avg E p (fun S ↦ (S.card : ℝ) + 1) := by
        refine avg_congr E p fun S hs ↦ ?_
        rw [card_insert_of_notMem (fun h ↦ he (hs h)), Nat.cast_add, Nat.cast_one]
      rw [avg_insert he, h₁, avg_add, avg_const, ih, card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
      ring

private theorem avg_card_sq {α : Type} [DecidableEq α] (E : Finset α) (p : ℝ) :
    avg E p (fun S ↦ (S.card : ℝ) ^ 2) =
      ((E.card : ℝ) * p) ^ 2 + ((E.card : ℝ) * p) * (1 - p) := by
  induction E using Finset.induction_on with
  | empty => simp [avg, w]
  | insert e E he ih =>
      have h₁ : avg E p (fun S ↦ ((insert e S).card : ℝ) ^ 2) =
          avg E p (fun S ↦ (S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) + 1) := by
        refine avg_congr E p fun S hs ↦ ?_
        rw [card_insert_of_notMem (fun h ↦ he (hs h)), Nat.cast_add, Nat.cast_one]
        ring
      rw [avg_insert he, h₁, avg_add, avg_add, avg_mul, avg_card, avg_const, ih,
        card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
      ring

private theorem fourth_add (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h : 0 ≤ (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2) := by positivity
  nlinarith only [h]

private theorem avg_abs_bound {α : Type} (E : Finset α) (p L : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (f g : Finset α → ℝ)
    (h : ∀ S ⊆ E, |f S - g S| ≤ L) : |avg E p f - avg E p g| ≤ L := by
  have h₀ : avg E p f ≤ avg E p g + L := by
    rw [← avg_const E p L, ← avg_add]
    exact avg_mono hp hp1 fun S hs ↦ by linarith [(abs_le.mp (h S hs)).2]
  have h₁ : avg E p g ≤ avg E p f + L := by
    rw [← avg_const E p L, ← avg_add]
    exact avg_mono hp hp1 fun S hs ↦ by linarith [(abs_le.mp (h S hs)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem sparse_fourth {α : Type} [DecidableEq α] (E A : Finset α)
    (f : Finset α → ℝ) (p D δ : ℝ)
    (hA : A ⊆ E) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlarge : 1 ≤ δ * D) (hpD : p * D = δ)
    (hAsize : (A.card : ℝ) ≤ 4 * D ^ 2)
    (hflip : Flip E f 16)
    (hthin : ∀ R ⊆ A, ∃ J ⊆ E \ A, (J.card : ℝ) ≤ 5 * D * (R.card : ℝ) ∧
      ∀ O ⊆ E \ A, f (R ∪ O) = f (R ∪ (O ∩ J))) :
    avg E p (fun S ↦ (f S - avg E p f) ^ 4) ≤ 10 ^ 10 * δ ^ 2 * D ^ 2 := by
  let B := E \ A
  let F := fun R ↦ avg B p (fun O ↦ f (R ∪ O))
  let μ := avg E p f
  let z := δ * D
  have hz : 1 ≤ z := hlarge
  have hD : 0 < D := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  have hBE : B ⊆ E := sdiff_subset
  have hAB : Disjoint A B := disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp hb).2 ha
  have hU : A ∪ B = E := union_sdiff_of_subset hA
  have hμ : μ = avg A p F := by
    dsimp only [μ, F]
    conv_lhs => rw [← hU, avg_union _ _ hAB]
  have hflipF : Flip A F 16 := by
    intro R hR a ha hna
    apply avg_abs_bound B p 16 hp hp1
    intro O hO
    rw [insert_union]
    apply hflip (R ∪ O) (union_subset (hR.trans hA) (hO.trans hBE)) a (hA ha)
    exact fun h ↦ (mem_union.mp h).elim hna (fun ho ↦ (disjoint_left.mp hAB ha) (hO ho))
  have hAmean : 0 ≤ (A.card : ℝ) * p := by positivity
  have hAmean' : (A.card : ℝ) * p ≤ 4 * z := by
    have h := mul_le_mul_of_nonneg_right hAsize hp
    have heq : (4 * D ^ 2) * p = 4 * z := by
      calc
        _ = 4 * D * (p * D) := by ring
        _ = _ := by rw [hpD]; unfold z; ring
    exact h.trans_eq heq
  have hAmeanSq := pow_le_pow_left₀ hAmean hAmean' 2
  have hzSq : z ≤ z ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ z by linarith)]
  have hstage₁ : avg A p (fun R ↦ (F R - μ) ^ 4) ≤ 16 ^ 4 * (76 * z ^ 2) := by
    rw [hμ]
    have hm := offsetFourth A p 16 hp hp1 (by norm_num) F hflipF 0
    simp only [zero_add, zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add] at hm
    nlinarith only [hm, hAmean', hAmeanSq, hzSq]
  have hstage₂ (R : Finset α) (hR : R ⊆ A) :
      avg B p (fun O ↦ (f (R ∪ O) - F R) ^ 4) ≤
        16 ^ 4 * (100 * (R.card : ℝ) ^ 2 + 15 * (R.card : ℝ)) := by
    obtain ⟨J, hJ, hJsize, hJy⟩ := hthin R hR
    have hF : F R = avg J p (fun O ↦ f (R ∪ O)) := avg_restrict hJ p _ hJy
    have hrestr : ∀ O ⊆ B, (f (R ∪ O) - F R) ^ 4 = (f (R ∪ (O ∩ J)) - F R) ^ 4 := by
      intro O hO
      rw [hJy O hO]
    rw [avg_restrict hJ p _ hrestr, hF]
    have hflipJ : Flip J (fun O ↦ f (R ∪ O)) 16 := by
      intro O hO a ha hna
      calc
        _ = |f (insert a (R ∪ O)) - f (R ∪ O)| := by
          change |f (R ∪ insert a O) - f (R ∪ O)| = _
          rw [show R ∪ insert a O = insert a (R ∪ O) by ext x; simp [or_left_comm]]
        _ ≤ 16 := by
          apply hflip (R ∪ O) (union_subset (hR.trans hA) (hO.trans (hJ.trans hBE)))
            a (hBE (hJ ha))
          exact fun h ↦ (mem_union.mp h).elim
            (fun hr ↦ disjoint_left.mp hAB (hR hr) (hJ ha)) hna
    have hm := offsetFourth J p 16 hp hp1 (by norm_num) _ hflipJ 0
    simp only [zero_add, zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hm
    have hj : 0 ≤ (J.card : ℝ) * p := by positivity
    have hj' : (J.card : ℝ) * p ≤ 5 * (R.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hJsize hp
      calc
        _ ≤ (5 * D * (R.card : ℝ)) * p := h
        _ = 5 * δ * (R.card : ℝ) := by
          calc
            _ = 5 * (R.card : ℝ) * (p * D) := by ring
            _ = _ := by rw [hpD]; ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg R.card : (0 : ℝ) ≤ R.card)]
    have hjSq := pow_le_pow_left₀ hj hj' 2
    nlinarith only [hm, hj', hjSq]
  have hAcard : avg A p (fun R ↦ (R.card : ℝ)) ≤ 4 * z := by rwa [avg_card]
  have hAcardSq : avg A p (fun R ↦ (R.card : ℝ) ^ 2) ≤ 20 * z ^ 2 := by
    rw [avg_card_sq]
    have h := mul_le_of_le_one_right hAmean (show 1 - p ≤ 1 by linarith)
    nlinarith only [h, hAmeanSq, hAmean', hzSq]
  change avg E p (fun S ↦ (f S - μ) ^ 4) ≤ _
  conv_lhs => rw [← hU, avg_union A B hAB]
  have hin (R : Finset α) (hR : R ⊆ A) :
      avg B p (fun O ↦ (f (R ∪ O) - μ) ^ 4) ≤
        8 * (16 ^ 4 * (100 * (R.card : ℝ) ^ 2 + 15 * (R.card : ℝ)) + (F R - μ) ^ 4) := by
    calc
      _ ≤ avg B p (fun O ↦ 8 * ((f (R ∪ O) - F R) ^ 4 + (F R - μ) ^ 4)) := by
        refine avg_mono hp hp1 fun O _ ↦ ?_
        convert fourth_add (f (R ∪ O) - F R) (F R - μ) using 1 <;> ring
      _ ≤ _ := by
        rw [avg_mul, avg_add, avg_const]
        linarith [hstage₂ R hR]
  refine (avg_mono hp hp1 hin).trans ?_
  rw [avg_mul, avg_add, avg_mul, avg_add, avg_mul, avg_mul]
  dsimp only [z] at hzSq hAcard hAcardSq hstage₁
  nlinarith only [hAcard, hAcardSq, hstage₁, hzSq,
    show 0 ≤ δ ^ 2 * D ^ 2 by positivity]


private theorem fourth_loss {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (V : Finset ι) (v : ι) (D Δ δ : ℝ)
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ) (hv : v ∈ V)
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10000) (hlarge : 1 ≤ δ * D)
    (_hΔ : 0 ≤ Δ) (hDΔ : 10 * Δ ≤ D) :
    ∑ S ∈ E.powerset, weight E S (δ / D) *
      (loss E tags v S - mean E tags v (δ / D)) ^ 4 ≤
        10 ^ 10 * δ ^ 2 * D ^ 2 := by
  let A := relevant E tags v
  let B := E \ A
  have hD : 1 ≤ D := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_left hc.le hδ.le
    linarith
  have hDp : 0 < D := by linarith
  have hA : A ⊆ E := relevant_subset E tags v
  change avg E (δ / D) (fun S ↦ (loss E tags v S - avg E (δ / D) (loss E tags v)) ^ 4) ≤ _
  refine sparse_fourth E A (loss E tags v) (δ / D) D δ hA
    (div_nonneg hδ.le hDp.le) ((div_le_one hDp).2 (by linarith))
    hδ (by linarith) hlarge (div_mul_cancel₀ δ hDp.ne')
    (relevant_size hlin hreg hv hDΔ hDp.le) (loss_flip hlin v) ?_
  intro R hR
  exact ⟨influence B R tags, influence_subset B R tags,
    influence_size hlin hreg sdiff_subset (hR.trans hA) hDΔ hDp.le,
    fun O hO ↦ loss_restrict hR hO⟩


end
end

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H2.combine
    OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H2.expected_loss
    OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H2.fourth_loss
