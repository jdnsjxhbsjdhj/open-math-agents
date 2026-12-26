import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1

/-!
# Joint weighted three-coloring via a finite obstruction and contraction
Credit: @gaogentleman-beep

Each indexed family gives a symmetric, zero-diagonal weight matrix.
The two scores become simultaneous one-third bounds for monochromatic
weight. We can contract any two vertices nonadjacent in both matrices
without changing the attainable bounds for colorings of the quotient.

For up to nine vertices, four parallel classes of lines in an affine
plane of order three account for each unordered pair exactly once.
No labeling of the balanced partitions can split every such quartet
two against two. The remaining case has complete positive support in
the union and at least ten vertices.
-/

namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1

open Finset
open scoped Classical

/-- In any two-labeling of three-colorings of nine vertices, find an
affine plane with three equally labeled parallel classes. -/
def H1 : Prop :=
  ∀ g : (Fin 9 → Fin 3) → Bool, ∃ c : Fin 4 → Fin 9 → Fin 3,
    (∀ x y : Fin 9, x ≠ y → ∃! i, c i x = c i y) ∧
    ∃ b, 3 ≤ ((univ : Finset (Fin 4)).filter (fun i => g (c i) = b)).card

/-- In a complete union of two weighted graphs on at least ten vertices,
bound both monochromatic edge weights by one third of their totals. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], 10 ≤ Fintype.card V →
    ∀ W Z : V → V → ℕ,
    (∀ x, W x x = 0) → (∀ x, Z x x = 0) →
    (∀ x y, W x y = W y x) → (∀ x y, Z x y = Z y x) →
    (∀ x y, x ≠ y → 0 < W x y ∨ 0 < Z x y) →
    ∃ a : V → Fin 3,
      3 * (∑ x, ∑ y, if a x = a y then W x y else 0) ≤ ∑ x, ∑ y, W x y ∧
      3 * (∑ x, ∑ y, if a x = a y then Z x y else 0) ≤ ∑ x, ∑ y, Z x y

namespace JointCut

/-- Translating the color at x permutes the assignments. Exactly one of
the three translations makes the colors at x and y agree. -/
lemma matrix_pair_count {V : Type} [Fintype V] [DecidableEq V]
    (x y : V) (ne : x ≠ y) :
    3 * (∑ a : V → Fin 3, if a x = a y then (1 : ℕ) else 0) =
      Fintype.card (V → Fin 3) := by
  have shift (k : Fin 3) :
      (∑ a : V → Fin 3, if a x = a y then (1 : ℕ) else 0) =
        ∑ a : V → Fin 3, if k + a x = a y then (1 : ℕ) else 0 := by
    let d : V → Fin 3 := fun z => if z = x then k else 0
    simpa [d, ne.symm] using (Equiv.sum_comp (Equiv.addLeft d)
      (fun a : V → Fin 3 => if a x = a y then (1 : ℕ) else 0)).symm
  have one (a : V → Fin 3) :
      (∑ k : Fin 3, if k + a x = a y then (1 : ℕ) else 0) = 1 := by
    simp [← eq_sub_iff_add_eq]
  calc
    _ = ∑ _k : Fin 3, ∑ a : V → Fin 3, if a x = a y then (1 : ℕ) else 0 := by
      rw [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    _ = ∑ k : Fin 3, ∑ a : V → Fin 3, if k + a x = a y then (1 : ℕ) else 0 :=
      sum_congr rfl fun k _ => shift k
    _ = _ := by rw [sum_comm]; simp [one]

/-- The total monochromatic weight over all three-colorings is one third
of the number of assignments times the total directed weight. -/
lemma matrix_mean {V : Type} [Fintype V] [DecidableEq V] (W : V → V → ℕ)
    (zero : ∀ x, W x x = 0) :
    3 * (∑ a : V → Fin 3, ∑ x, ∑ y, if a x = a y then W x y else 0) =
      Fintype.card (V → Fin 3) * (∑ x, ∑ y, W x y) := by
  have each (x y : V) :
      3 * (∑ a : V → Fin 3, if a x = a y then W x y else 0) =
        Fintype.card (V → Fin 3) * W x y := by
    by_cases e : x = y
    · simp [e, zero]
    have count := matrix_pair_count x y e
    rw [← card_filter] at count
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, ← mul_assoc, count]
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_congr rfl fun y _ => each x y

end JointCut

namespace JointCut

/-- On a set of at most two vertices, failure of injectivity amounts to
exactly two ordered pairs of distinct equally colored vertices. -/
lemma edge_identity {V : Type} [Fintype V] [DecidableEq V]
    (s : Finset V) (hs : s.card < 3) (w : ℕ) (a : V → Fin 3) :
    (∑ x, ∑ y, if a x = a y then
      (if x ∈ s ∧ y ∈ s ∧ x ≠ y then w else 0) else 0) +
    2 * (if Set.InjOn a s then w else 0) = 2 * w := by
  have cut :
      (∑ x, ∑ y, if a x = a y then
        (if x ∈ s ∧ y ∈ s ∧ x ≠ y then w else 0) else 0) =
      ∑ x ∈ s, ∑ y ∈ s, if a x = a y ∧ x ≠ y then w else 0 := by
    symm
    refine Eq.trans ?_ (sum_subset (subset_univ s) ?_)
    · refine sum_congr rfl fun x hx => ?_
      refine Eq.trans ?_ (sum_subset (subset_univ s) ?_)
      · refine sum_congr rfl fun y hy => ?_
        by_cases e : a x = a y <;> simp [e,hx,hy]
      · intro y _ hy
        simp [hy]
    · intro x _ hx
      simp [hx]
  rw [cut]
  by_cases h : s.card = 2
  · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
    have inj : Set.InjOn a (↑({x,y} : Finset V) : Set V) ↔ a x ≠ a y := by
      constructor
      · exact fun f he => ne (f (by simp) (by simp) he)
      · intro he z hz t ht eq
        simp only [mem_coe, mem_insert, mem_singleton] at hz ht
        rcases hz with rfl | rfl <;> rcases ht with rfl | rfl <;> first
          | rfl
          | exact (he eq).elim
          | exact (he eq.symm).elim
    simp only [inj]
    by_cases e : a x = a y
    · simp [ne,ne.symm,e,two_mul]
    · simp [ne,ne.symm,e,Ne.symm e]
  · have small : s.card ≤ 1 := by omega
    have one := Finset.card_le_one.mp small
    have inj : Set.InjOn a s := fun _ hx _ hy _ => one _ hx _ hy
    rw [if_pos inj]
    have empty : (∑ x ∈ s, ∑ y ∈ s, if a x = a y ∧ x ≠ y then w else 0) = 0 := by
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      simp [one x hx y hy]
    rw [empty, zero_add]

/-- Replace an indexed family by a symmetric matrix. Loops are excluded,
and the constant contribution of singletons and empty edges is retained. -/
lemma to_matrix {V I : Type} [Fintype V] [DecidableEq V]
    (S : Finset I) (A : I → Finset V) (w : I → ℕ) (small : ∀ e ∈ S, (A e).card < 3) :
    ∃ W : V → V → ℕ, (∀ x, W x x = 0) ∧ (∀ x y, W x y = W y x) ∧
    ∀ a : V → Fin 3, 3 * (∑ x, ∑ y, if a x = a y then W x y else 0) ≤ ∑ x, ∑ y, W x y →
      (∑ b : V → Fin 3, ∑ i ∈ S, if Set.InjOn b (A i) then w i else 0) ≤
        Fintype.card (V → Fin 3) * (∑ i ∈ S, if Set.InjOn a (A i) then w i else 0) := by
  let edge (i : I) (x y : V) := if x ∈ A i ∧ y ∈ A i ∧ x ≠ y then w i else 0
  let W := fun x y => ∑ i ∈ S, edge i x y
  have hzero (x : V) : W x x = 0 := by simp [W,edge]
  have hsymm (x y : V) : W x y = W y x := by
    refine sum_congr rfl fun i hi => ?_
    simp only [edge, ne_comm (a := y) (b := x), and_left_comm]
  refine ⟨W, hzero, hsymm, ?_⟩
  let M := fun b : V → Fin 3 => ∑ x, ∑ y, if b x = b y then W x y else 0
  let score := fun b : V → Fin 3 => ∑ i ∈ S, if Set.InjOn b (A i) then w i else 0
  have account (b : V → Fin 3) : M b + 2 * score b = 2 * ∑ i ∈ S, w i := by
    have mono : M b = ∑ i ∈ S, ∑ x, ∑ y, if b x = b y then edge i x y else 0 := by
      rw [sum_comm (s := S)]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm (s := S)]
      refine sum_congr rfl fun y hy => ?_
      by_cases e : b x = b y <;> simp [e,W]
    rw [mono]
    unfold score
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i hi => edge_identity _ (small i hi) _ b
  intro a ha
  let N := Fintype.card (V → Fin 3)
  have total : (∑ b, M b) + 2 * (∑ b, score b) = N * (2 * ∑ i ∈ S, w i) := by
    rw [mul_sum,← sum_add_distrib]
    simp only [account,sum_const,card_univ,N,Nat.nsmul_eq_mul]
  have from_a : N * M a + 2 * (N * score a) = N * (2 * ∑ i ∈ S, w i) := by
    rw [← account a, mul_add, mul_left_comm N 2]
  have mono : N * M a ≤ ∑ b, M b := by
    have h : 3 * (N * M a) ≤ 3 * (∑ b, M b) := by
      rw [mul_left_comm 3 N]
      exact (Nat.mul_le_mul_left N ha).trans_eq (matrix_mean W hzero).symm
    omega
  change (∑ b, score b) ≤ N * score a
  omega

end JointCut

namespace JointCut

/-- Each positive-weight ordered pair has equal colors in exactly one of the
four colorings, so the four monochromatic weights sum to the total weight. -/
lemma nine_weight_sum {V : Type} [Fintype V] (W : V → V → ℕ) (f : V → Fin 9)
    (proper : ∀ x y, f x = f y → W x y = 0)
    (c : Fin 4 → Fin 9 → Fin 3)
    (orth : ∀ x y : Fin 9, x ≠ y → ∃! i, c i x = c i y) :
    (∑ i, ∑ x, ∑ y, if c i (f x) = c i (f y) then W x y else 0) =
      ∑ x, ∑ y, W x y := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases e : f x = f y
  · simp [proper x y e]
  have one : (univ.filter fun i => c i (f x) = c i (f y)).card = 1 := by
    rw [card_eq_one_iff_existsUnique]
    simpa using orth (f x) (f y) e
  rw [← sum_filter, sum_const, one, Nat.nsmul_eq_mul, one_mul]

/-- In every set of at least three indices some summand is at most one
third of the entire sum. -/
lemma nine_good_index (w : Fin 4 → ℕ) (total : ℕ) (mass : ∑ i, w i = total)
    (T : Finset (Fin 4)) (size : 3 ≤ T.card) : ∃ i ∈ T, 3 * w i ≤ total := by
  by_contra! bad
  have pos : 0 < T.card := by omega
  have strict : (∑ _i ∈ T, total) < ∑ i ∈ T, 3 * w i :=
    sum_lt_sum_of_nonempty (card_pos.mp pos) bad
  rw [sum_const, Nat.nsmul_eq_mul, ← mul_sum] at strict
  have sub : (∑ i ∈ T, w i) ≤ total :=
    (sum_le_sum_of_subset (f := w) (subset_univ T)).trans_eq mass
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left 3 sub).trans
    (Nat.mul_le_mul_right total size))) strict

/-- Label a coloring by whether the first graph meets its target. The
certificate gives at least three indices with the same label. At least one
of those indices meets the first target, so all of them do. One of the
same indices also meets the second target. -/
lemma nine_bridge {V : Type} [Fintype V] (W Z : V → V → ℕ) (f : V → Fin 9)
    (proper : ∀ x y, f x = f y → W x y = 0 ∧ Z x y = 0)
    (cert : ∀ g : (Fin 9 → Fin 3) → Bool, ∃ c : Fin 4 → Fin 9 → Fin 3,
      (∀ x y : Fin 9, x ≠ y → ∃! i, c i x = c i y) ∧
      ∃ b, 3 ≤ ((univ : Finset (Fin 4)).filter (fun i => g (c i) = b)).card) :
    ∃ a : V → Fin 3,
      3 * (∑ x, ∑ y, if a x = a y then W x y else 0) ≤ ∑ x, ∑ y, W x y ∧
      3 * (∑ x, ∑ y, if a x = a y then Z x y else 0) ≤ ∑ x, ∑ y, Z x y := by
  let score (M : V → V → ℕ) (u : Fin 9 → Fin 3) :=
    ∑ x, ∑ y, if u (f x) = u (f y) then M x y else 0
  let total (M : V → V → ℕ) := ∑ x, ∑ y, M x y
  let g := fun u : Fin 9 → Fin 3 => decide (3 * score W u ≤ total W)
  obtain ⟨c, orth, b, big⟩ := cert g
  let T := univ.filter fun i => g (c i) = b
  obtain ⟨i, hi, goodW⟩ := nine_good_index (fun i => score W (c i)) (total W)
    (nine_weight_sum W f (fun x y h => (proper x y h).1) c orth) T big
  obtain ⟨j, hj, goodZ⟩ := nine_good_index (fun j => score Z (c j)) (total Z)
    (nine_weight_sum Z f (fun x y h => (proper x y h).2) c orth) T big
  have same : g (c j) = g (c i) :=
    (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
  have good : g (c j) = true := same.trans (decide_eq_true goodW)
  exact ⟨fun x => c j (f x), of_decide_eq_true good, goodZ⟩

end JointCut

namespace JointCut

/-- Minimize the number of classes among maps collapsing only pairs of zero
weight in both matrices. Two classes with no positive edge between them could
be merged, so the resulting union graph is complete. -/
lemma contraction_partition {V : Type} [Fintype V] [DecidableEq V]
    (W Z : V → V → ℕ) (wzero : ∀ x, W x x = 0) (zzero : ∀ x, Z x x = 0)
    (wsym : ∀ x y, W x y = W y x) (zsym : ∀ x y, Z x y = Z y x) :
    ∃ (S : Finset V) (p : V → S),
      (∀ x y, p x = p y → W x y = 0 ∧ Z x y = 0) ∧
      ∀ a b : S, a ≠ b → ∃ x y, p x = a ∧ p y = b ∧ (0 < W x y ∨ 0 < Z x y) := by
  let maps := (univ : Finset (V → V)).filter fun f =>
    ∀ x y, f x = f y → W x y = 0 ∧ Z x y = 0
  have has : maps.Nonempty := by
    refine ⟨id, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro x y e
    change x = y at e
    subst y
    exact ⟨wzero x, zzero x⟩
  obtain ⟨f, hf, minimal⟩ := exists_min_image maps (fun g => (univ.image g).card) has
  have proper : ∀ x y, f x = f y → W x y = 0 ∧ Z x y = 0 := (mem_filter.mp hf).2
  let S := univ.image f
  let p : V → S := fun x => ⟨f x, mem_image_of_mem f (mem_univ x)⟩
  refine ⟨S, p, fun x y h => proper x y (congrArg Subtype.val h), ?_⟩
  intro a b ne
  have ab : a.val ≠ b.val := fun h => ne (Subtype.ext h)
  by_contra none
  have cross (x y) (hx : f x = a.val) (hy : f y = b.val) :
      W x y = 0 ∧ Z x y = 0 := by
    have no : ¬ (0 < W x y ∨ 0 < Z x y) :=
      fun h => none ⟨x, y, Subtype.ext hx, Subtype.ext hy, h⟩
    omega
  let g : V → V := fun x => if f x = a.val then b.val else f x
  have valid : g ∈ maps := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x y e
    by_cases hx : f x = a.val <;> by_cases hy : f y = a.val
    · exact proper x y (hx.trans hy.symm)
    · have ey : f y = b.val := by simpa [g, hx, hy] using e.symm
      exact cross x y hx ey
    · have ex : f x = b.val := by simpa [g, hx, hy] using e
      rw [wsym x y, zsym x y]
      exact cross y x hy ex
    · exact proper x y (by simpa [g, hx, hy] using e)
  have sub : univ.image g ⊆ S.erase a.val := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    by_cases hx : f x = a.val
    · simp only [g, if_pos hx]
      exact mem_erase.mpr ⟨ab.symm, b.property⟩
    · simp only [g, if_neg hx]
      exact mem_erase.mpr ⟨hx, (p x).property⟩
  exact (not_lt_of_ge (minimal g valid))
    ((card_le_card sub).trans_lt (card_erase_lt_of_mem a.property))

/-- Summing the matrix of weights between fibers counts each ordered pair once. -/
lemma contraction_sum {V U : Type} [Fintype V] [Fintype U] [DecidableEq U]
    (p : V → U) (W : V → V → ℕ) :
    (∑ i, ∑ j, ∑ x ∈ univ.filter (fun x => p x = i),
      ∑ y ∈ univ.filter (fun y => p y = j), W x y) = ∑ x, ∑ y, W x y := by
  rw [← sum_fiberwise univ p (fun x => ∑ y, W x y)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact sum_fiberwise univ p (W x)

/-- Aggregation preserves zero diagonal, symmetry and both weight sums.
Each original entry is bounded by the corresponding aggregated entry. -/
lemma contraction_weight {V U : Type} [Fintype V] [Fintype U] [DecidableEq U]
    (p : V → U) (W : V → V → ℕ) (proper : ∀ x y, p x = p y → W x y = 0)
    (sym : ∀ x y, W x y = W y x) :
    let A (i j : U) := ∑ x ∈ univ.filter (fun x => p x = i),
      ∑ y ∈ univ.filter (fun y => p y = j), W x y
    (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧
    (∀ x y, W x y ≤ A (p x) (p y)) ∧
    ∀ a : U → Fin 3,
      3 * (∑ i, ∑ j, if a i = a j then A i j else 0) ≤ ∑ i, ∑ j, A i j →
      3 * (∑ x, ∑ y, if a (p x) = a (p y) then W x y else 0) ≤ ∑ x, ∑ y, W x y := by
  intro A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    exact proper x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · intro i j
    unfold A
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sym x y
  · intro x y
    calc
      W x y ≤ ∑ z ∈ univ.filter (fun z => p z = p y), W x z :=
        single_le_sum (f := W x) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ y, rfl⟩)
      _ ≤ A (p x) (p y) := by
        unfold A
        exact single_le_sum (s := univ.filter fun u => p u = p x)
          (f := fun u => ∑ z ∈ univ.filter (fun z => p z = p y), W u z)
          (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ x, rfl⟩)
  · intro a good
    have total : (∑ i, ∑ j, A i j) = ∑ x, ∑ y, W x y := contraction_sum p W
    have mono : (∑ i, ∑ j, if a i = a j then A i j else 0) =
        ∑ x, ∑ y, if a (p x) = a (p y) then W x y else 0 := by
      refine Eq.trans ?_ (contraction_sum p (fun x y =>
        if a (p x) = a (p y) then W x y else 0))
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      calc
        _ = ∑ x ∈ univ.filter (fun x => p x = i),
            ∑ y ∈ univ.filter (fun y => p y = j), if a i = a j then W x y else 0 := by
          by_cases e : a i = a j <;> simp [A, e]
        _ = _ := by
          apply sum_congr rfl
          intro x hx
          apply sum_congr rfl
          intro y hy
          rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2]
    rw [mono, total] at good
    exact good

/-- It suffices to prove the simultaneous cut bound for symmetric weighted
graphs whose positive edges together cover every pair of distinct vertices. -/
lemma contraction
    (complete : ∀ (U : Type) [Fintype U] [DecidableEq U] (A B : U → U → ℕ),
      (∀ x, A x x = 0) → (∀ x, B x x = 0) →
      (∀ x y, A x y = A y x) → (∀ x y, B x y = B y x) →
      (∀ x y, x ≠ y → 0 < A x y ∨ 0 < B x y) →
      ∃ a : U → Fin 3,
        3 * (∑ x, ∑ y, if a x = a y then A x y else 0) ≤ ∑ x, ∑ y, A x y ∧
        3 * (∑ x, ∑ y, if a x = a y then B x y else 0) ≤ ∑ x, ∑ y, B x y)
    {V : Type} [Fintype V] [DecidableEq V] (W Z : V → V → ℕ)
    (wzero : ∀ x, W x x = 0) (zzero : ∀ x, Z x x = 0)
    (wsym : ∀ x y, W x y = W y x) (zsym : ∀ x y, Z x y = Z y x) :
    ∃ a : V → Fin 3,
      3 * (∑ x, ∑ y, if a x = a y then W x y else 0) ≤ ∑ x, ∑ y, W x y ∧
      3 * (∑ x, ∑ y, if a x = a y then Z x y else 0) ≤ ∑ x, ∑ y, Z x y := by
  obtain ⟨S, p, proper, reach⟩ := contraction_partition W Z wzero zzero wsym zsym
  let agg (M : V → V → ℕ) (i j : S) :=
    ∑ x ∈ univ.filter (fun x => p x = i), ∑ y ∈ univ.filter (fun y => p y = j), M x y
  obtain ⟨a0, asy, aw, pullW⟩ :=
    contraction_weight p W (fun x y h => (proper x y h).1) wsym
  obtain ⟨b0, bsy, bz, pullZ⟩ :=
    contraction_weight p Z (fun x y h => (proper x y h).2) zsym
  have cover (i j : S) (ne : i ≠ j) : 0 < agg W i j ∨ 0 < agg Z i j := by
    obtain ⟨x, y, rfl, rfl, pos⟩ := reach i j ne
    rcases pos with h | h
    · exact Or.inl (lt_of_lt_of_le h (aw x y))
    · exact Or.inr (lt_of_lt_of_le h (bz x y))
  obtain ⟨a, ha, hb⟩ := complete S (agg W) (agg Z) a0 b0 asy bsy cover
  exact ⟨fun x => a (p x), pullW a ha, pullZ a hb⟩

end JointCut

theorem main : H1 → H2 → OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1.H1 := by
  intro cert dense V I _ _ H K A w hH hK
  obtain ⟨W, wzero, wsym, wscore⟩ := JointCut.to_matrix H A w hH
  obtain ⟨Z, zzero, zsym, zscore⟩ := JointCut.to_matrix K A w hK
  suffices h : ∃ a : V → Fin 3,
      3 * (∑ x, ∑ y, if a x = a y then W x y else 0) ≤ ∑ x, ∑ y, W x y ∧
      3 * (∑ x, ∑ y, if a x = a y then Z x y else 0) ≤ ∑ x, ∑ y, Z x y by
    obtain ⟨a, hw, hz⟩ := h
    exact ⟨a, wscore a hw, zscore a hz⟩
  refine JointCut.contraction ?_ W Z wzero zzero wsym zsym
  intro U _ _ X Y xzero yzero xsym ysym cover
  by_cases big : 10 ≤ Fintype.card U
  · exact dense U big X Y xzero yzero xsym ysym cover
  obtain ⟨f⟩ : Nonempty (U ↪ Fin 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  apply JointCut.nine_bridge X Y f _ cert
  intro x y h
  rw [f.injective h]
  exact ⟨xzero y, yzero y⟩

end OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1
