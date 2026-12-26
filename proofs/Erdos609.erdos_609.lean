import FormalConjectures.ErdosProblems.«609»
import Mathlib

/-!
# A rectangle estimate for the short odd cycle problem

Let N = 2^n + 1 and k = 1 + floor(sqrt N). For each of n layers take
k binary rectangles together with k optional row indices per column.
Symmetrize their union and clear the diagonal. Count the levels m < N
at which some such collection covers all off-diagonal positions while
the diagonals of all odd powers up to m vanish in every layer.

The result A satisfies A ≤ f(n) ≤ 3A. The layer description uses
O(N^(3/2) log N) bits. No edge colouring is enumerated. The compression
step removes a neighbourhood of size at least k at a time. Replacing such
a group of rows by the union of their columns introduces only entries
realized by three-step walks. The odd parity is essential for the bound.
-/

open Finset SimpleGraph Filter

namespace OddRectangles

variable {V : Type}

-- The shortest odd closed walk lemmas below are from Balllvin, with the
-- extraction conclusion strengthened to retain the length inequality.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/reductions/opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1.lean#L938-L1026 (via LTS Wiki)

/-- Subwalk of `p` from index `i` to index `j` (`i ≤ j ≤ p.length`), of length `j - i`. -/
private def subwalk {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  ((p.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_cancel' hij])

private lemma subwalk_length {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) :
    (subwalk p i j hij).length = j - i := by
  simp [subwalk]
  omega

private lemma min_odd_walk_getVert_inj {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hodd : Odd w.length)
    (hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → w.length ≤ q.length)
    {i j : ℕ} (hi : i < j) (hj : j < w.length) :
    w.getVert i ≠ w.getVert j := by
  intro heq
  let q1 : G.Walk (w.getVert i) (w.getVert i) := (subwalk w i j (le_of_lt hi)).copy rfl heq.symm
  have hq1_len : q1.length = j - i := by
    simp [q1, subwalk_length w (le_of_lt hi) (le_of_lt hj)]
  let q2 : G.Walk u u := (w.take i).append ((w.drop j).copy heq.symm rfl)
  have hq2_len : q2.length = i + (w.length - j) := by
    simp [q2]
    omega
  have hsum : q1.length + q2.length = w.length := by omega
  have hq1_lt : q1.length < w.length := by omega
  have hq2_lt : q2.length < w.length := by omega
  rcases Nat.even_or_odd q1.length with h1 | h1
  · have h2 : Odd q2.length := by
      rcases hodd with ⟨k, hk⟩
      rcases h1 with ⟨a, ha⟩
      exact ⟨k - a, by omega⟩
    exact absurd (hmin u q2 h2) (not_le.mpr hq2_lt)
  · exact absurd (hmin (w.getVert i) q1 h1) (not_le.mpr hq1_lt)

private lemma min_odd_walk_isCycle {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hodd : Odd w.length)
    (hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → w.length ≤ q.length) :
    w.IsCycle := by
  have hlen3 : 3 ≤ w.length := by
    rcases hodd with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · exfalso
      have hlen1 : w.length = 1 := by omega
      have hadj : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
      rw [Walk.getVert_zero, ← hlen1, Walk.getVert_length] at hadj
      exact G.ne_of_adj hadj rfl
    · omega
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, hlen3⟩
  cases w with
  | nil => simp at hlen3
  | cons h p =>
    simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy]
    rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    ext
    dsimp only
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (Ne.symm hne) (by omega)
    simp only [Walk.length_support] at ha hb
    have hpa : p.support[a] = (Walk.cons h p).getVert (a + 1) := by
      rw [Walk.getVert_cons_succ, Walk.support_getElem_eq_getVert]
    have hpb : p.support[b] = (Walk.cons h p).getVert (b + 1) := by
      rw [Walk.getVert_cons_succ, Walk.support_getElem_eq_getVert]
    have heq : (Walk.cons h p).getVert (a + 1) = (Walk.cons h p).getVert (b + 1) := by
      rw [← hpa, ← hpb]; exact hab
    have hlen_cons : (Walk.cons h p).length = p.length + 1 := rfl
    by_cases hblen : b = p.length
    · have h0 : (Walk.cons h p).getVert 0 = (Walk.cons h p).getVert (a + 1) := by
        rw [Walk.getVert_zero, heq, hblen, ← hlen_cons, Walk.getVert_length]
      exact min_odd_walk_getVert_inj (Walk.cons h p) hodd hmin
        (by omega : 0 < a + 1) (by omega : a + 1 < (Walk.cons h p).length) h0
    · exact min_odd_walk_getVert_inj (Walk.cons h p) hodd hmin
        (by omega : a + 1 < b + 1) (by omega : b + 1 < (Walk.cons h p).length) heq

private lemma exists_odd_cycle_of_odd_walk {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hodd : Odd w.length) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ (x : V) (q : G.Walk x x), q.length = n ∧ Odd q.length
  have hex : ∃ n, P n := ⟨w.length, u, w, rfl, hodd⟩
  obtain ⟨v, c, hclen, hcodd⟩ := Nat.find_spec hex
  have hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → c.length ≤ q.length := by
    intro x q hq
    rw [hclen]
    exact Nat.find_min' hex ⟨x, q, rfl, hq⟩
  exact ⟨v, c, min_odd_walk_isCycle c hcodd hmin, hcodd, hmin u w hodd⟩

lemma short_cycle [Fintype V] {G : SimpleGraph V} {x : V} (w : G.Walk x x)
    (h : Odd w.length) :
    ∃ l ∈ G.oddCycleLengths, l ≤ w.length ∧ l ≤ Fintype.card V := by
  obtain ⟨v, c, hc, ho, hl⟩ := exists_odd_cycle_of_odd_walk w h
  refine ⟨c.length, ⟨⟨v, c, hc, rfl⟩, ho⟩, hl, ?_⟩
  have hh := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).1.length_lt
  rw [Walk.length_tail] at hh
  omega

abbrev Vert (n : ℕ) := Fin (2 ^ n + 1)
abbrev Paint (n : ℕ) := Sym2 (Vert n) → Fin n

lemma mono_adj {n : ℕ} (c : Paint n) (i : Fin n) (x y : Vert n) :
    (Erdos609.monochromaticGraph c i).Adj x y ↔ x ≠ y ∧ c s(x, y) = i := by
  rw [Erdos609.monochromaticGraph, fromRel_adj, (Sym2.eq_swap : s(y, x) = s(x, y))]
  simp

/-- Bipartite layers give different binary labels to any pair of vertices. -/
theorem universal (n : ℕ) (c : Paint n) :
    Erdos609.MonochromaticHasOddCycleLe n (2 ^ n + 1) c := by
  classical
  by_contra h
  have hc (i : Fin n) : (Erdos609.monochromaticGraph c i).Colorable 2 := by
    rw [two_colorable_iff_forall_loop_even]
    intro x w
    by_contra he
    obtain ⟨l, hl, _, hN⟩ := short_cycle w (Nat.not_even_iff_odd.mp he)
    exact h ⟨i, l, hl, by simpa [Vert] using hN⟩
  let b (i : Fin n) : (Erdos609.monochromaticGraph c i).Coloring (Fin 2) :=
    Classical.choice (hc i)
  let label := fun x : Vert n => fun i : Fin n => b i x
  have inj : Function.Injective label := by
    intro x y hxy
    by_contra ne
    let i := c s(x, y)
    exact (b i).valid ((mono_adj c i x y).mpr ⟨ne, rfl⟩) (congrFun hxy i)
  have := Fintype.card_le_of_injective label inj
  simp [Vert] at this

lemma bound (n : ℕ) : Erdos609.f n ≤ 2 ^ n + 1 := by
  apply Nat.sInf_le
  exact universal n

lemma avoiding_iff {n m : ℕ} :
    (∃ c : Paint n, ¬ Erdos609.MonochromaticHasOddCycleLe n m c) ↔ m < Erdos609.f n := by
  let S := {u | ∀ c : Paint n, Erdos609.MonochromaticHasOddCycleLe n u c}
  have hb : S.Nonempty := ⟨2 ^ n + 1, universal n⟩
  constructor
  · rintro ⟨c, hc⟩
    by_contra! he
    obtain ⟨i, l, hl, hlt⟩ := Nat.sInf_mem hb c
    exact hc ⟨i, l, hl, hlt.trans he⟩
  · intro h
    by_contra! he
    exact h.not_ge (Nat.sInf_le (s := S) he)

abbrev Box (V : Type) := (V → Bool) × (V → Bool)
abbrev Packet (V : Type) (r k : ℕ) := (Fin r → Box V) × (V → Fin k → Option V)

variable {r k : ℕ}

def marks (q : Packet V r k) (x y : V) : Prop :=
  (∃ i, (q.1 i).1 x = true ∧ (q.1 i).2 y = true) ∨ ∃ j, q.2 y j = some x

instance [DecidableEq V] (q : Packet V r k) (x y : V) : Decidable (marks q x y) := by
  unfold marks
  infer_instance

abbrev layer (q : Packet V r k) : SimpleGraph V := SimpleGraph.fromRel (marks q)

lemma lists (S : Finset V) (hk : S.card ≤ k) :
    ∃ a : Fin k → Option V, ∀ x, (∃ i, a i = some x) ↔ x ∈ S := by
  let a (i : Fin k) : Option V :=
    if h : i.val < S.card then some (S.equivFin.symm ⟨i.val, h⟩).val else none
  refine ⟨a, fun x => ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    unfold a at hi
    split at hi
    next h =>
      rw [← Option.some.inj hi]
      exact Subtype.property _
    · contradiction
  · intro hx
    let i := S.equivFin ⟨x, hx⟩
    refine ⟨⟨i.val, i.isLt.trans_le hk⟩, ?_⟩
    simp [a, i]

lemma sparse (G : SimpleGraph V) (S : Finset V) (r k : ℕ) [DecidableRel G.Adj]
    (h : ∀ y, (S.filter fun x => G.Adj x y).card ≤ k) :
    ∃ q : Packet V r k, ∀ x y, marks q x y ↔ x ∈ S ∧ G.Adj x y := by
  choose a ha using fun y => lists _ (h y)
  refine ⟨(fun _ => (fun _ => false, fun _ => false), a), fun x y => ?_⟩
  simp [marks, ha]

def expand (G : SimpleGraph V) (T : Finset V) [DecidableRel G.Adj] [DecidableEq V]
    (q : Packet V r k) : Packet V (r + 1) k :=
  (Fin.cons ((fun x => decide (x ∈ T)), fun y => decide (∃ z ∈ T, G.Adj z y)) q.1, q.2)

lemma expand_iff [DecidableEq V] (G : SimpleGraph V) (T : Finset V) [DecidableRel G.Adj]
    (q : Packet V r k) (x y : V) :
    marks (expand G T q) x y ↔ (x ∈ T ∧ ∃ z ∈ T, G.Adj z y) ∨ marks q x y := by
  simp [marks, expand, Fin.exists_fin_succ, or_assoc]

/-- Compress the rows in S. Each dense step removes at least k rows and
uses one box. The remaining columns are listed directly. -/
lemma pack [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (r k : ℕ)
    (hs : S.card ≤ r * k) :
    ∃ q : Packet V r k, (∀ x ∈ S, ∀ y, G.Adj x y → marks q x y) ∧
      (∀ x y, marks q x y → ∃ w : G.Walk x y, Odd w.length ∧ w.length ≤ 3) := by
  classical
  induction r using Nat.strong_induction_on generalizing S with
  | h r ih =>
    by_cases h : ∀ y, (S.filter fun x => G.Adj x y).card ≤ k
    · obtain ⟨q, hq⟩ := sparse G S r k h
      refine ⟨q, fun x hx y ha => (hq x y).mpr ⟨hx, ha⟩, fun x y he => ?_⟩
      exact ⟨Walk.cons ((hq x y).mp he).2 Walk.nil, ⟨0, rfl⟩, by simp⟩
    push Not at h
    obtain ⟨v, hv⟩ := h
    let T := S.filter fun x => G.Adj x v
    have ht : T ⊆ S := filter_subset _ _
    have hc := card_sdiff_add_card_eq_card ht
    have hl : k < T.card := hv
    cases r with
    | zero => rw [zero_mul] at hs; omega
    | succ r =>
      rw [Nat.succ_mul] at hs
      obtain ⟨q, hq, he⟩ := ih r (Nat.lt_succ_self _) (S \ T) (by omega)
      refine ⟨expand G T q, ?_, ?_⟩
      · intro x hx y ha
        rw [expand_iff]
        by_cases hxT : x ∈ T
        · exact Or.inl ⟨hxT, x, hxT, ha⟩
        · exact Or.inr (hq x (mem_sdiff.mpr ⟨hx, hxT⟩) y ha)
      · intro x y hx
        rcases (expand_iff G T q x y).mp hx with ⟨hxt, z, hzt, hzy⟩ | hxy
        · have hxv : G.Adj x v := (mem_filter.mp hxt).2
          have hzv : G.Adj z v := (mem_filter.mp hzt).2
          exact ⟨Walk.cons hxv (Walk.cons hzv.symm (Walk.cons hzy Walk.nil)),
            ⟨1, rfl⟩, by simp⟩
        · exact he x y hxy

def width (N : ℕ) := Nat.sqrt N + 1

lemma compress [Fintype V] (G : SimpleGraph V) :
    ∃ q : Packet V (width (Fintype.card V)) (width (Fintype.card V)),
      G ≤ layer q ∧ ∀ x y, (layer q).Adj x y →
        ∃ w : G.Walk x y, Odd w.length ∧ w.length ≤ 3 := by
  classical
  obtain ⟨q, hq, he⟩ := pack G univ (width (Fintype.card V)) (width (Fintype.card V))
    (by rw [card_univ]; exact (Nat.lt_succ_sqrt _).le)
  refine ⟨q, ?_, ?_⟩
  · intro x y ha
    exact (fromRel_adj _ _ _).mpr ⟨ha.ne, Or.inl (hq x (mem_univ _) y ha)⟩
  · intro x y ha
    rcases ((fromRel_adj _ _ _).mp ha).2 with h | h
    · exact he _ _ h
    obtain ⟨w, ho, hl⟩ := he _ _ h
    exact ⟨w.reverse, by simpa, by simpa⟩

lemma lift_walk {G H : SimpleGraph V}
    (h : ∀ x y, H.Adj x y → ∃ w : G.Walk x y, Odd w.length ∧ w.length ≤ 3)
    {x y : V} (p : H.Walk x y) :
    ∃ q : G.Walk x y, q.length % 2 = p.length % 2 ∧ q.length ≤ 3 * p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl, by simp⟩
  | cons ha p ih =>
    obtain ⟨q, hp, hl⟩ := ih
    obtain ⟨w, hw, hw'⟩ := h _ _ ha
    rw [Nat.odd_iff] at hw
    refine ⟨w.append q, ?_⟩
    rw [Walk.length_append, Walk.length_cons]
    omega

section Matrices

variable [Fintype V] [DecidableEq V]

def passes {n : ℕ} (Q : Fin n → Packet V r k) (m : ℕ) : Prop :=
  (∀ x y, x ≠ y → ∃ i, (layer (Q i)).Adj x y) ∧
  (∀ i, ∀ j ∈ range (m + 1), j % 2 = 1 → ∀ x,
    ((layer (Q i)).adjMatrix ℕ ^ j) x x = 0)

instance {n : ℕ} (Q : Fin n → Packet V r k) (m : ℕ) : Decidable (passes Q m) := by
  unfold passes
  infer_instance

lemma diagonal_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (j : ℕ) :
    (G.adjMatrix ℕ ^ j) x x = 0 ↔ ∀ w : G.Walk x x, w.length ≠ j := by
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, Fintype.card_eq_zero_iff]
  constructor
  · exact fun h w hw => h.false ⟨w, hw⟩
  · exact fun h => ⟨fun w => h w.val w.property⟩

end Matrices

abbrev ArrayFamily (n : ℕ) := Fin n → Packet (Vert n)
  (width (Fintype.card (Vert n))) (width (Fintype.card (Vert n)))

/-- Compress an avoiding colouring. A diagonal contribution would lift to
an odd closed walk of at most three times the length and hence a short cycle. -/
lemma encode {n m : ℕ} (h : 3 * m < Erdos609.f n) :
    ∃ Q : ArrayFamily n, passes Q m := by
  obtain ⟨c, hc⟩ := avoiding_iff.mpr h
  choose Q hsub hwalk using fun i => compress (Erdos609.monochromaticGraph c i)
  refine ⟨Q, fun x y hne => ?_, fun i j hj hj' x => ?_⟩
  · exact ⟨c s(x, y), hsub _ ((mono_adj c _ _ _).mpr ⟨hne, rfl⟩)⟩
  rw [diagonal_zero_iff]
  intro w hw
  obtain ⟨p, hp, hl⟩ := lift_walk (hwalk i) w
  rw [hw] at hp hl
  obtain ⟨l, hl', hlp, _⟩ := short_cycle p (Nat.odd_iff.mpr (hp.trans hj'))
  exact hc ⟨i, l, hl', hlp.trans (hl.trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ
    (mem_range.mp hj))))⟩

/-- Overlapping layers are allowed. Resolve ties on unordered pairs. -/
lemma decode {n m : ℕ} (hn : 0 < n) (Q : ArrayFamily n) (h : passes Q m) :
    m < Erdos609.f n := by
  classical
  have hex (e : Sym2 (Vert n)) :
      ∃ i : Fin n, e.IsDiag ∨ e ∈ (layer (Q i)).edgeSet := by
    induction e using Sym2.ind with
    | h x y =>
      by_cases he : x = y
      · exact ⟨⟨0, hn⟩, Or.inl (by simp [he])⟩
      · obtain ⟨i, hi⟩ := h.1 x y he
        exact ⟨i, Or.inr hi⟩
  choose c hc using hex
  have hsub (i : Fin n) : Erdos609.monochromaticGraph c i ≤ layer (Q i) := by
    intro x y ha
    obtain ⟨hne, rfl⟩ := (mono_adj c i x y).mp ha
    exact (hc s(x, y)).resolve_left (by simpa)
  apply avoiding_iff.mp
  refine ⟨c, ?_⟩
  rintro ⟨i, l, ⟨⟨x, w, _, hw⟩, hl⟩, hm⟩
  have hz := h.2 i l (mem_range.mpr (Nat.lt_succ_of_le hm)) (Nat.odd_iff.mp hl) x
  exact (diagonal_zero_iff _ _ _).mp hz (w.mapLe (hsub i)) (by rw [Walk.length_mapLe, hw])

def score (n : ℕ) : ℕ :=
  ((range (2 ^ n + 1)).filter fun m =>
    0 < (univ.filter fun Q : ArrayFamily n => passes Q m).card).card

theorem estimate (n : ℕ) (hn : 0 < n) :
    score n ≤ Erdos609.f n ∧ Erdos609.f n ≤ 3 * score n := by
  constructor
  · calc
      _ ≤ (range (Erdos609.f n)).card := by
        apply card_le_card
        intro m hm
        obtain ⟨Q, hQ⟩ := card_pos.mp (mem_filter.mp hm).2
        exact mem_range.mpr (decode hn Q (mem_filter.mp hQ).2)
      _ = _ := card_range _
  · by_contra! h
    have hle : (range (score n + 1)).card ≤ score n := by
      apply card_le_card
      intro m hm
      have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
      have hm3 : 3 * m < Erdos609.f n := (Nat.mul_le_mul_left _ hm').trans_lt h
      obtain ⟨Q, hQ⟩ := encode hm3
      exact mem_filter.mpr ⟨mem_range.mpr (by have := bound n; omega),
        card_pos.mpr ⟨Q, mem_filter.mpr ⟨mem_univ _, hQ⟩⟩⟩
    rw [card_range] at hle
    omega

/-- Bit budget for all layers at a single level. -/
def bits (n : ℕ) :=
  let N := 2 ^ n + 1
  N * ((n + 4) * n * width N)

lemma array_count (n : ℕ) :
    Fintype.card (ArrayFamily n) ≤ 2 ^ bits n := by
  let N := 2 ^ n + 1
  let k := width N
  have hle : N + 1 ≤ 2 ^ (n + 2) := by
    have h : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    unfold N
    rw [pow_add]
    omega
  simp only [ArrayFamily, Packet, Box, Vert, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  calc
    ((2 ^ N * 2 ^ N) ^ k * ((N + 1) ^ k) ^ N) ^ n
      ≤ ((2 ^ N * 2 ^ N) ^ k * ((2 ^ (n + 2)) ^ k) ^ N) ^ n :=
        Nat.pow_le_pow_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hle _) _)) _
    _ = 2 ^ (N * ((n + 4) * n * k)) := by
      rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      ring

lemma budget_sq (n : ℕ) (hn : 1 ≤ n) :
    bits n ^ 2 ≤ 100 * n ^ 4 * (2 ^ n + 1) ^ 3 := by
  let N := 2 ^ n + 1
  have hk : width N ^ 2 ≤ 4 * N := by
    have hN : 1 ≤ N := Nat.succ_pos _
    have hs : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr hN
    unfold width
    nlinarith [Nat.sqrt_le' N]
  have h4 : (n + 4) ^ 2 ≤ (5 * n) ^ 2 := Nat.pow_le_pow_left (by omega) _
  calc
    bits n ^ 2 = N ^ 2 * ((n + 4) ^ 2 * n ^ 2 * width N ^ 2) := by
      change (N * ((n + 4) * n * width N)) ^ 2 = _
      ring
    _ ≤ N ^ 2 * ((5 * n) ^ 2 * n ^ 2 * (4 * N)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) hk)
    _ = 100 * n ^ 4 * N ^ 3 := by ring

/-- The family count is subexponential in the number of matrix positions. -/
theorem small_budget :
    (fun n : ℕ => (bits n : ℝ)) =o[atTop] (fun n : ℕ => ((2 : ℝ) ^ n + 1) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4
    (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop 1, h.bound (show 0 < c ^ 2 / 100 by positivity)]
    with n hn hb
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb ⊢
  have h1 : 100 * (n : ℝ) ^ 4 ≤ c ^ 2 * (2 ^ n + 1) := by nlinarith [sq_nonneg c]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (bits n : ℝ) ^ 2 ≤ 100 * (n : ℝ) ^ 4 * ((2 : ℝ) ^ n + 1) ^ 3 := by
      exact_mod_cast budget_sq n hn
    _ ≤ c ^ 2 * (2 ^ n + 1) * (2 ^ n + 1) ^ 3 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (c * (2 ^ n + 1) ^ 2) ^ 2 := by ring

end OddRectangles

def OMA.answer (n : ℕ) : ℝ := OddRectangles.score n

theorem OMA.solution : Erdos609.erdos_609.answer = OMA.answer →
    type_of% @Erdos609.erdos_609 := by
  intro h
  rw [h]
  constructor
  · apply Asymptotics.IsBigO.of_bound 3
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [OMA.answer, Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (OddRectangles.estimate n hn).2
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [OMA.answer, Real.norm_eq_abs, Nat.abs_cast, one_mul]
    exact_mod_cast (OddRectangles.estimate n hn).1
