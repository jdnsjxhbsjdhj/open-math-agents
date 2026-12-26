import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R2

/-!
# The 13-vertex pair-graph classification

`H2` of `Erdos19.erdos_19.R1.H1.R1.H1.R2`. A graph `S` on `Fin 13` with at most 11 edges,
at least three vertices of degree at least 4, the pair-degree condition on every edge and the
parity condition inherited from `P` is isomorphic to one of the 11 listed graphs.

Proof. Let `T` be the vertices of degree at least 4 (`3 ≤ |T| = h ≤ 5` by the handshake lemma).
No edge joins two vertices outside `T`. Order `T` increasingly and the other vertices by the bit
mask of their `T`-neighbours. This gives a code `(tt, ls)`: the `T`-rows and the sorted low masks.
`checkH h` (one `decide +kernel` per `h`) enumerates every such code, prunes a `T`-row whose vertex
misses degree 4 (degree 6 next to a degree-one vertex), checks the edge-count and parity
conditions, and finds each surviving code in `table` with a verified relabelling onto a listed
graph. The relabelling gives the edge bijection and the injective vertex map.
-/

namespace E19PG13

def pop (h x : ℕ) : ℕ := (List.range h).countP (fun i => x.testBit i)

/-- Adjacency inside the high part: row `j` holds the bits of the neighbours `i < j`. -/
def adjT (tt : List ℕ) (i j : ℕ) : Bool :=
  if i < j then (tt.getD j 0).testBit i
  else if j < i then (tt.getD i 0).testBit j
  else false

/-- Adjacency of the code `(tt, ls)`: positions `< h` are high, the rest are low. -/
def adjC (h : ℕ) (tt ls : List ℕ) (i j : ℕ) : Bool :=
  if i < h then (if j < h then adjT tt i j else (ls.getD (j - h) 0).testBit i)
  else (if j < h then (ls.getD (i - h) 0).testBit j else false)

def ttdeg (h : ℕ) (tt : List ℕ) (p : ℕ) : ℕ := (List.range h).countP (adjT tt p)

def cnt (ls : List ℕ) (p : ℕ) : ℕ := ls.countP (fun v => v.testBit p)

def fdeg (h : ℕ) (tt ls : List ℕ) (p : ℕ) : ℕ :=
  if p < h then ttdeg h tt p + cnt ls p else pop h (ls.getD (p - h) 0)

def dsum (h : ℕ) (tt ls : List ℕ) : ℕ := ((List.range 13).map (fdeg h tt ls)).sum

def allEven (h : ℕ) (tt ls : List ℕ) : Bool :=
  (List.range 13).all (fun p => fdeg h tt ls p % 2 == 0)

def pairOdd (h : ℕ) (tt ls : List ℕ) : Bool :=
  (List.range 13).any (fun p => (List.range 13).any (fun q =>
    decide (p < q) && fdeg h tt ls p % 2 == 1 && fdeg h tt ls q % 2 == 1 && !adjC h tt ls p q &&
    (List.range 13).all (fun r => fdeg h tt ls r % 2 == 0 || r == p || r == q)))

def okF (h : ℕ) (tt ls : List ℕ) : Bool :=
  decide (dsum h tt ls ≤ 22) && (decide (dsum h tt ls ≠ 22) || allEven h tt ls) &&
  (decide (dsum h tt ls ≠ 20) || allEven h tt ls || pairOdd h tt ls)

/-- Degree a high position needs: 6 when a degree-one low vertex hangs on it. -/
def need (h : ℕ) (ls : List ℕ) (j : ℕ) : ℕ :=
  if ls.any (fun v => pop h v == 1 && v.testBit j) then 6 else 4

def tailsAll (k : List (ℕ × ℕ) → Bool) : List (ℕ × ℕ) → Bool
  | [] => true
  | c :: cs => k (c :: cs) && tailsAll k cs

/-- `gl n cs b f`: `f` on every nondecreasing list of `n` first components of `cs`
whose second components sum to at most `b`. -/
def gl : ℕ → List (ℕ × ℕ) → ℕ → (List ℕ → Bool) → Bool
  | 0, _, _, f => f []
  | n + 1, cs, b, f => tailsAll (fun s => match s with
      | [] => true
      | c :: _ => !decide (c.2 ≤ b) || gl n s (b - c.2) (fun l => f (c.1 :: l))) cs

/-- `g2 h ls f j s`: choose the high rows `j-1, ..., 0` in front of `s`, pruning a row whose
vertex misses its degree. -/
def g2 (h : ℕ) (ls : List ℕ) (f : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, s => f s
  | j + 1, s => (List.range (2 ^ j)).all (fun x =>
      !decide (need h ls j ≤ ttdeg h (List.replicate j 0 ++ x :: s) j + cnt ls j) ||
        g2 h ls f j (x :: s))

def cands (h : ℕ) : List (ℕ × ℕ) :=
  ((List.range (2 ^ h)).filter (fun v => decide (pop h v ≤ 3))).map (fun v => (v, pop h v))

def classes : List (List (ℕ × ℕ)) := [
  [(0,1),(0,3),(0,4),(0,5),(1,3),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,3),(1,5),(1,6),(2,4),(2,5),(2,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(2,5),(2,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(2,6),(3,5),(3,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,6),(3,5),(3,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,5),(3,5)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,5),(4,5)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]]

def edgeE (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))

def verify (h : ℕ) (tt ls : List ℕ) (k : ℕ) (τ : List ℕ) : Bool :=
  τ.length == 13 && decide τ.Nodup && τ.all (fun x => decide (x < 13)) &&
  (List.range 13).all (fun p => (List.range 13).all (fun q =>
    adjC h tt ls p q == edgeE (classes.getD k []) (τ.getD p 0) (τ.getD q 0)))

def table : List (ℕ × List ℕ × List ℕ × ℕ × List ℕ) := [
  (3, [0, 0, 1], [0, 0, 0, 0, 0, 3, 3, 5, 6, 6], 0, [0, 2, 1, 8, 9, 10, 11, 12, 4, 5, 3, 6, 7]),
  (3, [0, 0, 2], [0, 0, 0, 0, 0, 3, 3, 5, 5, 6], 0, [2, 0, 1, 8, 9, 10, 11, 12, 4, 5, 6, 7, 3]),
  (3, [0, 0, 3], [0, 0, 0, 0, 0, 0, 0, 3, 7, 7], 2, [1, 2, 0, 6, 7, 8, 9, 10, 11, 12, 5, 3, 4]),
  (3, [0, 0, 3], [0, 0, 0, 0, 0, 0, 3, 3, 5, 6], 1, [1, 2, 0, 7, 8, 9, 10, 11, 12, 5, 6, 3, 4]),
  (3, [0, 1, 0], [0, 0, 0, 0, 0, 3, 5, 5, 6, 6], 0, [0, 1, 2, 8, 9, 10, 11, 12, 3, 5, 4, 6, 7]),
  (3, [0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 6, 7, 7], 2, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 5, 3, 4]),
  (3, [0, 1, 1], [0, 0, 0, 0, 0, 0, 3, 5, 6, 6], 1, [0, 1, 2, 7, 8, 9, 10, 11, 12, 3, 4, 5, 6]),
  (3, [0, 1, 2], [0, 0, 0, 0, 0, 0, 0, 5, 7, 7], 2, [1, 0, 2, 6, 7, 8, 9, 10, 11, 12, 5, 3, 4]),
  (3, [0, 1, 2], [0, 0, 0, 0, 0, 0, 3, 5, 5, 6], 1, [1, 0, 2, 7, 8, 9, 10, 11, 12, 3, 5, 6, 4]),
  (3, [0, 1, 3], [0, 0, 0, 0, 0, 0, 0, 0, 7, 7], 5, [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 3, 4]),
  (3, [0, 1, 3], [0, 0, 0, 0, 0, 0, 0, 3, 5, 6], 4, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 3, 4, 5]),
  (3, [0, 1, 3], [0, 0, 0, 0, 0, 0, 3, 3, 5, 5], 3, [0, 1, 2, 7, 8, 9, 10, 11, 12, 3, 4, 5, 6]),
  (3, [0, 1, 3], [0, 0, 0, 0, 0, 0, 3, 3, 6, 6], 3, [1, 0, 2, 7, 8, 9, 10, 11, 12, 3, 4, 5, 6]),
  (3, [0, 1, 3], [0, 0, 0, 0, 0, 0, 5, 5, 6, 6], 3, [1, 2, 0, 7, 8, 9, 10, 11, 12, 3, 4, 5, 6]),
  (4, [0, 0, 3, 7], [0, 0, 0, 0, 0, 0, 3, 3, 12], 6, [2, 3, 0, 1, 7, 8, 9, 10, 11, 12, 5, 6, 4]),
  (4, [0, 0, 3, 7], [0, 0, 0, 0, 0, 0, 3, 5, 10], 7, [2, 3, 0, 1, 7, 8, 9, 10, 11, 12, 6, 4, 5]),
  (4, [0, 0, 3, 7], [0, 0, 0, 0, 0, 0, 3, 6, 9], 7, [3, 2, 0, 1, 7, 8, 9, 10, 11, 12, 6, 4, 5]),
  (4, [0, 1, 1, 7], [0, 0, 0, 0, 0, 0, 3, 6, 12], 7, [0, 2, 3, 1, 7, 8, 9, 10, 11, 12, 4, 6, 5]),
  (4, [0, 1, 1, 7], [0, 0, 0, 0, 0, 0, 5, 6, 10], 7, [0, 3, 2, 1, 7, 8, 9, 10, 11, 12, 4, 6, 5]),
  (4, [0, 1, 1, 7], [0, 0, 0, 0, 0, 0, 6, 6, 9], 6, [0, 2, 3, 1, 7, 8, 9, 10, 11, 12, 6, 5, 4]),
  (4, [0, 1, 2, 7], [0, 0, 0, 0, 0, 0, 3, 5, 12], 7, [2, 0, 3, 1, 7, 8, 9, 10, 11, 12, 4, 6, 5]),
  (4, [0, 1, 2, 7], [0, 0, 0, 0, 0, 0, 5, 5, 10], 6, [2, 0, 3, 1, 7, 8, 9, 10, 11, 12, 6, 5, 4]),
  (4, [0, 1, 2, 7], [0, 0, 0, 0, 0, 0, 5, 6, 9], 7, [3, 0, 2, 1, 7, 8, 9, 10, 11, 12, 6, 4, 5]),
  (4, [0, 1, 3, 3], [0, 0, 0, 0, 0, 0, 3, 12, 12], 6, [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 4, 5, 6]),
  (4, [0, 1, 3, 3], [0, 0, 0, 0, 0, 0, 5, 10, 12], 7, [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 4, 5, 6]),
  (4, [0, 1, 3, 3], [0, 0, 0, 0, 0, 0, 6, 9, 12], 7, [0, 1, 3, 2, 7, 8, 9, 10, 11, 12, 5, 4, 6]),
  (4, [0, 1, 3, 5], [0, 0, 0, 0, 0, 0, 3, 10, 12], 7, [0, 2, 1, 3, 7, 8, 9, 10, 11, 12, 4, 6, 5]),
  (4, [0, 1, 3, 5], [0, 0, 0, 0, 0, 0, 5, 10, 10], 6, [0, 2, 1, 3, 7, 8, 9, 10, 11, 12, 4, 5, 6]),
  (4, [0, 1, 3, 5], [0, 0, 0, 0, 0, 0, 6, 9, 10], 7, [0, 3, 1, 2, 7, 8, 9, 10, 11, 12, 5, 4, 6]),
  (4, [0, 1, 3, 6], [0, 0, 0, 0, 0, 0, 3, 9, 12], 7, [2, 0, 1, 3, 7, 8, 9, 10, 11, 12, 4, 6, 5]),
  (4, [0, 1, 3, 6], [0, 0, 0, 0, 0, 0, 5, 9, 10], 7, [3, 0, 1, 2, 7, 8, 9, 10, 11, 12, 5, 6, 4]),
  (4, [0, 1, 3, 6], [0, 0, 0, 0, 0, 0, 6, 9, 9], 6, [2, 0, 1, 3, 7, 8, 9, 10, 11, 12, 4, 5, 6]),
  (4, [0, 1, 3, 7], [0, 0, 0, 0, 0, 0, 0, 3, 12], 8, [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 4, 5]),
  (4, [0, 1, 3, 7], [0, 0, 0, 0, 0, 0, 0, 5, 10], 8, [0, 2, 1, 3, 6, 7, 8, 9, 10, 11, 12, 4, 5]),
  (4, [0, 1, 3, 7], [0, 0, 0, 0, 0, 0, 0, 6, 9], 8, [0, 2, 3, 1, 6, 7, 8, 9, 10, 11, 12, 5, 4]),
  (5, [0, 0, 3, 7, 15], [0, 0, 0, 0, 0, 0, 0, 3], 9, [3, 4, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 1, 7, 15], [0, 0, 0, 0, 0, 0, 0, 6], 9, [0, 3, 4, 1, 2, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 2, 7, 15], [0, 0, 0, 0, 0, 0, 0, 5], 9, [3, 0, 4, 1, 2, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 3, 3, 15], [0, 0, 0, 0, 0, 0, 0, 12], 9, [0, 1, 3, 4, 2, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 3, 5, 15], [0, 0, 0, 0, 0, 0, 0, 10], 9, [0, 3, 1, 4, 2, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 3, 6, 15], [0, 0, 0, 0, 0, 0, 0, 9], 9, [3, 0, 1, 4, 2, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 3, 7, 7], [0, 0, 0, 0, 0, 0, 0, 24], 9, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 3, 7, 11], [0, 0, 0, 0, 0, 0, 0, 20], 9, [0, 1, 3, 2, 4, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 3, 7, 13], [0, 0, 0, 0, 0, 0, 0, 18], 9, [0, 3, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 3, 7, 14], [0, 0, 0, 0, 0, 0, 0, 17], 9, [3, 0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 5]),
  (5, [0, 1, 3, 7, 15], [0, 0, 0, 0, 0, 0, 0, 0], 10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])]

def found (h : ℕ) (tt ls : List ℕ) : Bool :=
  table.any (fun t => t.1 == h && t.2.1 == tt && t.2.2.1 == ls && decide (t.2.2.2.1 < 11) &&
    verify h tt ls t.2.2.2.1 t.2.2.2.2)

def checkH (h : ℕ) : Bool :=
  gl (13 - h) (cands h) (22 - 4 * h) (fun ls =>
    g2 h ls (fun tt => !okF h tt ls || found h tt ls) h [])

end E19PG13

namespace E19PG13

open Finset

/-! ## Soundness of the enumerators -/

theorem tailsAll_sound (k : List (ℕ × ℕ) → Bool) :
    ∀ (cs : List (ℕ × ℕ)), tailsAll k cs = true → ∀ pre c post, cs = pre ++ c :: post →
      k (c :: post) = true
  | [], _, pre, c, post, h => by simp at h
  | d :: cs, hk, pre, c, post, h => by
    simp only [tailsAll, Bool.and_eq_true] at hk
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hk.1
    | cons e pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact tailsAll_sound k cs hk.2 pre c post h.2

theorem gl_sound (h : ℕ) : ∀ (n : ℕ) (cs : List (ℕ × ℕ)) (b : ℕ) (f : List ℕ → Bool),
    gl n cs b f = true → cs.Pairwise (fun a c => a.1 < c.1) →
    ∀ l : List ℕ, l.length = n → l.Pairwise (· ≤ ·) → (∀ v ∈ l, (v, pop h v) ∈ cs) →
      (l.map (pop h)).sum ≤ b → f l = true := by
  intro n
  induction n with
  | zero =>
    intro cs b f hf _ l hl _ _ _
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simpa [gl] using hf
  | succ n ih =>
    intro cs b f hf hcs l hl hs hmem hsum
    cases l with
    | nil => simp at hl
    | cons v l =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.pairwise_cons] at hs
      simp only [List.map_cons, List.sum_cons] at hsum
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (hmem v (by simp))
      have hk := tailsAll_sound _ cs (by simpa [gl] using hf) pre (v, pop h v) post hsplit
      have hb' : pop h v ≤ b := by omega
      simp only [hb', decide_true, Bool.not_true, Bool.false_or] at hk
      have hcs' : ((v, pop h v) :: post).Pairwise (fun a c => a.1 < c.1) := by
        rw [hsplit] at hcs
        exact List.Pairwise.sublist (List.sublist_append_right _ _) hcs
      refine ih _ _ _ hk hcs' l hl hs.2 ?_ (by show _ ≤ b - pop h v; omega)
      intro w hw
      have hw' := hmem w (by simp [hw])
      rw [hsplit, List.mem_append] at hw'
      rcases hw' with hpre | hpost
      · exfalso
        rw [hsplit, List.pairwise_append] at hcs
        have h1 := hcs.2.2 _ hpre (v, pop h v) (by simp)
        have h2 := hs.1 w hw
        simp only at h1
        omega
      · exact hpost

theorem adjT_local (tt1 tt2 : List ℕ) (j : ℕ) (hag : ∀ k, j ≤ k → tt1.getD k 0 = tt2.getD k 0)
    (q : ℕ) : adjT tt1 j q = adjT tt2 j q := by
  unfold adjT
  split_ifs with h1 h2
  · rw [hag q (by omega)]
  · rw [hag j le_rfl]
  · rfl

theorem ttdeg_local (h : ℕ) (tt1 tt2 : List ℕ) (j : ℕ)
    (hag : ∀ k, j ≤ k → tt1.getD k 0 = tt2.getD k 0) : ttdeg h tt1 j = ttdeg h tt2 j := by
  unfold ttdeg
  congr 1
  funext q
  exact adjT_local tt1 tt2 j hag q

theorem getD_append_ge (a b : List ℕ) (k : ℕ) (hk : a.length ≤ k) :
    (a ++ b).getD k 0 = b.getD (k - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

theorem g2_sound (h : ℕ) (ls : List ℕ) (f : List ℕ → Bool) :
    ∀ (j : ℕ) (s : List ℕ), g2 h ls f j s = true →
      ∀ tt : List ℕ, tt.length = j → (∀ k (hk : k < tt.length), tt[k] < 2 ^ k) →
        (∀ k < j, need h ls k ≤ ttdeg h (tt ++ s) k + cnt ls k) → f (tt ++ s) = true := by
  intro j
  induction j with
  | zero =>
    intro s hg tt htl _ _
    rw [List.length_eq_zero_iff] at htl
    subst htl
    simpa [g2] using hg
  | succ j ih =>
    intro s hg tt htl hb hneed
    obtain ⟨tt', x, rfl⟩ : ∃ tt' x, tt = tt' ++ [x] := by
      have hne : tt ≠ [] := by rintro rfl; simp at htl
      exact ⟨tt.dropLast, tt.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at htl
    have hx : x < 2 ^ j := by
      have := hb tt'.length (by simp)
      simpa [htl] using this
    have hassoc : tt' ++ [x] ++ s = tt' ++ x :: s := by simp
    rw [hassoc] at hneed ⊢
    simp only [g2, List.all_eq_true, List.mem_range] at hg
    have hgx := hg x hx
    have hloc : ttdeg h (List.replicate j 0 ++ x :: s) j = ttdeg h (tt' ++ x :: s) j := by
      apply ttdeg_local
      intro k hk
      rw [getD_append_ge _ _ _ (by simp; omega), getD_append_ge _ _ _ (by omega)]
      simp [htl]
    have hj := hneed j (by omega)
    rw [show decide (need h ls j ≤ ttdeg h (List.replicate j 0 ++ x :: s) j + cnt ls j) = true
      from decide_eq_true (by rw [hloc]; exact hj), Bool.not_true, Bool.false_or] at hgx
    refine ih (x :: s) hgx tt' htl ?_ ?_
    · intro k hk
      have := hb k (by simp; omega)
      rwa [List.getElem_append_left hk] at this
    · intro k hk
      exact hneed k (by omega)

theorem cands_mem (h v : ℕ) (hv : v < 2 ^ h) (hp : pop h v ≤ 3) : (v, pop h v) ∈ cands h := by
  unfold cands
  rw [List.mem_map]
  exact ⟨v, by simp [hv, hp], rfl⟩

theorem cands_sorted (h : ℕ) : (cands h).Pairwise (fun a c => a.1 < c.1) := by
  unfold cands
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range.sublist List.filter_sublist).imp (fun hab => hab)

theorem checkH_sound (h : ℕ) (hc : checkH h = true) (ls : List ℕ)
    (hll : ls.length = 13 - h) (hs : ls.Pairwise (· ≤ ·))
    (hmem : ∀ v ∈ ls, v < 2 ^ h ∧ pop h v ≤ 3) (hsum : (ls.map (pop h)).sum ≤ 22 - 4 * h)
    (tt : List ℕ) (htl : tt.length = h) (htb : ∀ k (hk : k < tt.length), tt[k] < 2 ^ k)
    (hneed : ∀ k < h, need h ls k ≤ ttdeg h tt k + cnt ls k) (hok : okF h tt ls = true) :
    found h tt ls = true := by
  have h1 := gl_sound h _ _ _ _ hc (cands_sorted h) ls hll hs
    (fun v hv => cands_mem h v (hmem v hv).1 (hmem v hv).2) hsum
  have h2 := g2_sound h ls _ h [] h1 tt htl htb (by simpa using hneed)
  simpa [hok] using h2

theorem found_sound {h : ℕ} {tt ls : List ℕ} (hf : found h tt ls = true) :
    ∃ k τ, k < 11 ∧ verify h tt ls k τ = true := by
  simp only [found, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨t, -, ⟨-, hk⟩, hv⟩ := hf
  exact ⟨_, _, hk, hv⟩

/-! ## Code-level degree lemma -/

theorem countP_range_eq_sum (g : ℕ → Bool) :
    ∀ n, (List.range n).countP g = ∑ i ∈ Finset.range n, if g i = true then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.countP_append, Finset.sum_range_succ, countP_range_eq_sum g n]
    simp [List.countP_cons]

theorem sum_range_list (g : ℕ → ℕ) : ∀ n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,
      sum_range_list g n]
    simp

theorem map_getD_range (ls : List ℕ) : (List.range ls.length).map (fun j => ls.getD j 0) = ls := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem]

theorem range_split (h : ℕ) (hh : h ≤ 13) :
    List.range 13 = List.range h ++ (List.range (13 - h)).map (h + ·) := by
  rw [← List.range_add]
  congr 1
  omega

theorem fdeg_eq (h : ℕ) (tt ls : List ℕ) (hlen : ls.length = 13 - h) (hh : h ≤ 13) (p : ℕ) :
    fdeg h tt ls p = (List.range 13).countP (adjC h tt ls p) := by
  rw [range_split h hh, List.countP_append, List.countP_map]
  unfold fdeg
  by_cases hp : p < h
  · rw [if_pos hp]
    congr 1
    · unfold ttdeg
      apply List.countP_congr
      intro q hq
      rw [List.mem_range] at hq
      simp [adjC, hp, hq]
    · unfold cnt
      conv_lhs => rw [← map_getD_range ls, List.countP_map, hlen]
      apply List.countP_congr
      intro j _
      simp [adjC, hp]
  · rw [if_neg hp]
    have h0 : (List.range (13 - h)).countP (adjC h tt ls p ∘ (h + ·)) = 0 := by
      rw [List.countP_eq_zero]
      intro j _
      simp [adjC, hp]
    rw [h0, Nat.add_zero]
    unfold pop
    apply List.countP_congr
    intro q hq
    rw [List.mem_range] at hq
    simp [adjC, hp, hq]

/-! ## Bits -/

def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBits bs)

theorem testBit_ofBits : ∀ (bs : List Bool) (i : ℕ), (ofBits bs).testBit i = bs.getD i false
  | [], i => by simp [ofBits]
  | b :: bs, 0 => by simp [ofBits]
  | b :: bs, i + 1 => by simp [ofBits, Nat.testBit_bit_succ, testBit_ofBits bs i]

theorem ofBits_lt : ∀ bs : List Bool, ofBits bs < 2 ^ bs.length
  | [] => by simp [ofBits]
  | b :: bs => by
    have := ofBits_lt bs
    cases b <;> simp [ofBits, Nat.bit, pow_succ] <;> omega

end E19PG13

namespace E19PG13

open Finset

/-! ## The canonical code of a pair graph -/

section
variable (S : Finset (Finset (Fin 13)))

def deg (x : Fin 13) : ℕ := (S.filter (fun b => x ∈ b)).card

def Tset : Finset (Fin 13) := univ.filter (fun x => 4 ≤ deg S x)

def Ts : List (Fin 13) := (Tset S).sort (· ≤ ·)

def tcode (x : Fin 13) : ℕ := ofBits ((Ts S).map (fun t => decide ({t, x} ∈ S)))

def lowsL : List (Fin 13) :=
  ((List.finRange 13).filter (fun x => decide (x ∉ Tset S))).mergeSort
    (fun a b => decide (tcode S a ≤ tcode S b))

def Lst : List (Fin 13) := Ts S ++ lowsL S

def ttRows : List ℕ :=
  (Ts S).mapIdx (fun p y => ofBits (((Ts S).take p).map (fun t => decide ({t, y} ∈ S))))

def lsOf : List ℕ := (lowsL S).map (tcode S)

theorem nodup_Ts : (Ts S).Nodup := Finset.sort_nodup _ _

theorem mem_Ts {x : Fin 13} : x ∈ Ts S ↔ x ∈ Tset S := Finset.mem_sort _

theorem length_Ts : (Ts S).length = (Tset S).card := Finset.length_sort _

theorem lowsL_perm :
    (lowsL S).Perm ((List.finRange 13).filter (fun x => decide (x ∉ Tset S))) :=
  List.mergeSort_perm _ _

theorem mem_lowsL {x : Fin 13} : x ∈ lowsL S ↔ x ∉ Tset S := by
  rw [(lowsL_perm S).mem_iff]
  simp

theorem nodup_lowsL : (lowsL S).Nodup :=
  (lowsL_perm S).nodup_iff.mpr ((List.nodup_finRange 13).filter _)

theorem nodup_Lst : (Lst S).Nodup := by
  unfold Lst
  rw [List.nodup_append]
  refine ⟨nodup_Ts S, nodup_lowsL S, ?_⟩
  intro a ha b hb hab
  subst hab
  exact (mem_lowsL S).mp hb ((mem_Ts S).mp ha)

theorem mem_Lst (x : Fin 13) : x ∈ Lst S := by
  unfold Lst
  rw [List.mem_append, mem_Ts, mem_lowsL]
  exact em _

theorem length_Lst : (Lst S).length = 13 := by
  have h1 : (Lst S).toFinset = univ := by
    ext x
    simp [mem_Lst]
  rw [← List.toFinset_card_of_nodup (nodup_Lst S), h1]
  simp

theorem length_Ts_le : (Ts S).length ≤ 13 := by
  have := length_Lst S
  unfold Lst at this
  rw [List.length_append] at this
  omega

theorem length_lowsL : (lowsL S).length = 13 - (Ts S).length := by
  have := length_Lst S
  unfold Lst at this
  rw [List.length_append] at this
  omega

theorem length_lsOf : (lsOf S).length = 13 - (Ts S).length := by
  simp [lsOf, length_lowsL]

theorem lsOf_sorted : (lsOf S).Pairwise (· ≤ ·) := by
  unfold lsOf
  rw [List.pairwise_map]
  have := List.pairwise_mergeSort (le := fun a b => decide (tcode S a ≤ tcode S b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((List.finRange 13).filter (fun x => decide (x ∉ Tset S)))
  simpa [lowsL] using this

def eL (p : Fin 13) : Fin 13 := (Lst S)[p.val]'(by rw [length_Lst]; exact p.isLt)

theorem eL_inj : Function.Injective (eL S) := fun p q hpq =>
  Fin.ext ((nodup_Lst S).getElem_inj_iff.mp hpq)

noncomputable def eE : Fin 13 ≃ Fin 13 :=
  Equiv.ofBijective (eL S) (Finite.injective_iff_bijective.mp (eL_inj S))

theorem eE_apply (p : Fin 13) : eE S p = eL S p := rfl

theorem eL_lt (p : Fin 13) (hp : p.val < (Ts S).length) : eL S p = (Ts S)[p.val] := by
  simp only [eL, Lst]
  exact List.getElem_append_left hp

theorem eL_ge (p : Fin 13) (hp : (Ts S).length ≤ p.val) :
    eL S p = (lowsL S)[p.val - (Ts S).length]'(by rw [length_lowsL]; omega) := by
  simp only [eL, Lst]
  exact List.getElem_append_right hp

theorem eL_mem_T (p : Fin 13) : eL S p ∈ Tset S ↔ p.val < (Ts S).length := by
  constructor
  · intro hT
    by_contra hp
    rw [eL_ge S p (by omega)] at hT
    exact (mem_lowsL S).mp (List.getElem_mem _) hT
  · intro hp
    rw [eL_lt S p hp]
    exact (mem_Ts S).mp (List.getElem_mem _)

theorem length_ttRows : (ttRows S).length = (Ts S).length := by
  simp [ttRows]

theorem ttRows_getD (j : ℕ) (hj : j < (Ts S).length) :
    (ttRows S).getD j 0 =
      ofBits (((Ts S).take j).map (fun t => decide ({t, (Ts S)[j]} ∈ S))) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_ttRows]; exact hj)]
  simp [ttRows, List.getElem_mapIdx]

theorem lsOf_getD (i : ℕ) (hi : i < (lowsL S).length) :
    (lsOf S).getD i 0 = tcode S ((lowsL S)[i]) := by
  rw [List.getD_eq_getElem _ _ (by simp [lsOf]; exact hi)]
  simp [lsOf]

theorem ttRows_bound (j : ℕ) (hj : j < (ttRows S).length) : (ttRows S)[j] < 2 ^ j := by
  rw [length_ttRows] at hj
  simp only [ttRows, List.getElem_mapIdx]
  have := ofBits_lt (((Ts S).take j).map (fun t => decide ({t, (Ts S)[j]} ∈ S)))
  simpa [List.length_take, Nat.min_eq_left hj.le] using this

theorem tcode_lt (x : Fin 13) : tcode S x < 2 ^ (Ts S).length := by
  have := ofBits_lt ((Ts S).map (fun t => decide ({t, x} ∈ S)))
  simpa [tcode] using this

end

/-! ## Graph facts -/

theorem pair_ne {S : Finset (Finset (Fin 13))} (hS2 : ∀ e ∈ S, e.card = 2) {x y : Fin 13}
    (h : ({x, y} : Finset (Fin 13)) ∈ S) : x ≠ y := by
  rintro rfl
  have := hS2 _ h
  simp at this

theorem deg_eq_card (S : Finset (Finset (Fin 13))) (hS2 : ∀ e ∈ S, e.card = 2) (x : Fin 13) :
    deg S x = (univ.filter (fun y => ({x, y} : Finset (Fin 13)) ∈ S)).card := by
  unfold deg
  symm
  apply Finset.card_bij (fun y _ => ({x, y} : Finset (Fin 13)))
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp [hy]
  · intro y1 hy1 y2 hy2 heq
    simp only [mem_filter, mem_univ, true_and] at hy1 hy2
    have hx1 := pair_ne hS2 hy1
    have : y1 ∈ ({x, y2} : Finset (Fin 13)) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact absurd h.symm hx1
    · exact h
  · intro e he
    simp only [mem_filter] at he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hS2 _ he.1)
    simp only [mem_insert, mem_singleton] at he
    rcases he.2 with rfl | rfl
    · exact ⟨b, by simp [he.1], rfl⟩
    · exact ⟨a, by simp [Finset.pair_comm, he.1], Finset.pair_comm _ _⟩

theorem handshake (S : Finset (Finset (Fin 13))) (hS2 : ∀ e ∈ S, e.card = 2) :
    ∑ x, deg S x = 2 * S.card := by
  unfold deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ e ∈ S, (∑ x : Fin 13, if x ∈ e then 1 else 0) = 2 := by
    intro e he
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter, hS2 e he]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## Adjacency of the canonical code -/

section
variable (S : Finset (Finset (Fin 13)))

theorem adj_eq (hS2 : ∀ e ∈ S, e.card = 2)
    (hnoLL : ∀ x y, x ∉ Tset S → y ∉ Tset S → ({x, y} : Finset (Fin 13)) ∉ S)
    (p q : Fin 13) :
    adjC (Ts S).length (ttRows S) (lsOf S) p q = decide ({eL S p, eL S q} ∈ S) := by
  have hlen := length_lowsL S
  unfold adjC
  by_cases hp : p.val < (Ts S).length
  · rw [if_pos hp]
    by_cases hq : q.val < (Ts S).length
    · rw [if_pos hq]
      unfold adjT
      by_cases hpq : p.val < q.val
      · rw [if_pos hpq, ttRows_getD S q hq, testBit_ofBits, eL_lt S p hp, eL_lt S q hq,
          List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_take]; omega)]
        simp
      · by_cases hqp : q.val < p.val
        · rw [if_neg hpq, if_pos hqp, ttRows_getD S p hp, testBit_ofBits, eL_lt S p hp,
            eL_lt S q hq,
            List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_take]; omega)]
          simp only [List.getElem_map, List.getElem_take]
          rw [decide_eq_decide, Finset.pair_comm]
        · rw [if_neg hpq, if_neg hqp]
          have : p = q := Fin.ext (by omega)
          subst this
          symm
          rw [decide_eq_false_iff_not]
          exact fun hm => pair_ne hS2 hm rfl
    · rw [if_neg hq, lsOf_getD S _ (by omega), tcode, testBit_ofBits, eL_lt S p hp,
        eL_ge S q (by omega),
        List.getD_eq_getElem _ _ (by simp only [List.length_map]; omega)]
      simp
  · rw [if_neg hp]
    by_cases hq : q.val < (Ts S).length
    · rw [if_pos hq, lsOf_getD S _ (by omega), tcode, testBit_ofBits, eL_lt S q hq,
        eL_ge S p (by omega),
        List.getD_eq_getElem _ _ (by simp only [List.length_map]; omega)]
      simp only [List.getElem_map]
      rw [decide_eq_decide, Finset.pair_comm]
    · rw [if_neg hq]
      symm
      rw [decide_eq_false_iff_not]
      apply hnoLL
      · rw [eL_mem_T]; exact hp
      · rw [eL_mem_T]; exact hq

theorem deg_eL (hS2 : ∀ e ∈ S, e.card = 2)
    (hnoLL : ∀ x y, x ∉ Tset S → y ∉ Tset S → ({x, y} : Finset (Fin 13)) ∉ S) (p : Fin 13) :
    deg S (eL S p) = fdeg (Ts S).length (ttRows S) (lsOf S) p := by
  rw [fdeg_eq _ _ _ (length_lsOf S) (length_Ts_le S) p, countP_range_eq_sum,
    deg_eq_card S hS2, Finset.card_filter, ← Equiv.sum_comp (eE S),
    ← Fin.sum_univ_eq_sum_range
      (fun q => if adjC (Ts S).length (ttRows S) (lsOf S) p q = true then 1 else 0)]
  apply Finset.sum_congr rfl
  intro q _
  rw [adj_eq S hS2 hnoLL p q, eE_apply]
  simp

end

end E19PG13

namespace E19PG13

open Finset

/-! ## From the code back to an isomorphism -/

def classOK (E : List (ℕ × ℕ)) : Bool :=
  E.all (fun e => decide (e.1 < 13) && decide (e.2 < 13)) &&
  (List.range E.length).all (fun i => (List.range E.length).all (fun j =>
    i == j || !(E.getD i (0, 0) == E.getD j (0, 0) || E.getD i (0, 0) == (E.getD j (0, 0)).swap)))

theorem classes_ok : classes.all classOK = true := by decide

theorem length_classes : classes.length = 11 := rfl

theorem iso_of_verify (S : Finset (Finset (Fin 13))) (hS2 : ∀ e ∈ S, e.card = 2)
    (h : ℕ) (tt ls : List ℕ) (e : Fin 13 ≃ Fin 13)
    (hadj : ∀ p q : Fin 13, adjC h tt ls p q = decide ({e p, e q} ∈ S))
    (k : ℕ) (τ : List ℕ) (hk : k < 11) (hv : verify h tt ls k τ = true) :
    ∃ E : List (ℕ × ℕ), E ∈ classes ∧
      ∃ (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ), Function.Injective v ∧
        ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧ (idx i).val = {x, y} := by
  unfold verify at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv
  obtain ⟨⟨⟨hlen, hnd⟩, hlt⟩, hadjE⟩ := hv
  have hkc : k < classes.length := by rw [length_classes]; exact hk
  have hEmem : classes.getD k [] ∈ classes := by
    rw [List.getD_eq_getElem _ _ hkc]
    exact List.getElem_mem _
  generalize hE : classes.getD k [] = E at hEmem hadjE
  have hok : classOK E = true := List.all_eq_true.mp classes_ok E hEmem
  unfold classOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at hok
  obtain ⟨hE13, hEdist⟩ := hok
  -- τ as a function
  let tf : Fin 13 → ℕ := fun p => τ[p.val]'(by omega)
  have tf_lt : ∀ p, tf p < 13 := fun p => hlt _ (List.getElem_mem _)
  have tf_inj : Function.Injective tf := fun p q hpq => Fin.ext (hnd.getElem_inj_iff.mp hpq)
  have tgetD : ∀ p : Fin 13, τ.getD p.val 0 = tf p := fun p => List.getD_eq_getElem _ _ _
  let tF : Fin 13 → Fin 13 := fun p => ⟨tf p, tf_lt p⟩
  have tF_inj : Function.Injective tF := fun p q hpq => tf_inj (congrArg Fin.val hpq)
  let tE : Fin 13 ≃ Fin 13 := Equiv.ofBijective tF (Finite.injective_iff_bijective.mp tF_inj)
  let v : Fin 13 → ℕ := fun x => tf (e.symm x)
  have v_inj : Function.Injective v := fun x y hxy => e.symm.injective (tf_inj hxy)
  let W : ℕ → Fin 13 := fun a => if ha : a < 13 then e (tE.symm ⟨a, ha⟩) else 0
  have vW : ∀ a, a < 13 → v (W a) = a := by
    intro a ha
    have h1 : W a = e (tE.symm ⟨a, ha⟩) := dif_pos ha
    have h2 : tE (tE.symm ⟨a, ha⟩) = ⟨a, ha⟩ := tE.apply_symm_apply _
    show tf (e.symm (W a)) = a
    rw [h1, Equiv.symm_apply_apply]
    exact congrArg Fin.val h2
  have Wv : ∀ x, W (v x) = x := by
    intro x
    have hvx : v x < 13 := tf_lt _
    have h1 : W (v x) = e (tE.symm ⟨v x, hvx⟩) := dif_pos hvx
    have h2 : tE.symm ⟨v x, hvx⟩ = e.symm x := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [h1, h2, Equiv.apply_symm_apply]
  have key : ∀ x y : Fin 13, ({x, y} : Finset (Fin 13)) ∈ S ↔ edgeE E (v x) (v y) = true := by
    intro x y
    have h1 := hadjE (e.symm x).val (e.symm x).isLt (e.symm y).val (e.symm y).isLt
    rw [tgetD, tgetD] at h1
    have h2 := hadj (e.symm x) (e.symm y)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    show _ ↔ edgeE E (tf (e.symm x)) (tf (e.symm y)) = true
    rw [← h1, h2, decide_eq_true_iff]
  have hEget : ∀ i : Fin E.length, (E.get i).1 < 13 ∧ (E.get i).2 < 13 := by
    intro i
    have := hE13 (E.get i) (List.get_mem _ _)
    exact this
  have fmem : ∀ i : Fin E.length,
      ({W (E.get i).1, W (E.get i).2} : Finset (Fin 13)) ∈ S := by
    intro i
    rw [key, vW _ (hEget i).1, vW _ (hEget i).2]
    unfold edgeE
    rw [List.any_eq_true]
    exact ⟨E.get i, List.get_mem _ _, by simp⟩
  let f : Fin E.length → S := fun i => ⟨_, fmem i⟩
  have hget : ∀ i : Fin E.length, E.getD i.val (0, 0) = E.get i := by
    intro i
    rw [List.getD_eq_getElem _ _ i.isLt]
    rfl
  have f_inj : Function.Injective f := by
    intro i j hij
    have h1 : ({W (E.get i).1, W (E.get i).2} : Finset (Fin 13)) =
        {W (E.get j).1, W (E.get j).2} := congrArg Subtype.val hij
    have h2 := congrArg (fun s : Finset (Fin 13) => (s : Set (Fin 13))) h1
    simp only [Finset.coe_insert, Finset.coe_singleton] at h2
    rw [Set.pair_eq_pair_iff] at h2
    have hd := hEdist i.val i.isLt j.val j.isLt
    rw [hget i, hget j] at hd
    apply Fin.ext
    rcases hd with hd | ⟨hd1, hd2⟩
    · exact hd
    · exfalso
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · apply hd1
        have ha' := congrArg v ha
        have hb' := congrArg v hb
        rw [vW _ (hEget i).1, vW _ (hEget j).1] at ha'
        rw [vW _ (hEget i).2, vW _ (hEget j).2] at hb'
        exact Prod.ext ha' hb'
      · apply hd2
        have ha' := congrArg v ha
        have hb' := congrArg v hb
        rw [vW _ (hEget i).1, vW _ (hEget j).2] at ha'
        rw [vW _ (hEget i).2, vW _ (hEget j).1] at hb'
        exact Prod.ext ha' hb'
  have f_surj : Function.Surjective f := by
    rintro ⟨s, hs⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hS2 s hs)
    have := (key x y).mp hs
    unfold edgeE at this
    rw [List.any_eq_true] at this
    obtain ⟨e', he', hm⟩ := this
    obtain ⟨i, rfl⟩ := List.get_of_mem he'
    refine ⟨i, Subtype.ext ?_⟩
    show ({W (E.get i).1, W (E.get i).2} : Finset (Fin 13)) = {x, y}
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Wv, Wv]
    · rw [h1, h2, Wv, Wv, Finset.pair_comm]
  exact ⟨E, hEmem, Equiv.ofBijective f ⟨f_inj, f_surj⟩, v, v_inj,
    fun i => ⟨W (E.get i).1, W (E.get i).2, vW _ (hEget i).1, vW _ (hEget i).2, rfl⟩⟩

/-! ## Parity witness -/

theorem pairOdd_of (h : ℕ) (tt ls : List ℕ) (S : Finset (Finset (Fin 13)))
    (e : Fin 13 ≃ Fin 13) (d : Fin 13 → ℕ)
    (hdeg : ∀ p : Fin 13, fdeg h tt ls p = d (e p))
    (hadj : ∀ p q : Fin 13, adjC h tt ls p q = decide ({e p, e q} ∈ S))
    (a b : Fin 13) (hnot : ({a, b} : Finset (Fin 13)) ∉ S) (hab : a ≠ b)
    (hodd : ∀ z, d z % 2 = 1 ↔ z = a ∨ z = b) : pairOdd h tt ls = true := by
  wlog hlt : (e.symm a).val < (e.symm b).val generalizing a b
  · have hne : (e.symm a).val ≠ (e.symm b).val := fun h1 => hab (e.symm.injective (Fin.ext h1))
    exact this b a (by rwa [Finset.pair_comm]) hab.symm
      (fun z => by rw [hodd z, or_comm]) (by omega)
  have ha : fdeg h tt ls (e.symm a).val = d a := by rw [hdeg]; simp
  have hb : fdeg h tt ls (e.symm b).val = d b := by rw [hdeg]; simp
  have hadjab : adjC h tt ls (e.symm a).val (e.symm b).val = false := by
    rw [hadj]; simpa using hnot
  unfold pairOdd
  rw [List.any_eq_true]
  refine ⟨(e.symm a).val, List.mem_range.mpr (e.symm a).isLt, ?_⟩
  rw [List.any_eq_true]
  refine ⟨(e.symm b).val, List.mem_range.mpr (e.symm b).isLt, ?_⟩
  have hoa : d a % 2 = 1 := (hodd a).mpr (Or.inl rfl)
  have hob : d b % 2 = 1 := (hodd b).mpr (Or.inr rfl)
  have hall : (List.range 13).all (fun r => fdeg h tt ls r % 2 == 0 ||
      r == (e.symm a).val || r == (e.symm b).val) = true := by
    rw [List.all_eq_true]
    intro r hr
    rw [List.mem_range] at hr
    have hr' : fdeg h tt ls r = d (e ⟨r, hr⟩) := hdeg ⟨r, hr⟩
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases hro : d (e ⟨r, hr⟩) % 2 = 1
    · rcases (hodd _).mp hro with h1 | h1
      · left; right
        rw [← h1]; simp
      · right
        rw [← h1]; simp
    · left; left
      omega
  simp only [ha, hb, hadjab, hoa, hob, hall, hlt, decide_true, beq_self_eq_true, Bool.not_false,
    Bool.and_self, Bool.true_and, Bool.and_true]

/-! ## The main argument -/

theorem solve (P S : Finset (Finset (Fin 13)))
    (hP2 : ∀ e ∈ P, e.card = 2) (hP11 : P.card ≤ 11)
    (hPar : 9 < P.card → ∀ z : Fin 13, ¬ Odd ((P.filter (fun e => z ∈ e)).card))
    (hSP : S ⊆ P)
    (hEdge : ∀ x y : Fin 13, x ≠ y → ({x, y} : Finset (Fin 13)) ∈ S →
      3 ≤ deg S x / 2 + deg S y / 2)
    (hT3 : 3 ≤ (Tset S).card) (hc : ∀ h, 3 ≤ h → h ≤ 5 → checkH h = true) :
    ∃ E : List (ℕ × ℕ), E ∈ classes ∧
      ∃ (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ), Function.Injective v ∧
        ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧ (idx i).val = {x, y} := by
  have hS2 : ∀ e ∈ S, e.card = 2 := fun e he => hP2 e (hSP he)
  have hmemT : ∀ x, x ∈ Tset S ↔ 4 ≤ deg S x := fun x => by simp [Tset]
  have hnoLL : ∀ x y, x ∉ Tset S → y ∉ Tset S → ({x, y} : Finset (Fin 13)) ∉ S := by
    intro x y hx hy hxy
    rw [hmemT] at hx hy
    have := hEdge x y (pair_ne hS2 hxy) hxy
    omega
  have hh := length_Ts S
  have hdeg : ∀ p : Fin 13, fdeg (Ts S).length (ttRows S) (lsOf S) p = deg S (eE S p) :=
    fun p => (deg_eL S hS2 hnoLL p).symm
  have hadj : ∀ p q : Fin 13, adjC (Ts S).length (ttRows S) (lsOf S) p q =
      decide ({eE S p, eE S q} ∈ S) := fun p q => adj_eq S hS2 hnoLL p q
  have hhs := handshake S hS2
  have hSc : S.card ≤ 11 := (Finset.card_le_card hSP).trans hP11
  -- the code degree sum
  have hD : dsum (Ts S).length (ttRows S) (lsOf S) = 2 * S.card := by
    unfold dsum
    rw [sum_range_list, ← Fin.sum_univ_eq_sum_range, ← hhs, ← Equiv.sum_comp (eE S) (deg S)]
    exact Finset.sum_congr rfl (fun p _ => hdeg p)
  -- degree sums over T and its complement
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ Tset S) (deg S)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hhs] at hsplit
  have hTsum : (Tset S).card * 4 ≤ ∑ x ∈ Tset S, deg S x := by
    have := Finset.card_nsmul_le_sum (Tset S) (deg S) 4 (fun x hx => (hmemT x).mp hx)
    simpa using this
  have hlowfin : (lowsL S).toFinset = univ.filter (fun x => ¬ x ∈ Tset S) := by
    ext x
    simp [mem_lowsL]
  have hlowsum : ((lowsL S).map (deg S)).sum =
      ∑ x ∈ univ.filter (fun x => ¬ x ∈ Tset S), deg S x := by
    rw [← hlowfin, List.sum_toFinset _ (nodup_lowsL S)]
  have h5 : (Ts S).length ≤ 5 := by omega
  -- low vertices: their code is their degree
  have hpop : ∀ x ∈ lowsL S, pop (Ts S).length (tcode S x) = deg S x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : (Ts S).length + j < 13 := by rw [length_lowsL] at hj; omega
    have h1 := hdeg ⟨(Ts S).length + j, hj'⟩
    unfold fdeg at h1
    rw [if_neg (by simp)] at h1
    simp only [Nat.add_sub_cancel_left] at h1
    rw [lsOf_getD S j hj, eE_apply, eL_ge S _ (by simp)] at h1
    simpa using h1
  have hlsmap : (lsOf S).map (pop (Ts S).length) = (lowsL S).map (deg S) := by
    unfold lsOf
    rw [List.map_map]
    exact List.map_congr_left (fun x hx => hpop x hx)
  have hlowdeg : ∀ x ∈ lowsL S, deg S x ≤ 3 := by
    intro x hx
    have := (mem_lowsL S).mp hx
    rw [hmemT] at this
    omega
  -- facts about the low code list
  have hls_mem : ∀ v ∈ lsOf S, v < 2 ^ (Ts S).length ∧ pop (Ts S).length v ≤ 3 := by
    intro v hv
    unfold lsOf at hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact ⟨tcode_lt S x, by rw [hpop x hx]; exact hlowdeg x hx⟩
  have hls_sum : ((lsOf S).map (pop (Ts S).length)).sum ≤ 22 - 4 * (Ts S).length := by
    rw [hlsmap, hlowsum]
    omega
  -- the high vertices meet their needed degree
  have hneed : ∀ k < (Ts S).length, need (Ts S).length (lsOf S) k ≤
      ttdeg (Ts S).length (ttRows S) k + cnt (lsOf S) k := by
    intro k hk
    have hk13 : k < 13 := by omega
    have hfk : fdeg (Ts S).length (ttRows S) (lsOf S) k =
        ttdeg (Ts S).length (ttRows S) k + cnt (lsOf S) k := by
      unfold fdeg; rw [if_pos hk]
    have hdk : fdeg (Ts S).length (ttRows S) (lsOf S) k = deg S (eE S ⟨k, hk13⟩) :=
      hdeg ⟨k, hk13⟩
    have hkT : eE S ⟨k, hk13⟩ ∈ Tset S := by rw [eE_apply, eL_mem_T]; exact hk
    have h4 := (hmemT _).mp hkT
    unfold need
    split_ifs with hany
    · rw [List.any_eq_true] at hany
      obtain ⟨w, hw, hw1⟩ := hany
      simp only [Bool.and_eq_true, beq_iff_eq] at hw1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < (lowsL S).length := by simpa [lsOf] using hi
      have hp13 : (Ts S).length + i < 13 := by rw [length_lowsL] at hi'; omega
      set p : Fin 13 := ⟨(Ts S).length + i, hp13⟩ with hpdef
      have hfp : fdeg (Ts S).length (ttRows S) (lsOf S) p = 1 := by
        unfold fdeg
        rw [if_neg (by simp [hpdef])]
        simp only [hpdef, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem _ _ hi]
        exact hw1.1
      have hadjkp : adjC (Ts S).length (ttRows S) (lsOf S) k p = true := by
        unfold adjC
        rw [if_pos hk, if_neg (by simp [hpdef])]
        simp only [hpdef, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem _ _ hi]
        exact hw1.2
      have hm := hadj ⟨k, hk13⟩ p
      rw [hadjkp] at hm
      have hmS : ({eE S ⟨k, hk13⟩, eE S p} : Finset (Fin 13)) ∈ S := by
        simpa using hm.symm
      have hdp : deg S (eE S p) = 1 := by rw [← hdeg]; exact hfp
      have := hEdge _ _ (pair_ne hS2 hmS) hmS
      rw [hdp, ← hdk] at this
      omega
    · omega
  -- parity facts
  have hEven : (∀ z, ¬ Odd (deg S z)) → allEven (Ts S).length (ttRows S) (lsOf S) = true := by
    intro hz
    unfold allEven
    rw [List.all_eq_true]
    intro p hp
    rw [List.mem_range] at hp
    have h1 := hdeg ⟨p, hp⟩
    simp only [beq_iff_eq]
    rw [show fdeg (Ts S).length (ttRows S) (lsOf S) p = deg S (eE S ⟨p, hp⟩) from h1]
    have := hz (eE S ⟨p, hp⟩)
    rw [Nat.not_odd_iff_even, Nat.even_iff] at this
    exact this
  have hPeq : P = S → 9 < P.card → ∀ z, ¬ Odd (deg S z) := by
    intro hPS h9 z
    have := hPar h9 z
    rw [hPS] at this
    exact this
  have hok : okF (Ts S).length (ttRows S) (lsOf S) = true := by
    unfold okF
    rw [hD]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · by_cases h11 : 2 * S.card = 22
      · right
        have hPS : P = S :=
          (Finset.eq_of_subset_of_card_le hSP (by omega)).symm
        exact hEven (hPeq hPS (by rw [hPS]; omega))
      · left; exact h11
    · by_cases h10 : 2 * S.card = 20
      · by_cases hP10 : P.card = 10
        · left; right
          have hPS : P = S := (Finset.eq_of_subset_of_card_le hSP (by omega)).symm
          exact hEven (hPeq hPS (by omega))
        · right
          have hP11' : P.card = 11 := by
            have := Finset.card_le_card hSP
            omega
          obtain ⟨e0, he0P, he0S⟩ : ∃ e0 ∈ P, e0 ∉ S := by
            by_contra hcon
            push Not at hcon
            have := Finset.card_le_card (fun x hx => hcon x hx)
            omega
          have hPins : P = insert e0 S := by
            refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset he0P hSP) ?_).symm
            rw [Finset.card_insert_of_notMem he0S]
            omega
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP2 _ he0P)
          have hodd : ∀ z, deg S z % 2 = 1 ↔ z = a ∨ z = b := by
            intro z
            have hz := hPar (by omega) z
            rw [hPins, Finset.filter_insert] at hz
            by_cases hzab : z ∈ ({a, b} : Finset (Fin 13))
            · rw [if_pos hzab, Finset.card_insert_of_notMem (by simp [he0S])] at hz
              rw [Nat.not_odd_iff_even, Nat.even_iff] at hz
              have : z = a ∨ z = b := by simpa using hzab
              simp only [this, iff_true]
              unfold deg
              omega
            · rw [if_neg hzab] at hz
              rw [Nat.not_odd_iff_even, Nat.even_iff] at hz
              have : ¬ (z = a ∨ z = b) := by simpa using hzab
              simp only [this, iff_false]
              unfold deg
              omega
          exact pairOdd_of _ _ _ S (eE S) (deg S) hdeg hadj a b he0S hab hodd
      · left; left; exact h10
  have hfound := checkH_sound (Ts S).length (hc _ (by omega) h5) (lsOf S) (length_lsOf S)
    (lsOf_sorted S) hls_mem hls_sum (ttRows S) (length_ttRows S) (ttRows_bound S) hneed hok
  obtain ⟨k, τ, hk, hv⟩ := found_sound hfound
  exact iso_of_verify S hS2 _ _ _ (eE S) hadj k τ hk hv

end E19PG13

namespace E19PG13

set_option maxRecDepth 100000 in
theorem tH3 : checkH 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tH4 : checkH 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tH5 : checkH 5 = true := by decide +kernel

end E19PG13

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R2.H2 := by
  intro P S hP2 hP11 hPar hSP hEdge hT3
  exact E19PG13.solve P S hP2 hP11 hPar hSP hEdge hT3 (fun h h3 h5 => by
    interval_cases h
    · exact E19PG13.tH3
    · exact E19PG13.tH4
    · exact E19PG13.tH5)
