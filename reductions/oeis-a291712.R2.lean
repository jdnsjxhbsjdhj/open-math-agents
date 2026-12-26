import OMAStatements.S_oeis_a291712

/-!
# A291712 via the range of two-symbol discrepancies

-- Credit: @AvPrince26

Source: https://oeis.org/A291712

Both remaining questions concern only visit counts on prefixes.
For distinct x and y let d(n) count y minus x in the first n symbols.
An omitted x to y transition implies the following dichotomy.

* Either d tends to positive infinity,
* or d eventually stays in two consecutive integer levels.

Indeed, beyond finitely many small exits, each visit to x sees the
last y at the parity that prevents choosing y. Consecutive x visits
alternate parity, so there must be a y in between. This controls the
loss on EVERY late interval by one. Undirected oscillations of size
two would then give arbitrarily high floors on the remaining tail.
The two hypotheses separately exclude drift and confinement. No
estimate for the length of a prefix witnessing either is assumed.

Prefix and parity lemmas are from the accepted R1 by @Air-crypto,
including @CubeJerry's prefix interface. The use of paired x visits
also relates to the earlier gap tests by @changyk784 and @pankajarm.
The reduction below uses no hypothesis of R1.
-/

open OMA.S_oeis_a291712
namespace OMA.R_oeis_a291712_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L15-L23 (via LTS Wiki)
lemma getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.getD_cons_succ, List.sum_cons]
          exact (ih i).trans (Nat.le_add_left _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L25-L35 (via LTS Wiki)
lemma ok_exists (l : List ℕ) : ∃ m, Ok l m := by
  refine ⟨l.sum + 1, ?_, ?_, ?_⟩
  · omega
  · intro i hi heq
    have h := congrArg Prod.snd heq
    have hle := getD_le_sum l (i + 1)
    change l.getD (i + 1) 0 = l.sum + 1 at h
    omega
  · intro i hi heq hlast
    have hle := getD_le_sum l i
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L37-L37 (via LTS Wiki)
lemma tab_succ (n : ℕ) : tab (n + 1) = tab n ++ [sInf {m : ℕ | Ok (tab n) m}] := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L39-L42 (via LTS Wiki)
@[simp] lemma tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab_succ, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L44-L55 (via LTS Wiki)
private lemma tab_entry {i N : ℕ} (h : i < N) :
    (tab N).getD i 0 = sInf {m : ℕ | Ok (tab i) m} := by
  induction N with
  | zero => omega
  | succ N ih =>
      by_cases hi : i < N
      · rw [tab_succ, List.getD_append _ _ _ _ (by simpa using hi)]
        exact ih hi
      · have heq : i = N := by omega
        subst i
        rw [tab_succ, List.getD_append_right _ _ _ _ (by simp), tab_length]
        simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L57-L59 (via LTS Wiki)
private lemma a_succ (n : ℕ) : a (n + 1) = sInf {m : ℕ | Ok (tab n) m} := by
  unfold a
  simpa using tab_entry (i := n) (N := n + 1) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L61-L63 (via LTS Wiki)
private lemma tab_getD {i N : ℕ} (h : i < N) : (tab N).getD i 0 = a (i + 1) := by
  rw [a_succ]
  exact tab_entry h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L65-L66 (via LTS Wiki)
private lemma tab_last (n : ℕ) : (tab (n + 1)).getLastD 0 = a (n + 1) := by
  simp [a_succ, tab_succ, List.getLastD_eq_getLast?]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L68-L70 (via LTS Wiki)
private lemma b_ok (n : ℕ) : Ok (tab n) (a (n + 1)) := by
  rw [a_succ]
  exact Nat.sInf_mem (ok_exists _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L72-L72 (via LTS Wiki)
private lemma b_pos (n : ℕ) : 1 ≤ a (n + 1) := (b_ok n).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L74-L76 (via LTS Wiki)
private lemma b_le_of_ok {n m : ℕ} (h : Ok (tab n) m) : a (n + 1) ≤ m := by
  rw [a_succ]
  exact Nat.sInf_le h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L78-L82 (via LTS Wiki)
lemma pair_ne {i j : ℕ} (h : i < j) : (a (i + 1), a (i + 1 + 1)) ≠ (a (j + 1), a (j + 1 + 1)) := by
  have hi : i + 1 < (tab (j + 1)).length := by simp; omega
  have hpair := (b_ok (j + 1)).2.1 i hi
  rw [tab_getD (by omega), tab_getD (by omega), tab_last] at hpair
  exact hpair

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L84-L92 (via LTS Wiki)
lemma alternate {i j : ℕ} (hij : i < j) (heq : a (i + 1) = a (j + 1))
    (hbetween : ∀ k, i < k → k < j → a (k + 1) ≠ a (j + 1)) : i % 2 ≠ j % 2 := by
  have hi : i < (tab j).length := by simpa using hij
  have hb := (b_ok j).2.2 i hi
  rw [tab_getD hij, tab_length] at hb
  apply hb heq
  intro k hik hkj
  rw [tab_getD hkj]
  exact hbetween k hik hkj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L94-L114 (via LTS Wiki)
lemma greedy {n m : ℕ} (hm : 1 ≤ m)
    (hedges : ∀ i, i < n → (a (i + 1), a (i + 1 + 1)) ≠ (a (n + 1), m))
    (hparity : ∀ i, i ≤ n → a (i + 1) = m →
      (∀ j, i < j → j ≤ n → a (j + 1) ≠ m) → i % 2 ≠ (n + 1) % 2) :
    a (n + 1 + 1) ≤ m := by
  apply b_le_of_ok (n := n + 1) (m := m)
  refine ⟨hm, ?_, ?_⟩
  · intro i hi
    have hin : i < n := by simpa using hi
    rw [tab_getD (by omega), tab_getD (by omega), tab_last]
    exact hedges i hin
  · intro i hi heq hlast
    have hin : i ≤ n := by rw [tab_length] at hi; omega
    rw [tab_getD (by omega)] at heq
    simp only [tab_length]
    apply hparity i hin heq
    intro j hij hjn
    have hj : j < (tab (n + 1)).length := by simp; omega
    have h := hlast j hij hj
    rw [tab_getD (by omega)] at h
    exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L116-L121 (via LTS Wiki)
lemma pair_injective : Function.Injective (fun i => (a (i + 1), a (i + 1 + 1))) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (pair_ne hij h)
  · exact hij
  · exact False.elim (pair_ne hij h.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L136-L139 (via LTS Wiki)
private lemma afterFinite {S : Set ℕ} (h : S.Finite) :
    ∃ N : ℕ, ∀ i ≥ N, i ∉ S := by
  obtain ⟨B, hB⟩ := h.bddAbove
  exact ⟨B + 1, fun i hi hS => (show ¬ i ≤ B by omega) (hB hS)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93ce043e0eccabe2062840f8fc0f41986b13b379/reductions/oeis-a291712.R1.lean#L263-L280 (via LTS Wiki)
private lemma blockedTail (x y : ℕ) (hy : 1 ≤ y)
    (missing : ∀ i, a (i + 1) = x → a (i + 1 + 1) ≠ y) :
    ∃ N : ℕ, ∀ i ≥ N, a (i + 1) = x →
      ∃ j ≤ i, a (j + 1) = y ∧ (∀ k, j < k → k ≤ i → a (k + 1) ≠ y) ∧
        j % 2 = (i + 1) % 2 := by
  have finite : {i : ℕ | a (i + 1) = x ∧ a (i + 1 + 1) < y}.Finite := by
    apply Set.Finite.of_injOn (f := fun i : ℕ => a (i + 1 + 1)) (t := {j | j < y})
    · exact fun _ h => h.2
    · intro i hi j hj h
      exact pair_injective (Prod.ext (hi.1.trans hj.1.symm) h)
    · exact Set.finite_lt_nat _
  obtain ⟨N, hN⟩ := afterFinite finite
  refine ⟨N, ?_⟩
  intro i hi hix
  by_contra! unblocked
  have hmin := greedy hy (fun j _ h => missing j (congrArg Prod.fst h |>.trans hix)
    (congrArg Prod.snd h)) unblocked
  exact hN i hi ⟨hix, lt_of_le_of_ne hmin (missing i hix)⟩

/-- No one symbol acquires a lead tending to infinity over another.
The bound may depend on the pair, and is required only cofinally. -/
def H1 : Prop :=
  ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x ≠ y →
    let d := fun n : ℕ => ∑ i ∈ Finset.range n,
      (if a (i + 1) = y then (1 : ℤ) else if a (i + 1) = x then -1 else 0)
    ∃ B : ℤ, ∀ N : ℕ, ∃ n ≥ N, d n ≤ B

/-- On every tail the range of the count difference has diameter at
least two. The two times are deliberately NOT required in order. -/
def H2 : Prop :=
  ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x ≠ y →
    let d := fun n : ℕ => ∑ i ∈ Finset.range n,
      (if a (i + 1) = y then (1 : ℤ) else if a (i + 1) = x then -1 else 0)
    ∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, d i + 2 ≤ d j

/-- A one-sided bound on losses converts undirected oscillation to
escape to positive infinity. No assumption on individual increments. -/
theorem drift (d : ℕ → ℤ) (N : ℕ)
    (loss : ∀ i ≥ N, ∀ j ≥ i, d i ≤ d j + 1)
    (osc : ∀ n : ℕ, ∃ i ≥ n, ∃ j ≥ n, d i + 2 ≤ d j) :
    ∀ B : ℤ, ∃ n : ℕ, ∀ t ≥ n, B < d t := by
  have rise (k : ℕ) : ∃ t ≥ N, d N + (k : ℤ) ≤ d t := by
    induction k with
    | zero => exact ⟨N,le_rfl,by simp⟩
    | succ k ih =>
      obtain ⟨t,ht,high⟩ := ih
      obtain ⟨i,hi,j,hj,diff⟩ := osc t
      have := loss t ht i hi
      exact ⟨j,by omega,by omega⟩
  intro B
  obtain ⟨n,hn,high⟩ := rise (B + 2 - d N).toNat
  exact ⟨n,fun t ht => by have := loss n hn t ht; omega⟩

/-- The two premises are purely about the counting process. If there
is a deficit of one at the end of the current interval, its last
relevant symbol was x. Another x without an intervening y is banned. -/
theorem one_sided (s : ℕ → ℕ) (x y N : ℕ) (ne : x ≠ y)
    (apart : ∀ i ≥ N, ∀ j > i, s i = x → s j = x →
      (∀ k, i < k → k < j → s k ≠ x) → ∃ k, i < k ∧ k < j ∧ s k = y) :
    let d := fun n : ℕ => ∑ i ∈ Finset.range n,
      (if s i = y then (1 : ℤ) else if s i = x then -1 else 0)
    ∀ i ≥ N, ∀ j ≥ i, d i ≤ d j + 1 := by
  intro d i hi j hj
  have aux (t : ℕ) (ht : i ≤ t) :
      d i ≤ d t + 1 ∧ (d t < d i → ∃ p, i ≤ p ∧ p < t ∧ s p = x ∧
        ∀ q, p < q → q < t → s q ≠ x ∧ s q ≠ y) := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨by omega,fun h => (lt_irrefl _ h).elim⟩
    | succ t ht ih =>
      have step : d (t+1) = d t +
          (if s t = y then (1 : ℤ) else if s t = x then -1 else 0) :=
        Finset.sum_range_succ _ _
      by_cases tx : s t = x
      · have ge : d i ≤ d t := by
          by_contra! h
          obtain ⟨p,hp,hpt,px,clear⟩ := ih.2 h
          obtain ⟨k,pk,kt,ky⟩ := apart p (hi.trans hp) t hpt px tx
            (fun k a' b' => (clear k a' b').1)
          exact (clear k pk kt).2 ky
        rw [if_neg (tx.symm ▸ ne : s t ≠ y),if_pos tx] at step
        exact ⟨by omega,fun _ => ⟨t,ht,by omega,tx,fun q hq hqt => by omega⟩⟩
      by_cases ty : s t = y
      · rw [if_pos ty] at step
        have := ih.1
        exact ⟨by omega,fun h => by omega⟩
      rw [if_neg ty,if_neg tx,add_zero] at step
      refine ⟨step.symm ▸ ih.1,fun h => ?_⟩
      obtain ⟨p,hp,hpt,px,clear⟩ := ih.2 (by omega)
      refine ⟨p,hp,by omega,px,fun q pq qt => ?_⟩
      by_cases e : q = t
      · exact e.symm ▸ And.intro tx ty
      exact clear q pq (by omega)
  exact (aux j hj).1

/-- A missing ordered pair forces a one-sided count bound on every
sufficiently late interval, including intervals much shorter than the
age of the sequence. -/
theorem separation (x y : ℕ) (hy : 1 ≤ y) (ne : x ≠ y)
    (missing : ∀ i, a (i + 1) = x → a (i + 1 + 1) ≠ y) :
    let d := fun n : ℕ => ∑ i ∈ Finset.range n,
      (if a (i + 1) = y then (1 : ℤ) else if a (i + 1) = x then -1 else 0)
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, d i ≤ d j + 1 := by
  obtain ⟨N,blocked⟩ := blockedTail x y hy missing
  refine ⟨N,one_sided (fun t => a (t+1)) x y N ne ?_⟩
  intro i hi j ij xi xj gap
  have alt := alternate ij (xi.trans xj.symm) (fun k ik kj => by
    rw [xj]
    exact gap k ik kj)
  obtain ⟨p,pi,py,lp,ep⟩ := blocked i hi xi
  obtain ⟨q,qj,qy,lq,eq⟩ := blocked j (by omega) xj
  have qbig : i < q := by
    by_contra! h
    rcases lt_trichotomy p q with l|l|l
    · exact lp q l h qy
    · omega
    · exact lq p l (by omega) py
  have qlt : q < j := lt_of_le_of_ne qj (fun e => ne (xj.symm.trans (e ▸ qy)))
  exact ⟨q,qbig,qlt,qy⟩

theorem distinct_pair (bal : H1) (osc : H2) (x y : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (ne : x ≠ y) :
    ∃ i, a (i + 1) = x ∧ a (i + 1 + 1) = y := by
  by_contra! miss
  obtain ⟨N,loss⟩ := separation x y hy ne miss
  obtain ⟨B,hB⟩ := bal x y hx hy ne
  obtain ⟨n,hn⟩ := drift _ N loss (osc x y hx hy ne) B
  obtain ⟨t,ht,low⟩ := hB n
  exact not_lt_of_ge low (hn t ht)

/-- Distinct outgoing targets already supply the late visits needed
to force the diagonal, without any extra recurrence hypothesis. -/
theorem diagonal_pair (bal : H1) (osc : H2) (x : ℕ) (hx : 1 ≤ x) :
    ∃ i, a (i + 1) = x ∧ a (i + 1 + 1) = x := by
  by_contra! miss
  obtain ⟨N,blocked⟩ := blockedTail x x hx miss
  let z := x + (tab (N+1)).sum + 1
  obtain ⟨i,xi,zi⟩ := distinct_pair bal osc x z hx (by unfold z; omega) (by unfold z; omega)
  have late : N ≤ i := by
    by_contra! early
    have h := getD_le_sum (tab (N+1)) (i+1)
    rw [tab_getD (show i+1 < N+1 by omega),zi] at h
    unfold z at h
    omega
  obtain ⟨j,ji,_,last,eq⟩ := blocked i late xi
  have : j = i := le_antisymm ji (le_of_not_gt (fun h => last i h le_rfl xi))
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291712.main := by
  intro bal osc x y hx hy
  obtain ⟨i,xi,yi⟩ : ∃ i, a (i + 1) = x ∧ a (i + 1 + 1) = y := by
    by_cases ne : x = y
    · subst y
      exact diagonal_pair bal osc x hx
    exact distinct_pair bal osc x y hx hy ne
  refine ⟨i+1,⟨by omega,xi,yi⟩,?_⟩
  rintro j ⟨hj,xj,yj⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have h : r = i := pair_injective (Prod.ext (xj.trans xi.symm) (yj.trans yi.symm))
  omega

end OMA.R_oeis_a291712_R2
