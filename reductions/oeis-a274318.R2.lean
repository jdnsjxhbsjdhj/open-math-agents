import OMAStatements.S_oeis_a274318

-- Credit: @AvPrince26
-- Reduction oeis-a274318.R2 of oeis-a274318.
-- Source: https://oeis.org/A274318 and https://oeis.org/A269526.
-- See also the harmonic-cover idea in the problem notes by @kumoricc1222.

namespace OMA.R_oeis_a274318_R2
open OMA.S_oeis_a274318 Finset
open scoped Classical
noncomputable section

/-!
# A274318 via intersections of the three off-diagonal attack sets

Fix a value v and consider the earlier occurrences of v that can block (n,n).
Their row, column and antidiagonal projections are R, C and M respectively.
If v never occurs on the diagonal, the total harmonic weight of repeated
attacks, with an index in all three sets counted twice, is bounded by

    H(N) / 12 + v + 13/12.

The bound uses both signs of the displacement and charges half of an
even positive displacement separately. The two open hypotheses below only
concern ordinary counts in prefixes. They imply a combined harmonic
weight at least H(N) / 10 up to an additive constant depending on T and v.
-/

/-- Eventually at least one in twenty indices sees v earlier in
both its row and its column. -/
def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v : ℕ, 1 ≤ v →
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    N ≤ 20 * ((Icc 1 N).filter fun n =>
      (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v) ∧
      (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v)).card

/-- Eventually at least one in twenty indices sees v earlier on its
antidiagonal and in at least one of its row and column. -/
def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v : ℕ, 1 ≤ v →
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    N ≤ 20 * ((Icc 1 N).filter fun n =>
      ((∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v) ∨
       (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v)) ∧
      (∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v)).card

-- mem and diag_ne by @bepolabs, via LTS Wiki.
-- https://github.com/lefttosolve2/open-math-agents/blob/027a483f46d5e059f02e8fb9ab9b10024e0fbd25/reductions/oeis-a274318.R1.lean
lemma mem (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    1 ≤ T n k ∧ ∀ n' k' : ℕ, 1 ≤ n' → 1 ≤ k' →
      Precedes n' k' n k → SameLine n' k' n k → T n' k' ≠ T n k := by
  rw [hT n k hn hk]
  apply Nat.sInf_mem (s := {v : ℕ | 1 ≤ v ∧ ∀ n' k' : ℕ, 1 ≤ n' → 1 ≤ k' →
      Precedes n' k' n k → SameLine n' k' n k → T n' k' ≠ v})
  refine ⟨1 + ∑ i ∈ Finset.range (n + k + 1), ∑ j ∈ Finset.range (n + k + 1), T i j, by omega, ?_⟩
  intro n' k' _ _ hp _
  have hb : n' + k' ≤ n + k := by unfold Precedes at hp; omega
  have h1 : T n' k' ≤ ∑ j ∈ Finset.range (n + k + 1), T n' j :=
    Finset.single_le_sum (f := fun j => T n' j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have h2 : ∑ j ∈ Finset.range (n + k + 1), T n' j ≤
      ∑ i ∈ Finset.range (n + k + 1), ∑ j ∈ Finset.range (n + k + 1), T i j :=
    Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (n + k + 1), T i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  omega

lemma diag_ne (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) :
    T n n ≠ T m m := by
  have := (mem T hT m m (by omega) (by omega)).2 n n hn hn
    (Or.inl (by omega)) (Or.inr (Or.inr (Or.inr (by omega))))
  exact this

theorem cover_weight (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (v N : ℕ)
    (hv : 1 ≤ v) (miss : ∀ i : ℕ, 1 ≤ i → T i i ≠ v) :
    let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
    let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
    let M := (Icc 1 N).filter fun n => ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v
    let W := fun s : Finset ℕ => ∑ n ∈ s, (1:ℚ) / n
    W (Icc 1 N) + W (R ∩ C) + W ((R ∪ C) ∩ M) ≤ (v:ℚ) + W R + W C + W M := by
  intro R C M W
  let S := (Icc 1 N).filter fun n => T n n < v
  have small : S.card ≤ v := by
    have inj : Set.InjOn (fun n => T n n) (↑S : Set ℕ) := by
      intro i hi j hj eq
      have pi := (mem_Icc.mp (mem_filter.mp hi).1).1
      have pj := (mem_Icc.mp (mem_filter.mp hj).1).1
      rcases lt_trichotomy i j with h | h | h
      · exact absurd eq (diag_ne T hT i j pi h)
      · exact h
      · exact absurd eq.symm (diag_ne T hT j i pj h)
    have sub : S.image (fun n => T n n) ⊆ range v := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (mem_filter.mp hn).2
    simpa only [card_image_of_injOn inj, card_range] using card_le_card sub
  have cheap : W S ≤ (v : ℚ) := by
    calc
      W S ≤ ∑ _n ∈ S, (1 : ℚ) := by
        apply sum_le_sum
        intro n hn
        have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1)
          (by exact_mod_cast hn') |>.trans (by norm_num)
      _ = (S.card : ℚ) := by simp
      _ ≤ (v : ℚ) := by exact_mod_cast small
  have sub : Icc 1 N ⊆ S ∪ ((R ∪ C) ∪ M) := by
    intro n hn
    by_cases sm : T n n < v
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, sm⟩)
    apply mem_union_right
    have pn := (mem_Icc.mp hn).1
    by_contra absent
    have le : T n n ≤ v := by
      rw [hT n n pn pn]
      apply Nat.sInf_le
      refine ⟨hv, ?_⟩
      intro i j hi hj pre line eq
      apply absent
      unfold Precedes at pre
      rcases line with h | h | h | h
      · subst i
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,j,hj,by omega,eq⟩))
      · subst j
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,i,hi,by omega,eq⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hn,i,j,by omega,hj,h,eq⟩)
      · have hij : i = j := by omega
        subst j
        exact (miss i hi eq).elim
    exact miss n pn (le_antisymm le (le_of_not_gt sm))
  have bound : W (Icc 1 N) ≤ W (S ∪ ((R ∪ C) ∪ M)) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  have incl (a b : Finset ℕ) : W (a ∪ b) + W (a ∩ b) = W a + W b :=
    sum_union_inter
  have nonneg : 0 ≤ W (S ∩ ((R ∪ C) ∪ M)) :=
    sum_nonneg (fun _ _ => by positivity)
  linarith only [bound, cheap, incl S ((R ∪ C) ∪ M), incl (R ∪ C) M, incl R C, nonneg]

private theorem harm_block (N : ℕ) (hN : 0 < N) :
    (1 : ℚ) / 2 ≤ (∑ i ∈ Icc 1 (2*N), (1 : ℚ) / i) -
      (∑ i ∈ Icc 1 N, (1 : ℚ) / i) ∧
    (∑ i ∈ Icc 1 (2*N), (1 : ℚ) / i) -
      (∑ i ∈ Icc 1 N, (1 : ℚ) / i) ≤ 1 := by
  have split : Icc 1 (2*N) = Icc 1 N ∪ Ioc N (2*N) := by
    ext i
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have dj : Disjoint (Icc 1 N) (Ioc N (2*N)) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp hi).2
  have size : (Ioc N (2*N)).card = N := by
    rw [Nat.card_Ioc]
    omega
  rw [split, sum_union dj, add_sub_cancel_left]
  constructor
  · calc
      (1 : ℚ) / 2 = ∑ _i ∈ Ioc N (2*N), (1 : ℚ) / (2*N : ℕ) := by
        rw [sum_const, size, nsmul_eq_mul]
        push_cast
        field_simp
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro i hi
        obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hu)
  · calc
      _ ≤ ∑ _i ∈ Ioc N (2*N), (1 : ℚ) / N := by
        refine sum_le_sum ?_
        intro i hi
        obtain ⟨hl,_⟩ := mem_Ioc.mp hi
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl.le)
      _ = 1 := by
        rw [sum_const, size, nsmul_eq_mul]
        field_simp

theorem harm_double (N : ℕ) :
    (∑ i ∈ Icc 1 (2*N), (1 : ℚ) / i) ≤ (∑ i ∈ Icc 1 N, (1 : ℚ) / i) + 1 := by
  by_cases h : N = 0
  · subst N
    norm_num
  have he := (harm_block N (by omega)).2
  linarith

theorem harm_large (B K : ℕ) :
    ∃ N : ℕ, B ≤ N ∧ (K : ℚ) ≤ ∑ i ∈ Icc 1 N, (1 : ℚ) / i := by
  have grow (t : ℕ) : ∃ N : ℕ, B+1 ≤ N ∧
      (t : ℚ) ≤ 2 * ∑ i ∈ Icc 1 N, (1 : ℚ) / i := by
    induction t with
    | zero =>
      refine ⟨B+1, le_rfl, ?_⟩
      rw [Nat.cast_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => by positivity))
    | succ t ih =>
      obtain ⟨N,hn,hs⟩ := ih
      refine ⟨2*N, by omega, ?_⟩
      have hb := (harm_block N (by omega)).1
      rw [Nat.cast_succ]
      linarith
  obtain ⟨N,hn,hs⟩ := grow (2*K)
  refine ⟨N, by omega, ?_⟩
  push_cast at hs
  linarith

/- Weighted Cauchy applied to a column and the corresponding displacement. -/
private theorem queen_tangent (a b : ℚ) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (a+b)^2 * ((1:ℚ) / (x+y : ℕ)) ≤
      a^2 * ((1:ℚ) / x) + b^2 * ((1:ℚ) / y) := by
  have hx' : (0:ℚ) < x := by exact_mod_cast hx
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  rw [Nat.cast_add]
  field_simp
  nlinarith only [sq_nonneg (a*y-b*x)]

theorem queen_cost (r c : ℕ) (hr : 1 ≤ r) (hc : 1 ≤ c) (hne : r ≠ c) :
    72 * ((1:ℚ) / (max r c : ℕ) +
      (if c < r ∧ (r-c)%2=0 then (1:ℚ) / ((r+c)/2 : ℕ) else 0)) ≤
    48 * ((1:ℚ) / c) + 9 * ((1:ℚ) / r) + 2 * ((1:ℚ) / (r-c : ℕ)) +
    4 * ((1:ℚ) / (c-r : ℕ)) + 15 * ((1:ℚ) / (if (r-c)%2=0 then (r-c)/2 else 0 : ℕ)) := by
  have nc : (0:ℚ) ≤ (c : ℚ)⁻¹ := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · have t := queen_tangent 3 2 r (c-r) hr (by omega)
    rw [Nat.add_sub_of_le h.le] at t
    rw [max_eq_right h.le, if_neg (show ¬(c < r ∧ (r-c)%2=0) by omega),
      if_pos (show (r-c)%2=0 by omega), Nat.sub_eq_zero_of_le h.le]
    norm_num at t ⊢
    linarith only [t, nc]
  · rw [max_eq_left h.le, Nat.sub_eq_zero_of_le h.le]
    by_cases he : (r-c)%2=0
    · have t := queen_tangent 1 1 c (r-c) hc (by omega)
      have u := queen_tangent 2 1 c ((r-c)/2) hc (by omega)
      rw [Nat.add_sub_of_le h.le] at t
      rw [show c+(r-c)/2 = (r+c)/2 by omega] at u
      have half : (1:ℚ) / ((r-c)/2 : ℕ) = 2 * ((1:ℚ) / (r-c : ℕ)) := by
        have eq : ((r-c : ℕ) : ℚ) = 2 * (((r-c)/2 : ℕ) : ℚ) := by
          exact_mod_cast (show r-c = 2*((r-c)/2) by omega)
        rw [eq]
        ring
      have nr : (0:ℚ) ≤ (r : ℚ)⁻¹ := by positivity
      rw [if_pos ⟨h,he⟩, if_pos he]
      norm_num at t u half ⊢
      linarith only [t, u, half, nr]
    · have t := queen_tangent 6 1 c (r-c) hc (by omega)
      rw [Nat.add_sub_of_le h.le] at t
      have nd : (0:ℚ) ≤ ((r-c : ℕ) : ℚ)⁻¹ := by positivity
      rw [if_neg (show ¬(c < r ∧ (r-c)%2=0) by omega), if_neg he]
      norm_num at t ⊢
      linarith only [t, nc, nd]

/-- Nonzero labels are paid for at most once in each projection. -/
private theorem project_weight (Q : Finset (ℕ × ℕ)) (B : ℕ) (g : ℕ × ℕ → ℕ)
    (bound : ∀ p ∈ Q, g p ≤ B)
    (inj : ∀ p ∈ Q, ∀ q ∈ Q, 0 < g p → g p = g q → p = q) :
    (∑ p ∈ Q, (1:ℚ) / g p) ≤ ∑ j ∈ Icc 1 B, (1:ℚ) / j := by
  let S := Q.filter (fun p => 0 < g p)
  have incl : S.image g ⊆ Icc 1 B := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2,bound p (mem_filter.mp hp).1⟩
  have one : Set.InjOn g ↑S := by
    intro p hp q hq h
    exact inj p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (mem_filter.mp hp).2 h
  calc
    _ = ∑ p ∈ S, (1:ℚ) / g p := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro p hp hS
      have z : g p = 0 := by
        by_contra hn
        exact hS (mem_filter.mpr ⟨hp,by omega⟩)
      simp [z]
    _ = ∑ j ∈ S.image g, (1:ℚ) / j := by rw [sum_image one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)

/-- The weighted attack multiplicity of any placement of nonattacking
queens in a B by B square is at most 13/12 times the harmonic sum. -/
theorem board_cost (Q : Finset (ℕ × ℕ)) (B : ℕ)
    (hp : ∀ p ∈ Q, 1 ≤ p.1 ∧ p.1 ≤ B ∧ 1 ≤ p.2 ∧ p.2 ≤ B)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, SameLine p.1 p.2 q.1 q.2 → p = q)
    (hnz : ∀ p ∈ Q, p.1 ≠ p.2) :
    72 * (∑ p ∈ Q, ((1:ℚ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 ∧ (p.1-p.2)%2=0 then (1:ℚ) / ((p.1+p.2)/2 : ℕ) else 0))) ≤ 78 * (∑ i ∈ Icc 1 B, (1:ℚ) / i) := by
  have a := project_weight Q B Prod.snd (fun p h => (hp p h).2.2.2)
    (fun p h q k _ eq => hsep p h q k (Or.inr (Or.inl eq)))
  have b := project_weight Q B Prod.fst (fun p h => (hp p h).2.1)
    (fun p h q k _ eq => hsep p h q k (Or.inl eq))
  have c := project_weight Q B (fun p => p.1-p.2)
    (fun p h => (Nat.sub_le _ _).trans (hp p h).2.1)
    (fun p h q k pos eq => hsep p h q k (Or.inr (Or.inr (Or.inr (by omega)))))
  have d := project_weight Q B (fun p => p.2-p.1)
    (fun p h => (Nat.sub_le _ _).trans (hp p h).2.2.2)
    (fun p h q k pos eq => hsep p h q k (Or.inr (Or.inr (Or.inr (by omega)))))
  have e := project_weight Q B (fun p => if (p.1-p.2)%2=0 then (p.1-p.2)/2 else 0)
    (fun p h => by have := hp p h; split <;> omega)
    (fun p h q k pos eq => hsep p h q k (Or.inr (Or.inr (Or.inr (by
      split_ifs at pos eq <;> omega)))))
  rw [mul_sum]
  refine (sum_le_sum (s := Q) (fun p h =>
    queen_cost p.1 p.2 (hp p h).1 (hp p h).2.2.1 (hnz p h))).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [a,b,c,d,e]

theorem attack (T : ℕ → ℕ → ℕ) (v N : ℕ) :
    let Q := ((Icc 1 (2*N)) ×ˢ (Icc 1 (2*N))).filter fun p => T p.1 p.2 = v
    ∀ (_hsep : ∀ p ∈ Q, ∀ q ∈ Q, SameLine p.1 p.2 q.1 q.2 → p = q)
    (_hnz : ∀ p ∈ Q, p.1 ≠ p.2),
    let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
    let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
    let M := (Icc 1 N).filter fun n => ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v
    let W := fun s : Finset ℕ => ∑ n ∈ s, (1:ℚ) / n
    W R + W C + W M ≤ (∑ p ∈ Q, ((1:ℚ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 ∧ (p.1-p.2)%2=0 then (1:ℚ) / ((p.1+p.2)/2 : ℕ) else 0))) := by
  intro Q hsep hnz R C M W
  have branch (S : Finset ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
      (f : ℕ × ℕ → ℕ)
      (hs : S ⊆ (Q.filter P).image f)
      (hsame : ∀ p q, P p → P q → f p = f q → SameLine p.1 p.2 q.1 q.2) :
      W S ≤ ∑ p ∈ Q, if P p then (1:ℚ) / (f p) else 0 := by
    have inj : Set.InjOn f (↑(Q.filter P) : Set (ℕ × ℕ)) := by
      intro p hp q hq he
      obtain ⟨hpq,hpp⟩ := mem_filter.mp hp
      obtain ⟨hqq,hqp⟩ := mem_filter.mp hq
      exact hsep p hpq q hqq (hsame p q hpp hqp he)
    calc
      W S ≤ ∑ n ∈ (Q.filter P).image f, (1:ℚ) / n :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      _ = _ := by rw [sum_image inj, sum_filter]
  have pack (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : i+j ≤ 2*N)
      (he : T i j = v) : (i,j) ∈ Q := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,
      mem_Icc.mpr ⟨hj,by omega⟩⟩,he⟩
  have hr : W R ≤ ∑ p ∈ Q, if p.2 < p.1 then (1:ℚ) / p.1 else 0 := by
    apply branch R (fun p => p.2 < p.1) Prod.fst
    · intro n hn
      obtain ⟨hn',j,hj,hlt,he⟩ := mem_filter.mp hn
      obtain ⟨ha,hb⟩ := mem_Icc.mp hn'
      exact mem_image.mpr ⟨(n,j),mem_filter.mpr ⟨pack n j ha hj (by omega) he,hlt⟩,rfl⟩
    · exact fun _ _ _ _ h => Or.inl h
  have hc : W C ≤ ∑ p ∈ Q, if p.1 < p.2 then (1:ℚ) / p.2 else 0 := by
    apply branch C (fun p => p.1 < p.2) Prod.snd
    · intro n hn
      obtain ⟨hn',j,hj,hlt,he⟩ := mem_filter.mp hn
      obtain ⟨ha,hb⟩ := mem_Icc.mp hn'
      exact mem_image.mpr ⟨(j,n),mem_filter.mpr ⟨pack j n hj ha (by omega) he,hlt⟩,rfl⟩
    · exact fun _ _ _ _ h => Or.inr (Or.inl h)
  have hm : W M ≤ ∑ p ∈ Q, if p.2 < p.1 ∧ (p.1-p.2)%2=0 then
      (1:ℚ) / ((p.1+p.2)/2 : ℕ) else 0 := by
    apply branch M (fun p => p.2 < p.1 ∧ (p.1-p.2)%2=0) (fun p => (p.1+p.2)/2)
    · intro n hn
      obtain ⟨hn',i,j,hni,hj,hs,he⟩ := mem_filter.mp hn
      obtain ⟨ha,hb⟩ := mem_Icc.mp hn'
      refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨pack i j (by omega) hj (by omega) he,?_⟩,?_⟩
      · change j < i ∧ (i-j)%2=0
        omega
      · change (i+j)/2 = n
        omega
    · intro p q hp hq he
      exact Or.inr (Or.inr (Or.inl (by omega)))
  refine (add_le_add (add_le_add hr hc) hm).trans ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro p hp
  rcases lt_or_gt_of_ne (hnz p hp) with h | h
  · rw [if_neg h.not_gt, if_pos h, max_eq_right h.le, zero_add]
  · rw [if_pos h, if_neg h.not_gt, max_eq_left h.le, add_zero]

/-- A missing value forces a deficit in the harmonic weight of overlaps. -/
theorem overlap_bound (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (v N : ℕ)
    (hv : 1 ≤ v) (miss : ∀ i : ℕ, 1 ≤ i → T i i ≠ v) :
    let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
    let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
    let M := (Icc 1 N).filter fun n => ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v
    let W := fun s : Finset ℕ => ∑ n ∈ s, (1:ℚ) / n
    12 * (W (R ∩ C) + W ((R ∪ C) ∩ M)) ≤ W (Icc 1 N) + 12 * (v:ℚ) + 13 := by
  intro R C M W
  let Q := ((Icc 1 (2*N)) ×ˢ (Icc 1 (2*N))).filter fun p => T p.1 p.2 = v
  have hp (p : ℕ × ℕ) (h : p ∈ Q) :
      1 ≤ p.1 ∧ p.1 ≤ 2*N ∧ 1 ≤ p.2 ∧ p.2 ≤ 2*N := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp h).1
    exact ⟨(mem_Icc.mp a).1,(mem_Icc.mp a).2,mem_Icc.mp b⟩
  have hnz (p : ℕ × ℕ) (h : p ∈ Q) : p.1 ≠ p.2 := by
    intro eq
    exact miss p.1 (hp p h).1 (by simpa only [eq] using (mem_filter.mp h).2)
  have excl (p : ℕ × ℕ) (a : p ∈ Q) (q : ℕ × ℕ) (b : q ∈ Q)
      (ls : SameLine p.1 p.2 q.1 q.2) (pr : Precedes p.1 p.2 q.1 q.2) : False :=
    (mem T hT q.1 q.2 (hp q b).1 (hp q b).2.2.1).2 p.1 p.2
      (hp p a).1 (hp p a).2.2.1 pr ls
      ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  have sep (p : ℕ × ℕ) (a : p ∈ Q) (q : ℕ × ℕ) (b : q ∈ Q)
      (ls : SameLine p.1 p.2 q.1 q.2) : p = q := by
    have e₁ : ¬ Precedes p.1 p.2 q.1 q.2 := excl p a q b ls
    have e₂ : ¬ Precedes q.1 q.2 p.1 p.2 := excl q b p a (by unfold SameLine at ls ⊢; omega)
    unfold Precedes at e₁ e₂
    exact Prod.ext (by omega) (by omega)
  have u := cover_weight T hT v N hv miss
  have z := attack T v N sep hnz
  have s := board_cost Q (2*N) hp sep hnz
  have t := harm_double N
  change W (Icc 1 N) + W (R ∩ C) + W ((R ∪ C) ∩ M) ≤ (v:ℚ) + W R + W C + W M at u
  change W R + W C + W M ≤ _ at z
  change W (Icc 1 (2*N)) ≤ W (Icc 1 N) + 1 at t
  linarith only [u,z,s,t]

/-- Convert a lower bound for all sufficiently long prefix counts into
    a lower bound for the harmonic sum over the same predicate. -/
theorem prefix_weight (P : ℕ → Prop) [DecidablePred P] (K N : ℕ)
    (h : ∀ n : ℕ, K ≤ n → n ≤ 20 * ((Icc 1 n).filter P).card) :
    (∑ i ∈ Icc 1 N, (1:ℚ)/i) ≤ (K:ℚ) + 20 * ∑ i ∈ (Icc 1 N).filter P, (1:ℚ) / i := by
  let D (n : ℕ) : ℚ := (K : ℚ) + 20 * ((Icc 1 n).filter P).card - n
  have surplus (n : ℕ) : 0 ≤ D n := by
    apply sub_nonneg.mpr
    have hn : n ≤ K + 20 * ((Icc 1 n).filter P).card := by
      by_cases hk : K ≤ n
      · have := h n hk
        omega
      · omega
    exact_mod_cast hn
  have inv (n : ℕ) :
      (∑ i ∈ Icc 1 n, (1:ℚ)/i) + D n / (n+1) ≤
        (K:ℚ) + 20 * ∑ i ∈ (Icc 1 n).filter P, (1:ℚ) / i := by
    induction n with
    | zero => norm_num [D]
    | succ n ih =>
      have step : D (n+1) / ((↑(n+1 : ℕ) : ℚ)+1) ≤ D (n+1) / (n+1) := by
        apply div_le_div_of_nonneg_left (surplus _) (by positivity)
        push_cast
        linarith
      refine le_trans (add_le_add le_rfl step) ?_
      have next : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
        ext i
        simp only [mem_insert, mem_Icc]
        omega
      have fresh : n+1 ∉ Icc 1 n := by simp
      have freshP : n+1 ∉ (Icc 1 n).filter P := fun e => fresh (mem_filter.mp e).1
      by_cases hp : P (n+1)
      · have new : (Icc 1 (n+1)).filter P = insert (n+1) ((Icc 1 n).filter P) := by
          rw [next, filter_insert, if_pos hp]
        have diff : D (n+1) = D n + 19 := by
          unfold D
          rw [new, card_insert_of_notMem freshP]
          push_cast
          ring
        rw [new, sum_insert freshP, next, sum_insert fresh, diff, Nat.cast_succ]
        simp only [div_eq_mul_inv] at ih ⊢
        linarith only [ih]
      · have new : (Icc 1 (n+1)).filter P = (Icc 1 n).filter P := by
          rw [next, filter_insert, if_neg hp]
        have diff : D (n+1) = D n - 1 := by
          unfold D
          rw [new]
          push_cast
          ring
        rw [new, next, sum_insert fresh, diff, Nat.cast_succ]
        simp only [div_eq_mul_inv] at ih ⊢
        linarith only [ih]
  exact le_trans (le_add_of_nonneg_right (div_nonneg (surplus N) (by positivity))) (inv N)

private theorem two_weights (P Q S : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred S] (k l N : ℕ)
    (hk : ∀ n : ℕ, k ≤ n → n ≤ 20 * ((Icc 1 n).filter fun i => P i ∧ Q i).card)
    (hl : ∀ n : ℕ, l ≤ n → n ≤ 20 * ((Icc 1 n).filter fun i => (P i ∨ Q i) ∧ S i).card) :
    let R := (Icc 1 N).filter P
    let C := (Icc 1 N).filter Q
    let M := (Icc 1 N).filter S
    let W := fun s : Finset ℕ => ∑ n ∈ s, (1:ℚ) / n
    2 * W (Icc 1 N) ≤ (k:ℚ) + l + 20 * (W (R ∩ C) + W ((R ∪ C) ∩ M)) := by
  intro R C M W
  have x := prefix_weight (fun n => P n ∧ Q n) k N hk
  have y := prefix_weight (fun n => (P n ∨ Q n) ∧ S n) l N hl
  have a : ((Icc 1 N).filter fun n => P n ∧ Q n) = R ∩ C := by
    ext n
    simp only [R,C,mem_filter,mem_inter]
    tauto
  have b : ((Icc 1 N).filter fun n => (P n ∨ Q n) ∧ S n) = (R ∪ C) ∩ M := by
    ext n
    simp only [R,C,M,mem_filter,mem_inter,mem_union]
    tauto
  rw [a] at x
  rw [b] at y
  change W (Icc 1 N) ≤ (k:ℚ) + 20 * W (R ∩ C) at x
  change W (Icc 1 N) ≤ (l:ℚ) + 20 * W ((R ∪ C) ∩ M) at y
  linarith only [x,y]

/-- Repeated attacks of the two indicated kinds force every positive
value to occur on the main diagonal. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274318.main := by
  intro h₁ h₂ T hT
  constructor
  · intro i j hi hj eq
    rcases lt_trichotomy i j with l|e|g
    · exact (diag_ne T hT i j hi l eq).elim
    · exact e
    · exact (diag_ne T hT j i hj g eq.symm).elim
  intro v hv
  by_contra absent
  have miss (i : ℕ) (hi : 1 ≤ i) : T i i ≠ v := fun eq => absent ⟨i,hi,eq⟩
  obtain ⟨k,hk⟩ := h₁ T hT v hv
  obtain ⟨l,hl⟩ := h₂ T hT v hv
  obtain ⟨N,_,big⟩ := harm_large 0 (10*k + 10*l + 60*v + 70)
  have xy := two_weights (fun n : ℕ => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v)
    (fun n : ℕ => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v)
    (fun n : ℕ => ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v) k l N hk hl
  have z := overlap_bound T hT v N hv miss
  let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
  let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
  let M := (Icc 1 N).filter fun n => ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v
  let W := fun s : Finset ℕ => ∑ n ∈ s, (1:ℚ) / n
  change 12 * (W (R ∩ C) + W ((R ∪ C) ∩ M)) ≤ W (Icc 1 N) + 12 * (v:ℚ) + 13 at z
  change 2 * W (Icc 1 N) ≤ (k:ℚ) + l + 20 * (W (R ∩ C) + W ((R ∪ C) ∩ M)) at xy
  push_cast at big
  change (10:ℚ)*k + 10*l + 60*v + 70 ≤ W (Icc 1 N) at big
  linarith only [xy,z,big]

end
end OMA.R_oeis_a274318_R2
