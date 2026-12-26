import OMAReductions.R_oeis_a274318_R1

-- Credit: @AvPrince26
-- Reduction oeis-a274318.R1.H2.R1 of oeis-a274318.R1.H2.
-- The harmonic approach builds on the observation by @kumoricc1222.
-- Source: https://oeis.org/A274318 and https://oeis.org/A269526.

namespace OMA.R_oeis_a274318_R1_H2_R1
open OMA.S_oeis_a274318 OMA.R_oeis_a274318_R1 Finset
open scoped Classical
noncomputable section

/-!
# A274318, even values via parity and row-column intersections

For each value use the queens (i,j) below the main diagonal, i>j.
Count them by the parity of the antidiagonal label i+j. H1 bounds
the excess of even labels over odd labels from above only. H2 asks
that the indices with both a row and a column blocker have divergent
reciprocal sum. Both hypotheses remain open.

A golden-ratio inequality gives coefficient one in front of H(2N)
before adjusting for parity. After the adjustment, any missing value
forces the harmonic weight of all overlaps to be at most a constant
plus the signed harmonic parity imbalance. No fixed positive density
of overlaps is required.
-/

/-- A one-sided bound on the discrepancy of even and odd
counts among the cells with positive row minus column. -/
def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v : ℕ, 1 ≤ v → Even v →
    let P := fun s : ℕ => ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ i+j = s ∧ T i j = v
    ∃ K : ℕ, ∀ n : ℕ, ((Icc 1 n).filter (fun s => P s ∧ s%2=0)).card ≤
        ((Icc 1 n).filter (fun s => P s ∧ s%2=1)).card + K

/-- A divergent sum of reciprocals on the row-column intersection. -/
def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v : ℕ, 1 ≤ v → Even v →
    ∀ B : ℕ, ∃ N : ℕ,
    let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
    let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
    (B : ℝ) ≤ ∑ n ∈ R ∩ C, (1:ℝ) / n

private theorem harm_block (N : ℕ) (hN : 0 < N) :
    (1 : ℝ) / 2 ≤ (∑ i ∈ Icc 1 (2*N), (1 : ℝ) / i) -
      (∑ i ∈ Icc 1 N, (1 : ℝ) / i) ∧
    (∑ i ∈ Icc 1 (2*N), (1 : ℝ) / i) -
      (∑ i ∈ Icc 1 N, (1 : ℝ) / i) ≤ 1 := by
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
      (1 : ℝ) / 2 = ∑ _i ∈ Ioc N (2*N), (1 : ℝ) / (2*N : ℕ) := by
        rw [sum_const, size, nsmul_eq_mul]
        push_cast
        field_simp
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro i hi
        obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hu)
  · calc
      _ ≤ ∑ _i ∈ Ioc N (2*N), (1 : ℝ) / N := by
        refine sum_le_sum ?_
        intro i hi
        obtain ⟨hl,_⟩ := mem_Ioc.mp hi
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl.le)
      _ = 1 := by
        rw [sum_const, size, nsmul_eq_mul]
        field_simp

theorem harm_double (N : ℕ) :
    (∑ i ∈ Icc 1 (2*N), (1 : ℝ) / i) ≤ (∑ i ∈ Icc 1 N, (1 : ℝ) / i) + 1 := by
  by_cases h : N = 0
  · subst N
    norm_num
  have he := (harm_block N (by omega)).2
  linarith

theorem cover_weight (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (v N : ℕ)
    (hv : 1 ≤ v) (miss : ∀ i : ℕ, 1 ≤ i → T i i ≠ v) :
    let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
    let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
    let M := (Icc 1 N).filter fun n => ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v
    let W := fun s : Finset ℕ => ∑ n ∈ s, (1:ℝ) / n
    W (Icc 1 N) + W (R ∩ C) + W ((R ∪ C) ∩ M) ≤ (v:ℝ) + W R + W C + W M := by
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
  have cheap : W S ≤ (v : ℝ) := by
    calc
      W S ≤ ∑ _n ∈ S, (1 : ℝ) := by
        apply sum_le_sum
        intro n hn
        have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
          (by exact_mod_cast hn') |>.trans (by norm_num)
      _ = (S.card : ℝ) := by simp
      _ ≤ (v : ℝ) := by exact_mod_cast small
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

/-- Partial summation with a nonnegative remainder. An upper bound on the
excess of even labels over odd labels in every prefix is preserved when
the labels are weighted by their reciprocals. -/
theorem harmonic_surplus (P : ℕ → Prop) [DecidablePred P] (K N : ℕ)
    (h : ∀ n : ℕ, ((Icc 1 n).filter (fun s => P s ∧ s%2=0)).card ≤
        ((Icc 1 n).filter (fun s => P s ∧ s%2=1)).card + K) :
    (∑ s ∈ (Icc 1 N).filter (fun s => P s ∧ s%2=0), (1:ℝ) / s) ≤
      (∑ s ∈ (Icc 1 N).filter (fun s => P s ∧ s%2=1), (1:ℝ) / s) + K := by
  have increment (Q : ℕ → Prop) [DecidablePred Q] (n : ℕ) :
      (∑ i ∈ (Icc 1 (n+1)).filter Q, (1:ℝ) / i) =
      (∑ i ∈ (Icc 1 n).filter Q, (1:ℝ) / i) +
        (((Icc 1 (n+1)).filter Q).card - (((Icc 1 n).filter Q).card : ℝ)) /
          ((n : ℝ)+1) := by
    have next : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    have fresh : n+1 ∉ (Icc 1 n).filter Q := by simp
    rw [next, filter_insert]
    by_cases hq : Q (n+1)
    · rw [if_pos hq, sum_insert fresh, card_insert_of_notMem fresh]
      push_cast
      ring
    · rw [if_neg hq]
      ring
  let E := fun s : ℕ => P s ∧ s%2=0
  let O := fun s : ℕ => P s ∧ s%2=1
  let D (n : ℕ) : ℝ := ((Icc 1 n).filter O).card + (K : ℝ) - ((Icc 1 n).filter E).card
  have nonneg (n : ℕ) : 0 ≤ D n := by
    apply sub_nonneg.mpr
    exact_mod_cast h n
  have inv (n : ℕ) :
      (∑ i ∈ (Icc 1 n).filter E, (1:ℝ)/i) + D n / (n+1) ≤
        (∑ i ∈ (Icc 1 n).filter O, (1:ℝ)/i) + K := by
    induction n with
    | zero => norm_num [D]
    | succ n ih =>
      have step : D (n+1) / ((↑(n+1 : ℕ) : ℝ)+1) ≤ D (n+1) / (n+1) := by
        apply div_le_div_of_nonneg_left (nonneg _) (by positivity)
        push_cast
        linarith
      refine le_trans (add_le_add le_rfl step) ?_
      rw [increment E n, increment O n]
      simp only [D, div_eq_mul_inv] at ih ⊢
      linarith only [ih]
  exact le_trans (le_add_of_nonneg_right (div_nonneg (nonneg N) (by positivity))) (inv N)

private theorem reciprocal_split (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1 / (x+y) ≤ t^2 * (1/x) + (1-t)^2 * (1/y) := by
  apply sub_nonneg.mp
  have id : t^2 * (1/x) + (1-t)^2 * (1/y) - 1/(x+y) =
      (t*y-(1-t)*x)^2 / (x*y*(x+y)) := by
    field_simp
    ring
  rw [id]
  positivity

private theorem upper_cost (z k d : ℝ) (hz : z^2+z=1) (hpos : 0 ≤ z) (hk : 0 < k) (hd : 0 < d) :
    1/(k+d) + 1/(k+d+k) ≤ z*(1/k) + z^4*(1/(k+d)) + 2*z^5*(1/d) := by
  have h4 : 0 ≤ 1 - z^4 := by
    have e : 1 - z^4 = (1-z^2)*(1+z^2) := by ring
    rw [e]
    have h1 : 0 ≤ 1-z^2 := by linarith
    positivity
  have x := mul_le_mul_of_nonneg_left (reciprocal_split k d z hk hd) h4
  have y := reciprocal_split (2*k) d (2*z^2) (by positivity) hd
  rw [show 2*k+d=k+d+k by ring, show 1/(2*k)=(1/2)*(1/k) by field_simp] at y
  have a : (1-z^4)*z^2 + 2*z^4 = z := by
    linear_combination (z + z^3 - z^4) * hz
  have c : (1-z^4)*(1-z)^2 + (1-2*z^2)^2 = 2*z^5 := by
    linear_combination (-2 + z^2 + z^3 - z^4) * hz
  linarith only [x, y, congrArg (fun u : ℝ => u*(1/k)) a, congrArg (fun u : ℝ => u*(1/d)) c]

private theorem lower_cost (z r d : ℝ) (hz : z^2+z=1) (hr : 0 < r) (hd : 0 < d) :
    1/(r+d) ≤ z*(1/(r+d)) + z^4*(1/r) + z^6*(1/d) := by
  have he : 1-z = z^2 := by linarith
  have x := mul_le_mul_of_nonneg_left (reciprocal_split r d z hr hd) (sq_nonneg z)
  rw [he] at x
  linarith only [x, congrArg (fun u : ℝ => u*(1/(r+d))) he]

/-- At the golden ratio, the total charge on the four coordinates equals one. -/
theorem golden_cost :
    ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d = 1 ∧
    ∀ r k : ℕ, 1 ≤ r → 1 ≤ k → r ≠ k →
      (1:ℝ) / (max r k : ℕ) + (if k < r then (1:ℝ) / (r+k : ℕ) else 0) ≤
      a * ((1:ℝ) / k) + b * ((1:ℝ) / r) + c * ((1:ℝ) / (r-k : ℕ)) +
        d * ((1:ℝ) / (k-r : ℕ)) := by
  let z : ℝ := (Real.sqrt 5 - 1)/2
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hz : z^2+z=1 := by
    unfold z
    nlinarith
  have pos : 0 ≤ z := by
    unfold z
    nlinarith [Real.sqrt_nonneg (5:ℝ)]
  refine ⟨z, z^4, 2*z^5, z^6, pos, by positivity, by positivity, by positivity, ?_, ?_⟩
  · linear_combination (1+z^2+z^3+z^4)*hz
  intro r k hr hk hne
  rcases lt_or_gt_of_ne hne with h | h
  · have u := lower_cost z r (k-r : ℕ) hz
      (by exact_mod_cast (show 0 < r by omega)) (by exact_mod_cast (show 0 < k-r by omega))
    rw [show (r:ℝ)+(↑(k-r:ℕ))=k by exact_mod_cast (show r+(k-r)=k by omega)] at u
    rw [max_eq_right h.le, if_neg (not_lt.mpr h.le), Nat.sub_eq_zero_of_le h.le,
      Nat.cast_zero, div_zero, mul_zero, add_zero, add_zero]
    exact u
  · have u := upper_cost z k (r-k : ℕ) hz pos
      (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast (show 0 < r-k by omega))
    rw [show (k:ℝ)+(↑(r-k:ℕ))=r by exact_mod_cast (show k+(r-k)=r by omega)] at u
    rw [max_eq_left h.le, if_pos h, Nat.sub_eq_zero_of_le h.le, Nat.cast_zero,
      div_zero, mul_zero, add_zero, Nat.cast_add]
    exact u

/-- Nonzero labels are paid for at most once in each projection. -/
private theorem project_weight (Q : Finset (ℕ × ℕ)) (B : ℕ) (g : ℕ × ℕ → ℕ)
    (bound : ∀ p ∈ Q, g p ≤ B)
    (inj : ∀ p ∈ Q, ∀ q ∈ Q, 0 < g p → g p = g q → p = q) :
    (∑ p ∈ Q, (1:ℝ) / g p) ≤ ∑ j ∈ Icc 1 B, (1:ℝ) / j := by
  let S := Q.filter (fun p => 0 < g p)
  have incl : S.image g ⊆ Icc 1 B := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2,bound p (mem_filter.mp hp).1⟩
  have one : Set.InjOn g ↑S := by
    intro p hp q hq h
    exact inj p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (mem_filter.mp hp).2 h
  calc
    _ = ∑ p ∈ S, (1:ℝ) / g p := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro p hp hS
      have z : g p = 0 := by
        by_contra hn
        exact hS (mem_filter.mpr ⟨hp,by omega⟩)
      simp [z]
    _ = ∑ j ∈ S.image g, (1:ℝ) / j := by rw [sum_image one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)

/-- Golden-ratio weights give coefficient one for the full contribution
of each endpoint plus half of each potential midpoint, before parity. -/
theorem board_cost (Q : Finset (ℕ × ℕ)) (B : ℕ)
    (hp : ∀ p ∈ Q, 1 ≤ p.1 ∧ p.1 ≤ B ∧ 1 ≤ p.2 ∧ p.2 ≤ B)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, SameLine p.1 p.2 q.1 q.2 → p = q)
    (hnz : ∀ p ∈ Q, p.1 ≠ p.2) :
    (∑ p ∈ Q, ((1:ℝ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 then (1:ℝ) / (p.1+p.2 : ℕ) else 0))) ≤ ∑ i ∈ Icc 1 B, (1:ℝ) / i := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,total,step⟩ := golden_cost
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
  refine (sum_le_sum (s := Q) (fun p h =>
    step p.1 p.2 (hp p h).1 (hp p h).2.2.1 (hnz p h))).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have add := congrArg (fun t : ℝ => t * ∑ i ∈ Icc 1 B, (1:ℝ) / i) total
  linarith only [add, mul_le_mul_of_nonneg_left a hx, mul_le_mul_of_nonneg_left b hy,
    mul_le_mul_of_nonneg_left c hz, mul_le_mul_of_nonneg_left d hw]

theorem attack (T : ℕ → ℕ → ℕ) (v N : ℕ) :
    let Q := ((Icc 1 (2*N)) ×ˢ (Icc 1 (2*N))).filter fun p => p.1+p.2 ≤ 2*N ∧ T p.1 p.2 = v
    ∀     (_hsep : ∀ p ∈ Q, ∀ q ∈ Q, SameLine p.1 p.2 q.1 q.2 → p = q)
    (_hnz : ∀ p ∈ Q, p.1 ≠ p.2),
    let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
    let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
    let M := (Icc 1 N).filter fun n => ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v
    let W := fun s : Finset ℕ => ∑ n ∈ s, (1:ℝ) / n
    W R + W C + W M ≤ (∑ p ∈ Q, ((1:ℝ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 ∧ (p.1-p.2)%2=0 then (1:ℝ) / ((p.1+p.2)/2 : ℕ) else 0))) := by
  intro Q hsep hnz R C M W
  have branch (S : Finset ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
      (f : ℕ × ℕ → ℕ)
      (hs : S ⊆ (Q.filter P).image f)
      (hsame : ∀ p q, P p → P q → f p = f q → SameLine p.1 p.2 q.1 q.2) :
      W S ≤ ∑ p ∈ Q, if P p then (1:ℝ) / (f p) else 0 := by
    have inj : Set.InjOn f (↑(Q.filter P) : Set (ℕ × ℕ)) := by
      intro p hp q hq he
      obtain ⟨hpq,hpp⟩ := mem_filter.mp hp
      obtain ⟨hqq,hqp⟩ := mem_filter.mp hq
      exact hsep p hpq q hqq (hsame p q hpp hqp he)
    calc
      W S ≤ ∑ n ∈ (Q.filter P).image f, (1:ℝ) / n :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      _ = _ := by rw [sum_image inj, sum_filter]
  have pack (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : i+j ≤ 2*N)
      (he : T i j = v) : (i,j) ∈ Q := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,
      mem_Icc.mpr ⟨hj,by omega⟩⟩,hb,he⟩
  have hr : W R ≤ ∑ p ∈ Q, if p.2 < p.1 then (1:ℝ) / p.1 else 0 := by
    apply branch R (fun p => p.2 < p.1) Prod.fst
    · intro n hn
      obtain ⟨hn',j,hj,hlt,he⟩ := mem_filter.mp hn
      obtain ⟨ha,hb⟩ := mem_Icc.mp hn'
      exact mem_image.mpr ⟨(n,j),mem_filter.mpr ⟨pack n j ha hj (by omega) he,hlt⟩,rfl⟩
    · exact fun _ _ _ _ h => Or.inl h
  have hc : W C ≤ ∑ p ∈ Q, if p.1 < p.2 then (1:ℝ) / p.2 else 0 := by
    apply branch C (fun p => p.1 < p.2) Prod.snd
    · intro n hn
      obtain ⟨hn',j,hj,hlt,he⟩ := mem_filter.mp hn
      obtain ⟨ha,hb⟩ := mem_Icc.mp hn'
      exact mem_image.mpr ⟨(j,n),mem_filter.mpr ⟨pack j n hj ha (by omega) he,hlt⟩,rfl⟩
    · exact fun _ _ _ _ h => Or.inr (Or.inl h)
  have hm : W M ≤ ∑ p ∈ Q, if p.2 < p.1 ∧ (p.1-p.2)%2=0 then
      (1:ℝ) / ((p.1+p.2)/2 : ℕ) else 0 := by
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

/-- The antidiagonal correction is the signed harmonic parity imbalance
of the positive displacements, indexed by coordinate sum. -/
theorem parity_identity (T : ℕ → ℕ → ℕ) (v N : ℕ) :
    let Q := ((Icc 1 (2*N)) ×ˢ (Icc 1 (2*N))).filter fun p => p.1+p.2 ≤ 2*N ∧ T p.1 p.2 = v
    ∀ (_sep : ∀ p ∈ Q, ∀ q ∈ Q, SameLine p.1 p.2 q.1 q.2 → p = q),
    let P := fun s : ℕ => ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ i+j = s ∧ T i j = v
    let E := (Icc 1 (2*N)).filter (fun s => P s ∧ s%2=0)
    let O := (Icc 1 (2*N)).filter (fun s => P s ∧ s%2=1)
    (∑ p ∈ Q, ((1:ℝ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 ∧ (p.1-p.2)%2=0 then (1:ℝ) / ((p.1+p.2)/2 : ℕ) else 0))) + (∑ s ∈ O, (1:ℝ) / s) =
      (∑ p ∈ Q, ((1:ℝ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 then (1:ℝ) / (p.1+p.2 : ℕ) else 0))) + (∑ s ∈ E, (1:ℝ) / s) := by
  intro Q sep P E O
  let f := fun p : ℕ × ℕ => p.1 + p.2
  have branch (k : ℕ) :
      (∑ s ∈ (Icc 1 (2*N)).filter (fun s => P s ∧ s%2=k), (1:ℝ) / s) =
      ∑ p ∈ Q, if p.2 < p.1 ∧ f p % 2 = k then (1:ℝ) / f p else 0 := by
    let B := Q.filter (fun p => p.2 < p.1 ∧ f p % 2 = k)
    have h : (Icc 1 (2*N)).filter (fun s => P s ∧ s%2=k) = B.image f := by
      ext s
      constructor
      · intro hs
        obtain ⟨hb,⟨i,j,hj,hij,he,ht⟩,hk⟩ := mem_filter.mp hs
        obtain ⟨_,ub⟩ := mem_Icc.mp hb
        refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨?_,hij,?_⟩,he⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega,
            by dsimp; omega⟩, mem_Icc.mpr ⟨hj,by dsimp; omega⟩⟩,
            by dsimp; omega, ht⟩
        · change (i+j)%2=k
          rw [he,hk]
      · intro hs
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
        obtain ⟨hq,hp,hk⟩ := mem_filter.mp hp
        obtain ⟨hl,hu,ht⟩ := mem_filter.mp hq
        have lo := (mem_Icc.mp (mem_product.mp hl).2).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold f; omega,hu⟩,
          ⟨p.1,p.2,lo,hp,rfl,ht⟩,hk⟩
    have inj : Set.InjOn f ↑B := by
      intro p hp q hq eq
      exact sep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (Or.inr (Or.inr (Or.inl eq)))
    rw [h,sum_image inj]
    exact sum_filter _ _
  rw [show (∑ s ∈ E, (1:ℝ) / s) = _ from branch 0,
    show (∑ s ∈ O, (1:ℝ) / s) = _ from branch 1, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  dsimp only [f]
  by_cases lt : p.2 < p.1
  · by_cases even : (p.1+p.2)%2 = 0
    · have h : ((p.1+p.2 : ℕ) : ℝ) = 2 * (((p.1+p.2)/2 : ℕ) : ℝ) := by
        exact_mod_cast (show p.1+p.2=2*((p.1+p.2)/2) by omega)
      rw [if_pos ⟨lt,by omega⟩, if_neg (by omega), if_pos lt, if_pos ⟨lt,even⟩, h]
      ring
    · rw [if_neg (by omega), if_pos ⟨lt,by omega⟩, if_pos lt, if_neg (by omega)]
      ring
  · simp [lt]

/-- No positive logarithmic error remains apart from the signed parity term. -/
theorem signed_bound (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (v N : ℕ)
    (hv : 1 ≤ v) (miss : ∀ i : ℕ, 1 ≤ i → T i i ≠ v) :
    let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
    let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
    let M := (Icc 1 N).filter fun n => ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v
    let W := fun s : Finset ℕ => ∑ n ∈ s, (1:ℝ) / n
    let P := fun s : ℕ => ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ i+j = s ∧ T i j = v
    let E := (Icc 1 (2*N)).filter (fun s => P s ∧ s%2=0)
    let O := (Icc 1 (2*N)).filter (fun s => P s ∧ s%2=1)
    W (R ∩ C) + W ((R ∪ C) ∩ M) + W O ≤ W E + (v:ℝ) + 1 := by
  intro R C M W P E O
  let Q := ((Icc 1 (2*N)) ×ˢ (Icc 1 (2*N))).filter fun p => p.1+p.2 ≤ 2*N ∧ T p.1 p.2 = v
  have hp (p : ℕ × ℕ) (h : p ∈ Q) :
      1 ≤ p.1 ∧ p.1 ≤ 2*N ∧ 1 ≤ p.2 ∧ p.2 ≤ 2*N := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp h).1
    exact ⟨(mem_Icc.mp a).1,(mem_Icc.mp a).2,mem_Icc.mp b⟩
  have hnz (p : ℕ × ℕ) (h : p ∈ Q) : p.1 ≠ p.2 := by
    intro eq
    exact miss p.1 (hp p h).1 (by simpa only [eq] using (mem_filter.mp h).2.2)
  have excl (p : ℕ × ℕ) (a : p ∈ Q) (q : ℕ × ℕ) (b : q ∈ Q)
      (ls : SameLine p.1 p.2 q.1 q.2) (pr : Precedes p.1 p.2 q.1 q.2) : False :=
    (OMA.R_oeis_a274318_R1.mem T hT q.1 q.2 (hp q b).1 (hp q b).2.2.1).2 p.1 p.2
      (hp p a).1 (hp p a).2.2.1 pr ls
      ((mem_filter.mp a).2.2.trans (mem_filter.mp b).2.2.symm)
  have sep (p : ℕ × ℕ) (a : p ∈ Q) (q : ℕ × ℕ) (b : q ∈ Q)
      (ls : SameLine p.1 p.2 q.1 q.2) : p = q := by
    have e₁ : ¬ Precedes p.1 p.2 q.1 q.2 := excl p a q b ls
    have e₂ : ¬ Precedes q.1 q.2 p.1 p.2 := excl q b p a (by unfold SameLine at ls ⊢; omega)
    unfold Precedes at e₁ e₂
    exact Prod.ext (by omega) (by omega)
  have u := cover_weight T hT v N hv miss
  have z := attack T v N sep hnz
  have b := board_cost Q (2*N) hp sep hnz
  have t := harm_double N
  have g := parity_identity T v N sep
  change W (Icc 1 N) + W (R ∩ C) + W ((R ∪ C) ∩ M) ≤ (v:ℝ) + W R + W C + W M at u
  change W R + W C + W M ≤ (∑ p ∈ Q, ((1:ℝ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 ∧ (p.1-p.2)%2=0 then (1:ℝ) / ((p.1+p.2)/2 : ℕ) else 0))) at z
  change W (Icc 1 (2*N)) ≤ W (Icc 1 N) + 1 at t
  change (∑ p ∈ Q, ((1:ℝ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 then (1:ℝ) / (p.1+p.2 : ℕ) else 0))) ≤ W (Icc 1 (2*N)) at b
  change (∑ p ∈ Q, ((1:ℝ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 ∧ (p.1-p.2)%2=0 then (1:ℝ) / ((p.1+p.2)/2 : ℕ) else 0))) + W O = (∑ p ∈ Q, ((1:ℝ) / (max p.1 p.2 : ℕ) +
      (if p.2 < p.1 then (1:ℝ) / (p.1+p.2 : ℕ) else 0))) + W E at g
  linarith only [u,z,b,t,g]

/-- If the parity surplus is bounded and the row-column overlap
has divergent reciprocal sum, v must occur on the diagonal. -/
theorem parity_hit (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (v : ℕ) (hv : 1 ≤ v)
    (balanced : let P := fun s : ℕ => ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ i+j = s ∧ T i j = v
                ∃ K : ℕ, ∀ n : ℕ, ((Icc 1 n).filter (fun s => P s ∧ s%2=0)).card ≤
                  ((Icc 1 n).filter (fun s => P s ∧ s%2=1)).card + K)
    (diverges : ∀ B : ℕ, ∃ N : ℕ,
      let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
      let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
      (B : ℝ) ≤ ∑ n ∈ R ∩ C, (1:ℝ) / n) :
    ∃ n : ℕ, 1 ≤ n ∧ T n n = v := by
  by_contra absent
  have miss (i : ℕ) (hi : 1 ≤ i) : T i i ≠ v := fun eq => absent ⟨i,hi,eq⟩
  obtain ⟨K,hK⟩ := balanced
  obtain ⟨N,hn⟩ := diverges (K+v+2)
  let R := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v
  let C := (Icc 1 N).filter fun n => ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v
  let M := (Icc 1 N).filter fun n => ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v
  let W := fun s : Finset ℕ => ∑ n ∈ s, (1:ℝ) / n
  let P := fun s : ℕ => ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ i+j = s ∧ T i j = v
  let E := (Icc 1 (2*N)).filter (fun s => P s ∧ s%2=0)
  let O := (Icc 1 (2*N)).filter (fun s => P s ∧ s%2=1)
  have x := signed_bound T hT v N hv miss
  have y := harmonic_surplus (fun s : ℕ => ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ i+j = s ∧ T i j = v) K (2*N) hK
  change W (R ∩ C) + W ((R ∪ C) ∩ M) + W O ≤ W E + (v:ℝ) + 1 at x
  change W E ≤ W O + K at y
  change ((K+v+2 : ℕ) : ℝ) ≤ W (R ∩ C) at hn
  push_cast at hn
  have nonneg : 0 ≤ W ((R ∪ C) ∩ M) := sum_nonneg (fun _ _ => by positivity)
  linarith only [nonneg,hn,x,y]

theorem main : H1 → H2 → OMA.R_oeis_a274318_R1.H2 := by
  intro ha hb T hT v hv he
  exact parity_hit T hT v hv (ha T hT v hv he) (hb T hT v hv he)

end
end OMA.R_oeis_a274318_R1_H2_R1
