import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1_H2_R1

-- Reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1.H2.R1.H2.R1.H1.R1 of step SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1.H2.R1.H2.R1.H1
-- Credit: @erubboli

/-!
Bounded integer tests for the subcubic tournament anti-Sidorenko problem.
At precision N an orientation need only handle matrices of order at most N
with nonnegative integer entries and A(i,j)+A(j,i)=2N. In particular this
is a finite test at each N, and the orientation may vary with N.

A recurrent orientation passes all real fractional-tournament tests by
rounding complementary entries together and taking a limit in each fixed
finite sum of products. We then invoke the parent reduction's sampling
theorem `g6` by @Magicalliuning (#348627). The two inputs separate trees
with at most one cubic
vertex (paths and three-arm spiders) from trees with multiple branches.
For the spider case see Chen–Clemen–Noel, arXiv:2605.14138, Theorem 1.7.
-/

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset LimitObjects Filter
open scoped Topology Classical

/-- Integer tests with at most one branching vertex. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj], T.IsTree → 15 ≤ Fintype.card V →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    (∀ v, T.degree v ≤ 3) → (∀ v w, T.degree v = 3 → T.degree w = 3 → v = w) →
    ∀ N : ℕ, ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ m : ℕ, 0 < m → m ≤ N → ∀ A : Fin m → Fin m → ℕ,
        (∀ i j, A i j + A j i = 2*N) →
        (∑ f : V → Fin m, ∏ e ∈ digraphEdgeFinset D, A (f e.1) (f e.2)) ≤
          N^T.edgeFinset.card * m^Fintype.card V

/-- Integer tests with two distinct branching vertices. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj], T.IsTree → 15 ≤ Fintype.card V →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    (∀ v, T.degree v ≤ 3) → (∃ v w, T.degree v = 3 ∧ T.degree w = 3 ∧ v ≠ w) →
    ∀ N : ℕ, ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ m : ℕ, 0 < m → m ≤ N → ∀ A : Fin m → Fin m → ℕ,
        (∀ i j, A i j + A j i = 2*N) →
        (∑ f : V → Fin m, ∏ e ∈ digraphEdgeFinset D, A (f e.1) (f e.2)) ≤
          N^T.edgeFinset.card * m^Fintype.card V

lemma rounded {m : ℕ} (A : Fin m → Fin m → ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j + A j i = 1) :
    ∃ B : ℕ → Fin m → Fin m → ℕ, (∀ N i j, B N i j + B N j i = 2*N) ∧
      ∀ i j, Tendsto (fun N => (B N i j : ℝ)/(2*N)) atTop (𝓝 (A i j)) := by
  let low (N : ℕ) (i j : Fin m) := ⌊A i j * (2*N)⌋₊
  have bound (N : ℕ) (i j : Fin m) : low N i j ≤ 2*N := by
    have h1 : A i j ≤ 1 := by linarith [hs i j,ha j i]
    have h : (low N i j : ℝ) ≤ 2*N := (Nat.floor_le
      (mul_nonneg (ha i j) (by positivity : (0:ℝ) ≤ 2*N))).trans
        (mul_le_of_le_one_left (by positivity) h1)
    exact_mod_cast h
  have lim (i j : Fin m) : Tendsto (fun N : ℕ => (low N i j:ℝ)/(2*N)) atTop (𝓝 (A i j)) := by
    have ht : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    exact (tendsto_nat_floor_mul_div_atTop (ha i j)).comp ht
  let B (N : ℕ) (i j : Fin m) := if i = j then N else if i < j then low N i j else 2*N - low N j i
  refine ⟨B,?_,?_⟩
  · intro N i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [B,h.ne,h.ne',h,not_lt.mpr h.le, Nat.add_sub_of_le (bound N i j)]
    · simp [B,two_mul]
    · simp [B,h.ne,h.ne',h,not_lt.mpr h.le, Nat.sub_add_cancel (bound N j i)]
  · intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simpa only [B,if_neg h.ne,if_pos h] using lim i j
    · have hdiag : A i i = 1/2 := by linarith [hs i i]
      rw [hdiag]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      simp only [B,if_pos rfl]
      field_simp
    · rw [show A i j = 1 - A j i by linarith [hs i j]]
      apply (tendsto_const_nhds.sub (lim j i)).congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      simp only [B,if_neg h.ne',if_neg (not_lt.mpr h.le),Nat.cast_sub (bound N j i)]
      push_cast
      field_simp

lemma scaled_bound {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] {m N : ℕ} (hN : 0 < N) (B : Fin m → Fin m → ℕ)
    (h : (∑ f : V → Fin m, ∏ e ∈ digraphEdgeFinset D, B (f e.1) (f e.2)) ≤
      N^(digraphEdgeFinset D).card * m^Fintype.card V) :
    (∑ f : V → Fin m, ∏ e ∈ digraphEdgeFinset D, (B (f e.1) (f e.2):ℝ)/(2*N)) ≤
      (1/2:ℝ)^(digraphEdgeFinset D).card * (m:ℝ)^Fintype.card V := by
  simp_rw [prod_div_distrib,prod_const,← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (N:ℝ)^(digraphEdgeFinset D).card * (m:ℝ)^Fintype.card V := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,Nat.cast_prod] using
        (Nat.cast_le (α := ℝ)).mpr h
    _ = _ := by rw [mul_right_comm,← mul_pow]; ring_nf

/-- A cofinal family of exact integer tests on a fixed orientation gives
the bound on every fractional tournament. -/
lemma real_bound {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj]
    (test : ∃ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ N → ∀ A : Fin m → Fin m → ℕ,
      (∀ i j, A i j + A j i = 2*N) →
      (∑ f : V → Fin m, ∏ e ∈ digraphEdgeFinset D, A (f e.1) (f e.2)) ≤
        N^(digraphEdgeFinset D).card * m^Fintype.card V)
    (m : ℕ) (hm : 0 < m) (A : Fin m → Fin m → ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j + A j i = 1) :
    (∑ f : V → Fin m, ∏ e ∈ digraphEdgeFinset D, A (f e.1) (f e.2)) ≤
      (1/2:ℝ)^(digraphEdgeFinset D).card * (m:ℝ)^Fintype.card V := by
  obtain ⟨B,he,hl⟩ := rounded A ha hs
  have lim : Tendsto (fun N : ℕ => ∑ f : V → Fin m, ∏ e ∈ digraphEdgeFinset D,
      (B N (f e.1) (f e.2):ℝ)/(2*N)) atTop
      (𝓝 (∑ f : V → Fin m, ∏ e ∈ digraphEdgeFinset D, A (f e.1) (f e.2))) := by
    apply tendsto_finsetSum
    intro f _
    exact tendsto_finsetProd _ (fun e _ => hl (f e.1) (f e.2))
  apply le_of_tendsto_of_frequently lim
  exact (test.and_eventually (eventually_ge_atTop m)).mono fun N h =>
    scaled_bound D (hm.trans_le h.2) (B N) (h.1 m hm h.2 _ (he N))

lemma recurrent_choice {X : Type} [Finite X] (P : ℕ → X → Prop)
    (h : ∀ N, ∃ x, P N x) : ∃ x, ∃ᶠ N in atTop, P N x := by
  choose f hf using h
  obtain ⟨x,hx⟩ := Finite.exists_infinite_fiber f
  have occurs : ∃ᶠ N in atTop, f N = x := Nat.frequently_atTop_iff_infinite.mpr
    (Set.infinite_coe_iff.mp hx)
  exact ⟨x,occurs.mono fun N he => he ▸ hf N⟩

open OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1_H2_R1
  (g6 aq em)

theorem main : H1 → H2 → OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ V fv de T dt tree size _ _ noCherry deg
  let P (N : ℕ) (D : Digraph V) := D.IsOrientation T ∧
    ∀ m : ℕ, 0 < m → m ≤ N → ∀ A : Fin m → Fin m → ℕ,
      (∀ i j, A i j + A j i = 2*N) →
      (∑ f : V → Fin m, ∏ e ∈ digraphEdgeFinset D, A (f e.1) (f e.2)) ≤
        N^T.edgeFinset.card * m^Fintype.card V
  have allN : ∀ N, ∃ D, P N D := by
    by_cases hb : ∀ v w, T.degree v = 3 → T.degree w = 3 → v = w
    · exact h₁ T tree size noCherry deg hb
    · push Not at hb
      exact h₂ T tree size noCherry deg hb
  obtain ⟨D,hD⟩ := recurrent_choice P allN
  obtain ⟨N,hN⟩ := hD.exists
  have orient := hN.1
  have he : (digraphEdgeFinset D).card = T.edgeFinset.card := by convert em orient
  have loops (v : V) : ¬ D.Adj v v := fun h => T.loopless.irrefl v (orient.1 v v h)
  refine ⟨D,orient,fun W => ?_⟩
  rw [← he]
  refine g6 D loops ?_ W
  rw [aq]
  intro m hm F
  obtain ⟨A,ha,hs⟩ := F
  refine real_bound D ?_ m (Nat.pos_of_ne_zero hm.out) A ha hs
  rw [he]
  exact hD.mono fun _ h => h.2

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1_H2_R1_H1_R1
