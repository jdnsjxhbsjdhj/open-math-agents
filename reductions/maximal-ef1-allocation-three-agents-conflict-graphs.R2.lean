import OMAStatements.S_maximal_ef1_allocation_three_agents_conflict_graphs

/-!
A reduction to positive integral utilities and two questions about the
partitions balanced for a single agent. A partition is balanced for an
agent when that agent would accept any of its three positions.
-/

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2

open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
  (IsFeasible IsMaximal IsEF1)

/-- Find a balanced maximal partition for one common integral utility. -/
def H1 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin m → ℕ),
    (∀ g, 0 < w g) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (i j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w h : ℝ)) ≤ ∑ h ∈ B r k, (w h : ℝ)) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w g : ℝ)) A

/-- Resolve the case of three conflicting sets of balanced partitions.
Each agent has a balanced partition. On every partition balanced for
one agent, both other agents strictly prefer one and the same position
to both alternatives even after any single deletion from it. -/
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ),
    (∀ i g, 0 < w i g) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (i j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w i h : ℝ)) ≤ ∑ h ∈ B r k, (w i h : ℝ)) →
    (∀ i, ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w i g : ℝ)) A) →
    (∀ (i : Fin 3) (A : Fin 3 → Finset (Fin m)), IsFeasible G A → IsMaximal G A →
      IsEF1 (fun _ g => (w i g : ℝ)) A →
      ∃ r : Fin 3, ∀ j : Fin 3, j ≠ i → ∀ s : Fin 3, s ≠ r →
        A r ≠ ∅ ∧ ∀ g ∈ A r,
          (∑ h ∈ A s, (w j h : ℝ)) < ∑ h ∈ (A r).erase g, (w j h : ℝ)) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun i g => (w i g : ℝ)) A

lemma first_pick {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) :
    ∃ X : Finset (Fin m), X ⊆ S ∧ X.card ≤ 1 ∧
      ∀ g ∈ S, w g ≤ ∑ h ∈ X, w h := by
  rcases S.eq_empty_or_nonempty with e | ne
  · subst S
    exact ⟨∅, by simp⟩
  obtain ⟨x, hx, best⟩ := Finset.exists_max_image S w ne
  refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, ?_⟩
  intro g hg
  rw [Finset.sum_singleton]
  exact best g hg

lemma three_picks {m : ℕ} (v : Fin 3 → Fin m → ℝ) (U : Finset (Fin m)) :
    ∃ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      ∀ g ∈ U, (∀ i, g ∉ P i) → ∀ i, v i g ≤ ∑ h ∈ P i, v i h := by
  obtain ⟨X, hx, cx, bx⟩ := first_pick (v 0) U
  obtain ⟨Y, hy, cy, byy⟩ := first_pick (v 1) (U \ X)
  obtain ⟨Z, hz, cz, bz⟩ := first_pick (v 2) ((U \ X) \ Y)
  have dxy : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro g gx gy
    exact (Finset.mem_sdiff.mp (hy gy)).2 gx
  have dxz : Disjoint X Z := by
    rw [Finset.disjoint_left]
    intro g gx gz
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hz gz)).1).2 gx
  have dyz : Disjoint Y Z := by
    rw [Finset.disjoint_left]
    intro g gy gz
    exact (Finset.mem_sdiff.mp (hz gz)).2 gy
  refine ⟨![X, Y, Z], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hx, cx⟩
    · exact ⟨fun g hg => (Finset.mem_sdiff.mp (hy hg)).1, cy⟩
    · exact ⟨fun g hg => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hz hg)).1).1, cz⟩
  · intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (h rfl).elim
      | exact dxy
      | exact dxy.symm
      | exact dxz
      | exact dxz.symm
      | exact dyz
      | exact dyz.symm
  intro g hg h i
  have hX : g ∈ U \ X := Finset.mem_sdiff.mpr ⟨hg, h 0⟩
  have hY : g ∈ (U \ X) \ Y := Finset.mem_sdiff.mpr ⟨hX, h 1⟩
  fin_cases i
  · exact bx g hg
  · exact byy g hX
  · exact bz g hY

lemma bounded_completion {m : ℕ} (G : SimpleGraph (Fin m))
    (v : Fin 3 → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g) (U : Finset (Fin m))
    (complete : ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) :
    ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 v A := by
  obtain ⟨P, hp, hd, best⟩ := three_picks v U
  obtain ⟨A, hf, hm, ha⟩ := complete P hp hd
  refine ⟨A, hf, hm, ?_⟩
  intro i j
  rcases (A j).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  have pick : ∃ x ∈ A j, ∀ t ∈ P j, t = x := by
    rcases (P j).eq_empty_or_nonempty with empty | ⟨x, hx⟩
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, hx, by simp [empty]⟩
    exact ⟨x, (ha j).1 hx, fun t ht => Finset.card_le_one.mp (hp j).2 t ht x hx⟩
  obtain ⟨x, hx, allx⟩ := pick
  right
  refine ⟨x, hx, ?_⟩
  rcases ((A j).erase x).eq_empty_or_nonempty with he | hn
  · rw [he, Finset.sum_empty]
    exact Finset.sum_nonneg fun g _ => hv i g
  have co : ((A j).erase x).card = 1 := by
    have hlo := Finset.card_pos.mpr hn
    have hhi := (ha j).2.2
    have he := Finset.card_erase_of_mem hx
    omega
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp co
  have hmem : t ∈ (A j).erase x := by simp [ht]
  obtain ⟨htx, htj⟩ := Finset.mem_erase.mp hmem
  have unused : ∀ k, t ∉ P k := by
    intro k htk
    by_cases hkj : k = j
    · subst k
      exact htx (allx t htk)
    exact Finset.disjoint_left.mp (hf.1 j k (fun h => hkj h.symm)) htj ((ha k).1 htk)
  rw [ht, Finset.sum_singleton]
  apply (best t ((ha j).2.1 htj) unused i).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (ha i).1 (fun g _ _ => hv i g)

lemma integral_refinement {m : ℕ} (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) :
    ∃ w : Fin 3 → Fin m → ℕ, (∀ i g, 0 < w i g) ∧
      ∀ (i : Fin 3) (X Y : Finset (Fin m)),
        (∑ g ∈ X, (w i g : ℝ)) ≤ (∑ g ∈ Y, (w i g : ℝ)) →
        (∑ g ∈ X, v i g) ≤ ∑ g ∈ Y, v i g := by
  classical
  let cost (p : Fin 3 × Finset (Fin m) × Finset (Fin m)) : ℝ :=
    (m : ℝ) / ((∑ g ∈ p.2.1, v p.1 g) - ∑ g ∈ p.2.2, v p.1 g)
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ cost
    ⟨(0, ∅, ∅), Finset.mem_univ _⟩
  let c := max 0 (cost p) + 1
  have hc : 0 < c := by
    exact add_pos_of_nonneg_of_pos (le_max_left _ _) zero_lt_one
  let w (i : Fin 3) (g : Fin m) : ℕ := ⌊c * v i g⌋₊ + 1
  have lower (i : Fin 3) (S : Finset (Fin m)) :
      c * (∑ g ∈ S, v i g) ≤ ∑ g ∈ S, (w i g : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    simpa only [w, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (c * v i g)).le
  have upper (i : Fin 3) (S : Finset (Fin m)) :
      (∑ g ∈ S, (w i g : ℝ)) ≤ c * (∑ g ∈ S, v i g) + (m : ℝ) := by
    have hcard : S.card ≤ m := by simpa using Finset.card_le_univ S
    calc
      _ ≤ ∑ g ∈ S, (c * v i g + 1) := by
        refine Finset.sum_le_sum fun g _ => ?_
        simp only [w, Nat.cast_add, Nat.cast_one]
        exact add_le_add (Nat.floor_le (mul_nonneg hc.le (hv i g))) le_rfl
      _ = c * (∑ g ∈ S, v i g) + (S.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp
      _ ≤ _ := add_le_add le_rfl (by exact_mod_cast hcard)
  refine ⟨w, fun i g => Nat.succ_pos _, ?_⟩
  intro i X Y h
  by_contra! hbad
  have hpos := sub_pos.mpr hbad
  have hbound : cost (i, X, Y) < c := by
    exact lt_of_le_of_lt ((hp (i, X, Y) (Finset.mem_univ _)).trans (le_max_right 0 (cost p)))
      (lt_add_one _)
  change (m : ℝ) / ((∑ g ∈ X, v i g) - ∑ g ∈ Y, v i g) < c at hbound
  have hstrict := (div_lt_iff₀ hpos).mp hbound
  rw [mul_sub] at hstrict
  have hweak := (lower i X).trans (h.trans (upper i Y))
  linarith

lemma weak_comparison {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ g, 0 ≤ w g) (X Y : Finset (Fin m))
    (h : (∑ g ∈ Y, w g) ≤ ∑ g ∈ X, w g) :
    Y = ∅ ∨ ∃ g ∈ Y, (∑ t ∈ Y.erase g, w t) ≤ ∑ t ∈ X, w t := by
  rcases Y.eq_empty_or_nonempty with hY | ⟨g, hg⟩
  · exact Or.inl hY
  right
  refine ⟨g, hg, le_trans ?_ h⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset g Y) (fun t _ _ => hw t)

lemma remaining_agents :
    ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := by
  decide

lemma permute_positions (j k x y : Fin 3) (hjk : j ≠ k) (hxy : x ≠ y) :
    ∃ p : Equiv.Perm (Fin 3), p j = x ∧ p k = y := by
  let q : Equiv.Perm (Fin 3) := Equiv.swap j x
  have hj : q j = x := Equiv.swap_apply_left _ _
  have hq : x ≠ q k := by
    rw [← hj]
    exact q.injective.ne hjk
  refine ⟨q.trans (Equiv.swap (q k) y), ?_, ?_⟩
  · change Equiv.swap (q k) y (q j) = x
    rw [hj]
    exact Equiv.swap_apply_of_ne_of_ne hq hxy
  · exact Equiv.swap_apply_left _ _

/-- Three possible completions are indexed by the position that keeps its
whole provisional bundle. Each other position loses a single good and
can receive extra goods. Suppose that the only possible strong envy in
each completion is directed at its retained bundle. Choosing positions
by the value guaranteed across completions then gives a matching. -/
lemma three_roots {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g)
    (family : ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (i j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, v i h) ≤ ∑ h ∈ B r k, v i h) :
    ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 v A := by
  obtain ⟨B, hb⟩ := family
  have guarantee : ∀ i j : Fin 3, ∃ c : ℝ,
      (∃ g ∈ B j j, (∑ h ∈ (B j j).erase g, v i h) ≤ c) ∧
      ∀ r, c ≤ ∑ h ∈ B r j, v i h := by
    intro i j
    obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ
      (fun r => ∑ h ∈ B r j, v i h) Finset.univ_nonempty
    obtain ⟨g, hg, sub, _⟩ := (hb r).2.2.1 j
    refine ⟨∑ h ∈ B r j, v i h, ⟨g, hg, ?_⟩, fun a => hr a (Finset.mem_univ _)⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => hv i t)
  choose price erase_bound lower using guarantee
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (price 0) Finset.univ_nonempty
  have avail : (Finset.univ.erase x).Nonempty := by
    fin_cases x <;> decide
  obtain ⟨y, hy, best⟩ := Finset.exists_max_image (Finset.univ.erase x) (price 1) avail
  have hxy := (Finset.mem_erase.mp hy).1.symm
  obtain ⟨p, h0, h1⟩ := permute_positions 0 1 x y (by decide) hxy
  let r := p 2
  have picked : ∀ i, price i r ≤ price i (p i) := by
    intro i
    fin_cases i
    · change price 0 r ≤ price 0 (p 0)
      rw [h0]
      exact hx r (Finset.mem_univ _)
    · change price 1 r ≤ price 1 (p 1)
      rw [h1]
      apply best
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      rw [← h0]
      exact p.injective.ne (by decide : (2 : Fin 3) ≠ 0)
    · exact le_rfl
  have feasible := (hb r).1
  refine ⟨fun i => B r (p i),
    ⟨fun i j hij => feasible.1 _ _ (p.injective.ne hij), fun i => feasible.2 (p i)⟩, ?_, ?_⟩
  · intro u hu i
    refine (hb r).2.1 u ?_ (p i)
    intro j
    obtain ⟨a, rfl⟩ := p.surjective j
    exact hu a
  intro i j
  by_cases he : p j = r
  · change B r (p j) = ∅ ∨ ∃ g ∈ B r (p j),
      (∑ h ∈ (B r (p j)).erase g, v i h) ≤ ∑ h ∈ B r (p i), v i h
    rw [he]
    obtain ⟨g, hg, bound⟩ := erase_bound i r
    exact Or.inr ⟨g, hg, bound.trans ((picked i).trans (lower i (p i) r))⟩
  exact (hb r).2.2.2 i (p j) (p i) he

lemma forced_position {m : ℕ} (w : Fin m → ℝ) (hw : ∀ g, 0 ≤ w g)
    (A : Fin 3 → Finset (Fin m)) (x : Fin 3)
    (unique : ∀ a : Fin 3,
      (∀ d, A d = ∅ ∨ ∃ g ∈ A d,
        (∑ h ∈ (A d).erase g, w h) ≤ ∑ h ∈ A a, w h) → a = x)
    (s : Fin 3) (hs : s ≠ x) :
    A x ≠ ∅ ∧ ∀ g ∈ A x, (∑ h ∈ A s, w h) < ∑ h ∈ (A x).erase g, w h := by
  obtain ⟨r, hr, hm⟩ := Finset.exists_max_image (Finset.univ.erase x)
    (fun a => ∑ g ∈ A a, w g) ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩⟩
  have bad : ¬ (A x = ∅ ∨ ∃ g ∈ A x,
      (∑ h ∈ (A x).erase g, w h) ≤ ∑ h ∈ A s, w h) := by
    intro h
    apply (Finset.mem_erase.mp hr).1
    apply unique r
    intro d
    by_cases hdx : d = x
    · subst d
      rcases h with h | ⟨g, hg, hv⟩
      · exact Or.inl h
      exact Or.inr ⟨g, hg, hv.trans (hm s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩))⟩
    exact weak_comparison hw (A r) (A d) (hm d (Finset.mem_erase.mpr ⟨hdx, Finset.mem_univ _⟩))
  exact ⟨fun he => bad (Or.inl he), fun g hg =>
    lt_of_not_ge fun h => bad (Or.inr ⟨g, hg, h⟩)⟩

lemma rigid {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g)
    (no : ¬ ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ IsEF1 v B)
    (i : Fin 3) (A : Fin 3 → Finset (Fin m))
    (hf : IsFeasible G A) (hm : IsMaximal G A) (hi : IsEF1 (fun _ => v i) A) :
    ∃ x : Fin 3, ∀ u : Fin 3, u ≠ i → ∀ s : Fin 3, s ≠ x →
      A x ≠ ∅ ∧ ∀ g ∈ A x,
        (∑ h ∈ A s, v u h) < ∑ h ∈ (A x).erase g, v u h := by
  obtain ⟨j, k, hjk, cover⟩ := remaining_agents i
  let ok (u a : Fin 3) : Prop := ∀ d, A d = ∅ ∨ ∃ g ∈ A d,
    (∑ h ∈ (A d).erase g, v u h) ≤ ∑ h ∈ A a, v u h
  have some_ok (u : Fin 3) : ∃ a, ok u a := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
      (fun t => ∑ g ∈ A t, v u g) ⟨0, Finset.mem_univ _⟩
    exact ⟨a, fun d => weak_comparison (hv u) (A a) (A d) (ha d (Finset.mem_univ _))⟩
  have same (x y : Fin 3) (hx : ok j x) (hy : ok k y) : x = y := by
    by_contra hxy
    obtain ⟨p, pj, pk⟩ := permute_positions j k x y hjk hxy
    apply no
    refine ⟨fun r => A (p r), ⟨fun r t h => hf.1 _ _ (p.injective.ne h),
      fun r => hf.2 (p r)⟩, ?_, ?_⟩
    · intro g hg r
      refine hm g ?_ (p r)
      intro t
      obtain ⟨u, rfl⟩ := p.surjective t
      exact hg u
    intro r t
    rcases cover r with hr | hr | hr
    · subst r
      exact hi (p i) (p t)
    · subst r
      simpa only [pj] using hx (p t)
    · subst r
      simpa only [pk] using hy (p t)
  obtain ⟨x, hx⟩ := some_ok j
  obtain ⟨y, hy⟩ := some_ok k
  have eq := same x y hx hy
  subst y
  refine ⟨x, ?_⟩
  intro u hu
  apply forced_position (v u) (hv u) A x
  intro a ha
  rcases cover u with h | h | h
  · exact (hu h).elim
  · subst u
    exact same a x ha hy
  · subst u
    exact (same x a hx ha).symm

theorem main : H1 → H2 →
    type_of% @OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs.main := by
  intro one three m hm G v hv
  by_cases easy : ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2
  · obtain ⟨U, hu⟩ := easy
    exact bounded_completion G v hv U hu
  obtain ⟨w, hw, refine_le⟩ := integral_refinement v hv
  let u (i : Fin 3) (g : Fin m) : ℝ := w i g
  have hu (i : Fin 3) (g : Fin m) : 0 ≤ u i g := Nat.cast_nonneg _
  have balanced : ∀ i, ∃ A, IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => u i g) A := by
    intro i
    by_contra no
    apply no
    apply one m hm G (w i) (hw i) easy
    intro B
    exact no (three_roots G (fun _ g => u i g) (fun _ g => hu i g) B)
  have integral : ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 u A := by
    by_contra no
    apply no
    refine three m hm G w hw easy ?_ balanced (rigid G u hu no)
    intro B
    exact no (three_roots G u hu B)
  obtain ⟨A, hf, hx, he⟩ := integral
  refine ⟨A, hf, hx, ?_⟩
  intro i j
  rcases he i j with h | ⟨g, hg, h⟩
  · exact Or.inl h
  exact Or.inr ⟨g, hg, refine_le i _ _ h⟩

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2