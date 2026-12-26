import OMAStatements.S_g_average_case_np_from_p_neq_np
import Mathlib

namespace OMA.S_g_average_case_np_from_p_neq_np

/-! ### Section 1: Levin Reduction Transfer & Yao/Adleman Derandomization -/

theorem domReduction_errRate_le
    (α β γ : Type) [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (c : ℝ) (D₁ : α → ℝ) (D₂ : β → ℝ) (L₁ : α → γ) (L₂ : β → γ) (f : α → β) (B : β → γ)
    (hred : IsDomReduction c D₁ D₂ L₁ L₂ f) :
    errRate D₁ L₁ (B ∘ f) ≤ c * errRate D₂ L₂ B := by
  rcases hred with ⟨_, hL, hdom⟩
  unfold errRate
  have h1 : (∑ x : α, if (B ∘ f) x ≠ L₁ x then D₁ x else 0) =
      ∑ x : α, ∑ y : β, if f x = y then (if B y ≠ L₂ y then D₁ x else 0) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Function.comp, hL x]
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hne : B y ≠ L₂ y
  · rw [if_pos hne]
    simp_rw [if_pos hne]
    exact hdom y
  · rw [if_neg hne]
    simp_rw [if_neg hne, ite_self]
    simp

theorem exists_coin_le_avgErrRate
    (α β Ω : Type) [Fintype α] [Fintype Ω] [Nonempty Ω] [DecidableEq β]
    (D : α → ℝ) (L : α → β) (R : Ω → α → β) :
    ∃ ω : Ω, errRate D L (R ω) ≤ avgErrRate D L R := by
  by_contra hno
  push Not at hno
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  have hsum : ∑ _ω : Ω, avgErrRate D L R < ∑ ω : Ω, errRate D L (R ω) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ => hno ω)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  unfold avgErrRate at hsum
  rw [mul_div_cancel₀ _ (ne_of_gt hpos)] at hsum
  exact lt_irrefl _ hsum

/-! ### Section 2: Worst-Case vs. Average-Case Separation on Sparse Hard Sets -/

theorem errRate_le_sum_hardSet
    (α β : Type) [Fintype α] [DecidableEq β]
    (D : α → ℝ) (L E : α → β) (H : Finset α)
    (hD : ∀ x : α, 0 ≤ D x) (hagree : ∀ x : α, x ∉ H → L x = E x) :
    errRate D L E ≤ ∑ x ∈ H, D x := by
  classical
  unfold errRate
  have hrew : (∑ x ∈ H, D x) = ∑ x : α, if x ∈ H then D x else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hrew]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hne : E x ≠ L x
  · have hxH : x ∈ H := by
      by_contra hx
      exact hne (hagree x hx).symm
    rw [if_pos hne, if_pos hxH]
  · rw [if_neg hne]
    by_cases hxH : x ∈ H
    · rw [if_pos hxH]
      exact hD x
    · rw [if_neg hxH]

theorem unifDist_sparse_gap (n : ℕ) (hn : 1 ≤ n) :
    IsDist (unifDist n) ∧
    ∃ (L E : Fin n → Bool), L ≠ E ∧ errRate (unifDist n) L E = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdist : IsDist (unifDist n) := by
    refine ⟨fun _ => by unfold unifDist; positivity, ?_⟩
    simp [unifDist, ne_of_gt hn_pos]
  refine ⟨hdist, ?_⟩
  let z0 : Fin n := ⟨0, by omega⟩
  let L : Fin n → Bool := fun x => decide (x = z0)
  let E : Fin n → Bool := fun _ => false
  refine ⟨L, E, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq z0
    simp [L, E] at h0
  · unfold errRate
    have hcond : ∀ x : Fin n, (E x ≠ L x) ↔ (x = z0) := by
      intro x
      by_cases hx : x = z0 <;> simp [L, E, hx]
    have hsum : (∑ x : Fin n, if E x ≠ L x then unifDist n x else 0) =
        ∑ x : Fin n, if x = z0 then unifDist n x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = z0
      · simp [L, E, hx]
      · simp [L, E, hx]
    rw [hsum]
    simp [unifDist]

/-! ### Section 3: Group Random Self-Reducibility (Worst-Case → Average-Case) -/

theorem group_rsr_bounds
    (G H : Type) [Fintype G] [Group G] [Group H] [DecidableEq H]
    (f : G →* H) (A : G → H) :
    (∀ x : G, (Finset.univ.filter (fun r : G => rsrQuery A x r ≠ f x)).card ≤
      2 * errCard f A) ∧
    (4 * errCard f A < Fintype.card G →
      ∀ x : G, Fintype.card G <
        2 * (Finset.univ.filter (fun r : G => rsrQuery A x r = f x)).card) := by
  classical
  have hbad : ∀ x : G,
      (Finset.univ.filter (fun r : G => rsrQuery A x r ≠ f x)).card ≤ 2 * errCard f A := by
    intro x
    let S₁ : Finset G := Finset.univ.filter (fun r : G => A (x * r) ≠ f (x * r))
    let S₂ : Finset G := Finset.univ.filter (fun r : G => A r ≠ f r)
    have hsub : Finset.univ.filter (fun r : G => rsrQuery A x r ≠ f x) ⊆ S₁ ∪ S₂ := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
      by_contra hboth
      push Not at hboth
      apply hr
      unfold rsrQuery
      rw [hboth.1, hboth.2, map_mul, mul_inv_cancel_right]
    have hcard₁ : S₁.card = errCard f A := by
      unfold errCard
      refine Finset.card_bij (fun r _ => x * r) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hr ⊢
        exact hr
      · intro r₁ _ r₂ _ heq
        exact mul_left_cancel heq
      · intro g hg
        refine ⟨x⁻¹ * g, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hg ⊢
        simpa using hg
    have hle1 : (Finset.univ.filter (fun r : G => rsrQuery A x r ≠ f x)).card ≤
        (S₁ ∪ S₂).card := Finset.card_le_card hsub
    have hle2 : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    have hcard₂ : S₂.card = errCard f A := rfl
    omega
  refine ⟨hbad, ?_⟩
  intro hlt x
  have hbad_x := hbad x
  have hpart : (Finset.univ.filter (fun r : G => rsrQuery A x r = f x)).card +
      (Finset.univ.filter (fun r : G => rsrQuery A x r ≠ f x)).card = Fintype.card G := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun r : G => rsrQuery A x r = f x))
        (Finset.univ.filter (fun r : G => rsrQuery A x r ≠ f x)) := by
      refine Finset.disjoint_left.mpr fun r h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    have hunion :
        Finset.univ.filter (fun r : G => rsrQuery A x r = f x) ∪
        Finset.univ.filter (fun r : G => rsrQuery A x r ≠ f x) = Finset.univ := by
      ext r
      simp [em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  omega

/-! ### Section 4: Smooth Non-Adaptive `q`-Query Transfer & Indistinguishability Barrier -/

theorem smooth_nonadaptive_barrier
    (α Ω : Type) [Fintype α] [Fintype Ω] [Nonempty Ω] [DecidableEq α]
    (q : ℕ) (c : ℝ) (D : α → ℝ) (Q : Ω → Fin q → α) (dec : Ω → (Fin q → Bool) → Bool)
    (O₁ O₂ : α → Bool)
    (_hc : 0 ≤ c) (_hD : ∀ x : α, 0 ≤ D x) (hsmooth : IsSmoothQuery c D Q) :
    disagreeProb Q dec O₁ O₂ ≤ (q : ℝ) * c * errRate D O₁ O₂ ∧
    |accProb Q dec O₁ - accProb Q dec O₂| ≤ disagreeProb Q dec O₁ O₂ ∧
    ((q : ℝ) * c * errRate D O₁ O₂ < 1 / 2 →
      ¬ (3 / 4 ≤ accProb Q dec O₁ ∧ accProb Q dec O₂ ≤ 1 / 4)) := by
  classical
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  have hdisagree : disagreeProb Q dec O₁ O₂ ≤ (q : ℝ) * c * errRate D O₁ O₂ := by
    unfold disagreeProb
    have hsub : Finset.univ.filter (fun ω : Ω => runRed Q dec O₁ ω ≠ runRed Q dec O₂ ω) ⊆
        Finset.univ.biUnion (fun i : Fin q =>
          Finset.univ.filter (fun ω : Ω => O₁ (Q ω i) ≠ O₂ (Q ω i))) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      by_contra hall
      push Not at hall
      apply hω
      unfold runRed
      congr 1
      funext i
      exact hall i
    have hcard_le : (Finset.univ.filter (fun ω : Ω => runRed Q dec O₁ ω ≠ runRed Q dec O₂ ω)).card ≤
        ∑ i : Fin q, (Finset.univ.filter (fun ω : Ω => O₁ (Q ω i) ≠ O₂ (Q ω i))).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hreal_le : ((Finset.univ.filter (fun ω : Ω => runRed Q dec O₁ ω ≠ runRed Q dec O₂ ω)).card : ℝ) /
        (Fintype.card Ω : ℝ) ≤
        ∑ i : Fin q, ((Finset.univ.filter (fun ω : Ω => O₁ (Q ω i) ≠ O₂ (Q ω i))).card : ℝ) /
          (Fintype.card Ω : ℝ) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hΩ_pos)
    refine le_trans hreal_le ?_
    have hcoord : ∀ i : Fin q,
        ((Finset.univ.filter (fun ω : Ω => O₁ (Q ω i) ≠ O₂ (Q ω i))).card : ℝ) /
          (Fintype.card Ω : ℝ) ≤ c * errRate D O₁ O₂ := by
      intro i
      have hpart_nat : (Finset.univ.filter (fun ω : Ω => O₁ (Q ω i) ≠ O₂ (Q ω i))).card =
          ∑ y : α, if O₁ y ≠ O₂ y then
            (Finset.univ.filter (fun ω : Ω => Q ω i = y)).card else 0 := by
        have hfib : Finset.univ.filter (fun ω : Ω => O₁ (Q ω i) ≠ O₂ (Q ω i)) =
            (Finset.univ.filter (fun y : α => O₁ y ≠ O₂ y)).biUnion
              (fun y => Finset.univ.filter (fun ω : Ω => Q ω i = y)) := by
          ext ω
          simp
        rw [hfib, Finset.card_biUnion]
        · rw [Finset.sum_filter]
        · intro y₁ _ y₂ _ hne
          refine Finset.disjoint_left.mpr fun ω h1 h2 => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      have hpart_real :
          ((Finset.univ.filter (fun ω : Ω => O₁ (Q ω i) ≠ O₂ (Q ω i))).card : ℝ) /
            (Fintype.card Ω : ℝ) =
          ∑ y : α, if O₁ y ≠ O₂ y then
            ((Finset.univ.filter (fun ω : Ω => Q ω i = y)).card : ℝ) / (Fintype.card Ω : ℝ)
          else 0 := by
        rw [hpart_nat, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [hpart_real]
      unfold errRate
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hne : O₁ y ≠ O₂ y
      · have hne' : O₂ y ≠ O₁ y := hne.symm
        rw [if_pos hne, if_pos hne']
        exact hsmooth i y
      · have hne' : ¬ (O₂ y ≠ O₁ y) := fun h => hne h.symm
        rw [if_neg hne, if_neg hne', mul_zero]
    calc
      ∑ i : Fin q, ((Finset.univ.filter (fun ω : Ω => O₁ (Q ω i) ≠ O₂ (Q ω i))).card : ℝ) /
          (Fintype.card Ω : ℝ)
          ≤ ∑ _i : Fin q, (c * errRate D O₁ O₂) := Finset.sum_le_sum fun i _ => hcoord i
      _ = (q : ℝ) * (c * errRate D O₁ O₂) := by simp
      _ = (q : ℝ) * c * errRate D O₁ O₂ := by ring
  have hacc : |accProb Q dec O₁ - accProb Q dec O₂| ≤ disagreeProb Q dec O₁ O₂ := by
    have hone_side : ∀ (A B : α → Bool),
        accProb Q dec A - accProb Q dec B ≤ disagreeProb Q dec A B := by
      intro A B
      unfold accProb disagreeProb
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hΩ_pos)
      have hsub : Finset.univ.filter (fun ω : Ω => runRed Q dec A ω = true) ⊆
          Finset.univ.filter (fun ω : Ω => runRed Q dec B ω = true) ∪
          Finset.univ.filter (fun ω : Ω => runRed Q dec A ω ≠ runRed Q dec B ω) := by
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hB : runRed Q dec B ω = true
        · exact Or.inl hB
        · exact Or.inr (by rw [hω]; exact fun h => hB h.symm)
      have hle : (Finset.univ.filter (fun ω : Ω => runRed Q dec A ω = true)).card ≤
          (Finset.univ.filter (fun ω : Ω => runRed Q dec B ω = true)).card +
          (Finset.univ.filter (fun ω : Ω => runRed Q dec A ω ≠ runRed Q dec B ω)).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hle_r : ((Finset.univ.filter (fun ω : Ω => runRed Q dec A ω = true)).card : ℝ) ≤
          ((Finset.univ.filter (fun ω : Ω => runRed Q dec B ω = true)).card : ℝ) +
          ((Finset.univ.filter (fun ω : Ω => runRed Q dec A ω ≠ runRed Q dec B ω)).card : ℝ) := by
        exact_mod_cast hle
      linarith
    have hsymm : disagreeProb Q dec O₂ O₁ = disagreeProb Q dec O₁ O₂ := by
      unfold disagreeProb
      have hset : Finset.univ.filter (fun ω : Ω => runRed Q dec O₂ ω ≠ runRed Q dec O₁ ω) =
          Finset.univ.filter (fun ω : Ω => runRed Q dec O₁ ω ≠ runRed Q dec O₂ ω) := by
        ext ω
        simp [ne_comm]
      rw [hset]
    rw [abs_le]
    refine ⟨?_, hone_side O₁ O₂⟩
    have h2 := hone_side O₂ O₁
    rw [hsymm] at h2
    linarith
  refine ⟨hdisagree, hacc, ?_⟩
  intro hlt ⟨h1, h2⟩
  have hdiff : 1 / 2 ≤ |accProb Q dec O₁ - accProb Q dec O₂| := by
    have h3 : 1 / 2 ≤ accProb Q dec O₁ - accProb Q dec O₂ := by linarith
    exact le_trans h3 (le_abs_self _)
  linarith

/-! ### Main Theorem -/

theorem main_proof :
    (∀ (α β γ : Type) [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
      (c : ℝ) (D₁ : α → ℝ) (D₂ : β → ℝ) (L₁ : α → γ) (L₂ : β → γ) (f : α → β) (B : β → γ),
      IsDomReduction c D₁ D₂ L₁ L₂ f →
      errRate D₁ L₁ (B ∘ f) ≤ c * errRate D₂ L₂ B) ∧
    (∀ (α β Ω : Type) [Fintype α] [Fintype Ω] [Nonempty Ω] [DecidableEq β]
      (D : α → ℝ) (L : α → β) (R : Ω → α → β),
      ∃ ω : Ω, errRate D L (R ω) ≤ avgErrRate D L R) ∧
    ((∀ (α β : Type) [Fintype α] [DecidableEq β]
        (D : α → ℝ) (L E : α → β) (H : Finset α),
        (∀ x : α, 0 ≤ D x) → (∀ x : α, x ∉ H → L x = E x) →
        errRate D L E ≤ ∑ x ∈ H, D x) ∧
      (∀ (n : ℕ), 1 ≤ n →
        IsDist (unifDist n) ∧
        ∃ (L E : Fin n → Bool), L ≠ E ∧ errRate (unifDist n) L E = 1 / (n : ℝ))) ∧
    (∀ (G H : Type) [Fintype G] [Group G] [Group H] [DecidableEq H]
      (f : G →* H) (A : G → H),
      (∀ x : G, (Finset.univ.filter (fun r : G => rsrQuery A x r ≠ f x)).card ≤
        2 * errCard f A) ∧
      (4 * errCard f A < Fintype.card G →
        ∀ x : G, Fintype.card G <
          2 * (Finset.univ.filter (fun r : G => rsrQuery A x r = f x)).card)) ∧
    (∀ (α Ω : Type) [Fintype α] [Fintype Ω] [Nonempty Ω] [DecidableEq α]
      (q : ℕ) (c : ℝ) (D : α → ℝ) (Q : Ω → Fin q → α) (dec : Ω → (Fin q → Bool) → Bool)
      (O₁ O₂ : α → Bool),
      0 ≤ c → (∀ x : α, 0 ≤ D x) → IsSmoothQuery c D Q →
      disagreeProb Q dec O₁ O₂ ≤ (q : ℝ) * c * errRate D O₁ O₂ ∧
      |accProb Q dec O₁ - accProb Q dec O₂| ≤ disagreeProb Q dec O₁ O₂ ∧
      ((q : ℝ) * c * errRate D O₁ O₂ < 1 / 2 →
        ¬ (3 / 4 ≤ accProb Q dec O₁ ∧ accProb Q dec O₂ ≤ 1 / 4))) :=
  ⟨fun α β γ _ _ _ _ => domReduction_errRate_le α β γ,
   fun α β Ω _ _ _ _ => exists_coin_le_avgErrRate α β Ω,
   ⟨fun α β _ _ => errRate_le_sum_hardSet α β, unifDist_sparse_gap⟩,
   fun G H _ _ _ _ => group_rsr_bounds G H,
   fun α Ω _ _ _ _ => smooth_nonadaptive_barrier α Ω⟩

end OMA.S_g_average_case_np_from_p_neq_np

theorem OMA.solution :
    type_of% @OMA.S_g_average_case_np_from_p_neq_np.main :=
  OMA.S_g_average_case_np_from_p_neq_np.main_proof
