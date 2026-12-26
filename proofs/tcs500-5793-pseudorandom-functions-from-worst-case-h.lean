import OMAStatements.S_tcs500_5793_pseudorandom_functions_from_worst_case_h

open OMA.S_tcs500_5793_pseudorandom_functions_from_worst_case_h

namespace OMA_tcs500_5793_Proof

private def queriedSet {X A : Type*} [DecidableEq X] : OracleTree X A → (X → Bool) → Finset X
  | .done _, _ => ∅
  | .query y br, f => insert y (queriedSet (br (f y)) f)

private lemma card_queriedSet_le_depth {X A : Type*} [DecidableEq X]
    (t : OracleTree X A) (f : X → Bool) :
    (queriedSet t f).card ≤ t.depth := by
  induction t with
  | done a => simp [queriedSet, OracleTree.depth]
  | query y br ih =>
    simp only [queriedSet, OracleTree.depth]
    calc
      (insert y (queriedSet (br (f y)) f)).card ≤ (queriedSet (br (f y)) f).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ (br (f y)).depth + 1 := Nat.add_le_add_right (ih (f y)) 1
      _ ≤ max (br false).depth (br true).depth + 1 := by
        cases h : f y
        · exact Nat.add_le_add_right (le_max_left _ _) 1
        · exact Nat.add_le_add_right (le_max_right _ _) 1
      _ = 1 + max (br false).depth (br true).depth := Nat.add_comm _ _

private def flipAt {X : Type*} [DecidableEq X] (x : X) (f : X → Bool) : X → Bool :=
  Function.update f x (!f x)

private lemma flipAt_involutive {X : Type*} [DecidableEq X] (x : X) :
    Function.Involutive (flipAt x) := by
  intro f
  ext y
  unfold flipAt
  by_cases h : y = x
  · subst h
    simp
  · simp [h]

private lemma flipAt_apply_self {X : Type*} [DecidableEq X] (x : X) (f : X → Bool) :
    flipAt x f x = !f x := by
  simp [flipAt]

private lemma flipAt_apply_ne {X : Type*} [DecidableEq X] {x y : X} (h : y ≠ x) (f : X → Bool) :
    flipAt x f y = f y := by
  simp [flipAt, h]

private lemma eval_and_queried_flipAt {X A : Type*} [DecidableEq X]
    (t : OracleTree X A) (x : X) (f : X → Bool) (hx : x ∉ queriedSet t f) :
    t.eval (flipAt x f) = t.eval f ∧ queriedSet t (flipAt x f) = queriedSet t f := by
  induction t with
  | done a =>
    simp [OracleTree.eval, queriedSet]
  | query y br ih =>
    simp only [queriedSet, Finset.mem_insert, not_or] at hx
    have hyx : y ≠ x := Ne.symm hx.1
    have hfy : flipAt x f y = f y := flipAt_apply_ne hyx f
    have hrec := ih (f y) hx.2
    constructor
    · simp only [OracleTree.eval, hfy]
      exact hrec.1
    · simp only [queriedSet, hfy]
      rw [hrec.2]

private lemma sum_agree_at_x {X : Type*} [Fintype X] [DecidableEq X]
    (L : OracleTree X (X → Bool)) (x : X) :
    (2 : ℝ) * ∑ R : X → Bool, (if L.eval R x = R x then (1 : ℝ) else 0) ≤
      (Fintype.card (X → Bool) : ℝ) +
      ∑ R : X → Bool, (if x ∈ queriedSet L R then (1 : ℝ) else 0) := by
  let U : Finset (X → Bool) := Finset.univ.filter (fun R => x ∉ queriedSet L R)
  let Q : Finset (X → Bool) := Finset.univ.filter (fun R => x ∈ queriedSet L R)
  have hsplit : ∀ g : (X → Bool) → ℝ,
      ∑ R : X → Bool, g R = (∑ R ∈ Q, g R) + (∑ R ∈ U, g R) := by
    intro g
    have h := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (X → Bool)))
      (p := fun R => x ∈ queriedSet L R) g).symm
    exact h
  have hU_flip_mem : ∀ R ∈ U, flipAt x R ∈ U := by
    intro R hR
    have hx : x ∉ queriedSet L R := (Finset.mem_filter.mp hR).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [(eval_and_queried_flipAt L x R hx).2]
    exact hx
  have hU_sum_eq : ∑ R ∈ U, (if L.eval R x = R x then (1 : ℝ) else 0) =
      ∑ R ∈ U, (if L.eval (flipAt x R) x = flipAt x R x then (1 : ℝ) else 0) := by
    symm
    refine Finset.sum_bij (fun R _ => flipAt x R) hU_flip_mem ?_ ?_ ?_
    · intro R₁ _ R₂ _ h
      exact (flipAt_involutive x).injective h
    · intro R hR
      exact ⟨flipAt x R, hU_flip_mem R hR, flipAt_involutive x R⟩
    · intro R _
      rfl
  have hU_double : (2 : ℝ) * ∑ R ∈ U, (if L.eval R x = R x then (1 : ℝ) else 0) =
      ∑ R ∈ U, (1 : ℝ) := by
    calc
      (2 : ℝ) * ∑ R ∈ U, (if L.eval R x = R x then (1 : ℝ) else 0)
        = (∑ R ∈ U, (if L.eval R x = R x then (1 : ℝ) else 0)) +
          (∑ R ∈ U, (if L.eval (flipAt x R) x = flipAt x R x then (1 : ℝ) else 0)) := by
            rw [← hU_sum_eq]; ring
      _ = ∑ R ∈ U, ((if L.eval R x = R x then (1 : ℝ) else 0) +
            (if L.eval (flipAt x R) x = flipAt x R x then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ R ∈ U, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro R hR
            have hx : x ∉ queriedSet L R := (Finset.mem_filter.mp hR).2
            have heval : L.eval (flipAt x R) x = L.eval R x :=
              congrFun (eval_and_queried_flipAt L x R hx).1 x
            rw [heval, flipAt_apply_self]
            cases L.eval R x <;> cases R x <;> norm_num
  have hQ_le : ∑ R ∈ Q, (if L.eval R x = R x then (1 : ℝ) else 0) ≤ ∑ R ∈ Q, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro R _
    split_ifs <;> norm_num
  have hcard_eq : (Fintype.card (X → Bool) : ℝ) = (∑ R ∈ Q, (1 : ℝ)) + (∑ R ∈ U, (1 : ℝ)) := by
    have := hsplit (fun _ => (1 : ℝ))
    simpa using this
  have hQ_ind : ∑ R : X → Bool, (if x ∈ queriedSet L R then (1 : ℝ) else 0) = ∑ R ∈ Q, (1 : ℝ) := by
    simp [Q]
  rw [hsplit (fun R => if L.eval R x = R x then (1 : ℝ) else 0), mul_add, hU_double, hcard_eq, hQ_ind]
  linarith

private lemma random_learn_accuracy_le {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (L : OracleTree X (X → Bool)) :
    randomLearnAccuracy L ≤ (1 / 2 : ℝ) + (L.depth : ℝ) / (2 * (Fintype.card X : ℝ)) := by
  have hN_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hF_pos : (0 : ℝ) < (Fintype.card (X → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_all :
      (2 : ℝ) * ∑ R : X → Bool, ∑ x : X, (if L.eval R x = R x then (1 : ℝ) else 0) ≤
      (Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ) +
      (Fintype.card (X → Bool) : ℝ) * (L.depth : ℝ) := by
    calc
      (2 : ℝ) * ∑ R : X → Bool, ∑ x : X, (if L.eval R x = R x then (1 : ℝ) else 0)
        = ∑ x : X, (2 : ℝ) * ∑ R : X → Bool, (if L.eval R x = R x then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ x : X, ((Fintype.card (X → Bool) : ℝ) +
            ∑ R : X → Bool, (if x ∈ queriedSet L R then (1 : ℝ) else 0)) := by
            apply Finset.sum_le_sum
            intro x _
            exact sum_agree_at_x L x
      _ = (Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ) +
          ∑ R : X → Bool, ∑ x : X, (if x ∈ queriedSet L R then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            simp
      _ ≤ (Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ) +
          ∑ R : X → Bool, (L.depth : ℝ) := by
            apply add_le_add le_rfl
            apply Finset.sum_le_sum
            intro R _
            have hcard : ∑ x : X, (if x ∈ queriedSet L R then (1 : ℝ) else 0) =
                ((queriedSet L R).card : ℝ) := by
              simp
            rw [hcard]
            exact_mod_cast card_queriedSet_le_depth L R
      _ = (Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ) +
          (Fintype.card (X → Bool) : ℝ) * (L.depth : ℝ) := by
            simp
  unfold randomLearnAccuracy learnAccuracy
  have hrew : (∑ R : X → Bool, (∑ x : X, if L.eval R x = R x then (1 : ℝ) else 0) / (Fintype.card X : ℝ)) /
      (Fintype.card (X → Bool) : ℝ) =
      (∑ R : X → Bool, ∑ x : X, if L.eval R x = R x then (1 : ℝ) else 0) /
      ((Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ)) := by
    rw [← Finset.sum_div, div_div]
  rw [hrew]
  have hden_pos : (0 : ℝ) < 2 * ((Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ)) := by
    positivity
  have htarget : (1 / 2 : ℝ) + (L.depth : ℝ) / (2 * (Fintype.card X : ℝ)) =
      ((Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ) +
        (Fintype.card (X → Bool) : ℝ) * (L.depth : ℝ)) /
      (2 * ((Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ))) := by
    field_simp
  rw [htarget]
  have hlhs_eq :
      (∑ R : X → Bool, ∑ x : X, if L.eval R x = R x then (1 : ℝ) else 0) /
        ((Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ)) =
      ((2 : ℝ) * ∑ R : X → Bool, ∑ x : X, if L.eval R x = R x then (1 : ℝ) else 0) /
        (2 * ((Fintype.card X : ℝ) * (Fintype.card (X → Bool) : ℝ))) := by
    field_simp
  rw [hlhs_eq]
  exact div_le_div_of_nonneg_right hsum_all (le_of_lt hden_pos)

private def testTree {X : Type*} (L : OracleTree X (X → Bool)) (x : X) : OracleTree X Bool :=
  match L with
  | .done h => .query x (fun b => .done (decide (h x = b)))
  | .query y br => .query y (fun b => testTree (br b) x)

private lemma testTree_eval {X : Type*} (L : OracleTree X (X → Bool)) (x : X) (f : X → Bool) :
    (testTree L x).eval f = decide (L.eval f x = f x) := by
  induction L with
  | done h =>
    simp only [testTree, OracleTree.eval]
    exact decide_eq_decide.mpr Iff.rfl
  | query y br ih =>
    simp only [testTree, OracleTree.eval]
    exact ih (f y)

private lemma testTree_depth {X : Type*} (L : OracleTree X (X → Bool)) (x : X) :
    (testTree L x).depth = L.depth + 1 := by
  induction L with
  | done h =>
    simp [testTree, OracleTree.depth]
  | query y br ih =>
    simp only [testTree, OracleTree.depth, ih false, ih true]
    omega

private lemma prf_implies_hardness_of_learning
    {X K : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype K] [Nonempty K]
    (F : K → (X → Bool)) (q : ℕ) (ε : ℝ) (hprf : IsPRF F (q + 1) ε)
    (L : OracleTree X (X → Bool)) (hL : L.depth ≤ q) :
    familyLearnAccuracy L F ≤ (1 / 2 : ℝ) + (q : ℝ) / (2 * (Fintype.card X : ℝ)) + ε ∧
    ∃ k : K, learnAccuracy L (F k) ≤ (1 / 2 : ℝ) + (q : ℝ) / (2 * (Fintype.card X : ℝ)) + ε := by
  have hN_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hF_pos : (0 : ℝ) < (Fintype.card (X → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfam_eq : familyLearnAccuracy L F =
      (∑ x : X, familyAcceptRate F (testTree L x)) / (Fintype.card X : ℝ) := by
    unfold familyLearnAccuracy learnAccuracy familyAcceptRate
    simp_rw [testTree_eval, decide_eq_true_iff]
    rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, mul_comm (Fintype.card X : ℝ)]
    congr 1
    exact Finset.sum_comm
  have hrand_eq : randomLearnAccuracy L =
      (∑ x : X, randomAcceptRate (testTree L x)) / (Fintype.card X : ℝ) := by
    unfold randomLearnAccuracy learnAccuracy randomAcceptRate
    simp_rw [testTree_eval, decide_eq_true_iff]
    rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, mul_comm (Fintype.card X : ℝ)]
    congr 1
    exact Finset.sum_comm
  have hdiff : familyLearnAccuracy L F ≤ randomLearnAccuracy L + ε := by
    rw [hfam_eq, hrand_eq]
    have hsum_le : ∑ x : X, familyAcceptRate F (testTree L x) ≤
        ∑ x : X, (randomAcceptRate (testTree L x) + ε) := by
      apply Finset.sum_le_sum
      intro x _
      have hd : (testTree L x).depth ≤ q + 1 := by
        rw [testTree_depth]
        omega
      have habs := hprf (testTree L x) hd
      linarith [(abs_le.mp habs).2]
    have havg : (∑ x : X, familyAcceptRate F (testTree L x)) / (Fintype.card X : ℝ) ≤
        (∑ x : X, (randomAcceptRate (testTree L x) + ε)) / (Fintype.card X : ℝ) :=
      div_le_div_of_nonneg_right hsum_le (le_of_lt hN_pos)
    have hrhs : (∑ x : X, (randomAcceptRate (testTree L x) + ε)) / (Fintype.card X : ℝ) =
        (∑ x : X, randomAcceptRate (testTree L x)) / (Fintype.card X : ℝ) + ε := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ ε (ne_of_gt hN_pos)]
    linarith
  have hrand_bound := random_learn_accuracy_le L
  have hdepth_le : (L.depth : ℝ) / (2 * (Fintype.card X : ℝ)) ≤
      (q : ℝ) / (2 * (Fintype.card X : ℝ)) := by
    apply div_le_div_of_nonneg_right
    · exact_mod_cast hL
    · positivity
  have havg_bound : familyLearnAccuracy L F ≤
      (1 / 2 : ℝ) + (q : ℝ) / (2 * (Fintype.card X : ℝ)) + ε := by
    linarith
  refine ⟨havg_bound, ?_⟩
  by_contra hno
  have hall : ∀ k : K, (1 / 2 : ℝ) + (q : ℝ) / (2 * (Fintype.card X : ℝ)) + ε <
      learnAccuracy L (F k) := by
    intro k
    by_contra hle
    exact hno ⟨k, not_lt.mp hle⟩
  have hsum_gt : ∑ _k : K, ((1 / 2 : ℝ) + (q : ℝ) / (2 * (Fintype.card X : ℝ)) + ε) <
      ∑ k : K, learnAccuracy L (F k) := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hall k)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_gt
  have hdiv_gt : (1 / 2 : ℝ) + (q : ℝ) / (2 * (Fintype.card X : ℝ)) + ε <
      familyLearnAccuracy L F := by
    unfold familyLearnAccuracy
    rw [lt_div_iff₀ hK_pos]
    linarith
  linarith

end OMA_tcs500_5793_Proof

theorem OMA.solution :
    type_of% @OMA.S_tcs500_5793_pseudorandom_functions_from_worst_case_h.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _ _ L
    exact OMA_tcs500_5793_Proof.random_learn_accuracy_le L
  · intro X K _ _ _ _ _ F q ε hprf L hL
    exact OMA_tcs500_5793_Proof.prf_implies_hardness_of_learning F q ε hprf L hL
