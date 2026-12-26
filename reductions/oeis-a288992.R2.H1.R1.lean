import OMAReductions.R_oeis_a288992_R2

/-!
# A288992.R2.H1 via finite fourth moments

A token is one of the three output words 0010, 001, 000. To stream a
suffix through d more substitutions, each level needs at most one
unpaired letter of the preceding prefix. A history in {∅, 0, 1}^d
allows all three choices independently, even unreachable histories.

X and Y are fourth powers of the zero-count errors of two neighboring
output packets. Y is the incremental error after sending the first
token, so the two packets use the actual alignment at their boundary.
H1 bounds the marginals. H2 bounds the positive excess of their product
over the independent product. Both estimates remain hypotheses.
-/

-- Credit: @StarrySky123123 (length potential, neighboring packet moments, density transfer)
-- Credit: @max-otc (statement), @strantalis and @ptc-prover-bot (R2 word lemmas)
-- Credit: @holoiii (candidate density via parity), @yuka30240 (fourth moments of parity scores)
-- Source: https://oeis.org/A288991 and https://oeis.org/A288992
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/reductions/oeis-a288992.R2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/reductions/oeis-a288992.R1.H2.R1.lean

namespace OMA.R_oeis_a288992_R2_H1_R1
open OMA.S_oeis_a288992 Real Filter Finset
open OMA.R_oeis_a288992_R2 (step_cons blk_cases good_step good_append good_of_small
  step_head iter_prefix_succ getD_of_prefix)
open scoped Topology

/-- A uniform fourth-moment estimate for the two marginals. -/
def H1 : Prop :=
  let token (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  let run (s : List (Fin 3)) (w : List ℕ) :=
    s.foldl (fun u c => step (pad c ++ u)) w
  let E (w : List ℕ) : ℝ := w.count 0 - ((√17 - 1) / 4) * w.length
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (p q : Fin 3),
    let X (s : Fin d → Fin 3) := (E (run (List.ofFn s) (token p))) ^ 4
    let Y (s : Fin d → Fin 3) :=
      (E (run (List.ofFn s) (token p ++ token q)) - E (run (List.ofFn s) (token p))) ^ 4
    ∑ s, (X s + Y s) ≤ K * 13 ^ d

/-- Upper bound for the unnormalized covariance of fourth powers. -/
def H2 : Prop :=
  let token (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  let run (s : List (Fin 3)) (w : List ℕ) :=
    s.foldl (fun u c => step (pad c ++ u)) w
  let E (w : List ℕ) : ℝ := w.count 0 - ((√17 - 1) / 4) * w.length
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (p q : Fin 3),
    let X (s : Fin d → Fin 3) := (E (run (List.ofFn s) (token p))) ^ 4
    let Y (s : Fin d → Fin 3) :=
      (E (run (List.ofFn s) (token p ++ token q)) - E (run (List.ofFn s) (token p))) ^ 4
    3 ^ d * ∑ s, X s * Y s ≤ (∑ s, X s) * (∑ s, Y s) + K * 192 ^ d

/-! ## Carry propagation and growth -/

/-- A single step can pass at most one unmatched bit across any cut. -/
lemma carry_step (u v : List ℕ)
    (hu : ∀ i, u.getD i 0 ≤ 1) :
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  ∃ c : Fin 3, step (u ++ v) = step u ++ step (pad c ++ v) := by
  intro pad
  match u with
  | [] => exact ⟨0, rfl⟩
  | [x] =>
    have h : x ≤ 1 := hu 0
    interval_cases x
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  | x :: y :: t =>
    have ht : ∀ i, t.getD i 0 ≤ 1 := by
      intro i
      simpa [List.getD, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hu (i + 2)
    obtain ⟨c, hc⟩ := carry_step t v ht
    refine ⟨c, ?_⟩
    rw [List.cons_append, List.cons_append, step_cons, step_cons x y t, List.append_assoc]
    exact congrArg (fun l => step [x,y] ++ l) hc

lemma suffix (s : List (Fin 3)) (u v : List ℕ)
    (hu : ∀ i, u.getD i 0 ≤ 1) :
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  let run (s : List (Fin 3)) (w : List ℕ) :=
    s.foldl (fun u c => step (pad c ++ u)) w
  ∃ t : List (Fin 3), t.length = s.length ∧ run s (u ++ v) = run s u ++ run t v := by
  intro pad run
  induction s generalizing u v with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c s ih =>
    have good : ∀ i, (pad c ++ u).getD i 0 ≤ 1 := by
      intro i
      by_cases h : i < (pad c).length
      · rw [List.getD_append _ _ _ _ h]
        have short : (pad c).length ≤ 1 := by fin_cases c <;> decide
        have : i = 0 := by omega
        subst i
        fin_cases c <;> decide
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        exact hu _
    obtain ⟨k, hk⟩ := carry_step (pad c ++ u) v good
    obtain ⟨t, ht, he⟩ := ih (step (pad c ++ u)) (step (pad k ++ v))
      (fun i => (good_step _ i).1)
    refine ⟨k :: t, by simp [ht], ?_⟩
    change run s (step (pad c ++ (u ++ v))) = run s (step (pad c ++ u)) ++ run t (step (pad k ++ v))
    rw [← List.append_assoc, hk, he]

/-- Weight 12 on 0 and 5 on 1. All complete pairs expand by at least
17/10 in weight. Dropping a final 0 costs at most 17*12. -/
lemma pair_cost (w : List ℕ)
    (hg : ∀ i, w.getD i 0 ≤ 1 ∧ (w.getD i 0 = 1 → w.getD (i + 1) 0 = 0)) :
    17 * (5 * w.length + 7 * w.count 0) ≤
      10 * (5 * (step w).length + 7 * (step w).count 0) + 204 := by
  match w with
  | [] => decide
  | [x] =>
    have hx : x ≤ 1 := (hg 0).1
    interval_cases x <;> decide
  | x :: y :: t =>
    have hx : x ≤ 1 := (hg 0).1
    have hy : y ≤ 1 := (hg 1).1
    have hxy : x = 1 → y = 0 := (hg 0).2
    have ht : ∀ i, t.getD i 0 ≤ 1 ∧ (t.getD i 0 = 1 → t.getD (i + 1) 0 = 0) := by
      intro i
      simpa [List.getD, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hg (i + 2)
    have ih := pair_cost t ht
    rw [step_cons, List.length_append, List.count_append]
    interval_cases x <;> interval_cases y <;> simp [step] at hxy ⊢ <;> omega

/-- The affine shift of 30 absorbs the lost letter at every level. -/
lemma expansion :
  let token (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  let run (s : List (Fin 3)) (w : List ℕ) :=
    s.foldl (fun u c => step (pad c ++ u)) w
  ∀ s : List (Fin 3), ∀ p, (17/10 : ℝ)^s.length ≤ 2 * ((run s (token p)).length : ℝ) := by
  intro token pad run
  let W (w : List ℕ) := 5 * w.length + 7 * w.count 0
  let good (w : List ℕ) :=
    ∀ i, w.getD i 0 ≤ 1 ∧ (w.getD i 0 = 1 → w.getD (i + 1) 0 = 0)
  have grow (s : List (Fin 3)) (w : List ℕ) (hw : good w) (h0 : w.getD 0 0 = 0) :
      ((W w : ℝ) - 30) * (17/10)^s.length + 30 ≤ (W (run s w) : ℝ) := by
    induction s generalizing w with
    | nil => simp [run]
    | cons c s ih =>
      have hc : good (pad c) := by
        apply good_of_small
        · fin_cases c <;> decide
        · intro i hi
          fin_cases c <;> interval_cases i <;> decide
      have cost : 17 * W (pad c ++ w) ≤ 10 * W (step (pad c ++ w)) + 204 :=
        pair_cost _ (good_append hc hw h0)
      have le : W w ≤ W (pad c ++ w) := by
        simp only [W, List.length_append, List.count_append]
        omega
      have wt : (17 : ℝ) * W w ≤ 10 * (W (step (pad c ++ w)) : ℝ) + 204 := by
        exact_mod_cast (show 17 * W w ≤ 10 * W (step (pad c ++ w)) + 204 by omega)
      refine le_trans ?_ (ih _ (good_step (pad c ++ w)) (step_head _))
      rw [List.length_cons, pow_succ]
      have h : 0 ≤ ((17 : ℝ)/10)^s.length := by positivity
      nlinarith [mul_le_mul_of_nonneg_right wt h]
  intro s p
  cases s with
  | nil => fin_cases p <;> norm_num [run, token]
  | cons c s =>
    have base : 41 ≤ W (step (pad c ++ token p)) := by fin_cases c <;> fin_cases p <;> decide
    let w := step (pad c ++ token p)
    have lb : (41 : ℝ) ≤ W w := by exact_mod_cast base
    have h := grow s w (good_step _) (step_head _)
    have ub : (W (run s w) : ℝ) ≤ 12 * ((run s w).length : ℝ) := by
      have := List.count_le_length (a := 0) (l := run s w)
      exact_mod_cast (show W (run s w) ≤ 12 * (run s w).length by unfold W; omega)
    change (17/10 : ℝ)^(s.length + 1) ≤ 2 * ((run s w).length : ℝ)
    rw [pow_succ]
    have hp : 0 ≤ ((17 : ℝ)/10)^s.length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right lb hp]

/-! ## Marginals and mixed fourth powers -/

/-- The product at any one history is bounded by the total mixed moment.
The choice of bases uses 13² < 3 * 64 and 64 < (17/6)⁴. -/
lemma product_bound {I : Type} [Fintype I] (X Y : I → ℝ) (d : ℕ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (ha : ∑ i, (X i + Y i) ≤ A * 13 ^ d)
    (hb : 3 ^ d * ∑ i, X i * Y i ≤ (∑ i, X i) * (∑ i, Y i) + B * 192 ^ d)
    (i : I) :
    X i * Y i ≤ ((1 + A ^ 2 + B) * (17 / 6) ^ d) ^ 4 := by
  have sx := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hx i)
  have sy := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hy i)
  rw [Finset.sum_add_distrib] at ha
  have pair : (∑ i, X i) * (∑ i, Y i) ≤ A ^ 2 * 192 ^ d := by
    calc
      _ ≤ (A * 13 ^ d) * (A * 13 ^ d) :=
        mul_le_mul (by linarith) (by linarith) sy (by positivity)
      _ = A ^ 2 * (13 ^ 2) ^ d := by rw [pow_right_comm (13 : ℝ) 2 d]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
        (sq_nonneg _)
  have one : X i * Y i ≤ ∑ j, X j * Y j :=
    Finset.single_le_sum (f := fun j => X j * Y j)
      (fun j _ => mul_nonneg (hx j) (hy j)) (Finset.mem_univ i)
  have small : X i * Y i ≤ (A ^ 2 + B) * 64 ^ d := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 3 ^ d)).mp
    calc
      _ ≤ 3 ^ d * ∑ j, X j * Y j := mul_le_mul_of_nonneg_left one (by positivity)
      _ ≤ (A ^ 2 + B) * 192 ^ d := by linarith
      _ = _ := by rw [show (192 : ℝ) = 3 * 64 by norm_num, mul_pow]; ring
  have h : 1 ≤ 1 + A ^ 2 + B := by nlinarith
  have top : A ^ 2 + B ≤ (1 + A ^ 2 + B) ^ 4 :=
    (by linarith : A ^ 2 + B ≤ 1 + A ^ 2 + B).trans (le_self_pow₀ h (by decide))
  rw [mul_pow, pow_right_comm (17 / 6 : ℝ) d 4]
  exact small.trans (mul_le_mul top
    (pow_le_pow_left₀ (by norm_num) (by norm_num) d) (by positivity) (by positivity))

lemma mixed_bound (margin : H1) (covariance : H2) :
  let token (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  let run (s : List (Fin 3)) (w : List ℕ) :=
    s.foldl (fun u c => step (pad c ++ u)) w
  let E (w : List ℕ) : ℝ := w.count 0 - ((√17 - 1) / 4) * w.length
  ∃ K : ℝ, 1 ≤ K ∧ ∀ (s : List (Fin 3)) (p q : Fin 3),
    |E (run s (token p)) * (E (run s (token p ++ token q)) - E (run s (token p)))| ≤
      K * (17 / 6) ^ s.length := by
  intro token pad run E
  obtain ⟨A, hA, ha⟩ := margin
  obtain ⟨B, hB, hb⟩ := covariance
  refine ⟨1 + A^2 + B, by nlinarith, ?_⟩
  intro s p q
  let X (i : Fin s.length → Fin 3) := (E (run (List.ofFn i) (token p))) ^ 4
  let Y (i : Fin s.length → Fin 3) :=
    (E (run (List.ofFn i) (token p ++ token q)) - E (run (List.ofFn i) (token p))) ^ 4
  have h := product_bound X Y s.length A B hA hB
    (fun i => by unfold X; positivity) (fun i => by unfold Y; positivity)
    (ha _ p q) (hb _ p q) s.get
  simp only [X, Y, List.ofFn_get] at h
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [Even.pow_abs (by decide : Even 4), mul_pow]
  exact h

lemma basic_error (w : List ℕ) :
  let E (w : List ℕ) : ℝ := w.count 0 - ((√17 - 1) / 4) * w.length
  |E w| ≤ w.length := by
  intro E
  have hp : 0 ≤ (√17 - 1) / 4 ∧ (√17 - 1) / 4 ≤ 1 := by
    have := sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
    have := sqrt_nonneg (17 : ℝ)
    constructor <;> nlinarith
  have count : (w.count 0 : ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
  apply abs_le.mpr
  unfold E
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) w.length,
    Nat.cast_nonneg (α := ℝ) (w.count 0)]

/- One layer of a single token gives one or two complete tokens.
Only the two-token case contributes a cross term to the square. -/
set_option maxHeartbeats 650000 in
lemma energy (margin : H1) (covariance : H2) :
  let token (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  let run (s : List (Fin 3)) (w : List ℕ) :=
    s.foldl (fun u c => step (pad c ++ u)) w
  let E (w : List ℕ) : ℝ := w.count 0 - ((√17 - 1) / 4) * w.length
  ∃ B : ℝ, 0 < B ∧ ∀ (s : List (Fin 3)) (p : Fin 3),
    E (run s (token p)) ^ 2 ≤ B * (17 / 6) ^ s.length := by
  intro token pad run E
  obtain ⟨K, hk, mix⟩ := mixed_bound margin covariance
  have pos : 0 < K := by linarith
  have cases' : ∀ c p : Fin 3, ∃ u : Fin 3,
      step (pad c ++ token p) = token u ∨
      ∃ v : Fin 3, step (pad c ++ token p) = token u ++ token v := by decide +kernel
  have binary (p : Fin 3) : ∀ i, (token p).getD i 0 ≤ 1 := by
    intro i
    by_cases h : i < 4
    · fin_cases p <;> interval_cases i <;> decide
    · have short : (token p).length ≤ 4 := by fin_cases p <;> decide
      rw [List.getD_eq_default _ _ (by omega)]
      decide
  have additive (x y : List ℕ) : E (x ++ y) = E x + E y := by
    unfold E
    rw [List.count_append, List.length_append]
    push_cast
    ring
  refine ⟨16 * K, by positivity, ?_⟩
  suffices ∀ d : ℕ, ∀ (s : List (Fin 3)) (p : Fin 3), s.length = d →
      E (run s (token p)) ^ 2 ≤ 16 * K * (17 / 6) ^ d from fun s p => this _ s p rfl
  intro d
  induction d with
  | zero =>
    intro s p h
    have e : s = [] := List.length_eq_zero_iff.mp h
    subst s
    have b : |E (token p)| ≤ (token p).length := basic_error _
    have len : ((token p).length : ℝ) ≤ 4 := by fin_cases p <;> norm_num [token]
    change E (token p) ^ 2 ≤ _
    rw [pow_zero]
    obtain ⟨l, u⟩ := abs_le.mp b
    nlinarith
  | succ d ih =>
    rintro (_ | ⟨c, s⟩) p h
    · simp at h
    have hs : s.length = d := by simpa using h
    have z : 0 ≤ K * ((17 : ℝ) / 6) ^ d := by positivity
    change E (run s (step (pad c ++ token p))) ^ 2 ≤ _
    rw [pow_succ ((17 : ℝ) / 6) d]
    obtain ⟨u, eq | ⟨v, eq⟩⟩ := cases' c p
    · rw [eq]
      linarith [ih s u hs]
    · rw [eq]
      obtain ⟨r, hr, split⟩ := suffix s (token u) (token v) (binary u)
      change run s (token u ++ token v) = run s (token u) ++ run r (token v) at split
      have m : |E (run s (token u)) *
          (E (run s (token u ++ token v)) - E (run s (token u)))| ≤
          K * (17 / 6) ^ s.length := mix s u v
      rw [split, additive, add_sub_cancel_left, hs] at m
      rw [split, additive]
      nlinarith [ih s u hs, ih r v (hr.trans hs), (abs_le.mp m).2]

/-! ## Stable prefixes from the parent R2 file

These private lemmas are copied with their original statement. The
public lemmas of the imported reduction supply the one-step facts.
-/

lemma len_step (w : List ℕ) (hg : (∀ i : ℕ, w.getD i 0 ≤ 1 ∧ (w.getD i 0 = 1 → w.getD (i+1) 0 = 0))) :
    3 * (w.length / 2) ≤ (step w).length := by
  match w with
  | [] => simp
  | [x] => simp [step]
  | x :: y :: t =>
    have hx := (hg 0).1
    have hy := (hg 1).1
    have hxy := (hg 0).2
    simp at hx hy hxy
    have gt : (∀ i : ℕ, t.getD i 0 ≤ 1 ∧ (t.getD i 0 = 1 → t.getD (i+1) 0 = 0)) := by
      intro i
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, List.getD] using hg (i+2)
    have ih := len_step t gt
    have hb : 3 ≤ (step [x,y]).length := by
      interval_cases x <;> interval_cases y <;> simp_all [step]
    rw [step_cons, List.length_append]
    simp only [List.length_cons]
    omega

lemma word_good (t : ℕ) : (∀ i : ℕ, (step^[t] [0,0]).getD i 0 ≤ 1 ∧ ((step^[t] [0,0]).getD i 0 = 1 → (step^[t] [0,0]).getD (i+1) 0 = 0)) := by
  cases t with
  | zero =>
    apply good_of_small _ (by simp)
    intro i hi
    interval_cases i <;> decide
  | succ t => rw [Function.iterate_succ_apply']; exact good_step _

lemma word_len (t : ℕ) : t + 4 ≤ (step^[t+1] [0,0]).length := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Function.iterate_succ_apply' (n := t+1)]
    have h := len_step _ (word_good (t+1))
    omega

lemma word_prefix {i j : ℕ} (h : i ≤ j) :
    step^[i] [0,0] <+: step^[j] [0,0] := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (iter_prefix_succ _)

lemma prefix_count (j L : ℕ) (hj : L + 2 ≤ j) :
    ((step^[j] [0,0]).take L).count 0 = Nat.count (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (L+1) := by
  induction L with
  | zero => simp [Nat.count_succ]
  | succ L ih =>
    have hs := word_len (L+2)
    rw [show L+2+1 = L+1+2 by omega] at hs
    have hpre := word_prefix (show L+1+2 ≤ j by omega)
    have hlen := hpre.length_le
    have hindex : L < (step^[j] [0,0]).length := by omega
    have he : A288991 (L+1) = (step^[j] [0,0])[L] := by
      unfold A288991
      simp only [Nat.add_sub_cancel]
      rw [← getD_of_prefix hpre (by omega : L < (step^[L+1+2] [0,0]).length)]
      simp [List.getD, hindex]
    rw [← List.take_concat_get' _ _ hindex, List.count_append, ih (by omega), Nat.count_succ (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (L+1)]
    by_cases hz : (step^[j] [0,0])[L] = 0
    · simp [he, hz]
    · simp [he, hz]

lemma encode (w : List ℕ) : ∃ p : List (Fin 3), p.flatMap (fun p : Fin 3 => if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]) = step w := by
  match w with
  | [] => exact ⟨[], rfl⟩
  | [_] => exact ⟨[], rfl⟩
  | a :: b :: t =>
    obtain ⟨p,hp⟩ := encode t
    rw [step_cons, ← hp]
    rcases blk_cases a b with h|h|h|h <;> rw [h]
    · exact ⟨0::p,rfl⟩
    · exact ⟨1::p,rfl⟩
    · exact ⟨2::p,rfl⟩
    · exact ⟨p,rfl⟩

/-! ## From complete packets to arbitrary prefixes -/

lemma length_step_upper (w : List ℕ) : (step w).length ≤ 2 * w.length := by
  match w with
  | [] => decide
  | [x] => simp [step]
  | x :: y :: t =>
    have h := length_step_upper t
    have b : (step [x,y]).length ≤ 4 := by
      rcases blk_cases x y with e | e | e | e <;> rw [e] <;> decide
    rw [step_cons, List.length_append]
    simp only [List.length_cons]
    omega

lemma packet_upper :
  let token (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  let run (s : List (Fin 3)) (w : List ℕ) :=
    s.foldl (fun u c => step (pad c ++ u)) w
  ∀ s : List (Fin 3), ∀ p, (run s (token p)).length ≤ 6 * 2 ^ s.length := by
  intro token pad run
  have bound (s : List (Fin 3)) (w : List ℕ) :
      (run s w).length + 2 ≤ (w.length + 2) * 2 ^ s.length := by
    induction s generalizing w with
    | nil => simp [run]
    | cons c s ih =>
      have short : (pad c).length ≤ 1 := by fin_cases c <;> decide
      have hs := length_step_upper (pad c ++ w)
      rw [List.length_append] at hs
      refine le_trans (ih (step (pad c ++ w))) ?_
      rw [List.length_cons, pow_succ]
      have le : (step (pad c ++ w)).length + 2 ≤ 2 * (w.length + 2) := by omega
      exact (Nat.mul_le_mul_right _ le).trans_eq (by ring)
  intro s p
  have h : (token p).length + 2 ≤ 6 := by fin_cases p <;> decide
  exact (Nat.le_add_right _ 2).trans ((bound s (token p)).trans (Nat.mul_le_mul_right _ h))

/-- Every depth-(d+1) iterate is a concatenation of packets of depth d. -/
lemma split_packets (d : ℕ) (w : List ℕ) :
  let token (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  let run (s : List (Fin 3)) (w : List ℕ) :=
    s.foldl (fun u c => step (pad c ++ u)) w
  ∃ xs : List (List ℕ), step^[d + 1] w = xs.flatten ∧
    ∀ u ∈ xs, ∃ (s : List (Fin 3)) (p : Fin 3), s.length = d ∧ u = run s (token p) := by
  intro token pad run
  have nil (s : List (Fin 3)) : run s [] = [] := by
    induction s with
    | nil => rfl
    | cons c s ih =>
      change run s (step (pad c ++ [])) = []
      rw [show step (pad c ++ []) = [] by fin_cases c <;> decide, ih]
  have allZero (k : ℕ) (u : List ℕ) :
      run (List.replicate k 0) u = step^[k] u := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, Function.iterate_succ_apply]
      exact ih (step u)
  have binary (p : Fin 3) : ∀ i, (token p).getD i 0 ≤ 1 := by
    intro i
    by_cases h : i < 4
    · fin_cases p <;> interval_cases i <;> decide
    · have short : (token p).length ≤ 4 := by fin_cases p <;> decide
      rw [List.getD_eq_default _ _ (by omega)]
      decide
  have blocks (p s : List (Fin 3)) (hs : s.length = d) :
      ∃ xs : List (List ℕ), run s (p.flatMap token) = xs.flatten ∧
        ∀ u ∈ xs, ∃ (r : List (Fin 3)) (q : Fin 3), r.length = d ∧ u = run r (token q) := by
    induction p generalizing s with
    | nil => exact ⟨[], nil s, by simp⟩
    | cons x p ih =>
      obtain ⟨r, hr, split⟩ := suffix s (token x) (p.flatMap token) (binary x)
      obtain ⟨xs, eq, ok⟩ := ih r (hr.trans hs)
      refine ⟨run s (token x) :: xs, ?_, ?_⟩
      · rw [List.flatMap_cons, List.flatten_cons, ← eq]
        exact split
      · intro u hu
        rcases List.mem_cons.mp hu with e | h
        · exact ⟨s, x, hs, e⟩
        · exact ok u h
  obtain ⟨p, hp⟩ := encode w
  change p.flatMap token = step w at hp
  rw [Function.iterate_succ_apply, ← hp, ← allZero]
  exact blocks p _ (by simp)

lemma packet_accuracy (margin : H1) (covariance : H2) (ε : ℝ) (hε : 0 < ε) :
  let token (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let pad (c : Fin 3) : List ℕ :=
    if c = 0 then [] else if c = 1 then [0] else [1]
  let run (s : List (Fin 3)) (w : List ℕ) :=
    s.foldl (fun u c => step (pad c ++ u)) w
  let E (w : List ℕ) : ℝ := w.count 0 - ((√17 - 1) / 4) * w.length
  ∃ d : ℕ, ∀ (s : List (Fin 3)) (p : Fin 3), s.length = d →
    |E (run s (token p))| ≤ ε * (run s (token p)).length := by
  intro token pad run E
  obtain ⟨B, hB, hb⟩ := energy margin covariance
  have decays := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 50 / 51) (by norm_num)
  obtain ⟨d, hd⟩ := (decays.eventually (gt_mem_nhds
    (show (0 : ℝ) < ε^2 / 4 / B by positivity))).exists
  change (50 / 51 : ℝ)^d < ε^2 / 4 / B at hd
  have small : B * (50 / 51 : ℝ) ^ d ≤ ε^2 / 4 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hB).mp hd).le
  refine ⟨d, ?_⟩
  intro s p hs
  let u := run s (token p)
  have growth : (17/10 : ℝ)^d ≤ 2 * (u.length : ℝ) := hs ▸ expansion s p
  have energy' : E u ^ 2 ≤ B * (17/6)^d := hs ▸ hb s p
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [sq_abs]
  calc
    _ ≤ B * (17 / 6) ^ d := energy'
    _ = B * (50 / 51)^d * (((17/10 : ℝ)^d)^2) := by
      rw [pow_right_comm (17/10 : ℝ) d 2, mul_assoc, ← mul_pow]
      norm_num
    _ ≤ ε^2 / 4 * (2 * (u.length : ℝ))^2 :=
      mul_le_mul small (pow_le_pow_left₀ (by positivity) growth _) (by positivity) (by positivity)
    _ = _ := by change _ = (ε * u.length) ^ 2; ring

/-- At most one packet is incomplete, regardless of the prefix length. -/
lemma cut_error (ε B : ℝ) (he : 0 < ε) (hb : 0 ≤ B) :
  let E (w : List ℕ) : ℝ := w.count 0 - ((√17 - 1) / 4) * w.length
  ∀ (xs : List (List ℕ)) (n : ℕ),
    (∀ u ∈ xs, |E u| ≤ ε * u.length ∧ (u.length : ℝ) ≤ B) →
    |E (xs.flatten.take n)| ≤ ε * (xs.flatten.take n).length + B := by
  intro E xs
  induction xs with
  | nil => intro n h; simp [E, hb]
  | cons u xs ih =>
    intro n h
    obtain ⟨hu, hlen⟩ := h u (by simp)
    rw [List.flatten_cons]
    by_cases hn : n ≤ u.length
    · rw [List.take_append_of_le_length hn]
      have b : |E (u.take n)| ≤ (u.take n).length := basic_error _
      have l : ((u.take n).length : ℝ) ≤ u.length := by
        exact_mod_cast (List.length_take_le n u).trans hn
      exact (b.trans (l.trans hlen)).trans (le_add_of_nonneg_left (by positivity))
    · rw [List.take_append, List.take_of_length_le (by omega : u.length ≤ n)]
      let v := xs.flatten.take (n - u.length)
      have hv : |E v| ≤ ε * v.length + B :=
        ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have add : E (u ++ v) = E u + E v := by
        unfold E
        rw [List.count_append, List.length_append]
        push_cast
        ring
      change |E (u ++ v)| ≤ ε * ((u ++ v).length : ℝ) + B
      rw [add, List.length_append, Nat.cast_add]
      linarith [abs_add_le (E u) (E v)]

/-- The two finite moment estimates yield the predicted density, which is
stronger than the Cauchy property required by R2.H1. -/
lemma exact_density (margin : H1) (covariance : H2) :
    Tendsto (fun t : ℕ =>
      (Nat.count (fun i => 1 ≤ i ∧ A288991 i = 0) (t + 1) : ℝ) / t)
      atTop (nhds ((√17 - 1) / 4)) := by
  let Z := fun t : ℕ => Nat.count (fun i => 1 ≤ i ∧ A288991 i = 0) (t + 1)
  let ρ := (√17 - 1) / 4
  let E (w : List ℕ) : ℝ := w.count 0 - ρ * w.length
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have half : 0 < ε / 2 := by positivity
  obtain ⟨d, hd⟩ := packet_accuracy margin covariance _ half
  let B := (6 : ℝ) * 2 ^ d
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨N + 1, ?_⟩
  intro n hn
  let w := step^[n + 2] [0,0]
  let j := d + 1 + (n + 2)
  have size : n ≤ (step^[j] [0,0]).length := by
    have h := word_len (d + n + 2)
    rw [show d + n + 2 + 1 = j by unfold j; omega] at h
    omega
  obtain ⟨xs, ex, hx⟩ := split_packets d w
  have total : step^[j] [0,0] = xs.flatten := by
    rw [show j = d + 1 + (n + 2) by rfl, Function.iterate_add_apply]
    exact ex
  have size' : (xs.flatten.take n).length = n := by
    rw [← total, List.length_take, min_eq_left size]
  have zero : (xs.flatten.take n).count 0 = Z n := by
    rw [← total]
    exact prefix_count j n (by unfold j; omega)
  have good : ∀ u ∈ xs, |E u| ≤ ε / 2 * u.length ∧ (u.length : ℝ) ≤ B := by
    intro u hu
    obtain ⟨s, p, hs, rfl⟩ := hx u hu
    refine ⟨hd s p hs, ?_⟩
    have bound := packet_upper s p
    rw [hs] at bound
    unfold B
    exact_mod_cast bound
  have estimate : |E (xs.flatten.take n)| ≤ ε / 2 * (xs.flatten.take n).length + B :=
    cut_error _ _ half hb xs n good
  unfold E at estimate
  rw [zero, size'] at estimate
  have np : (0 : ℝ) < n := by exact_mod_cast show 0 < n by omega
  have large : 2 * B < n * ε := by
    have gt : (N : ℝ) < n := by exact_mod_cast show N < n by omega
    exact (div_lt_iff₀ he).mp (hN.trans gt)
  rw [Real.dist_eq]
  change |(Z n : ℝ) / n - ρ| < ε
  rw [show (Z n : ℝ) / n - ρ = ((Z n : ℝ) - ρ * n) / n by field_simp,
    abs_div, abs_of_pos np, div_lt_iff₀ np]
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a288992_R2.H1 :=
  fun h₁ h₂ => (exact_density h₁ h₂).cauchySeq

end OMA.R_oeis_a288992_R2_H1_R1
