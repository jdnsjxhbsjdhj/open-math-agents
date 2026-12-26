import OMAStatements.S_mo_212718

/-!
# Proof for straight-line program lower bounds for factorial and Pochhammer polynomials

Source: https://mathoverflow.net/questions/212718
Credit: @Kay0k1
-/

open OMA.S_mo_212718

private lemma evalSLPTable_eq_of_le (ops : ℕ → IntOp) :
    ∀ k j : ℕ, j ≤ k → evalSLPTable ops k j = evalSLP ops j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst this; rfl
  | succ m ih =>
    intro j hj
    unfold evalSLPTable
    by_cases h : j = m + 1
    · subst h; simp [evalSLP, evalSLPTable]
    · simp only [h, ite_false]
      exact ih j (by omega)

private lemma evalPolySLPTable_eq_of_le (ops : ℕ → PolyOp) :
    ∀ k j : ℕ, j ≤ k → evalPolySLPTable ops k j = evalPolySLP ops j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst this; rfl
  | succ m ih =>
    intro j hj
    unfold evalPolySLPTable
    by_cases h : j = m + 1
    · subst h; simp [evalPolySLP, evalPolySLPTable]
    · simp only [h, ite_false]
      exact ih j (by omega)

private lemma evalSLP_bound (ops : ℕ → IntOp) (L : ℕ) (hval : ValidSLP ops L) :
    ∀ k : ℕ, k ≤ L → |evalSLP ops k| ≤ (2 : ℤ) ^ (2 ^ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp [evalSLP, evalSLPTable]
    | succ m =>
      have hm : m < L := by omega
      have hv := hval m hm
      have heq : evalSLP ops (m + 1) = (ops m).eval (evalSLPTable ops m) := by
        simp [evalSLP, evalSLPTable]
      rw [heq]
      have hsq : (2 : ℤ) ^ (2 ^ (m + 1)) = (2 : ℤ) ^ (2 ^ m) * (2 : ℤ) ^ (2 ^ m) := by
        rw [← pow_add, pow_succ]; ring_nf
      have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ m) := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        calc (2 : ℤ) = (2 : ℤ) ^ 1 := by ring
          _ ≤ (2 : ℤ) ^ (2 ^ m) := pow_le_pow_right₀ (by norm_num) this
      cases hop : ops m with
      | const0 =>
        simp only [IntOp.eval, abs_zero]
        positivity
      | const1 =>
        simp only [IntOp.eval, abs_one]
        exact one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
      | add i j =>
        rw [hop] at hv
        rcases hv with ⟨hi, hj⟩
        have hbi : |evalSLPTable ops m i| ≤ (2 : ℤ) ^ (2 ^ m) := by
          rw [evalSLPTable_eq_of_le ops m i hi]
          exact (ih i (by omega) (by omega)).trans (pow_le_pow_right₀ (by norm_num)
            (Nat.pow_le_pow_right (by norm_num) hi))
        have hbj : |evalSLPTable ops m j| ≤ (2 : ℤ) ^ (2 ^ m) := by
          rw [evalSLPTable_eq_of_le ops m j hj]
          exact (ih j (by omega) (by omega)).trans (pow_le_pow_right₀ (by norm_num)
            (Nat.pow_le_pow_right (by norm_num) hj))
        change |evalSLPTable ops m i + evalSLPTable ops m j| ≤ (2 : ℤ) ^ (2 ^ (m + 1))
        calc |evalSLPTable ops m i + evalSLPTable ops m j|
            ≤ |evalSLPTable ops m i| + |evalSLPTable ops m j| := abs_add_le _ _
          _ ≤ (2 : ℤ) ^ (2 ^ m) + (2 : ℤ) ^ (2 ^ m) := add_le_add hbi hbj
          _ = 2 * (2 : ℤ) ^ (2 ^ m) := by ring
          _ ≤ (2 : ℤ) ^ (2 ^ m) * (2 : ℤ) ^ (2 ^ m) := by nlinarith
          _ = (2 : ℤ) ^ (2 ^ (m + 1)) := hsq.symm
      | sub i j =>
        rw [hop] at hv
        rcases hv with ⟨hi, hj⟩
        have hbi : |evalSLPTable ops m i| ≤ (2 : ℤ) ^ (2 ^ m) := by
          rw [evalSLPTable_eq_of_le ops m i hi]
          exact (ih i (by omega) (by omega)).trans (pow_le_pow_right₀ (by norm_num)
            (Nat.pow_le_pow_right (by norm_num) hi))
        have hbj : |evalSLPTable ops m j| ≤ (2 : ℤ) ^ (2 ^ m) := by
          rw [evalSLPTable_eq_of_le ops m j hj]
          exact (ih j (by omega) (by omega)).trans (pow_le_pow_right₀ (by norm_num)
            (Nat.pow_le_pow_right (by norm_num) hj))
        change |evalSLPTable ops m i - evalSLPTable ops m j| ≤ (2 : ℤ) ^ (2 ^ (m + 1))
        calc |evalSLPTable ops m i - evalSLPTable ops m j|
            ≤ |evalSLPTable ops m i| + |evalSLPTable ops m j| := abs_sub _ _
          _ ≤ (2 : ℤ) ^ (2 ^ m) + (2 : ℤ) ^ (2 ^ m) := add_le_add hbi hbj
          _ = 2 * (2 : ℤ) ^ (2 ^ m) := by ring
          _ ≤ (2 : ℤ) ^ (2 ^ m) * (2 : ℤ) ^ (2 ^ m) := by nlinarith
          _ = (2 : ℤ) ^ (2 ^ (m + 1)) := hsq.symm
      | mul i j =>
        rw [hop] at hv
        rcases hv with ⟨hi, hj⟩
        have hbi : |evalSLPTable ops m i| ≤ (2 : ℤ) ^ (2 ^ m) := by
          rw [evalSLPTable_eq_of_le ops m i hi]
          exact (ih i (by omega) (by omega)).trans (pow_le_pow_right₀ (by norm_num)
            (Nat.pow_le_pow_right (by norm_num) hi))
        have hbj : |evalSLPTable ops m j| ≤ (2 : ℤ) ^ (2 ^ m) := by
          rw [evalSLPTable_eq_of_le ops m j hj]
          exact (ih j (by omega) (by omega)).trans (pow_le_pow_right₀ (by norm_num)
            (Nat.pow_le_pow_right (by norm_num) hj))
        change |evalSLPTable ops m i * evalSLPTable ops m j| ≤ (2 : ℤ) ^ (2 ^ (m + 1))
        calc |evalSLPTable ops m i * evalSLPTable ops m j|
            = |evalSLPTable ops m i| * |evalSLPTable ops m j| := abs_mul _ _
          _ ≤ (2 : ℤ) ^ (2 ^ m) * (2 : ℤ) ^ (2 ^ m) :=
              mul_le_mul hbi hbj (abs_nonneg _) (by positivity)
          _ = (2 : ℤ) ^ (2 ^ (m + 1)) := hsq.symm

private lemma two_pow_le_factorial (n : ℕ) (hn : 4 ≤ n) : 2 ^ n ≤ Nat.factorial n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 3
    · subst h; decide
    · have hm4 : 4 ≤ m := by omega
      have := ih hm4
      rw [pow_succ, Nat.factorial_succ]
      calc 2 ^ m * 2 ≤ Nat.factorial m * 2 := Nat.mul_le_mul_right 2 this
        _ ≤ Nat.factorial m * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (m + 1) * Nat.factorial m := Nat.mul_comm _ _

private lemma evalPolySLP_natDegree_le (ops : ℕ → PolyOp) (L : ℕ) (hval : ValidPolySLP ops L) :
    ∀ k : ℕ, k ≤ L → (evalPolySLP ops k).natDegree ≤ 2 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp [evalPolySLP, evalPolySLPTable]
    | succ m =>
      have hm : m < L := by omega
      have hv := hval m hm
      have heq : evalPolySLP ops (m + 1) = (ops m).eval (evalPolySLPTable ops m) := by
        simp [evalPolySLP, evalPolySLPTable]
      rw [heq]
      have hpow_le : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      cases hop : ops m with
      | const0 => simp [PolyOp.eval]
      | const1 => simp [PolyOp.eval]
      | varX =>
        simp only [PolyOp.eval, Polynomial.natDegree_X]
        exact Nat.one_le_two_pow
      | add i j =>
        rw [hop] at hv
        rcases hv with ⟨hi, hj⟩
        have hbi : (evalPolySLPTable ops m i).natDegree ≤ 2 ^ m := by
          rw [evalPolySLPTable_eq_of_le ops m i hi]
          exact (ih i (by omega) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hi)
        have hbj : (evalPolySLPTable ops m j).natDegree ≤ 2 ^ m := by
          rw [evalPolySLPTable_eq_of_le ops m j hj]
          exact (ih j (by omega) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hj)
        change (evalPolySLPTable ops m i + evalPolySLPTable ops m j).natDegree ≤ 2 ^ (m + 1)
        exact (Polynomial.natDegree_add_le _ _).trans ((max_le hbi hbj).trans hpow_le)
      | sub i j =>
        rw [hop] at hv
        rcases hv with ⟨hi, hj⟩
        have hbi : (evalPolySLPTable ops m i).natDegree ≤ 2 ^ m := by
          rw [evalPolySLPTable_eq_of_le ops m i hi]
          exact (ih i (by omega) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hi)
        have hbj : (evalPolySLPTable ops m j).natDegree ≤ 2 ^ m := by
          rw [evalPolySLPTable_eq_of_le ops m j hj]
          exact (ih j (by omega) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hj)
        change (evalPolySLPTable ops m i - evalPolySLPTable ops m j).natDegree ≤ 2 ^ (m + 1)
        exact (Polynomial.natDegree_sub_le _ _).trans ((max_le hbi hbj).trans hpow_le)
      | mul i j =>
        rw [hop] at hv
        rcases hv with ⟨hi, hj⟩
        have hbi : (evalPolySLPTable ops m i).natDegree ≤ 2 ^ m := by
          rw [evalPolySLPTable_eq_of_le ops m i hi]
          exact (ih i (by omega) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hi)
        have hbj : (evalPolySLPTable ops m j).natDegree ≤ 2 ^ m := by
          rw [evalPolySLPTable_eq_of_le ops m j hj]
          exact (ih j (by omega) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hj)
        change (evalPolySLPTable ops m i * evalPolySLPTable ops m j).natDegree ≤ 2 ^ (m + 1)
        have hadd : (evalPolySLPTable ops m i * evalPolySLPTable ops m j).natDegree ≤ 2 ^ m + 2 ^ m :=
          Polynomial.natDegree_mul_le.trans (Nat.add_le_add hbi hbj)
        have heq2 : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
        omega

-- Constructive SLP of length 2*n + 1 computing n!
-- Wire 1 (op 0): const1 = 1 = 0!
-- Wire 2 (op 1): const1 = 1 = 0 + 1
-- Invariant for n >= 0: wire (2*n + 1) = n!, wire (2*n + 2) = n + 1
-- op (2*n + 2) writes wire (2*n + 3) = (n+1)! = mul (2*n + 1) (2*n + 2)  (valid: both <= 2*n + 2!)
-- op (2*n + 3) writes wire (2*n + 4) = n+2 = add (2*n + 2) 1            (valid: both <= 2*n + 3!)
private def factOps : ℕ → IntOp
  | 0 => .const1
  | 1 => .const1
  | k =>
    if k % 2 = 0 then
      .mul (k - 1) k
    else
      .add (k - 1) 1

private lemma factOps_valid : ∀ k : ℕ, (factOps k).ValidAt k := by
  intro k
  match k with
  | 0 => trivial
  | 1 => trivial
  | m + 2 =>
    change IntOp.ValidAt (m + 2) (if (m + 2) % 2 = 0 then .mul (m + 1) (m + 2) else .add (m + 1) 1)
    split_ifs <;> exact ⟨by omega, by omega⟩

private lemma evalSLP_succ (ops : ℕ → IntOp) (k : ℕ) :
    evalSLP ops (k + 1) = (ops k).eval (evalSLPTable ops k) := by
  simp [evalSLP, evalSLPTable]

private lemma evalSLP_factOps : ∀ n : ℕ,
    evalSLP factOps (2 * n + 1) = (Nat.factorial n : ℤ) ∧
    evalSLP factOps (2 * n + 2) = ((n + 1 : ℕ) : ℤ) := by
  intro n
  induction n with
  | zero =>
    simp [evalSLP, evalSLPTable, factOps, IntOp.eval]
  | succ m ih =>
    obtain ⟨hfact, hcnt⟩ := ih
    have h1 : evalSLP factOps 1 = 1 := by simp [evalSLP, evalSLPTable, factOps, IntOp.eval]
    have hfact' : evalSLP factOps (2 * (m + 1) + 1) = (Nat.factorial (m + 1) : ℤ) := by
      have heq : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      rw [heq, evalSLP_succ]
      have hop : factOps (2 * m + 2) = .mul (2 * m + 1) (2 * m + 2) := by
        cases h : 2 * m + 2 with
        | zero => omega
        | succ a =>
          cases a with
          | zero => omega
          | succ b =>
            have hmb : (b + 2) % 2 = 0 := by omega
            simp [factOps, hmb]; omega
      rw [hop, IntOp.eval,
        evalSLPTable_eq_of_le factOps (2 * m + 2) (2 * m + 1) (by omega),
        evalSLPTable_eq_of_le factOps (2 * m + 2) (2 * m + 2) le_rfl,
        hfact, hcnt, Nat.factorial_succ]
      push_cast; ring
    have hcnt' : evalSLP factOps (2 * (m + 1) + 2) = (((m + 1) + 1 : ℕ) : ℤ) := by
      have heq : 2 * (m + 1) + 2 = (2 * m + 3) + 1 := by omega
      rw [heq, evalSLP_succ]
      have hop : factOps (2 * m + 3) = .add (2 * m + 2) 1 := by
        cases h : 2 * m + 3 with
        | zero => omega
        | succ a =>
          cases a with
          | zero => omega
          | succ b =>
            have hmb : (b + 2) % 2 ≠ 0 := by omega
            simp [factOps, hmb]; omega
      rw [hop, IntOp.eval,
        evalSLPTable_eq_of_le factOps (2 * m + 3) (2 * m + 2) (by omega),
        evalSLPTable_eq_of_le factOps (2 * m + 3) 1 (by omega),
        hcnt, h1]
      push_cast; ring
    exact ⟨hfact', hcnt'⟩

theorem OMA.solution : type_of% @OMA.S_mo_212718.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Double-exponential value bound
    exact evalSLP_bound
  · -- (2) Unconditional Omega(log n) lower bound for computing n!
    intro n L ops hn hval heval
    have hbd := evalSLP_bound ops L hval L le_rfl
    rw [heval, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (Nat.factorial n : ℤ))] at hbd
    have h2n : (2 : ℤ) ^ n ≤ (Nat.factorial n : ℤ) := by
      exact_mod_cast two_pow_le_factorial n hn
    have hpow : (2 : ℤ) ^ n ≤ (2 : ℤ) ^ (2 ^ L) := h2n.trans hbd
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hpow
  · -- (3) Degree bound for univariate polynomial SLPs
    exact evalPolySLP_natDegree_le
  · -- (4) Root-counting lower bound
    intro n L ops hval hne hroots
    have hdeg := evalPolySLP_natDegree_le ops L hval L le_rfl
    set P := evalPolySLP ops L
    set S : Finset ℤ := (Finset.Icc 1 n).image (fun j : ℕ => (j : ℤ))
    have hcard_S : S.card = n := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
      omega
    have hsub : S ⊆ P.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      exact hroots j hj.1 hj.2
    have hle_roots : S.card ≤ P.roots.card :=
      (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hroots_le_deg : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  · -- (5) Constructive O(n) upper bound
    intro n
    exact ⟨factOps, fun k _ => factOps_valid k, (evalSLP_factOps n).1⟩
