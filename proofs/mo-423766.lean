import OMAStatements.S_mo_423766

open Filter

private noncomputable def factors : Finset ℕ :=
  insert 1 ((Finset.range (Nat.nth Nat.Prime 8 + 1)).filter Nat.Prime)

private lemma factors_card : factors.card = 10 := by
  rw [factors, Finset.card_insert_of_notMem (by simp [Nat.not_prime_one]),
    ← Nat.count_eq_card_filter_range, Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]

private lemma factor_count {n T : ℕ} (hn : n ≠ 0) (hlog : Real.log n < 2 * T) :
    n.primeFactorsList.length ≤ 3 * T := by
  have hp : 2 ^ n.primeFactorsList.length ≤ n := by
    calc
      _ ≤ n.primeFactorsList.prod :=
        List.pow_card_le_prod _ _ fun _ h => (Nat.prime_of_mem_primeFactorsList h).two_le
      _ = n := Nat.prod_primeFactorsList hn
  have h := Real.log_le_log (show (0 : ℝ) < 2 ^ n.primeFactorsList.length by positivity)
    (show (2 : ℝ) ^ n.primeFactorsList.length ≤ n by exact_mod_cast hp)
  rw [Real.log_pow] at h
  have htwo : (2 : ℝ) / 3 ≤ Real.log 2 := by
    convert Real.le_log_one_add_of_nonneg (x := 1) (by norm_num) using 1 <;> norm_num
  have hlo := mul_le_mul_of_nonneg_left htwo
    (show (0 : ℝ) ≤ n.primeFactorsList.length by positivity)
  exact_mod_cast (show (n.primeFactorsList.length : ℝ) ≤ (3 : ℝ) * T by linarith)

-- Padding the prime factors with ones gives a multiset of fixed size whose product is the number.
private lemma exists_factor_multiset {n T : ℕ}
    (hn : n ∈ Nat.smoothNumbers (Nat.nth Nat.Prime 8 + 1))
    (hlog : Real.log n < 2 * T) :
    ∃ s : Sym (↥factors) (3 * T), (s.toMultiset.map Subtype.val).prod = n := by
  obtain ⟨hn0, hprime⟩ := Nat.mem_smoothNumbers.mp hn
  let l := n.primeFactorsList ++ List.replicate (3 * T - n.primeFactorsList.length) 1
  have hl : ∀ a ∈ (l : Multiset ℕ), a ∈ factors := by
    intro a ha
    rw [Multiset.mem_coe, List.mem_append] at ha
    rcases ha with ha | ha
    · exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hprime a ha),
          Nat.prime_of_mem_primeFactorsList ha⟩)
    · have ha1 := List.eq_of_mem_replicate ha
      simp [factors, ha1]
  let m := (l : Multiset ℕ).attach.map fun a => (⟨a.val, hl a.val a.property⟩ : ↥factors)
  have hlen : m.card = 3 * T := by
    simp only [m, Multiset.card_map, Multiset.card_attach, Multiset.coe_card]
    simpa only [l, List.length_append, List.length_replicate] using
      Nat.add_sub_of_le (factor_count hn0 hlog)
  refine ⟨⟨m, hlen⟩, ?_⟩
  change (m.map Subtype.val).prod = n
  simp only [m, Multiset.map_map]
  change ((l : Multiset ℕ).attach.map Subtype.val).prod = n
  rw [Multiset.attach_map_val, Multiset.prod_coe]
  simp [l, List.prod_append, List.prod_replicate, Nat.prod_primeFactorsList hn0]

-- The padded multisets number at most (4T)^9 / 9!, which is strictly less than T^9.
private lemma multiset_count_lt {T : ℕ} (hT : 9 ≤ T) :
    Fintype.card (Sym (↥factors) (3 * T)) < T ^ 9 := by
  classical
  rw [Sym.card_sym_eq_choose, Fintype.card_coe, factors_card]
  have heq : 10 + 3 * T - 1 = 3 * T + 9 := by omega
  rw [heq, Nat.choose_symm_add]
  have hle : (3 * T + 9).choose 9 * Nat.factorial 9 ≤ (4 * T) ^ 9 := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hlt : (4 * T) ^ 9 < T ^ 9 * Nat.factorial 9 := by
    rw [mul_pow, mul_comm (T ^ 9)]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  exact Nat.lt_of_mul_lt_mul_right (hle.trans_lt hlt)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423766.main) := by
  classical
  intro h
  obtain ⟨A, hA⟩ := eventually_atTop.mp (h 9 (by decide))
  obtain ⟨T, hT⟩ := exists_nat_ge (max (9 : ℝ) A)
  have hT9 : 9 ≤ T := by exact_mod_cast (le_max_left (9 : ℝ) A).trans hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hden : 0 < (T : ℝ) ^ 8 := pow_pos hTpos _
  -- Subdivide [T, 2T) into T^9 half-open intervals of length 1 / T^8.
  let t (i : Fin (T ^ 9)) : ℝ := T + (i.val : ℝ) / (T : ℝ) ^ 8
  have hcases (i : Fin (T ^ 9)) :
      ∃ s : Sym (↥factors) (3 * T),
        t i ≤ Real.log (s.toMultiset.map Subtype.val).prod ∧
        Real.log (s.toMultiset.map Subtype.val).prod < t i + 1 / (T : ℝ) ^ 8 := by
    have hstart : (T : ℝ) ≤ t i := le_add_of_nonneg_right (by positivity)
    have hAexp : A ≤ Real.exp (t i) := calc
      A ≤ T := (le_max_right (9 : ℝ) A).trans hT
      _ ≤ t i := hstart
      _ ≤ Real.exp (t i) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    obtain ⟨n, hn, hnlo, hnhi⟩ := hA _ hAexp
    change n ∈ Nat.smoothNumbers (Nat.nth Nat.Prime 8 + 1) at hn
    change Real.exp (t i) ≤ (n : ℝ) at hnlo
    change (n : ℝ) < Real.exp (t i) + Real.exp (t i) / Real.log (Real.exp (t i)) ^ 8 at hnhi
    rw [Real.log_exp] at hnhi
    have hnpos := (Real.exp_pos (t i)).trans_le hnlo
    have hlow : t i ≤ Real.log n := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (t i)) hnlo
    have hwidth : 1 / (t i) ^ 8 ≤ 1 / (T : ℝ) ^ 8 :=
      one_div_le_one_div_of_le hden (pow_le_pow_left₀ hTpos.le hstart _)
    have hexp : Real.exp (t i) + Real.exp (t i) / (t i) ^ 8 ≤
        Real.exp (t i + 1 / (T : ℝ) ^ 8) := calc
      _ = Real.exp (t i) * (1 + 1 / (t i) ^ 8) := by ring
      _ ≤ Real.exp (t i) * Real.exp (1 / (T : ℝ) ^ 8) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (add_le_add_right hwidth 1).trans (by
          simpa only [add_comm] using Real.add_one_le_exp (1 / (T : ℝ) ^ 8))
      _ = _ := (Real.exp_add _ _).symm
    have hhigh : Real.log n < t i + 1 / (T : ℝ) ^ 8 := by
      simpa only [Real.log_exp] using Real.log_lt_log hnpos (hnhi.trans_le hexp)
    have hmax : t i + 1 / (T : ℝ) ^ 8 ≤ 2 * T := by
      have hi : (i.val : ℝ) + 1 ≤ (T : ℝ) ^ 9 := by
        exact_mod_cast (Nat.succ_le_of_lt i.isLt)
      have hb : ((i.val : ℝ) + 1) / (T : ℝ) ^ 8 ≤ T :=
        (div_le_iff₀ hden).mpr (hi.trans_eq (pow_succ' (T : ℝ) 8))
      dsimp [t]
      rw [add_assoc, ← add_div]
      linarith
    obtain ⟨s, hs⟩ := exists_factor_multiset hn (hhigh.trans_le hmax)
    exact ⟨s, hs.symm ▸ hlow, hs.symm ▸ hhigh⟩
  choose s hs using hcases
  have hsep {i j : Fin (T ^ 9)} (hij : i < j) : t i + 1 / (T : ℝ) ^ 8 ≤ t j := by
    have hh : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (Nat.succ_le_of_lt hij)
    dsimp [t]
    rw [add_assoc, ← add_div]
    exact add_le_add_right (div_le_div_of_nonneg_right hh hden.le) _
  have hne {i j : Fin (T ^ 9)} (hij : i < j) : s i ≠ s j := by
    intro heq
    have hab := (hs i).2.trans_le (hsep hij)
    rw [heq] at hab
    exact (not_lt_of_ge (hs j).1) hab
  have hinj : Function.Injective s := fun i j heq =>
    le_antisymm (le_of_not_gt fun hji => hne hji heq.symm)
      (le_of_not_gt fun hij => hne hij heq)
  have hcard := Fintype.card_le_of_injective s hinj
  rw [Fintype.card_fin] at hcard
  exact (not_le_of_gt (multiset_count_lt hT9)) hcard
