import OMAStatements.S_mo_239639

open scoped BigOperators
open OMA.S_mo_239639

private theorem factorial_product_dvd {ι : Type*} (d : ι → ℕ) (s : Finset ι) :
    (∏ i ∈ s, (d i).factorial) ∣ (∑ i ∈ s, d i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (Nat.mul_dvd_mul_left _ ih).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem string_eq (n : ℕ) (d : Fin n → ℕ) (h : 1 ≤ ∑ i, d i) :
    psiInt (Fin.cons 0 d) = ∑ i : Fin n, if d i = 0 then 0 else psiInt (decAt d i) := by
  classical
  let S := ∑ i, d i
  let D := ∏ i, (d i).factorial
  have hD : 0 < D := Finset.prod_pos fun i _ => Nat.factorial_pos _
  have hS : 0 < S := h
  have hfac : S.factorial = S * (S - 1).factorial := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS)
    rw [hk]
    simp [Nat.factorial_succ]
  have term (i : Fin n) :
      (if d i = 0 then 0 else psiInt (decAt d i)) * D =
        d i * (S - 1).factorial := by
    by_cases hi : d i = 0
    · simp [hi]
    let e := decAt d i
    let t := (Finset.univ : Finset (Fin n)).erase i
    have hit : i ∉ t := Finset.notMem_erase _ _
    have ht : insert i t = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
    have hei : e i = d i - 1 := by simp [e, decAt]
    have he (j : Fin n) (hj : j ∈ t) : e j = d j := by
      have hji := (Finset.mem_erase.mp hj).1
      simp [e, decAt, Function.update_of_ne hji]
    have hsum : ∑ j, e j = S - 1 := by
      have hs : (∑ j ∈ t, e j) = ∑ j ∈ t, d j := Finset.sum_congr rfl he
      have hd : S = d i + ∑ j ∈ t, d j := by
        change (∑ j ∈ Finset.univ, d j) = _
        rw [← ht, Finset.sum_insert hit]
      rw [← ht, Finset.sum_insert hit, hei, hs, hd]
      omega
    have hprod : D = d i * (∏ j, (e j).factorial) := by
      have hp : (∏ j ∈ t, (e j).factorial) = ∏ j ∈ t, (d j).factorial :=
        Finset.prod_congr rfl fun j hj => congrArg Nat.factorial (he j hj)
      change (∏ j ∈ Finset.univ, (d j).factorial) = _
      rw [← ht, Finset.prod_insert hit, Finset.prod_insert hit, hei, hp, ← Nat.mul_assoc]
      have hk : d i - 1 + 1 = d i := by omega
      have hf := Nat.factorial_succ (d i - 1)
      rw [hk] at hf
      rw [hf]
    have hdvd : (∏ j, (e j).factorial) ∣ (S - 1).factorial := by
      rw [← hsum]
      exact factorial_product_dvd e Finset.univ
    simp only [if_neg hi]
    change ((∑ j, e j).factorial / (∏ j, (e j).factorial)) * D = _
    rw [hsum, hprod, mul_left_comm, Nat.div_mul_cancel hdvd]
  have hleft : psiInt (Fin.cons 0 d) = S.factorial / D := by
    simp [psiInt, Fin.sum_univ_succ, Fin.prod_univ_succ, S, D]
  apply Nat.eq_of_mul_eq_mul_right hD
  rw [hleft, Nat.div_mul_cancel (factorial_product_dvd d Finset.univ), Finset.sum_mul, hfac]
  simp_rw [term]
  exact Finset.sum_mul _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_239639.main := by
  refine ⟨?_, ?_, string_eq, ?_⟩
  · intro g n a b hba ha
    have hab : (∑ i, b i) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hba i
    have han : (∑ i, a i) ≤ (n : ℚ) := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i)
    constructor
    · intro hb
      constructor <;> linarith
    · rintro rfl h
      norm_num at h
      have hn : (2 : ℚ) < n := by linarith
      have hn' : (2 : ℕ) < n := by exact_mod_cast hn
      omega
  · intro n d
    exact factorial_product_dvd d Finset.univ
  · decide
