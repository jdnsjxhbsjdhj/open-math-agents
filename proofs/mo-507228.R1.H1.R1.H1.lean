import OMAReductions.R_mo_507228_R1_H1_R1
import Mathlib

/-! Descending factorial radices represent all the required sums. The
prime-power assembly and the final sum identity reuse YizhiJiao's merged
R1 and the minimum construction from project note 514696.
Credit: @sunidhiashtekar -/

open Finset OMA.S_mo_507228
namespace DescendingFactorialInterval

/-- The first s descending factorial radices fill a consecutive interval using
exactly s positive divisors of k!, with no zero padding. -/
theorem fill (k s : ℕ) (hs : s ≤ k) (d : ℕ) (hd : d < k.descFactorial s) :
    ∃ u : Fin s → ℕ, (∀ i, u i ∣ k.factorial) ∧ ∑ i, u i = s + d := by
  induction s generalizing d with
  | zero =>
    have : d = 0 := by simpa using hd
    subst d
    exact ⟨Fin.elim0, (fun i => i.elim0), by simp⟩
  | succ s ih =>
    let P := k.descFactorial s
    let b := k - s
    have hfac : b.factorial * P = k.factorial := Nat.factorial_mul_descFactorial (by omega)
    have hP : 0 < P := by
      by_contra! h
      have : P = 0 := by omega
      rw [this, Nat.mul_zero] at hfac
      exact k.factorial_ne_zero hfac.symm
    have hdb : d < b * P := by simpa [P,b,Nat.descFactorial_succ] using hd
    by_cases small : d < P
    · obtain ⟨u, hu, hsum⟩ := ih (by omega) d small
      refine ⟨Fin.cons 1 u, Fin.cases (one_dvd _) hu, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hsum]
      omega
    · let j := (d+1)/P
      let r := (d+1)%P
      have hj : 0 < j := (Nat.div_pos (by omega) hP)
      have hjb : j ≤ b := (Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hdb : d+1 ≤ P*b))
      have hjdiv : j*P ∣ k.factorial := by
        rw [← hfac]
        exact mul_dvd_mul_right (Nat.dvd_factorial hj hjb) P
      obtain ⟨u, hu, hsum⟩ := ih (by omega) r (Nat.mod_lt _ hP)
      refine ⟨Fin.cons (j*P) u, Fin.cases hjdiv hu, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hsum]
      have decomp : r + j*P = d+1 := by
        simpa [r,j,Nat.mul_comm] using Nat.mod_add_div (d+1) P
      omega

private lemma primes_fit (k : ℕ) : k.factorial.primeFactors.card ≤ k := by
  have sub : k.factorial.primeFactors ⊆ Icc 1 k := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨pp.one_le, pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩
  simpa [Nat.card_Icc] using card_le_card sub

/-- A construction with k! as the common multiple. Each unused slot may hold any divisor of k!. -/
private lemma assemble (k : ℕ) (u : Fin (k - k.factorial.primeFactors.card) → ℕ)
    (hu : ∀ i, u i ∣ k.factorial) :
    sumWithLcm k ((∑ p ∈ k.factorial.primeFactors, p ^ k.factorial.factorization p) + ∑ i, u i) := by
  classical
  let P := k.factorial.primeFactors
  let I := (↥P) ⊕ Fin (k-P.card)
  let f : I → ℕ := Sum.elim (fun p : ↥P => (p : ℕ) ^ k.factorial.factorization p) u
  have cardI : Fintype.card I = k := by
    simp [I, P, Nat.add_sub_of_le (primes_fit k)]
  let e : Fin k ≃ I := Fintype.equivOfCardEq (by simpa using cardI.symm)
  have hf : ∀ i, f i ∣ k.factorial := by
    intro i
    cases i with
    | inl p => exact Nat.ordProj_dvd _ _
    | inr j => exact hu j
  refine ⟨1, by decide, fun i => f (e i), fun i => Nat.pos_of_dvd_of_pos (hf _) k.factorial_pos, ?_, ?_⟩
  · change (∑ i, f (e i)) = _
    rw [e.sum_comp]
    change (∑ i : (↥P ⊕ Fin (k-P.card)), f i) = _
    rw [Fintype.sum_sum_type]
    simp [f, P]
  · rw [Fin.prod_univ_eq_prod_range (fun i => 1+i), ← Nat.ascFactorial_eq_prod_range, Nat.one_ascFactorial]
    apply Nat.dvd_antisymm (Finset.lcm_dvd (fun i _ => hf (e i)))
    have hnz : (univ.lcm (fun i => f (e i))) ≠ 0 := Finset.lcm_ne_zero_iff.mpr
      (fun i _ => (Nat.pos_of_dvd_of_pos (hf (e i)) k.factorial_pos).ne')
    apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mp
    intro p
    by_cases hp : p ∈ P
    · apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hnz).mp
      let j : I := Sum.inl ⟨p,hp⟩
      have hd := Finset.dvd_lcm (s := (univ : Finset (Fin k))) (f := fun i => f (e i)) (mem_univ (e.symm j))
      simpa [j,f] using hd
    · have hz : k.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]


end DescendingFactorialInterval

theorem OMA.solution : OMA.R_mo_507228_R1_H1_R1.H1 := by
  intro k d hd
  let P := k.factorial.primeFactors
  let s := k-P.card
  obtain ⟨u,hu,hsum⟩ := DescendingFactorialInterval.fill k s (Nat.sub_le _ _) d hd
  have h := DescendingFactorialInterval.assemble k u hu
  have hpow : (∑ p ∈ P, p^k.factorial.factorization p) =
      (∑ p ∈ P, (p^k.factorial.factorization p - 1)) + P.card := by
    calc
      _ = ∑ p ∈ P, ((p^k.factorial.factorization p - 1)+1) := by
        apply sum_congr rfl
        intro p hp
        have hp' := pow_pos (Nat.prime_of_mem_primeFactors hp).pos (k.factorial.factorization p)
        omega
      _ = _ := by simp [sum_add_distrib]
  change sumWithLcm k ((∑ p ∈ P, p^k.factorial.factorization p) + ∑ i, u i) at h
  rw [hsum, hpow] at h
  have hcard : P.card + s = k := Nat.add_sub_of_le (DescendingFactorialInterval.primes_fit k)
  convert h using 1
  dsimp only [P] at *
  omega

