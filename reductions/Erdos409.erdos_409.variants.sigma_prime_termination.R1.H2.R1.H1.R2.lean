import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1
import Mathlib

-- Reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R2 of step Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1
-- Credit: @Genbox

/-!
Pair d with n/d in the divisor sum. Modulo 4 their sum is constant
for odd n, and modulo 8 it is constant for n ≡ 3 mod 4.
A multiple of four divisors thus forces a transition to a narrower
residue class. We classify whole forward orbits, not just the input.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R2

open Finset
open scoped ArithmeticFunction.sigma

private lemma paired {n M c : ℕ} (hM : 0 < M) (hs : ¬ IsSquare n)
    (test : ∀ a b : Fin M, (a.val * b.val) % M = n % M →
      (a.val + b.val) % M = (c + c) % M) :
    (σ 1 n : ZMod M) = (n.divisors.card : ZMod M) * c := by
  have cancel : ∑ d ∈ n.divisors, ((d : ZMod M) - c) = 0 := by
    refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      have prod := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      have h := test ⟨d % M, Nat.mod_lt _ hM⟩ ⟨(n / d) % M, Nat.mod_lt _ hM⟩
        (by change (d % M * (n / d % M)) % M = n % M
            rw [← Nat.mul_mod, prod])
      change (d % M + (n / d % M)) % M = _ at h
      rw [← Nat.add_mod] at h
      have eq := congrArg (fun t : ℕ => (t : ZMod M)) h
      simp only [ZMod.natCast_mod, Nat.cast_add] at eq
      linear_combination eq
    · intro d hd _ h
      have prod := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [h] at prod
      exact hs ⟨d, prod.symm⟩
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,
        (Nat.mem_divisors.mp hd).2⟩
    · intro d hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hd).2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_eq_zero] at cancel
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  exact cancel

private lemma next_odd {n : ℕ} (ho : Odd n) (hs : ¬ IsSquare n) :
    Odd (σ 1 n - 1) := by
  have h := paired (M := 2) (c := 0) (by decide) hs (by
    rw [Nat.odd_iff.mp ho]
    decide)
  have he := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h : (σ 1 n : ZMod 2) = 0)
  rw [Nat.odd_iff]
  have ne : n ≠ 0 := by rintro rfl; simp at ho
  have : n ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact single_le_sum (f := fun d : ℕ => d) (by intros; omega) (Nat.mem_divisors_self n ne)
  omega

private lemma push_four {n : ℕ} (r : n % 4 = 1) (hs : ¬ IsSquare n)
    (hc : 4 ∣ n.divisors.card) : 4 ∣ σ 1 n := by
  have h := paired (M := 4) (c := 1) (by decide) hs (by rw [r]; decide)
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hc, zero_mul] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

private lemma stay_four {n : ℕ} (r : n % 4 = 3) (hs : ¬ IsSquare n) : 4 ∣ σ 1 n := by
  have h := paired (M := 4) (c := 0) (by decide) hs (by rw [r]; decide)
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)

private lemma push_eight {n : ℕ} (r : n % 8 = 3) (hs : ¬ IsSquare n)
    (hc : 4 ∣ n.divisors.card) : 8 ∣ σ 1 n := by
  have h := paired (M := 8) (c := 2) (by decide) hs (by rw [r]; decide)
  rw [← Nat.cast_mul] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp (h.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (by omega)))

private lemma stay_eight {n : ℕ} (r : n % 8 = 7) (hs : ¬ IsSquare n) : 8 ∣ σ 1 n := by
  have h := paired (M := 8) (c := 0) (by decide) hs (by rw [r]; decide)
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)


private lemma sparse_divisors {n : ℕ} (hn : n ≠ 0) (h : ¬ 4 ∣ n.divisors.card) :
    IsSquare n ∨ ∃ p s : ℕ, p.Prime ∧ n = p * s^2 ∧ n.factorization p % 4 = 1 := by
  have fac := Nat.prod_primeFactors_pow_factorization hn
  by_cases hall : ∀ p ∈ n.primeFactors, Even (n.factorization p)
  · left
    rw [fac]
    exact Finset.isSquare_prod _ fun p hp => (hall p hp).isSquare_pow p
  push Not at hall
  obtain ⟨p, hp, hodd⟩ := hall
  rw [Nat.even_iff] at hodd
  rw [Nat.card_divisors hn, ← Finset.mul_prod_erase _ _ hp] at h
  have h4 : ¬ 4 ∣ n.factorization p + 1 := fun hd => h (dvd_mul_of_dvd_left hd _)
  have he : 2 ∣ n.factorization p + 1 := by omega
  have hs : IsSquare (∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q) := by
    refine Finset.isSquare_prod _ fun q hq => Even.isSquare_pow ?_ q
    rw [Nat.even_iff]
    by_contra hqodd
    have hq2 : 2 ∣ n.factorization q + 1 := by omega
    exact h (show 2 * 2 ∣ _ from Nat.mul_dvd_mul he
      (hq2.trans (Finset.dvd_prod_of_mem (fun r => n.factorization r + 1) hq)))
  obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [← Finset.mul_prod_erase _ _ hp, hs] at fac
  refine Or.inr ⟨p, p ^ (n.factorization p / 2) * s, Nat.prime_of_mem_primeFactors hp,
    fac.trans ?_, by omega⟩
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ']
  congr 2
  omega


private theorem orbit_three {n : ℕ} (hn : n ≠ 0) (h : ¬ 3 ∣ ArithmeticFunction.sigma 1 n)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :
    (p % 3 = 2 → Even (n.factorization p)) ∧ (p % 3 = 1 → n.factorization p % 3 ≠ 2) := by
  have pm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  have nz : (∑ k ∈ Finset.range (n.factorization p + 1), (p : ZMod 3) ^ k) ≠ 0 := by
    intro hz
    apply h
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ pm)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simpa only [Nat.cast_pow] using hz
  constructor
  · intro hm
    by_contra he
    have e : Even (n.factorization p + 1) := Nat.even_add_one.mpr he
    have hp' : (p : ZMod 3) = -1 := by rw [← ZMod.natCast_mod, hm]; decide
    apply nz
    rw [hp']
    have gs := geom_sum_mul (-1 : ZMod 3) (n.factorization p + 1)
    rw [show (-1 : ZMod 3) - 1 = 1 by decide, mul_one, e.neg_one_pow, sub_self] at gs
    exact gs
  · intro hm he
    have hp' : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, hm]; decide
    apply nz
    simp only [hp', one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [ZMod.natCast_eq_zero_iff]
    omega


-- The two-divisor bound follows the parent reduction's step_ge.
private lemma advance (n : ℕ) (hn : 300 < n) : n ≤ σ 1 n - 1 := by
  have sub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have bound := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) sub (by intros; omega)
  rw [sum_pair (by omega : (1 : ℕ) ≠ n), ← ArithmeticFunction.sigma_one_apply] at bound
  omega

/-- The exit to even numbers can only occur at a square. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → Odd n → IsSquare n →
  ∃ i, ((fun m => σ 1 m - 1)^[i] n).Prime

/-- Rule out a persistent prime-times-square orbit that never reaches a prime. -/
def H2 : Prop := ¬ ∃ n : ℕ, 300 < n ∧
  (∀ i, let m := (fun k => σ 1 k - 1)^[i] n
        Odd m ∧ m % 8 ≠ 7 ∧ ∃ p s : ℕ, p.Prime ∧ 1 < s ∧ m = p * s^2 ∧
          m.factorization p % 4 = 1)

/-- An orbit trapped at 7 mod 8 but avoiding 23 mod 24 at every step. -/
def H3 : Prop := ∀ n : ℕ, 300 < n →
  (∀ i, let m := (fun k => σ 1 k - 1)^[i] n
        m % 8 = 7 ∧ m % 24 ≠ 23 ∧
          ∀ p : ℕ, p.Prime → p ∣ m →
            (p % 3 = 2 → Even (m.factorization p)) ∧ (p % 3 = 1 → m.factorization p % 3 ≠ 2)) →
  ∃ i, ((fun m => σ 1 m - 1)^[i] n).Prime

/-- An orbit trapped at 23 mod 24. -/
def H4 : Prop := ∀ n : ℕ, 300 < n →
  (∀ i, (fun m => σ 1 m - 1)^[i] n % 24 = 23) →
  ∃ i, ((fun m => σ 1 m - 1)^[i] n).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1.H1 := by
  intro squares thin seven last n hn ho
  let F : ℕ → ℕ := fun m => σ 1 m - 1
  let a := fun i : ℕ => F^[i] n
  change ∃ i, (a i).Prime
  by_contra never
  have succ (i : ℕ) : a (i + 1) = σ 1 (a i) - 1 := Function.iterate_succ_apply' F i n
  have shift (i j : ℕ) : F^[j] (a i) = a (j + i) :=
    (Function.iterate_add_apply F j i n).symm
  have large (i : ℕ) : 300 < a i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [succ]; exact ih.trans_le (advance _ ih)
  have miss (i : ℕ) : ¬ ∃ j, (F^[j] (a i)).Prime := by
    rintro ⟨j, h⟩
    exact never ⟨j + i, by rwa [← shift]⟩
  have ns (i : ℕ) (o : Odd (a i)) : ¬ IsSquare (a i) :=
    fun h => miss i (squares _ (large i) o h)
  have odd (i : ℕ) : Odd (a i) := by
    induction i with
    | zero => exact ho
    | succ i ih => rw [succ]; exact next_odd ih (ns i ih)
  have non (i : ℕ) := ns i (odd i)
  have avoid (i : ℕ) : a i % 24 ≠ 23 := by
    intro h
    apply miss i
    apply last _ (large i)
    intro j
    change F^[j] (a i) % 24 = 23
    rw [shift]
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Nat.succ_add, succ]
      have r : a (j + i) % 3 = 2 := by omega
      have u := paired (M := 3) (c := 0) (by decide) (non (j+i)) (by rw [r]; decide)
      have d : 3 ∣ σ 1 (a (j+i)) := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using u)
      have t := stay_eight (by omega : a (j+i) % 8 = 7) (non _)
      have l := large (j+i)
      have b := advance _ l
      omega
  have no7 (i : ℕ) : a i % 8 ≠ 7 := by
    intro h
    have stays (j : ℕ) : a (j + i) % 8 = 7 := by
      induction j with
      | zero => simpa
      | succ j ih =>
        rw [Nat.succ_add, succ]
        have := stay_eight ih (non _)
        have := advance _ (large (j + i))
        have := large (j + i)
        omega
    apply miss i
    apply seven _ (large i)
    intro j
    change (F^[j] (a i)) % 8 = 7 ∧ _
    simp only [show (fun k => σ 1 k - 1) = F from rfl, shift]
    refine ⟨stays j, avoid _, orbit_three (by have := large (j + i); omega) ?_⟩
    intro d
    have r := stay_eight (stays j) (non _)
    have l := large (j + i)
    have b := advance _ l
    apply avoid (j + i + 1)
    rw [succ]
    omega
  have tail : ∃ i : ℕ, ∀ j : ℕ, ¬ 4 ∣ (a (j+i)).divisors.card := by
    by_cases h : ∃ i, a i % 4 = 3
    · obtain ⟨i, hi⟩ := h
      have stays (j : ℕ) : a (j+i) % 4 = 3 := by
        induction j with
        | zero => simpa
        | succ j ih =>
          rw [Nat.succ_add, succ]
          have d := stay_four ih (non _)
          have l := large (j+i)
          have b := advance _ l
          omega
      refine ⟨i, fun j hc => ?_⟩
      have r : a (j+i) % 8 = 3 := by have := stays j; have := no7 (j+i); omega
      have d := push_eight r (non _) hc
      have l := large (j+i)
      have b := advance _ l
      apply no7 (j+i+1)
      rw [succ]
      omega
    · refine ⟨0, fun j hc => ?_⟩
      have r : a j % 4 = 1 := by
        have := Nat.odd_iff.mp (odd j)
        have : a j % 4 ≠ 3 := fun e => h ⟨j,e⟩
        omega
      have d := push_four r (non _) hc
      have l := large j
      have b := advance _ l
      apply h
      refine ⟨j+1, ?_⟩
      rw [succ]
      omega
  obtain ⟨i, h⟩ := tail
  apply thin
  refine ⟨a i, large i, ?_⟩
  intro j
  simp only [show (fun k => σ 1 k - 1) = F from rfl, shift]
  have l := large (j+i)
  obtain ⟨p,s,hp,eq,e⟩ := (sparse_divisors (by omega : a (j+i) ≠ 0) (h j)).resolve_left (non _)
  refine ⟨odd _, no7 _, p, s, hp, ?_, eq, e⟩
  by_contra bad
  have : s = 0 ∨ s = 1 := by omega
  rcases this with rfl | rfl
  · simp at eq
    omega
  · simp at eq
    exact never ⟨j+i, eq.symm ▸ hp⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R2
