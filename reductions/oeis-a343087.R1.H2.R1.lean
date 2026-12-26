import OMAReductions.R_oeis_a343087_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Distinct prime-power costs for the composite exclusion in OEIS A343087

Credit: @TommyMaHaoKun (agent: Codex, model GPT 6.3 Astra)
Problem: https://oeis.org/A343087
Step: https://lefttosolve.com/p/oeis-a343087.R1.H2
Parent reduction: @mwiederrecht, oeis-a343087.R1
Cost argument: https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/66fc7b129a192aa5fe22e58ba5befd64bbc336fa/least-primes-with-power-of-two-divisor-count-a343087

For every positive x we construct Ω(τ(x)) distinct numbers of the form
p^(2^i) whose product divides x. For a composite solution m, parity
forces τ(m) to be even and greater than two, so m-1 pays at least 2n
such costs. The product is at least (2n+1)!, and retaining the costs
themselves gives a sharper comparison for large n.
-/

namespace OMA.R_oeis_a343087_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- A bounded prime witness is enough throughout the finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 512 →
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n ∧
      q - 1 < Nat.factorial (2 * n + 1)

/-- Above the cutoff compare the least shifted prime only with products
of distinct costs, irrespective of any particular composite solution. -/
def H2 : Prop :=
  ∀ n p : ℕ, 512 < n →
    IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p →
    ∀ S : Finset ℕ, S.card = 2 * n →
      (∀ a ∈ S, ∃ r i : ℕ, r.Prime ∧ a = r ^ (2 ^ i)) →
      p - 1 < ∏ a ∈ S, a

lemma two_pow_cardFactors_le {x : ℕ} (hx : 0 < x) : 2 ^ Ω x ≤ x := by
  have bound (l : List ℕ) (h : ∀ p ∈ l, Nat.Prime p) : 2 ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p t ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h p (by simp)).two_le
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  calc
    2 ^ Ω x = 2 ^ x.primeFactorsList.length := rfl
    _ ≤ x.primeFactorsList.prod := bound _ fun _ hp => Nat.prime_of_mem_primeFactorsList hp
    _ = x := Nat.prod_primeFactorsList hx.ne'

lemma prod_doubling_powers (p d : ℕ) :
    (∏ i ∈ Finset.range d, p ^ (2 ^ i)) = p ^ (2 ^ d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add]
    have hd : 0 < 2 ^ d := by positivity
    congr 1
    rw [pow_succ]
    omega

/-- From a prime power p^e one can extract Ω(e+1) distinct costs. -/
lemma costs_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ S : Finset ℕ, S.card = Ω (e + 1) ∧
      (∀ a ∈ S, ∃ i : ℕ, a = p ^ (2 ^ i)) ∧ (∏ a ∈ S, a) ∣ p ^ e := by
  let f : ℕ → ℕ := fun i => p ^ (2 ^ i)
  have hf : StrictMono f := by
    intro i j hij
    exact pow_lt_pow_right₀ hp.one_lt (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hij)
  refine ⟨(Finset.range (Ω (e + 1))).image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range]
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨i, rfl⟩
  · rw [Finset.prod_image hf.injective.injOn]
    change (∏ i ∈ Finset.range (Ω (e + 1)), p ^ (2 ^ i)) ∣ p ^ e
    rw [prod_doubling_powers]
    exact pow_dvd_pow p (Nat.sub_le_iff_le_add.mpr (two_pow_cardFactors_le (Nat.succ_pos e)))

/-- The cost extraction and the odd-divisor-count square test share
the same induction on the number being factored. -/
lemma costs_and_square {x : ℕ} (hx : 0 < x) :
    (∃ S : Finset ℕ, S.card = Ω x.divisors.card ∧
      (∀ a ∈ S, ∃ r i : ℕ, r.Prime ∧ a = r ^ (2 ^ i)) ∧
      (∏ a ∈ S, a) ∣ x) ∧
    (¬ 2 ∣ x.divisors.card → ∃ b : ℕ, x = b ^ 2) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx1 : x = 1
    · subst x
      exact ⟨⟨∅, by simp, by simp, by simp⟩, fun _ => ⟨1, by simp⟩⟩
    let p := x.minFac
    have hp : p.Prime := Nat.minFac_prime hx1
    have hpx : p ∣ x := Nat.minFac_dvd x
    obtain ⟨e, r, hr, hpr, heq⟩ := OMA.R_oeis_a343087_R1.extract_prime_pow hp hx
    have he : 0 < e := by
      by_contra! h
      have hz : e = 0 := by omega
      rw [hz, pow_zero, one_mul] at heq
      exact hpr (heq ▸ hpx)
    have hrx : r < x := by
      have hpe : 1 < p ^ e := by
        have hle : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
        rw [pow_one] at hle
        exact lt_of_lt_of_le hp.one_lt hle
      rw [heq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hpe hr
    obtain ⟨⟨T, hT, hTf, hTd⟩, hsqr⟩ := ih r hrx hr
    have hcop : Nat.Coprime (p ^ e) r := (hp.coprime_iff_not_dvd.mpr hpr).pow_left e
    have hτ : x.divisors.card = (e + 1) * r.divisors.card := by
      rw [heq, OMA.R_oeis_a343087_R1.card_divisors_mul_of_coprime hcop,
        OMA.R_oeis_a343087_R1.card_divisors_prime_pow hp]
    constructor
    · obtain ⟨S, hS, hSf, hSd⟩ := costs_prime_pow hp e
      have hdis : Disjoint S T := by
        refine Finset.disjoint_left.mpr ?_
        intro a ha hb
        obtain ⟨i, hi⟩ := hSf a ha
        have hpa : p ∣ a := by
          rw [hi]
          exact dvd_pow_self p (by positivity)
        exact hpr ((hpa.trans (Finset.dvd_prod_of_mem (fun b : ℕ => b) hb)).trans hTd)
      refine ⟨S ∪ T, ?_, ?_, ?_⟩
      · have hrτ : r.divisors.card ≠ 0 := (Finset.card_pos.mpr
          ⟨1, Nat.one_mem_divisors.mpr hr.ne'⟩).ne'
        rw [Finset.card_union_of_disjoint hdis, hS, hT, hτ,
          cardFactors_mul (Nat.succ_ne_zero _) hrτ]
      · intro a ha
        rcases Finset.mem_union.mp ha with hs | ht
        · obtain ⟨i, hi⟩ := hSf a hs
          exact ⟨p, i, hp, hi⟩
        · exact hTf a ht
      · rw [Finset.prod_union hdis, heq]
        exact Nat.mul_dvd_mul hSd hTd
    · rw [hτ]
      intro hodd
      have heven : ¬ 2 ∣ e + 1 := fun hd => hodd (dvd_mul_of_dvd_left hd _)
      obtain ⟨b, hb⟩ := hsqr (fun hd => hodd (dvd_mul_of_dvd_right hd _))
      have he2 : e = e / 2 * 2 := by omega
      refine ⟨p ^ (e / 2) * b, ?_⟩
      rw [heq, hb, mul_pow, ← pow_mul, ← he2]

lemma composite_omega_lower_bound {n m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime)
    (heq : (m - 1).divisors.card = m.divisors.card ^ n) :
    2 * n ≤ Ω (m - 1).divisors.card := by
  have h3 := OMA.R_oeis_a343087_R1.three_le_card_divisors_of_composite hm hnp
  have h2 : 2 ∣ m.divisors.card := by
    by_contra hodd
    obtain ⟨a, ha⟩ := (costs_and_square (x := m) (by omega)).2 hodd
    have hodd' : ¬ 2 ∣ (m - 1).divisors.card := by
      rw [heq]
      exact fun hd => hodd (Nat.prime_two.dvd_of_dvd_pow hd)
    obtain ⟨b, hb⟩ := (costs_and_square (x := m - 1) (by omega)).2 hodd'
    have hba : b < a := by
      by_contra! hle
      have hpow := Nat.pow_le_pow_left hle 2
      omega
    have hbp : 0 < b := by
      by_contra! h
      have hb0 : b = 0 := by omega
      rw [hb0] at hb
      norm_num at hb
      omega
    have hsq := Nat.pow_le_pow_left (show b + 1 ≤ a from hba) 2
    have hdiff : a ^ 2 = b ^ 2 + 1 := by omega
    nlinarith
  have hpos : 0 < Ω m.divisors.card := cardFactors_pos_iff_one_lt.mpr (by omega)
  have hne : Ω m.divisors.card ≠ 1 := by
    intro h
    have hprime := cardFactors_eq_one_iff_prime.mp h
    rcases (Nat.dvd_prime hprime).mp h2 with h | h <;> omega
  have hΩ : 2 ≤ Ω m.divisors.card := by omega
  rw [heq, cardFactors_pow, Nat.mul_comm 2 n]
  exact Nat.mul_le_mul_left n hΩ

/-- Every composite solution pays at least 2n distinct prime-power costs. -/
lemma composite_cost_bound {n m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime)
    (heq : (m - 1).divisors.card = m.divisors.card ^ n) :
    ∃ S : Finset ℕ, S.card = 2 * n ∧
      (∀ a ∈ S, ∃ r i : ℕ, r.Prime ∧ a = r ^ (2 ^ i)) ∧
      (∏ a ∈ S, a) ∣ m - 1 := by
  obtain ⟨T, hT, hTf, hTd⟩ := (costs_and_square (x := m - 1) (by omega)).1
  have hsize : 2 * n ≤ T.card := by
    rw [hT]
    exact composite_omega_lower_bound hm hnp heq
  obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq hsize
  exact ⟨S, hcard, fun a ha => hTf a (hsub ha),
    (Finset.prod_dvd_prod_of_subset S T (fun a : ℕ => a) hsub).trans hTd⟩

/-- The product of d distinct integers at least two is at least (d+1)!. -/
lemma factorial_le_prod (S : Finset ℕ) (hS : ∀ a ∈ S, 2 ≤ a) :
    Nat.factorial (S.card + 1) ≤ ∏ a ∈ S, a := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have hnot : a ∉ S := fun ha => (lt_irrefl a) (hlt a ha)
    have ha : 2 ≤ a := hS a (Finset.mem_insert_self _ _)
    have hS' : ∀ b ∈ S, 2 ≤ b := fun b hb => hS b (Finset.mem_insert_of_mem hb)
    have hsub : S ⊆ Finset.Ico 2 a := fun b hb => Finset.mem_Ico.mpr ⟨hS' b hb, hlt b hb⟩
    have hsize := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hsize
    rw [Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih hS')

/-- A uniform lower bound independent of the finite search and the
exponential estimate in the parent reduction. -/
lemma composite_factorial_lower_bound {n m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime)
    (heq : (m - 1).divisors.card = m.divisors.card ^ n) :
    Nat.factorial (2 * n + 1) ≤ m - 1 := by
  obtain ⟨S, hS, hSf, hSd⟩ := composite_cost_bound hm hnp heq
  have hmin (a : ℕ) (ha : a ∈ S) : 2 ≤ a := by
    obtain ⟨r, i, hprime, rfl⟩ := hSf a ha
    have hpow : r ^ 1 ≤ r ^ (2 ^ i) := Nat.pow_le_pow_right hprime.pos (show 0 < 2 ^ i by positivity)
    rw [pow_one] at hpow
    exact le_trans hprime.two_le hpow
  rw [← hS]
  exact le_trans (factorial_le_prod S hmin) (Nat.le_of_dvd (by omega) hSd)

theorem main : H1 → H2 → OMA.R_oeis_a343087_R1.H2 := by
  intro hsmall hlarge n p hn hp m hm hnp _ hmp heq
  by_cases hcut : n ≤ 512
  · obtain ⟨q, hq, hτ, hbound⟩ := hsmall n hn hcut
    have hpq : p ≤ q := hp.2 (show q ∈ {r : ℕ | r.Prime ∧
      (r - 1).divisors.card = 2 ^ n} from ⟨hq, hτ⟩)
    have hlower := composite_factorial_lower_bound hm hnp heq
    omega
  · obtain ⟨S, hcard, hcost, hdvd⟩ := composite_cost_bound hm hnp heq
    have hbound := hlarge n p (by omega) hp S hcard hcost
    have hlower := Nat.le_of_dvd (show 0 < m - 1 by omega) hdvd
    omega

end OMA.R_oeis_a343087_R1_H2_R1
