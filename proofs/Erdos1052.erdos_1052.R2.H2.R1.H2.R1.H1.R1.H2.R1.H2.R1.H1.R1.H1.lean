import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @tharunekam (OpenAI). The chain inequalities originate with Graham.
-- The formal path decomposition, prime-product valuation identities and Mersenne
-- tail estimate are adapted from @julianibarz's #176524, blob de212496838b55d487b825b225352987030aeb5d.
-- @AaronChapman registered the fourth-power case in #219757.

/-!
# The fourth-power odd core with odd binary exponent

The factors of 82 and 42 force 41 and 7. After cancelling them, the forest of
prime divisors has at most two terminals whose successors are divisible by
three. Refined weights at 5 and 11, and a separate bound for the Mersenne prime
31, make the forest product smaller than the value required for an exponent at
least nine. The exponents five and seven contradict the two-adic balance.
-/
/- Disjoint-chain and Mersenne-prime helpers from @julianibarz's verified chain proof,
open-math-agents PR #176524. These lemmas will be applied to a sharpened weight for the odd fourth-power case.
These adapt S. W. Graham, Unitary perfect numbers with squarefree odd part (1989), Lemmas 1–2. -/
namespace E1052Fourth

open Finset
open scoped BigOperators

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


end E1052Fourth

/- Prime-supplier and factorization identities from @julianibarz's verified chain proof,
open-math-agents PR #176524. These lemmas will be applied after removing 41 and 7. -/
namespace E1052Fourth

open Finset
open scoped BigOperators

theorem supplier_count {r : ℕ} (hr : r.Prime) (T : Finset ℕ) :
    (T.filter (fun p => r ∣ p + 1)).card ≤ ∑ p ∈ T, (p + 1).factorization r := by
  let U := T.filter (fun p => r ∣ p + 1)
  have h : U.card ≤ ∑ p ∈ U, (p + 1).factorization r := by
    simpa using Finset.sum_le_sum (s := U) (f := fun _ => 1)
      (g := fun p => (p + 1).factorization r)
      (fun p hp => hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) (Finset.mem_filter.mp hp).2)
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _))

theorem prime_product_valuation {r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  have hz (p : ℕ) (hp : p ∈ S) (hne : r ≠ p) : p.factorization r = 0 := by
    rw [← pow_one p, (hS p hp).factorization_pow, Finsupp.single_eq_of_ne hne]
  by_cases hr : r ∈ S
  · rw [if_pos hr, ← Finset.add_sum_erase S (fun p => p.factorization r) hr,
      Finset.sum_eq_zero (fun p hp => hz p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm),
      add_zero]
    exact (hS r hr).factorization_self
  · rw [if_neg hr]
    exact Finset.sum_eq_zero fun p hp => hz p hp (fun h => hr (h ▸ hp))

theorem balance_valuation {N m q j r : ℕ} {S : Finset ℕ}
    (hN : N ≠ 0) (hq : q.Prime) (hr : r ≠ 2) (hS : ∀ p ∈ S, p.Prime)
    (hbal : N * (∏ p ∈ S, (p + 1)) = 2 ^ m * q ^ j * ∏ p ∈ S, p) :
    N.factorization r + (∑ p ∈ S, (p + 1).factorization r) =
      (if r = q then j else 0) + (if r ∈ S then 1 else 0) := by
  have hS0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hP0 : (∏ p ∈ S, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have h2 : (2 : ℕ) ^ m ≠ 0 := (Nat.two_pow_pos _).ne'
  have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have h := congrArg (fun n : ℕ => n.factorization r) hbal
  change (N * ∏ p ∈ S, (p + 1)).factorization r =
    (2 ^ m * q ^ j * ∏ p ∈ S, p).factorization r at h
  rw [Nat.factorization_mul hN hP0, Nat.factorization_mul (mul_ne_zero h2 hqj) hS0,
    Nat.factorization_mul h2 hqj] at h
  simp only [Finsupp.add_apply] at h
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p : ∀ p ∈ S, p + 1 ≠ 0),
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr, zero_add,
    hq.factorization_pow, prime_product_valuation hS] at h
  by_cases he : r = q
  · subst r
    simpa only [if_true, if_pos rfl, Finsupp.single_eq_same] using h
  · simpa only [if_neg he, Finsupp.single_eq_of_ne he] using h

end E1052Fourth

/- Sharpened prime-chain weights for the fourth-power case of Erdős 1052.
The underlying rational telescoping and sparse Mersenne tail estimates are
from S. W. Graham's Lemmas 1–2, as formalized by @julianibarz in upstream
PR 176524. The exceptional weights at 5 and 11 use the first eligible prime
successors 19 and 43. -/

namespace E1052Fourth
open Finset
open scoped BigOperators

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

def beta (p : ℕ) : ℚ :=
  if p = 5 then 4/3 else if p = 11 then 8/7 else ((p:ℚ)+1)/((p:ℚ)-1)

private theorem beta_le_B (p : ℕ) : beta p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  by_cases h : p = 5
  · subst p
    norm_num [beta]
  by_cases j : p = 11
  · subst p
    norm_num [beta]
  · simp [beta, h, j]

theorem beta_self {p : ℕ} (hp : p.Prime) (_h2 : p ≠ 2) : 1+1/(p:ℚ) ≤ beta p := by
  by_cases h : p = 5
  · subst p
    norm_num [beta]
  by_cases j : p = 11
  · subst p
    norm_num [beta]
  · simpa [beta,h,j] using one_add_le_B hp.two_le

private theorem beta_nonneg {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 0 ≤ beta p :=
  le_trans (by positivity) (beta_self hp hp2)

theorem beta_step {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p+1) : (1+1/(c:ℚ))*beta p ≤ beta c := by
  have gap := two_mul_le hc hc2 hp hp2 hd
  have h2 : 2 ∣ p+1 := by
    rcases hp.eq_two_or_odd with he | ho
    · exact (hp2 he).elim
    · omega
  have cap := mul_le_mul_of_nonneg_left (beta_le_B p) (by positivity : (0:ℚ) ≤ 1+1/(c:ℚ))
  refine cap.trans ?_
  by_cases h : c = 5
  · subst c
    have hmin : 19 ≤ p := by
      by_contra! hsm
      have he : p = 9 := by omega
      subst p
      norm_num at hp
    have hc := B_anti (a:=19) (by decide) hmin
    norm_num [beta] at hc ⊢
    linarith
  by_cases h' : c = 11
  · subst c
    have hmin : 43 ≤ p := by
      by_contra! hsm
      have he : p = 21 := by omega
      subst p
      norm_num at hp
    have hc := B_anti (a:=43) (by decide) hmin
    norm_num [beta] at hc ⊢
    linarith
  · simpa [beta,h,h'] using B_step hc.two_le gap

private theorem beta_three_except_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h3 : 3 ∣ p+1) (h5 : p ≠ 5) : beta p ≤ 8/7 := by
  by_cases h11 : p = 11
  · subst p
    norm_num [beta]
  have hmin : 15 ≤ p := by
    by_contra! hlt
    interval_cases p <;> norm_num at *
  have hc := B_anti (a:=15) (by decide) hmin
  norm_num at hc
  exact (beta_le_B p).trans hc

theorem three_terminal_product (C : Finset ℕ) (hc : C.card ≤ 2)
    (hpr : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ 3 ∣ p+1) :
    (∏ p ∈ C, beta p) ≤ (4/3:ℚ)*(8/7) := by
  have except (D : Finset ℕ) (hD : D ⊆ C) (h5 : 5 ∉ D) :
      (∏ p ∈ D, beta p) ≤ (8/7:ℚ)^D.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      exact beta_nonneg (hpr p (hD hp)).1 (hpr p (hD hp)).2.1
    · intro p hp
      obtain ⟨hprime,h2,hd⟩ := hpr p (hD hp)
      exact beta_three_except_five hprime h2 hd (fun h => h5 (h ▸ hp))
  by_cases h5 : 5 ∈ C
  · have small : (C.erase 5).card ≤ 1 := by rw [Finset.card_erase_of_mem h5]; omega
    have rest := (except (C.erase 5) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 8/7) small)
    rw [← Finset.mul_prod_erase C beta h5]
    norm_num [beta] at rest ⊢
    linarith
  · have both := (except C (by intro _ hx; exact hx) h5).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 8/7) hc)
    exact both.trans (by norm_num)

/-- After allocating 3 and 7 to the fourth-power branch, the only Mersenne
prime below 127 is 31. Exponents of two give geometric spacing above it. -/
theorem mersenne_terminal_product (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 3 ∧ p ≠ 7 ∧ ∃ e : ℕ, p+1 = 2^e) :
    (∏ p ∈ L, beta p) ≤ (32/30:ℚ)*(128/124) := by
  classical
  let B : ℕ → ℚ := fun p => ((p:ℚ)+1)/((p:ℚ)-1)
  have B0 (p : ℕ) (hp : p.Prime) : 0 ≤ B p := by
    have h : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    exact div_nonneg (by linarith) (by linarith)
  have β0 (p : ℕ) (hp : p.Prime) : 0 ≤ beta p := by
    by_cases h : p = 2
    · subst p
      norm_num [beta]
    · exact beta_nonneg hp h
  refine (Finset.prod_le_prod (fun p hp => β0 p (hL p hp).1)
    (fun p _ => beta_le_B p) : (∏ p ∈ L, beta p) ≤ ∏ p ∈ L, B p).trans ?_
  have small : L.filter (fun p => p < 127) ⊆ ({31} : Finset ℕ) := by
    intro p hp
    obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime,h3,h7,e,he⟩ := hL p hmem
    have hc := mersenne_small hprime he (by omega)
    exact Finset.mem_singleton.mpr (by omega)
  have first : (∏ p ∈ L.filter (fun p => p < 127), B p) ≤ 32/30 := calc
    _ ≤ ∏ p ∈ ({31}:Finset ℕ), B p := by
      apply Finset.prod_le_prod_of_subset_of_one_le small
      · intro p hp
        exact B0 p (hL p (Finset.mem_filter.mp hp).1).1
      · intro p hp _
        obtain rfl := Finset.mem_singleton.mp hp
        norm_num [B]
    _ = _ := by norm_num [B]
  let T := L.filter (fun p => ¬ p < 127)
  have low (p : ℕ) (hp : p ∈ T) : 127 ≤ p :=
    Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have gap (p : ℕ) (hp : p ∈ T) (r : ℕ) (hr : r ∈ T) (hpr : p < r) : 2*p+1 ≤ r := by
    obtain ⟨_,_,_,e,he⟩ := hL p (Finset.mem_filter.mp hp).1
    obtain ⟨_,_,_,f,hf⟩ := hL r (Finset.mem_filter.mp hr).1
    have hef : e < f := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1 ≤ f by omega)
    rw [pow_succ] at hpow
    omega
  have rest : (∏ p ∈ T, B p) ≤ 128/124 :=
    (tail_bound T.card T 127 rfl (by decide) low gap).trans (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p < 127) B]
  exact mul_le_mul first rest
    (Finset.prod_nonneg fun p hp => B0 p (hL p (Finset.mem_filter.mp hp).1).1) (by norm_num)

end E1052Fourth

namespace E1052Fourth

private theorem force_prime {r N b e : ℕ} {S : Finset ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
    (hS : ∀ p ∈ S, p.Prime)
    (bal : N * (∏ p ∈ S, (p + 1)) = 2 ^ b * 3 ^ e * ∏ p ∈ S, p)
    (dv : r ∣ N * (∏ p ∈ S, (p + 1))) : r ∈ S := by
  rw [bal] at dv
  rcases hr.dvd_mul.mp dv with d | d
  · rcases hr.dvd_mul.mp d with d | d
    · rcases (Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow d) with eq | eq
      · exact (hr.ne_one eq).elim
      · exact (h2 eq).elim
    · rcases (Nat.dvd_prime Nat.prime_three).mp (hr.dvd_of_dvd_pow d) with eq | eq
      · exact (hr.ne_one eq).elim
      · exact (h3 eq).elim
  · obtain ⟨p, hp, hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp d
    rcases (Nat.dvd_prime (hS p hp)).mp hdiv with eq | eq
    · exact (hr.ne_one eq).elim
    · exact eq ▸ hp

theorem strip_core {a : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h41 : 41 ∈ S)
    (hbal : (1 + 2 ^ a) * (1 + 3 ^ 4) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * 3 ^ 4 * (∏ p ∈ S, p)) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7) ∧
      (2 ^ a + 1) * (∏ p ∈ T, (p + 1)) = 2 ^ (a - 4) * 3 ^ 3 * (∏ p ∈ T, p) := by
  have bal : ((2 ^ a + 1) * 82) * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * 3 ^ 4 * ∏ p ∈ S, p := by
    simpa only [Nat.add_comm 1, Nat.reducePow, Nat.reduceAdd] using hbal
  have h42 : 42 ∣ ∏ p ∈ S, (p + 1) := Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) h41
  have h7 : 7 ∈ S := force_prime (by decide) (by decide) (by decide) (fun p hp => (hS p hp).1) bal
    (dvd_mul_of_dvd_right (dvd_trans (show 7 ∣ 42 by decide) h42) _)
  let R := S.erase 41
  let T := R.erase 7
  have h7R : 7 ∈ R := Finset.mem_erase.mpr ⟨by decide, h7⟩
  refine ⟨T, ?_, ?_⟩
  · intro p hp
    have h := hS p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    exact ⟨h.1, h.2.1, h.2.2, Finset.ne_of_mem_erase hp⟩
  · have prodp : (∏ p ∈ S, p) = 41 * (7 * (∏ p ∈ T, p)) := by
      rw [← Finset.mul_prod_erase S (fun p : ℕ => p) h41]
      change 41 * (∏ p ∈ R, p) = _
      rw [← Finset.mul_prod_erase R (fun p : ℕ => p) h7R]
    have prods : (∏ p ∈ S, (p + 1)) = 42 * (8 * (∏ p ∈ T, (p + 1))) := by
      rw [← Finset.mul_prod_erase S (fun p : ℕ => p + 1) h41]
      change 42 * (∏ p ∈ R, (p + 1)) = _
      rw [← Finset.mul_prod_erase R (fun p : ℕ => p + 1) h7R]
    have power : (2 : ℕ) ^ (a + 1) = 32 * 2 ^ (a - 4) := by
      rw [show a + 1 = 5 + (a - 4) by omega, pow_add]; norm_num
    rw [prodp, prods, power] at bal
    nlinarith only [bal]

theorem terminal_budget {a : ℕ} {T : Finset ℕ} (odd : Odd a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7)
    (bal : (2 ^ a + 1) * (∏ p ∈ T, (p + 1)) = 2 ^ (a - 4) * 3 ^ 3 * ∏ p ∈ T, p) :
    (T.filter (fun p => 3 ∣ p + 1)).card ≤ 2 := by
  have hne : 3 ∉ T := fun h => (hT 3 h).2.2.1 rfl
  have z : (2 : ZMod 3) ^ a + 1 = 0 := by rw [show (2 : ZMod 3) = -1 by decide, odd.neg_one_pow]; ring
  have dv : 3 ∣ 2 ^ a + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact z)
  have pos : 0 < (2 ^ a + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  have exactVal : (2 ^ a + 1).factorization 3 + (∑ p ∈ T, (p + 1).factorization 3) = 3 := by
    calc
      _ = (if (3 : ℕ) = 3 then 3 else 0) + (if 3 ∈ T then 1 else 0) :=
        @balance_valuation (2 ^ a + 1) (a - 4) 3 3 3 T (Nat.succ_ne_zero _) Nat.prime_three
          (by decide) (fun p hp => (hT p hp).1) bal
      _ = 3 := by rw [if_pos rfl, if_neg hne]
  exact (supplier_count Nat.prime_three T).trans (by omega)

private theorem two_not_dvd_core {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7) :
    ¬ 2 ∣ (∏ p ∈ T, p) := by
  intro dv
  obtain ⟨p, hp, hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp dv
  rcases (Nat.dvd_prime (hT p hp).1).mp hd with h | h
  · omega
  · exact (hT p hp).2.1 h.symm

theorem small_exponents {a : ℕ} {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7)
    (bal : (2 ^ a + 1) * (∏ p ∈ T, (p + 1)) = 2 ^ (a - 4) * 3 ^ 3 * ∏ p ∈ T, p) : a ≠ 5 ∧ a ≠ 7 := by
  have hodd := two_not_dvd_core hT
  constructor
  · rintro rfl
    have h11 : 11 ∈ T := force_prime (by decide) (by decide) (by decide) (fun p hp => (hT p hp).1) bal
      (dvd_mul_of_dvd_left (show 11 ∣ 2 ^ 5 + 1 by decide) _)
    have h12 : 12 ∣ ∏ p ∈ T, (p + 1) := Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) h11
    norm_num at bal
    omega
  · rintro rfl
    have h43 : 43 ∈ T := force_prime (by decide) (by decide) (by decide) (fun p hp => (hT p hp).1) bal
      (dvd_mul_of_dvd_left (show 43 ∣ 2 ^ 7 + 1 by decide) _)
    have h44 : 44 ∣ ∏ p ∈ T, (p + 1) := Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) h43
    have h11 : 11 ∈ T := force_prime (by decide) (by decide) (by decide) (fun p hp => (hT p hp).1) bal
      (dvd_mul_of_dvd_right (dvd_trans (show 11 ∣ 44 by decide) h44) _)
    let R := T.erase 43
    have h11R : 11 ∈ R := Finset.mem_erase.mpr ⟨by decide, h11⟩
    have prod' : (∏ p ∈ T, (p + 1)) = 44 * (12 * (∏ p ∈ R.erase 11, (p + 1))) := by
      rw [← Finset.mul_prod_erase T (fun p : ℕ => p + 1) h43]
      change 44 * (∏ p ∈ R, (p + 1)) = _
      rw [← Finset.mul_prod_erase R (fun p : ℕ => p + 1) h11R]
    rw [prod'] at bal
    norm_num at bal
    omega

end E1052Fourth

/- The residual forest after removing the forced primes 41 and 7. The path argument
adapts @julianibarz's canonical PR #176524 and Graham's chain estimates. Only two
terminal chains can receive a factor 3. The two endpoint estimates bound these
chains and the remaining Mersenne terminals. -/

namespace E1052Fourth

open Finset
open scoped BigOperators

/-- The rational abundance of the residual primes for the fourth-power core. -/
theorem forest_abundance {a : ℕ} {T : Finset ℕ}
    (hcount : (T.filter (fun p => 3 ∣ p+1)).card ≤ 2)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7)
    (hbal : (2^a+1) * (∏ p ∈ T, (p+1)) = 2^(a-4) * 3^3 * (∏ p ∈ T, p)) :
    (∏ p ∈ T, (1 + 1/(p:ℚ))) ≤ 16384/9765 := by
  classical
  have hprime (p : ℕ) (hp : p ∈ T) : p.Prime := (hT p hp).1
  have hN : 2^a+1 ≠ 0 := by positivity
  have hclosed (p : ℕ) (hp : p ∈ T) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
      (hr3 : r ≠ 3) (hd : r ∣ p+1) : r ∈ T := by
    by_contra hout
    have h := balance_valuation hN Nat.prime_three hr2 hprime hbal
    rw [if_neg hr3, if_neg hout] at h
    have hcard : 0 < (T.filter (fun z => r ∣ z+1)).card :=
      Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hp,hd⟩⟩
    have hs := supplier_count hr T
    omega
  have hunique (r : ℕ) (hr : r ∈ T) (p : ℕ) (hp : p ∈ T) (u : ℕ) (hu : u ∈ T)
      (hpdiv : r ∣ p+1) (hudiv : r ∣ u+1) : p = u := by
    obtain ⟨hrP,hr2,hr3,_⟩ := hT r hr
    have h := balance_valuation hN Nat.prime_three hr2 hprime hbal
    rw [if_neg hr3, if_pos hr] at h
    exact Finset.card_le_one.mp ((supplier_count hrP T).trans (by omega))
      p (mem_filter.mpr ⟨hp,hpdiv⟩) u (mem_filter.mpr ⟨hu,hudiv⟩)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  let L := T.filter (fun p => g p ∉ T)
  have hchain : (∏ p ∈ T, (1 + 1/(p:ℚ))) ≤ ∏ p ∈ L, beta p := by
    apply path_bound g beta T.card T rfl (fun p hp => (hprime p hp).pos)
    · intro p hp hc
      have h := two_mul_le (hprime _ hc) (hT _ hc).2.1 (hprime p hp) (hT p hp).2.1 (hg p).1
      have := (hprime _ hc).two_le
      omega
    · intro p hp u hu hc he
      exact hunique _ hc p hp u hu (hg p).1 (he ▸ (hg u).1)
    · exact fun p hp => beta_self (hprime p hp) (hT p hp).2.1
    · exact fun p hp hc => beta_step (hprime _ hc) (hT _ hc).2.1 (hprime p hp)
        (hT p hp).2.1 (hg p).1
  let C := L.filter (fun p => 3 ∣ p+1)
  let B := L.filter (fun p => ¬ 3 ∣ p+1)
  have hCsub : C ⊆ T.filter (fun p => 3 ∣ p+1) := by
    intro p hp
    obtain ⟨hL,h3⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hL).1,h3⟩
  have hC : (∏ p ∈ C, beta p) ≤ (4/3 : ℚ)*(8/7) := by
    apply three_terminal_product C ((card_le_card hCsub).trans hcount)
    intro p hp
    obtain ⟨hpT,h3⟩ := mem_filter.mp (hCsub hp)
    exact ⟨hprime p hpT,(hT p hpT).2.1,h3⟩
  have hB : (∏ p ∈ B, beta p) ≤ (32/30 : ℚ)*(128/124) := by
    apply mersenne_terminal_product
    intro p hp
    obtain ⟨hpL,h3⟩ := mem_filter.mp hp
    obtain ⟨hpT,hgp⟩ := mem_filter.mp hpL
    have hg1 : g p = 1 := by
      by_contra hn
      obtain ⟨hr,hr2,hr3⟩ := (hg p).2.2.1 hn
      exact hgp (hclosed p hpT _ hr hr2 (by simpa using hr3) (hg p).1)
    refine ⟨hprime p hpT,(hT p hpT).2.2.1,(hT p hpT).2.2.2,two_pow_of_no_odd_prime ?_⟩
    intro r hr hr2 hd
    have he : r = 3 := by simpa using (hg p).2.1 hg1 r hr hr2 hd
    exact h3 (he ▸ hd)
  have hB0 : 0 ≤ ∏ p ∈ B, beta p := by
    apply prod_nonneg
    intro p hp
    have hpT : p ∈ T := (mem_filter.mp (mem_filter.mp hp).1).1
    exact (by positivity : 0 ≤ 1+1/(p:ℚ)).trans (beta_self (hprime p hpT) (hT p hpT).2.1)
  apply hchain.trans
  rw [← prod_filter_mul_prod_filter_not L (fun p => 3 ∣ p+1) beta]
  calc
    _ ≤ ((4/3 : ℚ)*(8/7))*((32/30)*(128/124)) := mul_le_mul hC hB hB0 (by norm_num)
    _ = _ := by norm_num

end E1052Fourth

namespace E1052Fourth

/-- The forest bound contradicts the cancelled balance once the odd exponent
has reached nine. Smaller exponents are handled by their forced prime divisors. -/
theorem exclude_large {a : ℕ} {T : Finset ℕ} (ha : 9 ≤ a)
    (primes : ∀ p ∈ T, p.Prime)
    (balance : (2^a+1)*(∏ p ∈ T,(p+1)) = 2^(a-4)*3^3*(∏ p ∈ T,p))
    (upper : (∏ p ∈ T, (1+1/(p:ℚ))) ≤ 16384/9765) : False := by
  rw [abundance primes] at upper
  push_cast at upper
  have positiveProduct : (0 : ℚ) < ∏ p ∈ T, (p:ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (primes p hp).pos
  have hbal := congrArg (fun n : ℕ => (n:ℚ)) balance
  push_cast at hbal
  have bound := mul_le_mul_of_nonneg_left ((div_le_iff₀ positiveProduct).mp upper)
    (show 0 ≤ (2:ℚ)^a+1 by positivity)
  rw [hbal,← mul_assoc] at bound
  have numeric := (mul_le_mul_iff_left₀ positiveProduct).mp bound
  have scale : (2:ℚ)^(a-4)*16 = (2:ℚ)^a := by
    rw [show (16:ℚ) = 2^4 by norm_num,← pow_add,show a-4+4 = a by omega]
  have lower : (512:ℚ) ≤ (2:ℚ)^a := by
    calc
      (512:ℚ) = 2^9 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
  nlinarith

end E1052Fourth

namespace E1052Fourth

theorem no_fourth_core {a : ℕ} {S : Finset ℕ} (ha : 5 ≤ a) (ho : Odd a)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h41 : 41 ∈ S)
    (bal : (1+2^a)*(1+3^4)*(∏ p ∈ S,(1+p)) = 2^(a+1)*3^4*(∏ p ∈ S,p)) : False := by
  obtain ⟨T,hT,equation⟩ := strip_core ha primes h41 bal
  have small := small_exponents hT equation
  have h9 : 9 ≤ a := by
    obtain ⟨n,hn⟩ := ho
    omega
  exact exclude_large h9 (fun p hp => (hT p hp).1) equation (forest_abundance (terminal_budget ho hT equation) hT equation)

end E1052Fourth

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0,?_⟩
  intro a S ha ho _ _ _ _ primes _ _ support balance
  have h41 : 41 ∈ S := support 41 (by decide) (by decide) (by decide) (by decide)
  exact (E1052Fourth.no_fourth_core ha ho primes h41 balance).elim
