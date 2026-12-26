import OMAReductions.R_oeis_a201560_R1_H2_R1
import Mathlib

/-! A quantitative barrier for reciprocal index at least two.
H1 is independent of the power sum and uses only normality of the set
of prime factors. H2 is the unbounded residual above both thresholds. -/
namespace OMA.R_oeis_a201560_R1_H2_R1_H2_R1
open OMA.S_oeis_a201560 Finset

private theorem digits {n : ℕ} (sq : Squarefree n) (odd : 2 ∉ n.primeFactors)
    (many : 5100000 < n.primeFactors.card) : 30000000 ≤ Nat.log 10 n := by
  let S := n.primeFactors
  have sm : (S.filter (fun p => ¬100000 ≤ p)).card ≤ 100000 := by
    refine le_trans (card_le_card (t := range 100000) ?_) (card_range _).le
    exact fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  have mid : (S.filter (fun p => ¬2000000 ≤ p)).card ≤ 1000000 := by
    let T := S.filter (fun p => ¬2000000 ≤ p)
    have half (p : ℕ) (hp : p ∈ T) : p%2 = 1 := by
      have h := (mem_filter.mp hp).1
      have ne : p ≠ 2 := by rintro rfl; exact odd h
      exact Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors h).odd_of_ne_two ne)
    have inj : Set.InjOn (fun p : ℕ => p / 2) ↑T := by
      intro p hp q hq eq
      change p/2 = q/2 at eq
      have := half p hp
      have := half q hq
      omega
    change T.card ≤ _
    rw [← card_image_of_injOn inj]
    refine le_trans (card_le_card (t := range 1000000) ?_) (card_range _).le
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  have l : 5000000 < (S.filter (100000 ≤ ·)).card := by
    have := card_filter_add_card_filter_not (s := S) (fun p => 100000 ≤ p)
    change 5100000 < S.card at many
    omega
  have u : 4000000 ≤ (S.filter (2000000 ≤ ·)).card := by
    have := card_filter_add_card_filter_not (s := S) (fun p => 2000000 ≤ p)
    change 5100000 < S.card at many
    omega
  have upper :
      100000^(S.filter (100000 ≤ ·)).card * 20^(S.filter (2000000 ≤ ·)).card ≤ n := by
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree sq]
    rw [← prod_const,← prod_const,prod_filter,prod_filter,← prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs <;> omega
  have lo (x : ℕ) : (10:ℕ)^(5*x) ≤ 20^(4*x) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 10^5 ≤ 20^4) _
  have splitPow (x : ℕ) : (10:ℕ)^(5*x+x) = 100000^x * 10^x := by
    rw [pow_add,pow_mul,show (10:ℕ)^5=100000 by decide]
  have combine (k : ℕ) (hl : 5*k < (S.filter (100000 ≤ ·)).card)
      (hu : 4*k ≤ (S.filter (2000000 ≤ ·)).card) :
      5*(5*k)+(5*k) ≤ Nat.log 10 n := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 10)
    rw [splitPow]
    refine le_trans ?_ upper
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hl.le)
      ((lo k).trans (Nat.pow_le_pow_right (by decide) hu))
  exact combine 1000000 l u

private theorem manyFactors {n : ℕ} (hn : 1 < n) (odd : 2 ∉ n.primeFactors)
    (divs : ∀ p ∈ n.primeFactors, p-1 ∣ n-1)
    (k : ℕ) (hk : 2 ≤ k) (hs : (∑ p ∈ n.primeFactors, n/p) = k*n+1)
    (cap : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → 2 ∉ S →
      (∀ p ∈ S, ∀ q ∈ S, ¬p ∣ q-1) → S.card ≤ 5100000 →
      ∀ m : ℕ, (∑ p ∈ S, m/p) ≤ 2*m) :
    5100000 < n.primeFactors.card := by
  have sep (p : ℕ) (hp : p ∈ n.primeFactors) (q : ℕ) (hq : q ∈ n.primeFactors)
      (bad : p ∣ q-1) : False := by
    have d := Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hp) (bad.trans (divs q hq))
    rw [show n-(n-1)=1 by omega] at d
    exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.eq_one_of_dvd_one d)
  by_contra! h
  have c := cap n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) odd sep h n
  have := Nat.mul_le_mul_right n hk
  omega

def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → 2 ∉ S →
    (∀ p ∈ S, ∀ q ∈ S, ¬p ∣ q-1) → S.card ≤ 5100000 →
    ∀ m : ℕ, (∑ p ∈ S, m/p) ≤ 2*m

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → a n = 0 →
    2 ∉ n.primeFactors →
    (∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p]) →
    ∀ k : ℕ, 2 ≤ k → (∑ p ∈ n.primeFactors, n/p) = k*n+1 →
    (∀ m : ℕ, (∀ p ∈ n.primeFactors, p % m = 1) →
      k+1 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+(k+1) ≤ n.primeFactors.card) →
    5100000 < n.primeFactors.card → 30000000 ≤ Nat.log 10 n → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a201560_R1_H2_R1.H2 := by
  intro cap rest n hn sq eq odd loc k hk hs moduli
  have large := manyFactors hn odd (fun p hp => (loc p hp).1) k hk hs cap
  exact rest n hn sq eq odd loc k hk hs moduli large (digits sq odd large)

end OMA.R_oeis_a201560_R1_H2_R1_H2_R1

