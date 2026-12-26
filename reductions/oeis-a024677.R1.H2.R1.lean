import OMAReductions.R_oeis_a024677_R1
import Mathlib

/-!
# A two-prime sufficient condition for A024677
Source: https://oeis.org/A024677
Credit: @huynd2210

Robert Israel's comment proposes primes pq-6, q, pq+6 under Dickson's
conjecture. Here we only need the two endpoints to be prime. A local
sieve keeps the midpoint free of primes below p and covers all eleven
intervening positions. The prime-pair assertion is still conjectural.
-/

namespace OMA.R_oeis_a024677_R1_H2_R1
open OMA.S_oeis_a024677

lemma from_pairs (p : ℕ)
    (h : ∀ B : ℕ, ∃ x : ℕ, B < x ∧ x.Prime ∧ (x + 12).Prime ∧
      (∀ t, x < t → t < x + 12 → ¬ Nat.Prime t) ∧ (x + 6).minFac = p) :
    {n : ℕ | 1 ≤ n ∧ a n = p}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨x, hNx, hx, hx12, hgap, hfac⟩ := h (Nat.nth Nat.Prime N)
  let n := Nat.count Nat.Prime x
  have hn : Nat.nth Nat.Prime n = x := Nat.nth_count hx
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hNn : N < n := hmono.lt_iff_lt.mp (by simpa only [hn] using hNx)
  have hlt : x < Nat.nth Nat.Prime (n + 1) := by
    rw [← hn]
    exact hmono (Nat.lt_succ_self n)
  have hnext : Nat.nth Nat.Prime (n + 1) = x + 12 := by
    apply le_antisymm
    · by_contra! hgt
      have hle := Nat.le_nth_of_lt_nth_succ hgt hx12
      omega
    · by_contra! hlt'
      exact hgap _ hlt hlt' (Nat.prime_nth_prime (n + 1))
  refine ⟨n, ⟨by omega, ?_⟩, hNn⟩
  have hmid : (x + (x + 12)) / 2 = x + 6 := by omega
  simpa only [a, hn, hnext, hmid] using hfac

lemma blocked (x p q r : ℕ) (hp : 5 ≤ p) (hq : 7 < q) (hr : 7 < r)
    (bx : p < x) (bq : q < x) (br : r < x)
    (ho : x % 2 = 1) (ht : x % 3 = 1)
    (hp6 : p ∣ x+6) (hq4 : q ∣ x+4) (hr10 : r ∣ x+10) :
    ∀ t : ℕ, x < t → t < x+12 → ¬ t.Prime := by
  have composite {d t : ℕ} (hd : 1 < d) (hlt : d < t) (hdvd : d ∣ t) :
      ¬ t.Prime := by
    intro hprime
    have he : d = 1 ∨ d = t := by
      exact (Nat.dvd_prime hprime).mp hdvd
    omega
  intro t hlo hhi
  have hcases : t = x+1 ∨ t = x+2 ∨ t = x+3 ∨ t = x+4 ∨ t = x+5 ∨
      t = x+6 ∨ t = x+7 ∨ t = x+8 ∨ t = x+9 ∨ t = x+10 ∨ t = x+11 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact composite (d := 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
    | exact composite (d := 3) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
    | exact composite (by omega) (by omega) hp6
    | exact composite (by omega) (by omega) hq4
    | exact composite (by omega) (by omega) hr10


/-- A finite system of congruences that forces the entire interior of
a gap of length 12 and fixes the least prime divisor at its center. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ (L : ℕ) (d : ℕ → ℕ),
      (∀ l : ℕ, l.Prime → l ≤ L → d l ≤ 12 ∧ ¬ l ∣ d l ∧ ¬ l ∣ 12-d l) ∧
      ∀ x : ℕ, L < x → (∀ l : ℕ, l.Prime → l ≤ L → l ∣ x+d l) →
        (∀ t, x < t → t < x+12 → ¬ Nat.Prime t) ∧ (x+6).minFac = p

/-- Prime pairs in prescribed residue classes. For each small prime l,
x is in class -d(l). Neither endpoint is zero in this class. -/
def H2 : Prop :=
  ∀ (L : ℕ) (d : ℕ → ℕ),
    (∀ l : ℕ, l.Prime → l ≤ L → d l ≤ 12 ∧ ¬ l ∣ d l ∧ ¬ l ∣ 12-d l) →
    ∀ B : ℕ, ∃ x : ℕ, B < x ∧ x.Prime ∧ (x+12).Prime ∧
      (∀ l : ℕ, l.Prime → l ≤ L → l ∣ x+d l)

theorem main : H1 → H2 → OMA.R_oeis_a024677_R1.H2 := by
  intro sieve pairs p hp h5
  obtain ⟨L,d,good,force⟩ := sieve p hp h5
  apply from_pairs
  intro B
  obtain ⟨x,hx,h1,h2,h3⟩ := pairs L d good (max B L)
  exact ⟨x,by omega,h1,h2,force x (by omega) h3⟩



/-- Local construction. The small-prime offset is 3 except at 2 and 3;
the two auxiliary primes cover offsets 4 and 10. -/
theorem local_sieve : H1 := by
  intro p hp h5
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (p+11)
  obtain ⟨r,hr,hrp⟩ := Nat.exists_infinite_primes (q+1)
  let d : ℕ → ℕ := fun l =>
    if l = 2 then 1 else if l = 3 then 2 else if l = p then 6 else
    if l = q then 4 else if l = r then 10 else 3
  have large (l u : ℕ) (hu : 0 < u) (hlt : u < l) : ¬ l ∣ u :=
    fun h => hlt.not_ge (Nat.le_of_dvd hu h)
  have no3 (l : ℕ) (hl : 3 < l) : ¬ l ∣ 3 := large _ _ (by decide) hl
  have no6 : ¬ p ∣ 6 := by
    intro h
    rcases hp.dvd_mul.mp (show p ∣ 2*3 from h) with h2|h3
    · exact large p 2 (by decide) (by omega) h2
    · exact no3 p (by omega) h3
  have dp : d p = 6 := by simp [d,show p ≠ 2 by omega,show p ≠ 3 by omega]
  have dq : d q = 4 := by
    simp [d,show q ≠ 2 by omega,show q ≠ 3 by omega,show q ≠ p by omega]
  have dr : d r = 10 := by
    simp [d,show r ≠ 2 by omega,show r ≠ 3 by omega,show r ≠ p by omega,show r ≠ q by omega]
  refine ⟨r,d,?_,?_⟩
  · intro l hl _
    by_cases h2 : l = 2
    · subst l; rw [show d 2 = 1 by rfl]; decide
    by_cases h3 : l = 3
    · subst l; rw [show d 3 = 2 by rfl]; decide
    by_cases he : l = p
    · subst l; rw [dp]; exact ⟨by decide,no6,no6⟩
    by_cases heq : l = q
    · subst l; rw [dq]; exact ⟨by decide,large _ _ (by decide) (by omega),large _ _ (by decide) (by omega)⟩
    by_cases her : l = r
    · subst l; rw [dr]; exact ⟨by decide,large _ _ (by decide) (by omega),large _ _ (by decide) (by omega)⟩
    have hl3 : 3 < l := by have := hl.two_le; omega
    rw [show d l = 3 by simp [d,h2,h3,he,heq,her]]
    refine ⟨by decide,no3 l hl3,?_⟩
    intro h
    exact (hl.dvd_mul.mp (show l ∣ 3*3 from h)).elim (no3 l hl3) (no3 l hl3)
  · intro x hx hit
    have ho := hit 2 Nat.prime_two (by omega)
    have ht := hit 3 Nat.prime_three (by omega)
    rw [show d 2 = 1 by rfl] at ho
    rw [show d 3 = 2 by rfl] at ht
    have hp6 := hit p hp (by omega)
    have hq4 := hit q hqp (by omega)
    have hr10 := hit r hrp le_rfl
    rw [dp] at hp6
    rw [dq] at hq4
    rw [dr] at hr10
    refine ⟨blocked x p q r h5 (by omega) (by omega) (by omega) (by omega)
      hx (by omega) (by omega) hp6 hq4 hr10,?_⟩
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hp6)
    by_contra! h
    let l := (x+6).minFac
    have hl : l.Prime := Nat.minFac_prime (by omega)
    have hd : l ∣ x+6 := Nat.minFac_dvd _
    have hlp : l < p := h
    have hc := hit l hl (by omega)
    by_cases h2 : l = 2
    · rw [h2] at hd; omega
    by_cases h3 : l = 3
    · rw [h3] at hd; omega
    have hl3 : 3 < l := by have := hl.two_le; omega
    have dl : d l = 3 := by
      simp [d,h2,h3,show l ≠ p by omega,show l ≠ q by omega,show l ≠ r by omega]
    rw [dl] at hc
    have hs := Nat.dvd_sub hd hc
    rw [show x+6-(x+3) = 3 by omega] at hs
    exact no3 l hl3 hs

/-- Only the restricted prime-pair assertion is needed. -/
theorem pairs_suffice : H2 → OMA.R_oeis_a024677_R1.H2 := main local_sieve



/-- The residue version follows from the usual two linear forms with
common step M and difference 12. The two coprimality hypotheses suffice
because 2 and 3 divide 12, and larger primes cannot cover all classes. -/
theorem of_progression_pairs
    (pairs : ∀ M A : ℕ, 0 < M → A.Coprime M → (A+12).Coprime M →
      ∀ B : ℕ, ∃ t : ℕ, B < A+M*t ∧ (A+M*t).Prime ∧ (A+M*t+12).Prime) :
    OMA.R_oeis_a024677_R1.H2 := by
  apply pairs_suffice
  intro L d ok B
  let S := (Finset.range (L+1)).filter Nat.Prime
  let M := ∏ l ∈ S, l
  have spec (l : ℕ) (hl : l ∈ S) : l.Prime ∧ l ≤ L :=
    ⟨(Finset.mem_filter.mp hl).2, Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)⟩
  have pos : 0 < M := Finset.prod_pos (fun l hl => (spec l hl).1.pos)
  obtain ⟨A,hA⟩ := Nat.chineseRemainderOfFinset (fun l => l*12-d l) (fun l => l) S
    (fun l hl => (spec l hl).1.ne_zero)
    (fun i hi j hj h => (Nat.coprime_primes (spec i hi).1 (spec j hj).1).mpr h)
  have hits (l : ℕ) (hl : l ∈ S) : l ∣ A+d l := by
    obtain ⟨hp,hle⟩ := spec l hl
    have le : d l ≤ l*12 := by have := (ok l hp hle).1; have := hp.two_le; omega
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((hA l hl).add_right (d l)).trans
    rw [Nat.sub_add_cancel le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right l 12)
  have left : A.Coprime M := by
    apply Nat.Coprime.prod_right
    intro l hl
    obtain ⟨hp,hle⟩ := spec l hl
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hs := Nat.dvd_sub (hits l hl) hd
    rw [show A+d l-A = d l by omega] at hs
    exact (ok l hp hle).2.1 hs
  have right : (A+12).Coprime M := by
    apply Nat.Coprime.prod_right
    intro l hl
    obtain ⟨hp,hle⟩ := spec l hl
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hv := Nat.dvd_sub hd (hits l hl)
    rw [show A+12-(A+d l) = 12-d l by omega] at hv
    exact (ok l hp hle).2.2 hv
  obtain ⟨t,ht,hl,hr⟩ := pairs M A pos left right B
  refine ⟨_,ht,hl,hr,?_⟩
  intro l hp hle
  have mem : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
  have div : l ∣ M := Finset.dvd_prod_of_mem (fun j => j) mem
  rw [Nat.add_right_comm]
  exact dvd_add (hits l mem) (dvd_mul_of_dvd_left div t)


end OMA.R_oeis_a024677_R1_H2_R1
