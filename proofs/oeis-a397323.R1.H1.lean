import OMAReductions.R_oeis_a397323_R1
import Mathlib

open OMA.S_oeis_a397323

namespace HexPrimeRecurrence

/-- Before the first label c*q divisible by the prime q, all positive
multiples c*t with t<q have already been used. -/
theorem first_prime_block {a : ℕ → ℕ} {n q c : ℕ}
    (choice : IsLeast {v | Eligible a n v} (a n)) (hq : q.Prime)
    (entry : a n = q*c) (fresh : ∀ j < n, ¬ q ∣ a j) :
    ∀ t, 0 < t → t < q → ∃ j < n, a j = t*c := by
  intro t ht htq
  obtain ⟨apos, _, neighbors⟩ := choice.1
  have cp : 0 < c := by by_contra! h; simp_all
  by_contra! unused
  apply (Nat.mul_lt_mul_of_pos_right htq cp).not_ge
  rw [← entry]
  apply choice.2
  refine ⟨Nat.mul_pos ht cp,unused,?_⟩
  intro j hjpos hj adj
  have old := neighbors j hjpos hj adj
  rw [entry, (hq.coprime_iff_not_dvd.mpr (fresh j hj)).gcd_mul_left_cancel c] at old
  apply lt_of_lt_of_le old
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ht cp))
  exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_left _ _))
    (Nat.gcd_dvd_right _ _)

/-- A multiple of d occurs by index L for any positive common multiple L of
d and the primes up to d. In particular L = d! suffices. -/
theorem hit_by {a : ℕ → ℕ} (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    {d L : ℕ} (hd : 0 < d) (hL : 0 < L) (hdL : d ∣ L)
    (small : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ L) :
    ∃ n ≤ L, d ∣ a n := by
  classical
  by_contra! avoided
  have positive (i : ℕ) : 0 < a i := by
    cases i with
    | zero => omega
    | succ i => exact (greedy _ (by omega)).1.1
  have boundedPrimes {i q : ℕ} (hi : i ≤ L) (hq : q.Prime) (dv : q ∣ a i) : q ≤ d := by
    by_contra! big
    have ex : ∃ z, q ∣ a z := ⟨i,dv⟩
    let n := Nat.find ex
    have ni : n ≤ i := Nat.find_min' ex dv
    have value : q ∣ a n := Nat.find_spec ex
    have np : 0 < n := by
      by_contra! h
      have eq : n = 0 := by omega
      rw [eq,first] at value
      exact hq.not_dvd_one value
    obtain ⟨c,hc⟩ := value
    obtain ⟨j,hj,old⟩ := first_prime_block (greedy n np) hq hc
      (fun j hj => Nat.find_min ex hj) d hd big
    exact avoided j (by omega) (old ▸ dvd_mul_right _ _)
  have bound {i : ℕ} (hi : i ≤ L) : a i ≤ L := by
    by_cases z : i = 0
    · rw [z, first]; omega
    apply (greedy i (by omega)).2
    refine ⟨hL,?_,?_⟩
    · intro j hj he
      exact avoided j (by omega) (he ▸ hdL)
    · intro j jp hj _
      have ne := (greedy j jp).1.2.1 0 jp
      obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd (show a j ≠ 1 by omega)
      exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hL)
        (Nat.dvd_gcd (small q hq (boundedPrimes (by omega) hq dv)) dv))
  have inj : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact ((greedy j (by omega)).1.2.1 i h e).elim
    · exact h
    · exact ((greedy i (by omega)).1.2.1 j h e.symm).elim
  have count := Finset.card_le_card_of_injOn (s := Finset.range (L+1))
    (t := Finset.Icc 1 L) a (by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨positive i,bound (by omega)⟩) inj.injOn
  simp at count

end HexPrimeRecurrence

theorem OMA.solution : OMA.R_oeis_a397323_R1.H1 := by
  intro a first greedy p hp B
  let M := (Finset.range (B+1)).sup a
  let d := p*(M+1)
  have dp : 0 < d := Nat.mul_pos hp.pos (by omega)
  obtain ⟨n,_,hn⟩ := HexPrimeRecurrence.hit_by first greedy dp (Nat.factorial_pos d)
    (Nat.dvd_factorial dp le_rfl) (fun _ hq h => Nat.dvd_factorial hq.pos h)
  have positive : 0 < a n := by
    by_cases z : n = 0
    · simp [z,first]
    · exact (greedy n (by omega)).1.1
  refine ⟨n,?_,dvd_trans (dvd_mul_right _ _) hn⟩
  by_contra! h
  have bound : a n ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
  have lower := Nat.le_of_dvd positive hn
  have : M+1 ≤ d := Nat.le_mul_of_pos_left _ hp.pos
  omega
