import OMAReductions.R_oeis_a087583_R2

-- Reduction oeis-a087583.R2.H1.R1 of step oeis-a087583.R2.H1
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A087583

/-!
For every shift p, any prescribed finite set of prime divisors can be
avoided by p+d for arbitrarily large decimal palindromes d. We prove
this local assertion by spacing repeated copies of a digit r by φ(m)
places. The number of copies controls the residue modulo m, and r
controls the residue modulo 10.

Two estimates remain open. The first asks that local admissibility give
enough survivors even when the least allowed prime factor grows. The
second bounds a signed sum over those survivors from above. Below t³,
an integer with all prime factors at least t has at most two of them,
counting multiplicity. Thus every composite survivor, squares included,
contributes +1. Comparing the estimates forces a prime beyond both
maxima of the prefix. It need not be the greedy move.
-/

namespace OMA.R_oeis_a087583_R2_H1_R1

open Finset OMA.S_oeis_a087583

/-- From avoidance of fixed divisors to a growing least-factor cutoff. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
  (∀ m B : ℕ, 1 < m → Nat.Coprime 10 m →
    ∃ d : ℕ, B < d ∧ IsPalindrome d ∧ Nat.Coprime (p + d) (10 * m)) →
  ∀ N : ℕ, ∃ t ≥ N,
    let S := (Ico (t^2) (t^3)).filter fun d =>
      (Nat.digits 10 d).reverse = Nat.digits 10 d ∧
      p + d < t^3 ∧ t ≤ (p + d).minFac
    t < S.card

/-- A one-sided Liouville estimate on exactly the same sifted set. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ T : ℕ, ∀ t ≥ T,
    let S := (Ico (t^2) (t^3)).filter fun d =>
      (Nat.digits 10 d).reverse = Nat.digits 10 d ∧
      p + d < t^3 ∧ t ≤ (p + d).minFac
    (∑ d ∈ S, (-1 : ℤ) ^ (p + d).primeFactorsList.length) ≤ (t : ℤ)

/-- Write k+1 copies of r, with h zeroes between successive copies.
The last identity describes adjoining one more copy at either end. -/
lemma spaced (m h r : ℕ) (hp : 10^(h+1) ≡ 1 [MOD m])
    (hr : 0 < r) (hr' : r < 10) (k : ℕ) :
    ∃ d : ℕ, k + 1 ≤ d ∧ d % 10 = r ∧ d ≡ r * (k+1) [MOD m] ∧
      IsPalindrome d ∧
      r :: (List.replicate h 0 ++ Nat.digits 10 d) =
        Nat.digits 10 d ++ (List.replicate h 0 ++ [r]) := by
  induction k with
  | zero =>
    refine ⟨r, hr, Nat.mod_eq_of_lt hr', by simp [Nat.ModEq], ?_, ?_⟩ <;>
      simp [IsPalindrome, Nat.digits_of_lt 10 r hr.ne' hr']
  | succ k ih =>
    obtain ⟨d, hd, _, hres, hpal, he⟩ := ih
    let z := r + 10^(h+1)*d
    have hz : Nat.digits 10 z = r :: (List.replicate h 0 ++ Nat.digits 10 d) := by
      dsimp only [z]
      rw [pow_succ', mul_assoc, Nat.digits_add 10 (by decide) _ _ hr' (.inl hr.ne'),
        Nat.digits_base_pow_mul (by decide) (by omega : 0 < d)]
    refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
    · have hd' : d ≤ 10^(h+1)*d := Nat.le_mul_of_pos_left d (by positivity)
      dsimp only [z]
      omega
    · dsimp only [z]
      rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
    · have hstep := (hp.mul hres).add_left r
      rw [one_mul, show r + r * (k + 1) = r * (k.succ + 1) by rw [Nat.succ_eq_add_one]; ring] at hstep
      exact hstep
    · unfold IsPalindrome at hpal ⊢
      rw [hz, List.reverse_cons, List.reverse_append, List.reverse_replicate, hpal, he,
        List.append_assoc]
    · rw [hz]
      simpa only [List.cons_append, List.append_assoc] using
        congrArg (fun w => r :: (List.replicate h 0 ++ w)) he

/-- Fix an outer digit and independently prescribe any residue modulo m. -/
lemma prescribe (m r u B : ℕ) (hm : 1 < m) (co : Nat.Coprime 10 m)
    (hr : 0 < r) (hr' : r < 10) (cr : Nat.Coprime r m) :
    ∃ d : ℕ, B < d ∧ IsPalindrome d ∧ d % 10 = r ∧ d ≡ u [MOD m] := by
  have ht : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  let h := m.totient - 1
  have hh : h + 1 = m.totient := Nat.sub_add_cancel ht
  have hten : 10^(h+1) ≡ 1 [MOD m] := by rw [hh]; exact Nat.ModEq.pow_totient co
  have hrpow : r^(h+1) ≡ 1 [MOD m] := by rw [hh]; exact Nat.ModEq.pow_totient cr
  let L := r^h * u + m * (B + 1)
  have hL : B < L := by
    have := Nat.le_mul_of_pos_left (B+1) (by omega : 0 < m)
    dsimp only [L]
    omega
  have hres : L ≡ r^h * u [MOD m] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have hrL := (hres.mul_left r).trans (show r * (r^h*u) ≡ u [MOD m] from by
    rw [← mul_assoc, ← pow_succ']
    simpa only [one_mul] using hrpow.mul_right u)
  obtain ⟨d, hd, he, hdu, hpal, _⟩ := spaced m h r hten hr hr' (L-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at hd hdu
  exact ⟨d, hL.trans_le hd, hpal, he, hdu.trans hrL⟩

/-- There is no fixed local obstruction, even for shifts that are not prime. -/
lemma admissible (p m B : ℕ) (hm : 1 < m) (co : Nat.Coprime 10 m) :
    ∃ d : ℕ, B < d ∧ IsPalindrome d ∧ Nat.Coprime (p + d) (10 * m) := by
  have tab : ∀ x : Fin 10, ∃ r : Fin 10, 0 < r.val ∧ r.val ∣ 100 ∧
      Nat.Coprime ((x.val + r.val) % 10) 10 := by decide
  obtain ⟨r, hr, hdv, last⟩ := tab ⟨p % 10, by omega⟩
  have cr : Nat.Coprime r.val m := (co.pow_left 2).of_dvd_left hdv
  obtain ⟨d, big, pal, units, res⟩ := prescribe m r.val (m - p % m + 1) B hm co hr r.isLt cr
  refine ⟨d, big, pal, Nat.Coprime.mul_right ?_ ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod, units]
    exact last
  · have hh := (Nat.mod_modEq p m).symm.add res
    have pm := Nat.mod_lt p (by omega : 0 < m)
    rw [show p % m + (m - p % m + 1) = m + 1 by omega] at hh
    apply Nat.coprime_of_mul_modEq_one 1
    rw [mul_one]
    exact hh.trans (Nat.add_modEq_right_iff.mpr (dvd_refl m))

/-- No composite in the cubic window can have an odd number of factors. -/
lemma composite_sign (x t : ℕ) (ht : 2 ≤ t) (hx : 1 < x)
    (small : x < t^3) (rough : t ≤ x.minFac) (comp : ¬ x.Prime) :
    (-1 : ℤ) ^ x.primeFactorsList.length = 1 := by
  have prod := Nat.prod_primeFactorsList (by omega : x ≠ 0)
  have count : t ^ x.primeFactorsList.length ≤ x := by
    have h := List.pow_card_le_prod x.primeFactorsList t (fun q hq =>
      rough.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
        (Nat.dvd_of_mem_primeFactorsList hq)))
    rwa [prod] at h
  have upper : x.primeFactorsList.length < 3 := by
    by_contra! h
    exact (not_le_of_gt small) ((Nat.pow_le_pow_right (by omega : 0 < t) h).trans count)
  have nonempty := Nat.primeFactorsList_eq_nil x
  have pos : 0 < x.primeFactorsList.length :=
    List.length_pos_iff.mpr fun h => by have := nonempty.mp h; omega
  have ne : x.primeFactorsList.length ≠ 1 := by
    intro h
    obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp h
    have hq' : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hq]; simp : q ∈ x.primeFactorsList)
    rw [hq, List.prod_singleton] at prod
    exact comp (prod ▸ hq')
  rw [show x.primeFactorsList.length = 2 by omega]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a087583_R2.H1 := by
  intro supply signs a n h0 steps _
  have hp : (a n).Prime := by
    cases n with
    | zero => rw [h0]; exact Nat.prime_two
    | succ i => exact (steps i (by omega)).1.1
  obtain ⟨T, bound⟩ := signs (a n) hp
  let B := (usedDiffs a n).sup id + (usedPrimes a n).sup id
  obtain ⟨t, ht, many⟩ := supply (a n) hp (admissible (a n)) (T+B+2)
  let S := (Ico (t^2) (t^3)).filter fun d =>
    (Nat.digits 10 d).reverse = Nat.digits 10 d ∧
    a n + d < t^3 ∧ t ≤ (a n + d).minFac
  change t < S.card at many
  have hsum : (∑ d ∈ S, (-1 : ℤ) ^ (a n + d).primeFactorsList.length) ≤ (t : ℤ) :=
    bound t (by omega)
  by_contra missing
  have allpos : ∀ d ∈ S, (-1 : ℤ) ^ (a n + d).primeFactorsList.length = 1 := by
    intro d hd
    obtain ⟨hi, hpal, hlt, hf⟩ := mem_filter.mp hd
    have lower := (mem_Ico.mp hi).1
    have td : t ≤ d := (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans lower
    apply composite_sign _ t (by omega) (by have := hp.two_le; omega) hlt hf
    intro hprime
    unfold B at ht
    exact missing ⟨d, hpal, hprime, by omega, by omega⟩
  have hs : (∑ d ∈ S, (-1 : ℤ) ^ (a n + d).primeFactorsList.length) =
      ∑ _d ∈ S, (1 : ℤ) := sum_congr rfl allpos
  rw [hs, sum_const, nsmul_eq_mul, mul_one] at hsum
  omega

end OMA.R_oeis_a087583_R2_H1_R1
