import OMAStatements.S_mo_440138
import Mathlib

open OMA.S_mo_440138

theorem OMA.solution : type_of% @OMA.S_mo_440138.main := by
  refine ⟨?_, ?_⟩
  · intro p n k hp R _ hchar
    have hprime : p.Prime := hp.out
    have hhonda : ∀ x : R, hondaEnd p n R x = x ^ p ^ n := fun x =>
      iterateFrobenius_def p n x
    have hiter : ∀ x : R, (hondaEnd p n R)^[k] x = x ^ p ^ (k * n) := by
      induction k with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', ih, hhonda, ← pow_mul]
        congr 1
        rw [← pow_add]
        congr 1
        ring
    have hcharPS : CharP (PowerSeries R) p := ⟨fun m => by
      constructor
      · intro h
        have h0 := congrArg (PowerSeries.coeff 0) h
        rw [show (m : PowerSeries R) = PowerSeries.C (m : R) from
            (map_natCast PowerSeries.C m).symm,
          PowerSeries.coeff_zero_C, map_zero] at h0
        exact (CharP.cast_eq_zero_iff R p m).mp h0
      · intro hd
        obtain ⟨q, rfl⟩ := hd
        rw [Nat.cast_mul, show (p : PowerSeries R) = PowerSeries.C (p : R) from
            (map_natCast PowerSeries.C p).symm,
          CharP.cast_eq_zero R p, map_zero, zero_mul]⟩
    haveI : CharP (PowerSeries R) p := hcharPS
    have hGa : p • (PowerSeries.X : PowerSeries R) = 0 := by
      rw [nsmul_eq_mul, CharP.cast_eq_zero (PowerSeries R) p, zero_mul]
    have hGm : (1 + (PowerSeries.X : PowerSeries R)) ^ p - 1 = PowerSeries.X ^ p := by
      have hpow : (1 + (PowerSeries.X : PowerSeries R)) ^ p =
          ∑ i ∈ Finset.range (p + 1),
            (1 : PowerSeries R) ^ i * PowerSeries.X ^ (p - i) * (p.choose i : PowerSeries R) :=
        add_pow 1 PowerSeries.X p
      have hsplit := Finset.sum_range_succ'
        (fun i => (1 : PowerSeries R) ^ i * PowerSeries.X ^ (p - i) * (p.choose i : PowerSeries R)) p
      rw [hsplit] at hpow
      have hsplit2 := Finset.sum_range_succ
        (fun i => (1 : PowerSeries R) ^ (i + 1) * PowerSeries.X ^ (p - (i + 1)) *
          (p.choose (i + 1) : PowerSeries R)) (p - 1)
      have hp1 : p - 1 + 1 = p := by have := hprime.pos; omega
      rw [hp1] at hsplit2
      rw [hsplit2] at hpow
      have hmid : ∑ i ∈ Finset.range (p - 1),
          (1 : PowerSeries R) ^ (i + 1) * PowerSeries.X ^ (p - (i + 1)) *
            (p.choose (i + 1) : PowerSeries R) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        have hdvd : p ∣ p.choose (i + 1) :=
          hprime.dvd_choose_self (by omega) (by omega)
        have hzero : (p.choose (i + 1) : PowerSeries R) = 0 := by
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, Nat.cast_mul, CharP.cast_eq_zero (PowerSeries R) p, zero_mul]
        rw [hzero, mul_zero]
      rw [hmid, zero_add] at hpow
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
        one_pow, one_mul, tsub_zero, tsub_self, pow_zero] at hpow
      rw [hpow]
      ring
    have hpol : Nontrivial R →
        (Polynomial.X ^ p ^ n : Polynomial R).Monic ∧
        (Polynomial.X ^ p ^ n : Polynomial R).natDegree = p ^ n := fun _ =>
      ⟨Polynomial.monic_X_pow (p ^ n), Polynomial.natDegree_X_pow (p ^ n)⟩
    exact ⟨hhonda, hiter, hGa, hGm, fun f g => by dsimp [fglMul]; ring, hpol⟩
  · intro p n hp K _ _ hchar _ hcard
    have hprime : p.Prime := hp.out
    refine ⟨fun x => ?_, fun k hk1 hkn => ?_⟩
    · dsimp [hondaEnd]
      rw [iterateFrobenius_def]
      by_cases hx : x = 0
      · rw [hx, zero_pow (pow_ne_zero n hprime.ne_zero)]
      · have hord : x ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
        have hpos : 1 ≤ p ^ n := Nat.one_le_pow n p hprime.pos
        calc x ^ p ^ n = x ^ (p ^ n - 1 + 1) := by congr 1; omega
          _ = x ^ (p ^ n - 1) * x := pow_succ x (p ^ n - 1)
          _ = x ^ (Fintype.card K - 1) * x := by rw [hcard]
          _ = 1 * x := by rw [hord]
          _ = x := one_mul x
    · classical
      by_contra hall
      push Not at hall
      let q : Polynomial K := Polynomial.X ^ p ^ k - Polynomial.X
      have hqne : q ≠ 0 := by
        intro h0
        have hdeg := congrArg (fun f : Polynomial K => f.coeff (p ^ k)) h0
        have hgt : 1 < p ^ k := Nat.one_lt_pow (by omega) hprime.one_lt
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
          Polynomial.coeff_X_of_ne_one (Nat.ne_of_gt hgt), sub_zero, Polynomial.coeff_zero] at hdeg
        exact one_ne_zero hdeg
      have hsub : (Finset.univ : Finset K) ⊆ q.roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hqne, Polynomial.IsRoot]
        have hx := hall x
        dsimp [hondaEnd] at hx
        rw [iterateFrobenius_def] at hx
        simp [q, hx]
      have hle1 : Fintype.card K ≤ q.roots.card := by
        calc Fintype.card K = (Finset.univ : Finset K).card := (Finset.card_univ).symm
          _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      have hle2 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
      have hdeg : q.natDegree ≤ p ^ k := by
        have h1 : (Polynomial.X ^ p ^ k : Polynomial K).natDegree = p ^ k :=
          Polynomial.natDegree_X_pow (p ^ k)
        have h2 : (Polynomial.X : Polynomial K).natDegree = 1 := Polynomial.natDegree_X
        have hgt : 1 ≤ p ^ k := Nat.one_le_pow k p hprime.pos
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq h1) (by omega))
      have hlt : p ^ k < p ^ n := Nat.pow_lt_pow_right hprime.one_lt hkn
      omega
