import OMAStatements.S_oeis_a370905

open OMA.S_oeis_a370905 ArithmeticFunction Finset Nat

def S : ArithmeticFunction ℤ := ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

def P : ArithmeticFunction ℤ := ⟨(·.totient), by simp⟩

theorem squareFactor {a b : ℕ} (h : a.Coprime b) : IsSquare (a*b) → IsSquare a := fun ⟨c, hc⟩ =>
  (isSquare_iff_exists_sq a).2 (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 h) (hc.trans (sq c).symm))

private theorem sp : (S*P).IsMultiplicative := by
  apply IsMultiplicative.mul
  · refine ⟨by simp [S],fun {a b} h => ?_⟩
    have sq : IsSquare (a*b) ↔ IsSquare a ∧ IsSquare b :=
      ⟨fun g => ⟨squareFactor h g,squareFactor h.symm (mul_comm a b ▸ g)⟩, fun ⟨x,y⟩ => x.mul y⟩
    simp [S,sq]; grind
  · exact ⟨by simp [P],fun {a b} h => by simp [P,totient_mul h]⟩

/-- Pair consecutive terms. An even index and its odd successor
contribute exactly the totient of the corresponding prime power. -/
private theorem local_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ range (k+1), (-1:ℤ)^i * (p:ℤ)^(k-i)) = (S*P) (p^k) := by
  have sq (i : ℕ) : IsSquare (p^i) ↔ Even i :=
    ⟨fun ⟨r,h⟩ => ⟨r.factorization p,by simpa [hp,← sq,two_mul] using congrArg (·.factorization p) h⟩,
      (·.isSquare_pow p)⟩
  rw [mul_apply,sum_divisorsAntidiagonal (S · * P ·),sum_divisors_prime_pow hp]
  trans ∑ i ∈ range (k+1), if Even i then ((p^(k-i)).totient:ℤ) else 0
  swap
  · exact sum_congr rfl fun i hi => by simp [S,P,sq,hp.ne_zero,Nat.pow_div (by simpa using hi : i ≤ k) hp.pos]
  induction k using twoStepInduction with
  | zero => rw [sum_range_one,sum_range_one]; simp
  | one => simp [sum_range_succ,totient_prime hp, cast_sub hp.one_le]; ring
  | more k ih _ =>
    simp only [sum_range_succ' _ (k+2),sum_range_succ' _ (k+1)]
    simp [totient_prime_pow_succ hp,cast_sub hp.one_le,Nat.even_add_one]
    ring_nf at ih ⊢
    rw [ih]

theorem T (n) (hn : n ≠ 0) : A206369 n = ((range n).filter (n.gcd · ∈ n.divisors.filter IsSquare)).card := by
  rw [show A206369 n = (S * P) n by
    rw [sp.multiplicative_factorization _ hn]
    exact prod_congr rfl fun p hp => local_sum (prime_of_mem_primeFactors hp) _,
    mul_apply, sum_divisorsAntidiagonal (S · * P ·), ← sum_card_fiberwise_eq_card_filter, sum_filter]
  push_cast
  exact sum_congr rfl fun d hd => by simp [S, P, (pos_of_mem_divisors hd).ne', ← totient_div_of_dvd (dvd_of_mem_divisors hd)]

theorem OMA.solution : type_of% @OMA.S_oeis_a370905.main := by
  intro n hn
  rw [card_filter, sum_product_right, a, cast_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← card_filter, T y (by simp at hy; omega)]
  congr 1
  refine card_nbij' (y - ·) (y - ·) ?_ ?_ ?_ ?_ <;> intro x hx <;> simp_all [gcd_comm, le_of_lt, gcd_dvd_left] <;> omega
