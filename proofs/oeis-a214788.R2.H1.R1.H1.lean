import OMAReductions.R_oeis_a214788_R2_H1_R1

/-!
# Synchronizing negative Fibonacci half-turns

For the two inert factors of Art DuPre's A214788, use @jh005479-sudo's
quadratic algebra formulas from R2. The indices 5 and -5 have the same
Fibonacci value. Choose a sign at each half-turn so the resulting indices
are both 1 modulo 4. CRT on their quotients then gives the desired odd hit.
-/
namespace Early
open A214788 QuadraticAlgebra

/-- One negative half-turn takes either of the indices 5 and -5 to a hit. -/
theorem localHit {a u j : ℕ} (hu : 5 < u)
    (neg : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)^(2*u) = -1)
    (hj : j ≡ 2*u+5 [MOD 4*u] ∨ j ≡ 2*u-5 [MOD 4*u]) :
    a ∣ Nat.fib j + 5 := by
  have per : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1) ∣ 4*u := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*u = 2*u+2*u by omega, pow_add, neg, neg_one_mul, neg_neg]
  have aux (z : ℕ) (hz : j ≡ z [MOD 4*u]) (idx : (z:ℤ) = ((2*u:ℕ):ℤ)+5 ∨
      (z:ℤ) = ((2*u:ℕ):ℤ)-5) : a ∣ Nat.fib j + 5 := by
    have same : (Nat.fib j : ZMod a) = (Nat.fib z : ZMod a) := by
      have hh := pow_mod_orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1) j
      have eq := hz.of_dvd per
      rw [← show ((QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)^j).im = (Nat.fib j : ZMod a)
            by rw [w_pow],
          ← show ((QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)^z).im = (Nat.fib z : ZMod a)
            by rw [w_pow]]
      rw [← hh, show j % _ = z % _ from eq, pow_mod_orderOf]
    apply transfer (j:=z) _ same
    have hi := congrArg QuadraticAlgebra.im neg
    have hr := congrArg QuadraticAlgebra.re neg
    rw [w_pow] at hi hr
    simp only [im_neg, im_one, neg_zero] at hi
    simp only [re_neg, re_one, hi, sub_zero] at hr
    have zz : (Int.fib ((2*u : ℕ):ℤ) : ZMod a) = 0 := by rw [Int.fib_natCast, Int.cast_natCast]; exact hi
    have zo : (Int.fib (((2*u : ℕ):ℤ)+1) : ZMod a) = -1 := by
      rw [show ((2*u : ℕ):ℤ)+1 = ((2*u+1:ℕ):ℤ) by omega, Int.fib_natCast, Int.cast_natCast]
      exact hr
    have res : (Int.fib (z:ℤ) : ZMod a) = -5 := by
      rcases idx with h|h
      · rw [h,add_comm,Int.fib_add]
        simp only [Int.cast_add,Int.cast_mul,zz,zo,mul_zero,mul_neg_one,zero_add]
        norm_num [show Int.fib 5 = 5 by decide]
      · rw [h,sub_eq_add_neg,add_comm,Int.fib_add]
        simp only [Int.cast_add,Int.cast_mul,zz,zo,mul_zero,mul_neg_one,zero_add]
        norm_num [show Int.fib (-5) = 5 by decide]
    rw [Int.fib_natCast, Int.cast_natCast] at res
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [res, neg_add_cancel]
  rcases hj with h|h
  · exact aux _ h (.inl (by omega))
  · exact aux _ h (.inr (by omega))

theorem oddIndex {u v : ℕ} (hu : 5 < u) (hv : 5 < v) (cop : u.Coprime v) :
    ∃ j : ℕ, 0 < j ∧ j < 4*(u*v) ∧ Odd j ∧
      (j ≡ 2*u+5 [MOD 4*u] ∨ j ≡ 2*u-5 [MOD 4*u]) ∧
      (j ≡ 2*v+5 [MOD 4*v] ∨ j ≡ 2*v-5 [MOD 4*v]) := by
  have choose (a : ℕ) (ha : 5 < a) : ∃ x : ℕ,
      4*x+1 = 2*a+5 ∨ 4*x+1 = 2*a-5 := by
    by_cases h : a%2=0
    · exact ⟨a/2+1, Or.inl (by omega)⟩
    · exact ⟨a/2-1, Or.inr (by omega)⟩
  obtain ⟨x,hx⟩ := choose u hu
  obtain ⟨y,hy⟩ := choose v hv
  let t := Nat.chineseRemainder cop x y
  have ht : t.val < u*v := Nat.chineseRemainder_lt_mul cop x y (by omega) (by omega)
  have htx : 4*t.val+1 ≡ 4*x+1 [MOD 4*u] := (t.property.1.mul_left' 4).add_right 1
  have hty : 4*t.val+1 ≡ 4*y+1 [MOD 4*v] := (t.property.2.mul_left' 4).add_right 1
  refine ⟨4*t.val+1, by omega, by omega, ⟨2*t.val, by omega⟩, ?_, ?_⟩
  · exact hx.elim (fun e => Or.inl (e ▸ htx)) (fun e => Or.inr (e ▸ htx))
  · exact hy.elim (fun e => Or.inl (e ▸ hty)) (fun e => Or.inr (e ▸ hty))

end Early

theorem OMA.solution : OMA.R_oeis_a214788_R2_H1_R1.H1 := by
  intro a b u v hu hv cop ab f g
  obtain ⟨j,pos,lt,odd,h,k⟩ := Early.oddIndex hu hv cop
  exact ⟨j,pos,lt,odd,ab.mul_dvd_of_dvd_of_dvd (Early.localHit hu f h)
    (Early.localHit hv g k)⟩
