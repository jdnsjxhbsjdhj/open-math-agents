import OMAReductions.R_oeis_a214788_R2

/-!
# Earlier hits for two prime powers
For Art DuPre's A214788, as formalized by Sudharsan Rajendiran.
Builds on @jh005479-sudo's R2 (#146950), @thehalvo's period method,
and the shift idea in @MK-Henry's H2 proof following @i-kacba.

An inert prime power supplies a negative half-turn, a split one
a shorter period. A short period gives two shots at parity. For two
inert factors, use independent signs at index 5 and reflect an odd
hit. Only one orientation of the mixed case can remain.
-/

namespace Early
open QuadraticAlgebra A214788

/- Adapted from A214788.per_lift and prime_period_bound by @jh005479-sudo
   (upstream #146950, crediting @thehalvo's period construction in #142925).
   Lift the negative sign, retaining the half-period at an inert prime power. -/
theorem minusLift {p e : ℕ} (hp : p.Prime) (p7 : 7 ≤ p) (ep : 0 < e)
    (hne : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)^p = 1 - QuadraticAlgebra.omega) :
    (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)^((p+1)*p^(e-1)) = -1 := by
  have neg : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1) ^ (p + 1) = -1 := by
    rw [pow_succ, hne]
    linear_combination (-1 : QuadraticAlgebra (ZMod p) 1 1) * (w_mul_inv (R := ZMod p))
  have base : (p : QuadraticAlgebra ℤ 1 1) ∣
      (QuadraticAlgebra.omega : QuadraticAlgebra ℤ 1 1) ^ (p + 1) - (-1) := by
    rw [w_pow] at neg ⊢
    have dr : (p : ℤ) ∣ ((Nat.fib (p+1+1) : ℤ) - Nat.fib (p+1)) - (-1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      apply sub_eq_zero.mpr
      simpa using congrArg QuadraticAlgebra.re neg
    have di : (p : ℤ) ∣ (Nat.fib (p+1) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa using congrArg QuadraticAlgebra.im neg
    obtain ⟨x, hx⟩ := dr
    obtain ⟨y, hy⟩ := di
    refine ⟨⟨x, y⟩, ?_⟩
    ext
    · simpa using hx
    · simpa using hy
  have lift := dvd_sub_pow_of_dvd_sub base (e - 1)
  have odd : Odd (p^(e-1)) := (hp.odd_of_ne_two (by omega)).pow
  rw [odd.neg_one_pow, ← pow_mul, show e-1+1 = e by omega] at lift
  obtain ⟨z,hz⟩ := lift
  rw [w_pow, ← Nat.cast_pow] at hz
  have hM : ((p ^ e : ℕ) : ZMod (p ^ e)) = 0 := ZMod.natCast_self _
  generalize p ^ e = M at hz hM ⊢
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp at hr hi
  have cr := congrArg (fun v : ℤ => (v : ZMod M)) hr
  have ci := congrArg (fun v : ℤ => (v : ZMod M)) hi
  push_cast at cr ci
  rw [hM, zero_mul] at cr ci
  rw [w_pow]
  ext
  · simp
    linear_combination cr
  · simpa using ci

end Early
namespace Early
open A214788 QuadraticAlgebra
theorem finish {r j : ℕ} (odd : Odd r) (pos : 0 < j) (lt : j < 2*r-4)
    (tri : j%3 ≠ 0) (hit : r ∣ Nat.fib j + 5) :
    ∃ i : ℕ, 0 < i ∧ i < 2*r-4 ∧ 2*r ∣ Nat.fib i + 5 := by
  have C := period_fib (m:=2) (t:=3) (by decide) (by decide)
  have h2 : 2 ∣ Nat.fib j + 5 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,← C.map_mod_nat j]
    rcases (by omega : j%3=1 ∨ j%3=2) with h|h <;> rw [h] <;> decide
  exact ⟨j,pos,lt,Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr odd) h2 hit⟩

theorem shift {r t : ℕ} (odd : Odd r) (hit : 2*r ∣ Nat.fib (2*r-4) + 5)
    (per : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1) ∣ t)
    (pos : 0 < t) (lt : t < 2*r-4) (tri : (2*r-4-t)%3 ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ i < 2*r-4 ∧ 2*r ∣ Nat.fib i + 5 := by
  have eq := shifted r t per ((2*r-4-t : ℕ) : ℤ)
  rw [show ((2*r-4-t : ℕ) : ℤ)+t=((2*r-4 : ℕ) : ℤ) by omega] at eq
  exact finish odd (by omega) (by omega) tri
    (transfer ((dvd_mul_left _ _).trans hit) (by simpa using eq.symm))

theorem short {r t : ℕ} (odd : Odd r) (mod3 : r%3 = 1) (hit : 2*r ∣ Nat.fib (2*r-4) + 5)
    (per : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1) ∣ t)
    (pos : 0 < t) (lt : 2*t < 2*r-4) :
    ∃ i : ℕ, 0 < i ∧ i < 2*r-4 ∧ 2*r ∣ Nat.fib i + 5 := by
  by_cases bad : (2*r-4-t)%3=0
  · exact shift odd hit (per.trans (dvd_mul_left t 2)) (by omega) lt (by omega)
  · exact shift odd hit per pos (by omega) bad

end Early

namespace Early
open A214788 QuadraticAlgebra

theorem localBound {p e : ℕ} (hp : p.Prime) (p7 : 29 ≤ p) (ep : 0 < e) :
    ∃ u : ℕ, 5 < u ∧ 7*(2*u) ≤ 8*p^e ∧
      orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1) ∣ 4*u ∧
      ((2*u = (p-1)*p^(e-1) ∧
        (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)^p = QuadraticAlgebra.omega ∧
        orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1) ∣ 2*u) ∨
       (2*u = (p+1)*p^(e-1) ∧
        (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)^p = 1-QuadraticAlgebra.omega ∧
        (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)^(2*u) = -1)) := by
  have powid : p^e = p*p^(e-1) := by
    rw [← pow_succ', Nat.sub_add_cancel ep]
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have pos : 1 ≤ p^(e-1) := Nat.one_le_pow _ _ hp.pos
  have size : p^(e-1)*29 ≤ p*p^(e-1) := by
    rw [mul_comm];exact Nat.mul_le_mul_right _ p7
  rcases frobenius p hp (by omega) with wp|wp
  · have base : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1) ∣ p-1 := by
      apply orderOf_dvd_of_pow_eq_one
      have c : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1) ^ (p - 1) * QuadraticAlgebra.omega = QuadraticAlgebra.omega := by
        rw [← pow_succ, show p - 1 + 1 = p by omega, wp]
      have d := congrArg (fun t => t * ((QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1) - 1)) c
      simpa only [mul_assoc, w_mul_inv, mul_one] using d
    let u := (p/2)*p^(e-1)
    have eq : 2*u = (p-1)*p^(e-1) := by
      rw [show p-1 = 2*(p/2) by omega, mul_assoc]
    have diff := eq
    rw [Nat.sub_mul,one_mul] at diff
    have d := (per_lift p e ep).trans (mul_dvd_mul_right base (p^(e-1)))
    rw [← eq] at d
    exact ⟨u,by omega,by omega,d.trans ⟨2,by omega⟩,Or.inl ⟨eq,wp,d⟩⟩
  · let u := (p/2+1)*p^(e-1)
    have eq : 2*u = (p+1)*p^(e-1) := by
      rw [show p+1 = 2*(p/2+1) by omega, mul_assoc]
    have plus := eq
    rw [add_mul,one_mul] at plus
    have d := minusLift hp (by omega) ep wp
    rw [← eq] at d
    refine ⟨u,by omega,by omega,?_,Or.inr ⟨eq,wp,d⟩⟩
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*u=2*u+2*u by omega,pow_add,d,neg_one_mul,neg_neg]

theorem reflected {r T j : ℕ} (odd : Odd r) (pos : 0 < j) (lt : j < T) (bd : T < 2*r-4)
    (tri : T%3 = 1) (oj : Odd j)
    (per : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1) ∣ T)
    (hit : r ∣ Nat.fib j + 5) : ∃ i : ℕ, 0 < i ∧ i < 2*r-4 ∧ 2*r ∣ Nat.fib i + 5 := by
  by_cases bad : j%3=0
  · have eq := shifted r T per (-(j:ℤ))
    have ev : Even (j+1) := by obtain ⟨k,eq⟩ := oj; exact ⟨k+1,by omega⟩
    rw [show -(j:ℤ)+T=((T-j : ℕ):ℤ) by omega, Int.fib_neg_natCast,ev.neg_one_pow,one_mul] at eq
    exact finish odd (j:=T-j) (by omega) (by omega) (by omega) (transfer hit (by simpa using eq))
  · exact finish odd pos (by omega) bad hit
end Early

namespace Early

theorem narrow (p q e f : ℕ) (hp : p.Prime) (hq : q.Prime) (sp : 29 ≤ p) (sq : 31 ≤ q)
    (m : (p^e*q^f)%3=1) (t : ((p+1)*p^(e-1)*((q-1)*q^(f-1)))%3=1)
    (g : Nat.gcd (2*((p+1)*p^(e-1))) ((q-1)*q^(f-1))=2) :
    p%3=1 ∧ q%12=11 ∧ Even f := by
  have unit3 (r : ℕ) (hr : r.Prime) (hb : 5 ≤ r) : r%3 ≠ 0 := by
    intro h
    have hd := hr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have pupper := unit3 p hp (by omega)
  have qupper := unit3 q hq (by omega)
  have pmod : p%3=1 := by
    by_contra h
    have hd : 3 ∣ p+1 := by omega
    have htotal := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd (p^(e-1))) ((q-1)*q^(f-1))
    have := Nat.mod_eq_zero_of_dvd htotal
    omega
  have qmod : q%3=2 := by
    by_contra h
    have hd : 3 ∣ q-1 := by omega
    have htotal := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd (q^(f-1))) ((p+1)*p^(e-1))
    have := Nat.mod_eq_zero_of_dvd htotal
    omega
  have po := hp.eq_two_or_odd.resolve_left (by omega)
  have qo := hq.eq_two_or_odd.resolve_left (by omega)
  have qfour : q%4=3 := by
    by_contra h
    have ha : 4 ∣ 2*(p+1) := by omega
    have hb : 4 ∣ q-1 := by omega
    have hd : 4 ∣ 2*((p+1)*p^(e-1)) := by
      rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left ha _
    have hboth := Nat.dvd_gcd hd (dvd_mul_of_dvd_left hb (q^(f-1)))
    rw [g] at hboth
    omega
  refine ⟨pmod,by omega,?_⟩
  by_contra h
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
  have pp : p ≡ 1 [MOD 3] := pmod
  have qq : q ≡ 2 [MOD 3] := qmod
  have square : q^2 ≡ 1 [MOD 3] := (qq.pow 2).trans (by decide)
  have oddpow : q^f ≡ 2 [MOD 3] := by
    rw [hk, pow_succ, pow_mul]
    simpa using (square.pow k).mul qq
  have bad : p^e*q^f ≡ 2 [MOD 3] := by simpa using (pp.pow e).mul oddpow
  change (p^e*q^f)%3 = 2 at bad
  omega

end Early

namespace Early
open QuadraticAlgebra A214788

/- Using A214788.w_pow from @jh005479-sudo (#146950), based on @thehalvo (#142925).
   Reflect an even hit in the negative half-period. The fixed point obstruction
   is 5 * 5^2 + 4, by the quadratic norm identity. -/
private lemma halfNeg {a A k : ℕ}
    (neg : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)^A = -1)
    (eq : k ≡ A [MOD 2*A]) :
    (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)^k = -1 := by
  have per : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1) ∣ 2*A := by
    apply orderOf_dvd_of_pow_eq_one
    rw [two_mul, pow_add, neg, neg_one_mul, neg_neg]
  rw [← pow_mod_orderOf _ k, show k % _ = A % _ from eq.of_dvd per, pow_mod_orderOf, neg]

private lemma coordNorm {a : ℕ} (n : ℕ) :
    ((Nat.fib (n+1) : ZMod a) - Nat.fib n)^2 +
    ((Nat.fib (n+1) : ZMod a) - Nat.fib n)*Nat.fib n - (Nat.fib n : ZMod a)^2 =
    (-1 : ZMod a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ (-1 : ZMod a)]
    linear_combination - ih

theorem alt {a A N j : ℕ} (ha : 5 < a) (d : a ∣ Nat.fib N + 5) (ev : Even N)
    (neg : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)^A = -1)
    (eq : j + N ≡ A [MOD 2*A]) : a ∣ Nat.fib j + 5 := by
  have _ := ha
  have hp := halfNeg neg eq
  rw [pow_add, w_pow, w_pow] at hp
  have hr := congrArg QuadraticAlgebra.re hp
  have hi := congrArg QuadraticAlgebra.im hp
  simp at hr hi
  have hm := coordNorm (a := a) N
  rw [ev.neg_one_pow] at hm
  have hcast : (Nat.fib N : ZMod a) + 5 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr d
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  linear_combination ((Nat.fib (N+1) : ZMod a) - Nat.fib N)*hi -
    (Nat.fib N : ZMod a)*hr - (Nat.fib j : ZMod a)*hm + hcast

theorem distinct {a A N : ℕ} (ha : 5 < a) (d : a ∣ Nat.fib N + 5) (ev : Even N)
    (neg : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)^A = -1)
    (h : ¬ a ∣ 129) (eq : N + N ≡ A [MOD 2*A]) : False := by
  have _ := ha
  have hp := halfNeg neg eq
  rw [pow_add, w_pow] at hp
  have hr := congrArg QuadraticAlgebra.re hp
  have hi := congrArg QuadraticAlgebra.im hp
  simp at hr hi
  have hm := coordNorm (a := a) N
  rw [ev.neg_one_pow] at hm
  have hcast : (Nat.fib N : ZMod a) + 5 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr d
  apply h
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  linear_combination 2*hr + hi - 2*hm - 5*((Nat.fib N : ZMod a)-5)*hcast

end Early

namespace Early

theorem dual {A B N : ℕ} (ha : 0 < A) (hb : 0 < B)
    (g : Nat.gcd (2*A) B = 2) (ea : Even A) (en : Even N)
    (t : (A*B)%3=1) (m : N%3=1) (lo : A*B < N) (hi : 2*(A*B) < N + 3*B)
    (dist : ¬ (N+N ≡ A [MOD 2*A])) :
    ∃ j : ℕ, 0<j ∧ j<N ∧ j%3≠0 ∧ (j+N ≡ A [MOD 2*A]) ∧ (j ≡ N [MOD B]) := by
  have lcm : Nat.lcm (2*A) B = A*B := by
    have h := Nat.gcd_mul_lcm (2*A) B
    rw [g, Nat.mul_assoc] at h
    omega
  have dA : 2*A ∣ A*B := lcm ▸ Nat.dvd_lcm_left (2*A) B
  have dB : B ∣ A*B := dvd_mul_left _ _
  let a := N*(2*A)+A-N
  have off : a+N=N*(2*A)+A := by
    dsimp [a]
    have := Nat.le_mul_of_pos_right N (show 0 < 2*A by omega)
    omega
  have compat : a ≡ N [MOD Nat.gcd (2*A) B] := by
    rw [g]
    change a%2=N%2
    have hd : 2 ∣ N*(2*A) := ⟨N*A,by ring⟩
    obtain ⟨z,hz⟩ := ea
    obtain ⟨w,hw⟩ := en
    omega
  let k := Nat.chineseRemainder' compat
  have hlt : k.val < A*B := lcm ▸ Nat.chineseRemainder'_lt_lcm compat (by omega) (by omega)
  have hA : k.val+N ≡ A [MOD 2*A] := by
    have he := k.property.1.add_right N
    rw [off] at he
    exact he.trans (Nat.mul_modulus_add_modEq_iff.mpr Nat.ModEq.rfl)
  have hB : k.val ≡ N [MOD B] := k.property.2
  by_cases hz : k.val%3=0
  · have shift (d : ℕ) (hd : d ∣ A*B) : k.val+A*B ≡ k.val [MOD d] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left k.val
    have sA := ((shift _ dA).add_right N).trans hA
    have sB := (shift _ dB).trans hB
    have ne : k.val+A*B ≠ N := by
      intro h
      rw [h] at sA
      exact dist sA
    have small : k.val+A*B < N := by
      by_contra! h
      have dv := (Nat.modEq_iff_dvd' h).mp sB.symm
      have three : 3 ∣ k.val+A*B-N := by omega
      have cp : Nat.Coprime 3 B := Nat.prime_three.coprime_iff_not_dvd.mpr (by
        intro hd
        have he := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd A)
        omega)
      have hlow := Nat.le_of_dvd (show 0 < k.val+A*B-N by omega)
        (cp.mul_dvd_of_dvd_of_dvd three dv)
      omega
    exact ⟨_,by omega,small,by omega,sA,sB⟩
  · exact ⟨_,by omega,by omega,hz,hA,hB⟩

end Early

namespace Early

theorem forty {q : ℕ} (hq : q.Prime) (sq : 43 < q) (m : q % 12 = 11)
    (d : q ∣ Nat.fib 82 + 5) : q = 179 ∨ q = 892559 := by
  have fac : Nat.fib 82 + 5 = 2 * 2 * 3 * 103 * 179 * 283 * 1097 * 892559 := by
    norm_num
  rw [fac] at d
  have drop {r : ℕ} (hr : r.Prime) : q ∣ r ↔ q = r := by
    simp [Nat.dvd_prime hr, hq.ne_one]
  simp only [hq.dvd_mul, drop (by norm_num : Nat.Prime 2), drop (by norm_num : Nat.Prime 3),
    drop (by norm_num : Nat.Prime 103), drop (by norm_num : Nat.Prime 179),
    drop (by norm_num : Nat.Prime 283), drop (by norm_num : Nat.Prime 1097),
    drop (by norm_num : Nat.Prime 892559)] at d
  omega

private theorem binPow_eq {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem nonhit (m n : ℕ)
    (h : (npowBinRec n (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod m) 1 1)).im + 5 ≠ 0) :
    ¬ m ∣ Nat.fib n + 5 := by
  rw [binPow_eq, A214788.w_pow] at h
  rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_ofNat]

theorem test43 (q : ℕ) (h : q = 179 ∨ q = 892559) :
    ¬ q ^ 2 ∣ Nat.fib (2 * 43 * q - 4) + 5 := by
  rcases h with rfl | rfl <;> apply nonhit <;> decide +kernel

end Early
namespace Early
open A214788 QuadraticAlgebra

theorem transport {j n r T : ℕ} (hit : r ∣ Nat.fib n + 5)
    (per : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1) ∣ T)
    (eq : j ≡ n [MOD T]) : r ∣ Nat.fib j + 5 := by
  apply transfer hit
  have h := eq.of_dvd per
  have e : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1)^j = QuadraticAlgebra.omega^n := by
    rw [← pow_mod_orderOf _ j, show j % _ = n % _ from h, pow_mod_orderOf]
  exact by simpa only [w_pow] using congrArg QuadraticAlgebra.im e

theorem dualCase {a b A B N : ℕ} (ha : 5 < a) (ab : a.Coprime b)
    (odd : Odd (a*b)) (pa : 0 < A) (pb : 0 < B) (g : Nat.gcd (2*A) B = 2)
    (ea : Even A) (t : (A*B)%3=1) (m : N%3=1) (lo : A*B < N) (hi : 2*(A*B) < N + 3*B)
    (n : N = 2*(a*b)-4) (h : ¬ a ∣ 129)
    (neg : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)^A = -1)
    (per : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1) ∣ B)
    (hit : 2*(a*b) ∣ Nat.fib N + 5) :
    ∃ i : ℕ, 0 < i ∧ i < 2*(a*b)-4 ∧ 2*(a*b) ∣ Nat.fib i + 5 := by
  have en : Even N := Nat.even_iff.mpr (by omega)
  have d : a*b ∣ Nat.fib N + 5 := (dvd_mul_left _ _).trans hit
  have da := (dvd_mul_right _ _).trans d
  obtain ⟨j,hj,hj',tri,h1,h2⟩ := dual pa pb g ea en t m lo hi (distinct ha da en neg h)
  exact finish odd hj (by omega) tri
    (ab.mul_dvd_of_dvd_of_dvd (alt ha da en neg h1) (transport ((dvd_mul_left _ _).trans d) per h2))

theorem fortyTransfer {q f : ℕ} (_hq : q.Prime) (sq : 43 < q) (hf : 2 ≤ f)
    (split : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) 1 1)^q = QuadraticAlgebra.omega)
    (hit : 2*(43*q^f) ∣ Nat.fib (2*(43*q^f)-4) + 5) :
    q ∣ Nat.fib 82 + 5 ∧ q^2 ∣ Nat.fib (2*43*q-4) + 5 := by
  have base : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) 1 1) ∣ q-1 := by
    apply orderOf_dvd_of_pow_eq_one
    have c : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) 1 1) ^ (q - 1) * QuadraticAlgebra.omega = QuadraticAlgebra.omega := by
      rw [← pow_succ, show q - 1 + 1 = q by omega, split]
    have d := congrArg (fun t => t * ((QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) 1 1) - 1)) c
    simpa only [mul_assoc, w_mul_inv, mul_one] using d
  have d2 : q^2 ∣ Nat.fib (2*(43*q^f)-4) + 5 :=
    (pow_dvd_pow q hf).trans ((dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans hit))
  have one : 1 ≡ q [MOD q-1] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
  have aux (i : ℕ) : 1 ≡ q^i [MOD q-1] := by simpa using one.pow i
  have bigger : q ≤ q^f := Nat.le_self_pow (by omega) _
  have sqper := (per_lift q 2 (by decide)).trans (mul_dvd_mul_right base (q^(2-1)))
  rw [show q^(2-1)=q by simp] at sqper
  constructor
  · apply transport ((dvd_pow_self q (by decide : 2 ≠ 0)).trans d2) base
    apply Nat.ModEq.add_right_cancel' 4
    rw [Nat.sub_add_cancel (by omega : 4 ≤ 2*(43*q^f))]
    simpa using ((aux f).mul_left 43).mul_left 2
  · apply transport d2 sqper
    apply Nat.ModEq.add_right_cancel' 4
    rw [Nat.sub_add_cancel (by omega : 4 ≤ 2*(43*q^f)),Nat.sub_add_cancel (by omega : 4 ≤ 2*43*q)]
    have eq := (aux (f-1)).mul_right' q
    rw [one_mul,←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ f)] at eq
    simpa only [mul_assoc] using eq.mul_left (2*43)
end Early
namespace OMA.R_oeis_a214788_R2_H1_R1
open A214788 Early QuadraticAlgebra
/-- Synchronize two negative half-turns at an odd Fibonacci index. -/
def H1 : Prop := ∀ a b u v : ℕ, 5 < u → 5 < v → u.Coprime v → a.Coprime b →
  (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)^(2*u) = -1 →
  (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1)^(2*v) = -1 →
  ∃ j : ℕ, 0 < j ∧ j < 4*(u*v) ∧ Odd j ∧ a*b ∣ Nat.fib j + 5
/-- Residual mixed case, with the split prime larger and of even exponent. -/
def H2 : Prop := ∀ p q e f : ℕ, p.Prime → q.Prime → 29≤p → 31≤q → p<q → 0<e → 0<f →
  (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)^p = 1-QuadraticAlgebra.omega →
  (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) 1 1)^q = QuadraticAlgebra.omega →
  Nat.gcd (2*((p+1)*p^(e-1))) ((q-1)*q^(f-1))=2 →
  p%3=1 → q%12=11 → Even f → 2 ≤ e →
  2*(p^e*q^f)-4 + 3*((q-1)*q^(f-1)) ≤ 2*((p+1)*p^(e-1)*((q-1)*q^(f-1))) →
  (p^e*q^f)%3=1 → (∃ z : ZMod (2*(p^e*q^f)), z^2=129) →
  (p ∣ Nat.fib (2*q^f-4)+5 ∨ Nat.fib (2*q^f+4) ≡ 5 [MOD p]) →
  (q ∣ Nat.fib (2*p^e-4)+5 ∨ Nat.fib (2*p^e+4) ≡ 5 [MOD q]) →
  p^e ∣ ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(p+1)*(p-1))-1)))).natAbs →
  q^f ∣ ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(q+1)*(q-1))-1)))).natAbs →
  let n := 2*(p^e*q^f)
  n ∣ Nat.fib (n-4)+5 → ∃ j : ℕ, 0<j ∧ j<n-4 ∧ n ∣ Nat.fib j+5

theorem main : H1 → H2 → OMA.R_oeis_a214788_R2.H1 := by
  intro both mixed p q e f hp hq sp sq pq ep fp m root cp cq rp rq
  dsimp only
  intro hit
  have cop : Nat.Coprime (p^e) (q^f) :=
    (((Nat.coprime_primes hp hq).mpr (by omega)).pow_left e).pow_right f
  have odd : Odd (p^e*q^f) :=
    ((hp.odd_of_ne_two (by omega)).pow).mul ((hq.odd_of_ne_two (by omega)).pow)
  obtain ⟨u,hu,bu,pu,du⟩ := localBound hp sp ep
  obtain ⟨v,hv,bv,pv,dv⟩ := localBound hq (by omega) fp
  have small : 4*(u*v) < 2*(p^e*q^f)-4 := by
    have large : 29*31 ≤ p^e*q^f := Nat.mul_le_mul (sp.trans (Nat.le_self_pow (by omega) _))
      (sq.trans (Nat.le_self_pow (by omega) _))
    have h : 49*(4*(u*v)) ≤ 64*(p^e*q^f) := by
      convert Nat.mul_le_mul bu bv using 1 <;> ring
    omega
  have pos : 0 < 4*(u*v) := by positivity
  have period : orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e*q^f)) 1 1) ∣ 4*(u*v) := by
    rw [per_coprime cop]
    exact Nat.lcm_dvd (pu.trans ⟨v,by ring⟩) (pv.trans ⟨u,by ring⟩)
  by_cases t : (4*(u*v))%3=1
  case neg => exact shift odd hit period pos small (by omega)
  rcases du with ⟨au,_,_⟩|⟨au,ipu,nu⟩
  · have cv : 2*v ≤ (q+1)*q^(f-1) := by
      rcases dv with ⟨av,_,_⟩|⟨av,_,_⟩
      · rw [av]; exact Nat.mul_le_mul_right _ (by omega)
      · exact av.le
    have gap : 4*(u*v)+3 ≤ p^e*q^f := by
      have diff : (p-1)*(q+1)+3 ≤ p*q := by
        have h1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have h2 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
        have product : q+1 ≤ p*q := by nlinarith
        rw [Nat.sub_mul,one_mul,mul_add,mul_one]
        omega
      have hP : 0 < p^(e-1)*q^(f-1) := by positivity
      calc
        4*(u*v)+3 = (2*u)*(2*v)+3 := by ring
        _ ≤ (p-1)*p^(e-1)*((q+1)*q^(f-1))+3 := by
          rw [au];exact Nat.add_le_add_right (Nat.mul_le_mul_left _ cv) _
        _ ≤ ((p-1)*(q+1)+3)*(p^(e-1)*q^(f-1)) := by
          rw [add_mul _ 3]; apply Nat.add_le_add
          · exact le_of_eq (by ring)
          · omega
        _ ≤ (p*q)*(p^(e-1)*q^(f-1)) := Nat.mul_le_mul_right _ diff
        _ = p^e*q^f := by
          rw [mul_mul_mul_comm,← pow_succ',← pow_succ',Nat.sub_add_cancel ep,Nat.sub_add_cancel fp]
    exact short odd m hit period pos (by omega)
  rcases dv with ⟨av,iqv,sv⟩|⟨av,_,nv⟩
  · have g : 2 ∣ Nat.gcd (4*u) (2*v) := Nat.dvd_gcd ⟨2*u,by omega⟩ ⟨v,rfl⟩
    by_cases g2 : Nat.gcd (4*u) (2*v) = 2
    · have G : Nat.gcd (2*((p+1)*p^(e-1))) ((q-1)*q^(f-1))=2 := by
        rw [← au,← av,show 2*(2*u)=4*u by omega];exact g2
      have T : ((p+1)*p^(e-1)*((q-1)*q^(f-1)))%3=1 := by
        rw [← au,← av,show 2*u*(2*v)=4*(u*v) by ring];exact t
      obtain ⟨p3,q12,ev⟩ := narrow p q e f hp hq sp sq m T G
      have qf : 2 ≤ f := by obtain ⟨z,hz⟩ := ev; omega
      have bound : 5 < p^e := lt_of_lt_of_le (by omega : 5 < p) (Nat.le_self_pow (by omega) _)
      have nh : ¬ p^e ∣ 129 := by
        intro h
        have pd := (dvd_pow_self p ep.ne').trans h
        rw [show 129 = 3*43 by decide,hp.dvd_mul] at pd
        have p43 : p = 43 := by
          rcases pd with d|d
          · have := Nat.le_of_dvd (by decide) d;omega
          · exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp d
        subst p
        have e1 : e=1 := by
          by_contra h1
          have g := Nat.pow_le_pow_right (by decide : 0 < 43) (by omega : 2 ≤ e)
          have := Nat.le_of_dvd (by decide) h
          omega
        subst e
        rw [pow_one] at hit
        obtain ⟨d,d2⟩ := fortyTransfer hq pq qf iqv hit
        exact test43 q (forty hq pq q12 d) d2
      have tu : 2*u*(2*v)=4*(u*v) := by ring
      by_cases hi : 2*(2*u*(2*v)) < (2*(p^e*q^f)-4) + 3*(2*v)
      · exact dualCase bound cop odd (by omega) (by omega)
          (by rw [show 2*(2*u)=4*u by omega];exact g2)
          ⟨u,by omega⟩ (by omega) (by omega) (by omega) hi rfl nh nu sv hit
      · have pe : 2 ≤ e := by
          by_contra hn
          have he : e=1 := by omega
          have bq : q ≤ q^f := Nat.le_self_pow (by omega) _
          have bp : 0 < q^(f-1) := by positivity
          have bs : 31*q^(f-1) ≤ q^f := by
            calc
              _ ≤ q*q^(f-1) := Nat.mul_le_mul_right _ sq
              _ = q^f := by rw [←pow_succ',Nat.sub_add_cancel fp]
          have bvq := av
          rw [Nat.sub_mul,one_mul,←pow_succ',Nat.sub_add_cancel fp] at bvq
          rw [he, pow_one] at hi
          rw [he,Nat.sub_self,pow_zero,mul_one] at au
          have hh : 2*u*(2*v) ≤ (p+1)*q^f := Nat.mul_le_mul au.le (by omega)
          rw [add_mul,one_mul] at hh
          omega
        rw [au,av] at hi
        exact mixed p q e f hp hq sp sq pq ep fp ipu iqv G p3 q12 ev pe (le_of_not_gt hi) m root cp cq rp rq hit
    · have l := Nat.lcm_pos (by positivity : 0 < 4*u) (by positivity : 0 < 2*v)
      have lg := Nat.gcd_mul_lcm (4*u) (2*v)
      have gp := Nat.gcd_pos_of_pos_left (2*v) (by positivity : 0 < 4*u)
      have b := Nat.mul_le_mul_right (Nat.lcm (4*u) (2*v)) (by omega : 4 ≤ Nat.gcd (4*u) (2*v))
      rw [lg,show 4*u*(2*v)=2*(4*(u*v)) by ring] at b
      apply short odd m hit _ l (by omega)
      rw [per_coprime cop]
      exact Nat.lcm_dvd (pu.trans (Nat.dvd_lcm_left _ _)) (sv.trans (Nat.dvd_lcm_right _ _))
  · by_cases c : Nat.Coprime u v
    · obtain ⟨j,lo,hi,oj,hj⟩ := both _ _ _ _ hu hv c cop nu nv
      exact reflected odd lo hi small t oj period hj
    · have l := Nat.lcm_pos (by omega : 0 < u) (by omega : 0 < v)
      have lg := Nat.gcd_mul_lcm u v
      have gp := Nat.gcd_pos_of_pos_left v (by omega : 0 < u)
      change Nat.gcd u v ≠ 1 at c
      have b := Nat.mul_le_mul_right (Nat.lcm u v) (by omega : 2 ≤ Nat.gcd u v)
      rw [lg] at b
      apply short odd m hit _ (by positivity : 0 < 4*Nat.lcm u v) (by omega)
      rw [per_coprime cop]
      exact Nat.lcm_dvd (pu.trans (mul_dvd_mul_left _ (Nat.dvd_lcm_left _ _)))
        (pv.trans (mul_dvd_mul_left _ (Nat.dvd_lcm_right _ _)))
end OMA.R_oeis_a214788_R2_H1_R1
