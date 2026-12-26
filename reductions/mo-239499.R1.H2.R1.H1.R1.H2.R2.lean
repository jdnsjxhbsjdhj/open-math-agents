import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @kumagi
/-!
# An auxiliary quadratic exponent for MathOverflow 239499

Source: https://mathoverflow.net/questions/239499. Only the specified
semiprime step is treated. Write q = p + 4x and n = p + 2x - 2u.
Then up = (x-u)²+1 and uq = (x+u)²+1. The two local signs imply that
both primes divide 4^x+1 and also 4^(u²-u+1)+1. The latter restriction
eliminates the small parameters without an upper bound on p or q.
-/

namespace OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R2

def H1 : Prop := ∀ u x p q : ℕ, 10 ≤ u → u < x → u % 4 = 1 → x % 2 = 1 →
    let blocked := ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ)
    p.Prime → q.Prime → 100 < p → p % 4 = 1 → p ∉ blocked → q ∉ blocked →
    q = p + 4*x → u*p = (x-u)^2+1 → u*q = (x+u)^2+1 →
    p ∣ 4^x+1 → q ∣ 4^x+1 →
    p ∣ 4^(u^2-u+1)+1 → q ∣ 4^(u^2-u+1)+1 → False

def H2 : Prop := ∀ u x p q : ℕ, 10 ≤ u → u < x → u % 8 = 2 → x % 2 = 1 →
    let blocked := ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ)
    p.Prime → q.Prime → 100 < p → p % 4 = 1 → p ∉ blocked → q ∉ blocked →
    q = p + 4*x → u*p = (x-u)^2+1 → u*q = (x+u)^2+1 →
    p ∣ 4^x+1 → q ∣ 4^x+1 →
    p ∣ 4^(u^2-u+1)+1 → q ∣ 4^(u^2-u+1)+1 → False

theorem cast_dvd {p x : ℕ} : p ∣ 4^x+1 ↔ (4 : ZMod p)^x = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact eq_neg_iff_add_eq_zero.symm

theorem local_sign {r s x : ℕ} (pr : r.Prime) (big : 100 < r) (m : r % 4 = 1)
    (diff : s = r + 4*x ∨ r = s + 4*x) (pos : 0 < s) :
    ((2 : ZMod r) ^ ((s-1)/2) = if r % 8 = 1 then -1 else 1) ↔ r ∣ 4^x+1 := by
  let _ : Fact r.Prime := ⟨pr⟩
  have nz : (2 : ZMod r) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h))
    omega
  have flip : (if r % 8 = 1 then -1 else 1 : ZMod r) = -(2^(r/2)) := by
    split_ifs with h
    · rw [(ZMod.euler_criterion r nz).mp
        ((ZMod.exists_sq_eq_two_iff (by omega : r ≠ 2)).mpr (.inl h))]
    · rcases ZMod.pow_div_two_eq_neg_one_or_one r nz with e | e
      · have := (ZMod.exists_sq_eq_two_iff (by omega : r ≠ 2)).mp
          ((ZMod.euler_criterion r nz).mpr e)
        omega
      · rw [e, neg_neg]
  rw [flip, cast_dvd, show (4:ZMod r) = 2^2 by ring, ← pow_mul]
  rcases diff with eq | eq
  · rw [show (s-1)/2 = r/2 + 2*x by omega, pow_add]
    conv_lhs => rhs; rw [← mul_neg_one]
    exact mul_right_inj' (pow_ne_zero _ nz)
  · rw [show r/2 = (s-1)/2 + 2*x by omega, pow_add, ← neg_eq_iff_eq_neg,
      ← mul_neg_one, eq_comm]
    exact mul_right_inj' (pow_ne_zero _ nz)

theorem quadratic_exp {r x u : ℕ} (hr : r.Prime) (big : 100 < r)
    (odd : x % 2 = 1) (hx : r ∣ 4^x+1) (eq :
      (u^2-u+1) + x^2 = (r-1)*u + x*(2*u) ∨
      (u^2-u+1) + x^2 + x*(2*u) = (r-1)*u) : r ∣ 4^(u^2-u+1)+1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have nz : (4:ZMod r) ≠ 0 := by
    intro e
    have := Nat.le_of_dvd (by decide : 0 < 4)
      ((ZMod.natCast_eq_zero_iff 4 r).mp (by simpa using e))
    omega
  have s := cast_dvd.mp hx
  have ox : Odd x := Nat.odd_iff.mpr odd
  have a : (4:ZMod r)^(x^2) = -1 := by rw [pow_two,pow_mul,s,ox.neg_one_pow]
  have b : (4:ZMod r)^(x*(2*u)) = 1 := by rw [pow_mul,s,pow_mul,neg_one_sq,one_pow]
  have c : (4:ZMod r)^((r-1)*u) = 1 := by
    rw [pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  apply cast_dvd.mpr
  rcases eq with e | e
  · have h := congrArg (fun i => (4:ZMod r)^i) e
    simp only [pow_add,a,b,c,mul_neg_one,mul_one] at h
    rw [← pow_add] at h
    exact neg_eq_iff_eq_neg.mp h
  · rw [← e, pow_add, pow_add, a, b, mul_one, mul_neg_one] at c
    exact neg_eq_iff_eq_neg.mp c

theorem square_between (z b : ℕ) (lo : b^2 < z^2) (hi : z^2 < (b+1)^2) : False := by
  by_cases h : z ≤ b
  · exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left h 2)) lo
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left (by omega : b+1 ≤ z) 2)) hi

theorem exclude_five {p z : ℕ} (hp : p.Prime) (big : 100 < p)
    (h : p ∣ 4^21+1) (e : 5*p = z^2+1) : False := by
  rw [show (4:ℕ)^21+1 = 5*13*29*113*1429*14449 by norm_num] at h
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 29),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 113),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1429),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 14449)] at h
  have : p = 113 ∨ p = 1429 ∨ p = 14449 := by omega
  rcases this with rfl | rfl | rfl
  · exact square_between z 23 (by omega) (by omega)
  · exact square_between z 84 (by omega) (by omega)
  · exact square_between z 268 (by omega) (by omega)

theorem small {p u z : ℕ} (hp : p.Prime) (big : 100 < p)
    (h : p ∣ 4^(u^2-u+1)+1) (e : u*p = z^2+1)
    (m : u % 4 = 1 ∨ u % 8 = 2) : 10 ≤ u := by
  by_contra! lt
  have : u = 1 ∨ u = 2 ∨ u = 5 ∨ u = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · have := Nat.le_of_dvd (by positivity) h
    norm_num at this
    omega
  · have := Nat.le_of_dvd (by positivity) h
    norm_num at this
    omega
  · exact exclude_five hp big h e
  · have hz : (z^2+1)%3 = 0 := by rw [← e]; omega
    rw [Nat.add_mod, Nat.pow_mod z] at hz
    have r := Nat.mod_lt z (by decide : 0 < 3)
    interval_cases z%3 <;> norm_num at hz

theorem residues {p u z : ℕ} (hp : p % 4 = 1) (e : u*p = z^2+1) :
    u % 4 = 1 ∨ u % 8 = 2 := by
  have h := congrArg (· % 8) e
  simp only [Nat.mul_mod u p, Nat.add_mod (z^2) 1, Nat.pow_mod z] at h
  have r := Nat.mod_lt z (by decide : 0 < 8)
  have : p%8 = 1 ∨ p%8 = 5 := by omega
  rcases this with h8 | h8 <;> rw [h8] at h <;>
    interval_cases z%8 <;> norm_num at h <;> omega

theorem param {n p q : ℕ} (hn : n % 2 = 1) (hp : p % 4 = 1)
    (hq : q % 4 = 1) (gt : 100 < p) (lt : p < q) (e : 4+n^2 = p*q) :
    ∃ u x : ℕ, p+q = 2*n+4*u ∧ u < x ∧ x % 2 = 1 ∧ q = p+4*x ∧
      u*p = (x-u)^2+1 ∧ u*q = (x+u)^2+1 := by
  let x := (q-p)/4
  have eq : q = p+4*x := by unfold x; omega
  have odd : x % 2 = 1 := by
    have h8 : (p*q)%8 = 5 := by
      rw [← e, Nat.add_mod, Nat.pow_mod n]
      have a : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
      rcases a with a|a|a|a <;> norm_num [a]
    rw [Nat.mul_mod] at h8
    have pp : p%8 = 1 ∨ p%8 = 5 := by omega
    have qq : q%8 = 1 ∨ q%8 = 5 := by omega
    rcases pp with a|a <;> rcases qq with b|b <;> rw [a,b] at h8 <;> norm_num at h8 <;> omega
  have low : p < n := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2, Nat.mul_le_mul_left p (show p+4 ≤ q by omega)]
  have high : n < p+2*x := by
    by_contra! h
    rw [eq] at e
    nlinarith [Nat.pow_le_pow_left h 2]
  let u := (p+2*x-n)/2
  have mid : p + 2*x = n + 2*u := by unfold u; omega
  have ux : u < x := by omega
  have s : (p+2*x)^2 = n^2 + 4 + 4*x^2 := by rw [eq] at e; nlinarith
  have h : u*p+2*x*u = x^2+u^2+1 := by
    have b := congrArg (fun a => a^2) mid
    nlinarith [congrArg (fun a => a*u) mid]
  refine ⟨u,x,by omega,ux,odd,eq,?_,?_⟩
  · have b := congrArg (fun a => a^2) (Nat.sub_add_cancel ux.le)
    nlinarith [congrArg (fun a => a*u) (Nat.sub_add_cancel ux.le)]
  · rw [eq]
    nlinarith

/-- A passing pair has arithmetic mean at least n+20. -/
theorem separation {n p q : ℕ} (hn : n % 2 = 1) (hp : p.Prime) (hq : q.Prime)
    (mp : p % 4 = 1) (mq : q % 4 = 1) (lt : p < q) (gt : 100 < p)
    (eq : 4+n^2 = p*q)
    (a : (2 : ZMod p) ^ ((q-1)/2) = if p%8=1 then -1 else 1)
    (b : (2 : ZMod q) ^ ((p-1)/2) = if q%8=1 then -1 else 1) :
    2*n+40 ≤ p+q ∧ ∃ u x : ℕ, 10 ≤ u ∧ u < x ∧ (u%4=1 ∨ u%8=2) ∧ x%2=1 ∧
      q = p+4*x ∧ u*p = (x-u)^2+1 ∧ u*q = (x+u)^2+1 ∧ p ∣ 4^x+1 ∧ q ∣ 4^x+1 ∧
      p ∣ 4^(u^2-u+1)+1 ∧ q ∣ 4^(u^2-u+1)+1 := by
  obtain ⟨u,x,mid,ux,odd,diff,e,f⟩ := param hn mp mq gt lt eq
  have px := (local_sign hp gt mp (Or.inl diff) hq.pos).mp a
  have qx := (local_sign hq (by omega) mq (Or.inr diff) hp.pos).mp b
  have sq : u^2-u+u = u^2 := Nat.sub_add_cancel (by nlinarith)
  have l : (p-1)*u+u = p*u := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have r : (q-1)*u+u = q*u := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have py := quadratic_exp (u := u) hp gt odd px (Or.inl (by nlinarith [congrArg (fun a => a*u) diff]))
  have qy := quadratic_exp (u := u) hq (by omega) odd qx (Or.inr (by nlinarith))
  have m := residues mp e
  have bound := small hp gt py e m
  exact ⟨by omega,u,x,bound,ux,m,odd,diff,e,f,px,qx,py,qy⟩

theorem main : H1 → H2 → OMA.R_mo_239499_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n p q hn hp hq
  dsimp only
  intro mp mq bp bq lt gt eq a b
  obtain ⟨_,u,x,bound,ux,m,odd,diff,e,f,px,qx,py,qy⟩ :=
    separation hn hp hq mp mq lt gt eq a b
  rcases m with c|c
  · exact h1 u x p q bound ux c odd hp hq gt mp bp bq diff e f px qx py qy
  · exact h2 u x p q bound ux c odd hp hq gt mp bp bq diff e f px qx py qy

/-- The extra divisibilities and size restrictions lose no solutions.
The parameter equations recover the original odd argument. -/
theorem necessary (h : OMA.R_mo_239499_R1_H2_R1_H1_R1.H2) : H1 ∧ H2 := by
  have recover (u x p q : ℕ) (ux : u < x) (hp : p.Prime) (hq : q.Prime)
      (gt : 100 < p) (mp : p % 4 = 1) (diff : q = p+4*x)
      (e : u*p = (x-u)^2+1) (a : p ∣ 4^x+1) (b : q ∣ 4^x+1)
      (bp : p ∉ ([17,37,41,61,73,89,97,101,109,137,181,193] : List ℕ))
      (bq : q ∉ ([17,37,41,61,73,89,97,101,109,137,181,193] : List ℕ)) : False := by
    have mq : q%4 = 1 := by omega
    let n := p + 2*(x-u)
    have eq : 4+n^2 = p*q := by
      unfold n
      have l : q = p + 4*(x-u) + 4*u := by omega
      rw [l]
      nlinarith
    exact h n p q (by unfold n; omega) hp hq mp mq bp bq (by omega) gt eq
      ((local_sign hp gt mp (Or.inl diff) hq.pos).mpr a)
      ((local_sign hq (by omega) mq (Or.inr diff) hp.pos).mpr b)
  constructor <;> intro u x p q _ ux _ _ <;> dsimp only <;>
    intro hp hq gt mp bp bq diff e _ a b _ _ <;> exact recover u x p q ux hp hq gt mp diff e a b bp bq


end OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R2
