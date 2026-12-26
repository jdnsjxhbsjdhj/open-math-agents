import OMAReductions.R_oeis_a373443_R2_H2_R1

-- Reduction oeis-a373443.R2.H2.R1.H1.R1 of step oeis-a373443.R2.H2.R1.H1
-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/09d8956b6aa5bc64d8e8099e09bc51485993f8fa/reductions/oeis-a373443.R2.H2.R1.H2.R1.lean
-- Reuse the author's elementary hexagonal identities, congruence lemmas,
-- divisor interval extension and parts of the finite search from #366634.

/-!
# Practical plus hexagonal numbers and the squarefree part of 8n+1

Source: https://oeis.org/A373443
Somu and Tran's conjecture, stated by darealpandaboi. Following #362135
and #364121, see also ddanila's discriminant tests and Ali Romman's
practical multiplier argument.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons

The theorem all_exceptions applies without any branch hypotheses.
Write 8n+1 = r d². An exception must satisfy n < 4608 (2^26 r)^4.
In particular, the squarefree part of the discriminant has to grow
at least as a constant times the fourth root of n.

For a sharper criterion, take any odd prime q at which 8n+1 is a
square, possibly zero. Choose D a power of two so that R = qD is
on the scale of the fourth root of n. Put T = floor(sqrt(n/(2R²))).
The obstruction uses three consecutive even integers just below or
equal to sqrt(T+r). For one such z, the odd number M = z²−r avoids q.
The discriminant is a square modulo M, with root zd. In the range
of the estimate, M is positive and close enough to T for a divisor
cover at R, extended first by M and then by the remaining quotient,
to produce a practical plus hexagonal representation. A prime dividing
x²−r for an even x just above sqrt(r) gives the uniform consequence.

On this branch the quotient at k+4G is prime, and n is 2 modulo 3.
If the quotient at k−24G is composite then k ≥ 28G and three more
primes are forced. A kernel-checked finite search covers G from 64
through 256. Both discriminant cases remain open for G ≥ 512.
-/

namespace OMA.R_oeis_a373443_R2_H2_R1_H1_R1
open OMA.S_oeis_a373443

-- The quotient at k−24G is prime.
def H1 : Prop :=
  ∀ (G k p q r s t w : ℕ), (∃ e : ℕ, G = 2^e) → 512 ≤ G →
    24*G < k → k < 32*G → p.Prime → 64*G < p → 2*p < 4*k+32*G-1 →
    q.Prime → q+32*G+1=2*p+4*k →
    r.Prime → r+4*k+16*G=4*p+1 →
    w.Prime → w+12*k+72*G=8*p+3 →
    s+16*G+1=4*p+4*k → t+144*G+3=4*p+12*k →
    ((∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime)) →
    (60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime) →
    s.Prime →
    (∃ u : ℕ, u+4*k+8*G=8*p+1 ∧ u.Prime) →
    (let n := k*(2*k-1)+32*G*p
     n%3=2 ∧
     (∀ r d : ℕ, 8*n+1=r*d^2 →
      n < 4608*(67108864*r)^4 ∧
      ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → IsSquare (8*(n : ZMod ℓ)+1) →
        n < 4608*(131072*ℓ^2)^4 ∨ n < 4608*(131072*ℓ^2*r)^2) ∧
     ∀ ℓ D M : ℕ, (∃ e : ℕ, D=2^e) → ℓ.Prime → 2 < ℓ → ℓ ≤ D →
       Odd M → Nat.Coprime ℓ M → M ≤ 2*(ℓ*D) →
       2*(ℓ*D*M)^2 ≤ n → ℓ*n ≤ (2*ℓ+1)*(ℓ*D*M)^2 →
       IsSquare (8*(n : ZMod ℓ)+1) → ¬ IsSquare (8*(n : ZMod M)+1)) →
    t.Prime →
    (let n := k*(2*k-1)+32*G*p
     (8*n+1)%5=2 ∨ (8*n+1)%5=3) →
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)

-- The quotient at k−24G is five times a prime.
def H2 : Prop :=
  ∀ (G k p q r s t w : ℕ), (∃ e : ℕ, G = 2^e) → 512 ≤ G →
    24*G < k → k < 32*G → p.Prime → 64*G < p → 2*p < 4*k+32*G-1 →
    q.Prime → q+32*G+1=2*p+4*k →
    r.Prime → r+4*k+16*G=4*p+1 →
    w.Prime → w+12*k+72*G=8*p+3 →
    s+16*G+1=4*p+4*k → t+144*G+3=4*p+12*k →
    ((∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime)) →
    (60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime) →
    s.Prime →
    (∃ u : ℕ, u+4*k+8*G=8*p+1 ∧ u.Prime) →
    (let n := k*(2*k-1)+32*G*p
     n%3=2 ∧
     (∀ r d : ℕ, 8*n+1=r*d^2 →
      n < 4608*(67108864*r)^4 ∧
      ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → IsSquare (8*(n : ZMod ℓ)+1) →
        n < 4608*(131072*ℓ^2)^4 ∨ n < 4608*(131072*ℓ^2*r)^2) ∧
     ∀ ℓ D M : ℕ, (∃ e : ℕ, D=2^e) → ℓ.Prime → 2 < ℓ → ℓ ≤ D →
       Odd M → Nat.Coprime ℓ M → M ≤ 2*(ℓ*D) →
       2*(ℓ*D*M)^2 ≤ n → ℓ*n ≤ (2*ℓ+1)*(ℓ*D*M)^2 →
       IsSquare (8*(n : ZMod ℓ)+1) → ¬ IsSquare (8*(n : ZMod M)+1)) →
    (∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c) → 28*G ≤ k →
    (let n := k*(2*k-1)+32*G*p
     (8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0) →
    (∃ u : ℕ, 5*u+196*G+7=16*p+28*k ∧ u.Prime) →
    (∃ v : ℕ, 5*v+8*G+1=8*p+4*k ∧ v.Prime) →
    (∃ z : ℕ, 5*z+12*k+36*G=16*p+3 ∧ z.Prime) →
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)

namespace HexCover

open Finset OMA.R_oeis_a373443_R2 OMA.R_oeis_a373443_R2_H2_R1.Shift

lemma hex_poly (x : ℕ) : x*(2*x-1)+x=2*x^2 := by
  rcases x with _|x
  · rfl
  · have h : 2*x.succ-1=2*x+1 := by omega
    rw [h]
    ring

lemma hex_congr {x y m : ℕ} (h : x ≡ y [MOD m]) :
    x*(2*x-1) ≡ y*(2*y-1) [MOD m] := by
  apply Nat.ModEq.add_right_cancel h
  rw [hex_poly,hex_poly]
  exact (h.pow 2).mul_left 2

/-- A square discriminant gives a hexagonal residue at any odd modulus. -/
lemma odd_root (n M : ℕ) (mo : Odd M) (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ x : ℕ, x*(2*x-1) ≡ n [MOD M] := by
  let _ : NeZero M := ⟨mo.pos.ne'⟩
  obtain ⟨y,hy⟩ := sq
  have co := Nat.coprime_two_left.mpr mo
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using (ZMod.unitOfCoprime 2 co).isUnit
  have h4 : IsUnit (4 : ZMod M) := by
    rw [show (4 : ZMod M)=2^2 by norm_num]
    exact h2.pow 2
  have h8 : IsUnit (8 : ZMod M) := by
    rw [show (8 : ZMod M)=2^3 by norm_num]
    exact h2.pow 3
  obtain ⟨u,hu⟩ := h4
  let x := ((↑u⁻¹ : ZMod M)*(y+1)).val
  have hx : 4*(x : ZMod M)-1=y := by
    unfold x
    rw [ZMod.natCast_zmod_val,←hu,←mul_assoc,Units.mul_inv,one_mul,add_sub_cancel_right]
  have ex := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly x)
  push_cast at ex
  refine ⟨x,(ZMod.natCast_eq_natCast_iff _ _ M).mp (h8.mul_right_inj.mp ?_)⟩
  push_cast
  rw [←hx] at hy
  linear_combination 8*ex - hy

lemma combine {a b n : ℕ} (co : a.Coprime b)
    (ra : ∃ x : ℕ, x*(2*x-1) ≡ n [MOD a])
    (rb : ∃ y : ℕ, y*(2*y-1) ≡ n [MOD b]) :
    ∃ j : ℕ, j*(2*j-1) ≡ n [MOD a*b] := by
  obtain ⟨x,hx⟩ := ra
  obtain ⟨y,hy⟩ := rb
  obtain ⟨j,hj,hj'⟩ := Nat.chineseRemainder co x y
  exact ⟨j,(Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨(hex_congr hj).trans hx,(hex_congr hj').trans hy⟩⟩

/-- Quotient and remainder lift an arbitrary initial interval of divisor
sums, provided that it contains every possible remainder. -/
lemma lift_cover {D A t : ℕ} (pos : 0 < D) (ht : 0 < t) (le : t ≤ A)
    (cov : ∀ m : ℕ, m < A → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m)
    (j : ℕ) (hj : j < A*t) :
    ∃ s ⊆ (D*t).divisors, ∑ d ∈ s, d = j := by
  have lt := Nat.mod_lt j ht
  obtain ⟨r,hr,er⟩ := cov (j%t) (lt.trans_le le)
  obtain ⟨s,hs,es⟩ := cov (j/t) ((Nat.div_lt_iff_lt_mul ht).mpr hj)
  have dis : Disjoint r (s.image (fun x => t*x)) := by
    rw [disjoint_left]
    intro x hx hmem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hmem
    have h := single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    rw [er] at h
    exact lt.not_ge ((Nat.le_mul_of_pos_right t (Nat.pos_of_mem_divisors (hs hy))).trans h)
  obtain ⟨u,hu,eu⟩ := join_disjoint pos ht hr hs dis
  exact ⟨u,hu,eu.trans (by rw [er,es]; exact Nat.mod_add_div j t)⟩

theorem joint_root (n q D M : ℕ) (hd : ∃ e : ℕ, D=2^e)
    (qo : Odd q) (mo : Odd M) (co : Nat.Coprime q M)
    (sq : IsSquare (8*(n : ZMod q)+1)) (sm : IsSquare (8*(n : ZMod M)+1)) :
    ∃ j : ℕ, j < q*D*M ∧ j*(2*j-1) ≡ n [MOD q*D*M] := by
  obtain ⟨e,rfl⟩ := hd
  obtain ⟨k,_,hk⟩ := hex_root n e
  have rc := combine ((Nat.coprime_two_right.mpr qo).pow_right e)
    (odd_root n q qo sq) ⟨k,hk⟩
  have cp := co.mul_left ((Nat.coprime_two_left.mpr mo).pow_left e)
  obtain ⟨j,hj⟩ := combine cp rc (odd_root n M mo sm)
  have := mo.pos
  have := qo.pos
  exact ⟨j%(q*2^e*M),Nat.mod_lt _ (by positivity),
    (hex_congr (Nat.mod_modEq _ _)).trans hj⟩

theorem flexible (n q D M : ℕ) (hd : ∃ e : ℕ, D = 2^e) (pq : q.Prime)
    (oq : 2 < q) (hq : q ≤ D) (mo : Odd M) (co : Nat.Coprime q M)
    (um : M ≤ 2*(q*D)) (lo : 2*(q*D*M)^2 ≤ n)
    (hi : q*n ≤ (2*q+1)*(q*D*M)^2)
    (sq : IsSquare (8*(n : ZMod q)+1)) (sm : IsSquare (8*(n : ZMod M)+1)) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  obtain ⟨j,hj,he⟩ := joint_root n q D M hd (pq.odd_of_ne_two (by omega)) mo co sq sm
  have lt : j*(2*j-1) < n := calc
    _ ≤ j*(2*j) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*j^2 := by ring
    _ < 2*(q*D*M)^2 := by gcongr
    _ ≤ n := lo
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp he
  have pos : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have pR := Nat.mul_pos pq.pos (show 0 < D by omega)
  have pB := Nat.mul_pos pR mo.pos
  let A := (2*q+1)*D
  have low : 2*(q*D) ≤ A := by unfold A; nlinarith
  have ah : n ≤ (q*D*M)*(A*M) := by
    apply Nat.le_of_mul_le_mul_left _ pq.pos
    exact hi.trans (le_of_eq (by unfold A; ring))
  have bt : t ≤ A*M := Nat.le_of_mul_le_mul_left (by rw [←et]; omega) pB
  have cov (m : ℕ) (h : m < A) :
      ∃ s ⊆ (q*D).divisors, ∑ d ∈ s, d = m := by
    rw [mul_comm q D]
    apply prime_cover hd pq oq (by omega)
    unfold A at h
    rw [Nat.sub_mul, one_mul]
    apply Nat.le_sub_of_add_le
    linarith only [h,hq]
  have lim : q*D*M*t ≤ A*M*t :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨q*D*M*t,j,⟨Nat.mul_pos pB pos,?_⟩,by omega⟩
  exact fun i h => lift_cover pB pos bt (lift_cover pR mo.pos (um.trans low) cov) i (h.trans_le lim)

lemma close_upper {q R T M n : ℕ} (pq : q.Prime)
    (step : 8*q*(T+1-M) ≤ M) (_le : M ≤ T)
    (hn : n < 2*(R*(T+1))^2) : q*n ≤ (2*q+1)*(R*M)^2 := by
  have h : 8*q*(T+1) ≤ (8*q+1)*M := by
    have aux : 8*q*(T+1) ≤ M+8*q*M := by rw [← Nat.sub_le_iff_le_add,←Nat.mul_sub]; exact step
    linarith only [aux]
  have est : 2*q*(T+1)^2 ≤ (2*q+1)*M^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32*q by have := pq.pos; omega)
    have big : (8*q+1)^2 ≤ 32*q*(2*q+1) := by nlinarith [pq.two_le]
    calc
      _ = (8*q*(T+1))^2 := by ring
      _ ≤ ((8*q+1)*M)^2 := Nat.pow_le_pow_left h 2
      _ ≤ 32*q*((2*q+1)*M^2) := by rw [mul_pow,←mul_assoc]; exact Nat.mul_le_mul_right _ big
  exact (Nat.mul_le_mul_left q hn.le).trans (by
    rw [show q*(2*(R*(T+1))^2)=R^2*(2*q*(T+1)^2) by ring,
      show (2*q+1)*(R*M)^2=R^2*((2*q+1)*M^2) by ring]
    exact Nat.mul_le_mul_left _ est)

lemma q_scale {G q : ℕ} (hp : 0 < q) (hq : q^2 ≤ G) :
    ∃ D : ℕ, (∃ e : ℕ, D=2^e) ∧ 36*G ≤ (q*D)^2 ∧ (q*D)^2 ≤ 144*G := by
  have pos : 0 < q^2 := by positivity
  have ge : 1 ≤ 36*G/q^2 := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  obtain ⟨e,h,h'⟩ := exists_nat_pow_near ge (by decide : 1 < (4:ℕ))
  rw [Nat.le_div_iff_mul_le pos] at h
  rw [Nat.div_lt_iff_lt_mul pos] at h'
  refine ⟨2^(e+1),⟨_,rfl⟩,?_⟩
  rw [mul_pow,←pow_mul,Nat.mul_comm (e+1),pow_mul,show (2:ℕ)^2=4 by decide,
    mul_comm (q^2)]
  rw [pow_succ] at h' ⊢
  constructor
  · exact h'.le
  · linarith

lemma t_scale {n G R : ℕ} (hR : 0 < R) (l : 36*G ≤ R^2) (u : R^2 ≤ 144*G)
    (nl : 3200*G^2 ≤ n) (nu : n ≤ 4608*G^2) :
    ∃ T : ℕ, G ≤ T^2 ∧ T ≤ 2*R ∧ 2*(R*T)^2 ≤ n ∧ n < 2*(R*(T+1))^2 := by
  let T := Nat.sqrt (n/(2*R^2))
  have hr : 0 < 2*R^2 := by positivity
  have a : 2*(R*T)^2 ≤ n := by
    rw [show 2*(R*T)^2=T^2*(2*R^2) by ring]
    exact (Nat.le_div_iff_mul_le hr).mp (Nat.sqrt_le' _)
  have b : n < 2*(R*(T+1))^2 := by
    rw [show 2*(R*(T+1))^2=(T+1)^2*(2*R^2) by ring]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_sqrt' _)
  have g : 0 < G := by nlinarith
  refine ⟨T,?_,?_,a,b⟩
  · have h : 0 < T := by
      by_contra! h
      rw [show T=0 by omega,zero_add,mul_one] at b
      nlinarith
    by_contra! lt
    have h1 : (T+1)^2 ≤ 4*G := by nlinarith [Nat.pow_le_pow_left (show T+1 ≤ 2*T by omega) 2]
    have h2 := Nat.mul_le_mul u h1
    rw [mul_pow] at b
    nlinarith
  · have h := Nat.pow_le_pow_left l 2
    by_contra! lt
    have h' := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left lt hR) (by decide : (2:ℕ) ≠ 0)
    nlinarith

lemma enough {G q r T : ℕ} (big : (131072*q^2)^2 ≤ G)
    (br : 131072*q^2*r ≤ G) (lo : G ≤ T^2) :
    (256*q)^2*(T+r) ≤ T^2 := by
  have le := big.trans lo
  rw [pow_two, pow_two T] at le
  have cmp := Nat.mul_self_le_mul_self_iff.mp le
  have e := Nat.mul_le_mul_right T cmp
  linarith only [e,br,lo]

lemma square_lift {n r M d z : ℕ} (he : 8*n+1=r*d^2) (hz : z^2=r+M) :
    IsSquare (8*(n : ZMod M)+1) := by
  have a := congrArg (Nat.cast : ℕ → ZMod M) he
  have b := congrArg (Nat.cast : ℕ → ZMod M) hz
  push_cast at a b
  rw [ZMod.natCast_self, add_zero] at b
  exact ⟨(z : ZMod M)*d,by rw [a,←b]; ring⟩

/-- Choose an even square near T+r. Among three consecutive even arguments
the second difference of the squares is 8, so at least one works modulo q. -/
theorem near_root (q T r : ℕ) (pq : q.Prime) (oq : 2 < q) (ro : Odd r)
    (large : (256*q)^2 * (T+r) ≤ T^2) :
    ∃ M z : ℕ, Odd M ∧ q.Coprime M ∧ z^2 = r+M ∧ M ≤ T ∧ 8*q*(T+1-M) ≤ M := by
  let y := Nat.sqrt (T+r)
  have odd_r := Nat.odd_iff.mp ro
  have yp : 0 < y := Nat.sqrt_pos.mpr (by omega)
  have ys : y*y ≤ T+r := Nat.sqrt_le _
  have yl : T+r < (y+1)*(y+1) := Nat.lt_succ_sqrt _
  have big : 256*q*y ≤ T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, pow_two y]
    exact (Nat.mul_le_mul_left _ ys).trans large
  have yq : y ≤ q*y := by simpa using Nat.mul_le_mul_right y (show 1 ≤ q by omega)
  have yT : 256*y ≤ T := by nlinarith only [big, yq]
  have y4 : 4 ≤ y := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show y+1 ≤ 4 by omega)
    omega
  let a := 2*(y/2-2)
  have a4 : a+4 ≤ y := by unfold a; omega
  have a5 : y ≤ a+5 := by unfold a; omega
  have gap : T+r+1 ≤ a^2+24*y := by
    have bound := Nat.mul_self_le_mul_self (show y+1 ≤ a+6 by omega)
    nlinarith only [bound, yl, a4]
  have ra : r ≤ a^2 := by omega
  have pick : ∃ z : ℕ, a ≤ z ∧ z ≤ y ∧ z%2 = 0 ∧ ¬q ∣ z^2-r := by
    have ae : a%2 = 0 := by unfold a; omega
    by_cases ha : q ∣ a^2-r
    · by_cases hb : q ∣ (a+2)^2-r
      · refine ⟨a+4, by omega, a4, by omega, ?_⟩
        intro hc
        have rb : r ≤ (a+2)^2 := by nlinarith
        have rc : r ≤ (a+4)^2 := by nlinarith
        have e : ((a+4)^2-r)+(a^2-r) = 2*((a+2)^2-r)+2^3 := by
          have e' : (a+4)^2+a^2 = 2*(a+2)^2+2^3 := by ring
          omega
        have hh := dvd_add hc ha
        rw [e] at hh
        have h8 : q ∣ 2^3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hb 2)).mp hh
        exact (not_le.mpr oq) (Nat.le_of_dvd (by decide) (pq.dvd_of_dvd_pow h8))
      · exact ⟨a+2, by omega, by omega, by omega, hb⟩
    · exact ⟨a, le_rfl, by omega, ae, ha⟩
  obtain ⟨z, za, zy, ze, zn⟩ := pick
  have lo : a^2 ≤ z^2 := Nat.pow_le_pow_left za _
  have hi : z^2 ≤ T+r := by simpa only [pow_two] using (Nat.mul_self_le_mul_self zy).trans ys
  refine ⟨z^2-r, z, ?_, pq.coprime_iff_not_dvd.mpr zn, by omega, by omega, ?_⟩
  · have z2 : z^2%2 = 0 := by rw [pow_two, Nat.mul_mod, ze]
    exact Nat.odd_iff.mpr (by omega)
  · have g : T+1-(z^2-r) ≤ 24*y := by omega
    have g' := Nat.mul_le_mul_left (8*q) g
    have gt : T ≤ (z^2-r)+24*y := by omega
    nlinarith only [big, g', gt, yq]

/-- An odd prime factor of a nearby even square minus the squarefree
part supplies a square discriminant. Squarefreeness is not needed. -/
theorem small_anchor (n r d : ℕ) (he : 8*n+1 = r*d^2) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q^2 ≤ 512*r ∧ IsSquare (8*(n : ZMod q)+1) := by
  have odd : ¬2 ∣ r := by
    intro h
    have := h.trans (Nat.dvd_mul_right r (d^2))
    omega
  have hs : 0 < r.sqrt := Nat.sqrt_pos.mpr (by omega)
  let x := 2*((r.sqrt+3)/2)
  have lo : r.sqrt+2 ≤ x := by unfold x; omega
  have hi : x ≤ r.sqrt+3 := by unfold x; omega
  have lb : r+1 < x^2 := by
    have lt : r < (r.sqrt+1)^2 := Nat.lt_succ_sqrt' r
    nlinarith [Nat.pow_le_pow_left lo 2]
  have ub : x^2 ≤ r+15*r.sqrt := by
    nlinarith [Nat.pow_le_pow_left hi 2, Nat.sqrt_le' r]
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd (show x^2-r ≠ 1 by omega)
  refine ⟨q,hq,?_,?_,?_⟩
  · have two : 2 ∣ x^2 := by rw [pow_two]; exact (Nat.dvd_mul_right 2 _).trans (Nat.dvd_mul_right x x)
    have := hq.two_le
    by_contra! bad
    rw [show q=2 by omega] at dv
    omega
  · have := Nat.le_of_dvd (by omega) dv
    have le : q ≤ 15*r.sqrt := by omega
    nlinarith [Nat.pow_le_pow_left le 2, Nat.sqrt_le' r]
  · have hr : r ≡ x^2 [MOD q] := (Nat.modEq_iff_dvd' (by omega : r ≤ x^2)).mpr dv
    have hx := (ZMod.natCast_eq_natCast_iff r (x^2) q).mpr hr
    have hn := congrArg (Nat.cast : ℕ → ZMod q) he
    push_cast at hx hn
    refine ⟨(x : ZMod q)*d, ?_⟩
    rw [hn,hx]
    ring

theorem radical (n G q r d : ℕ) (nl : 3200*G^2 ≤ n) (nu : n ≤ 4608*G^2)
    (he : 8*n+1=r*d^2) (pq : q.Prime) (oq : 2 < q)
    (sq : IsSquare (8*(n : ZMod q)+1))
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    G < (131072*q^2)^2 ∨ G < 131072*q^2*r := by
  by_contra! big
  have gq : q^2 ≤ G := by
    have le : q^2 ≤ (q^2)^2 := by simpa using Nat.pow_le_pow_right (show 0 < q^2 by have := pq.pos; positivity) (show 1 ≤ 2 by decide)
    have h := Nat.pow_le_pow_left (show q^2 ≤ 131072*q^2 by omega) 2
    exact le.trans (h.trans big.1)
  have ro : Odd r := Odd.of_dvd_nat (show Odd (8*n+1) from ⟨4*n,by ring⟩) ⟨d^2,he⟩
  obtain ⟨D,hd,h1,h2⟩ := q_scale pq.pos gq
  have pos : 0 < q*D := by obtain ⟨e,rfl⟩ := hd; exact Nat.mul_pos pq.pos (by positivity)
  have ge : q ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ pq.pos
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [←pow_two,←pow_two,←pow_two]
    have h := Nat.pow_le_pow_left (show q^2 ≤ 131072*q^2 by omega) 2
    exact h.trans (big.1.trans (by omega))
  obtain ⟨T,g,t,l,u⟩ := t_scale pos h1 h2 nl nu
  obtain ⟨M,z,mo,co,hz,le,step⟩ := near_root q T r pq oq ro (enough big.1 big.2 g)
  apply fail
  apply flexible n q D M hd pq oq ge mo co (le.trans t)
    _ (close_upper pq step le u) sq (square_lift he hz)
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ le) 2)) l

theorem square_part (n G r d : ℕ) (nl : 3200*G^2 ≤ n) (nu : n ≤ 4608*G^2)
    (he : 8*n+1=r*d^2)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    G < (67108864*r)^2 := by
  obtain ⟨q,pq,oq,hq,sq⟩ := small_anchor n r d he
  have lim : 131072*q^2 ≤ 67108864*r := by omega
  rcases radical n G q r d nl nu he pq oq sq fail with h|h
  · exact h.trans_le (Nat.pow_le_pow_left lim 2)
  · rw [pow_two]
    exact h.trans_le (Nat.mul_le_mul lim (by omega))

lemma absolute_bound {n K : ℕ} (hk : 5 ≤ K)
    (f : ∀ G : ℕ, 3200*G^2 ≤ n → n ≤ 4608*G^2 → G < K) :
    n < 4608*K^2 := by
  by_contra! h
  let G := Nat.sqrt (n/3200)
  have h1 : G^2*3200 ≤ n :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 3200)).mp (Nat.sqrt_le' _)
  have h2 : n < (G+1)^2*3200 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 3200)).mp (Nat.lt_succ_sqrt' _)
  have hg : K ≤ G := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3200)).mpr
    rw [←pow_two,mul_comm]
    exact (Nat.mul_le_mul_right _ (by decide : 3200 ≤ 4608)).trans h
  have top : n ≤ 4608*G^2 := by
    have l : 5 ≤ G := hk.trans hg
    have lim : (5*(G+1))^2 ≤ (6*G)^2 := Nat.pow_le_pow_left (by omega) _
    linarith only [lim,h2]
  exact (f G (by omega) top).not_ge hg

/-- Applies to every exception, without any prime-pattern assumption.
One may choose r to be the squarefree part of 8n+1. -/
theorem all_exceptions (n : ℕ)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    ∀ r d : ℕ, 8*n+1=r*d^2 →
      n < 4608*(67108864*r)^4 ∧
      ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → IsSquare (8*(n : ZMod ℓ)+1) →
        n < 4608*(131072*ℓ^2)^4 ∨ n < 4608*(131072*ℓ^2*r)^2 := by
  intro r d he
  have pos : 0 < r := Nat.pos_of_mul_pos_right (by rw [←he]; omega : 0 < r*d^2)
  constructor
  · rw [show (67108864*r)^4=((67108864*r)^2)^2 by ring]
    apply absolute_bound
    · have : 3 ≤ 67108864*r := by omega
      exact le_trans (by decide : 5 ≤ 3^2) (Nat.pow_le_pow_left this 2)
    · exact fun G nl nu => square_part n G r d nl nu he fail
  · intro q pq oq sq
    let A := (131072*q^2)^2
    let B := 131072*q^2*r
    have le : 5 ≤ max A B := by
      have : 5 ≤ B := by
        have p := Nat.mul_pos (pow_pos pq.pos 2) pos
        unfold B
        rw [mul_assoc]
        omega
      exact this.trans (le_max_right _ _)
    have h := absolute_bound (n:=n) le (fun G nl nu => by
      rcases radical n G q r d nl nu he pq oq sq fail with h|h
      · exact h.trans_le (le_max_left _ _)
      · exact h.trans_le (le_max_right _ _))
    rcases le_total A B with c|c
    · rw [max_eq_right c] at h
      exact Or.inr h
    · rw [max_eq_left c] at h
      left
      rw [show (131072*q^2)^4=A^2 by unfold A; ring]
      exact h

theorem classify (G k p q r s t n : ℕ) (hg : ∃ e : ℕ, G = 2^e) (hG : 64 ≤ G)
    (hk : 24*G < k) (uk : k < 32*G) (pp : p.Prime) (lp : 64*G < p)
    (pq : q.Prime) (eq : q+32*G+1=2*p+4*k)
    (pr : r.Prime) (er : r+4*k+16*G=4*p+1)
    (es : s+16*G+1=4*p+4*k) (ps : s.Prime)
    (et : t+144*G+3=4*p+12*k) (en : n=k*(2*k-1)+32*G*p)
    (res : (8*n+1)%5=2 ∨ (8*n+1)%5=3 ∨ ((8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0)) :
    (t.Prime → (8*n+1)%5=2 ∨ (8*n+1)%5=3) ∧
    (5 ∣ t → (8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have chk : ∀ g a z : ZMod 5, g ≠ 0 → z ≠ 0 →
      2*z+4*a-32*g-1 ≠ 0 → 4*z+1-4*a-16*g ≠ 0 →
      4*z+4*a-16*g-1 ≠ 0 →
      let T := 4*z+12*a-144*g-3
      let D := (4*a-1)^2+256*g*z
      (D=0 → T=0) ∧ (T=0 → D=0 ∨ D=1 ∨ D=4) := by decide +kernel
  have ng : (G : ZMod 5) ≠ 0 := by
    obtain ⟨e,rfl⟩ := hg
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (by decide)
  have np (a : ℕ) (pa : a.Prime) (ha : 5 < a) : (a : ZMod 5) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff a 5).mp (not_multiple (by decide) pa ha)
  have cast {i j : ℕ} (h : i=j) : (i : ZMod 5)=j := congrArg (Nat.cast : ℕ → ZMod 5) h
  have cq := cast eq
  have cr := cast er
  have cs := cast es
  have ct := cast et
  have cn := cast en
  have hp := cast (hex_poly k)
  have nd : ((8*n+1 : ℕ) : ZMod 5) = (4*(k : ZMod 5)-1)^2+256*G*p := by
    push_cast at cn hp ⊢
    linear_combination 8*cn + 8*hp
  push_cast at cq cr cs ct
  have h := chk G k p ng (np p pp (by omega))
    (by rw [show 2*(p : ZMod 5)+4*k-32*G-1 = q by linear_combination -cq]; exact np q pq (by omega))
    (by rw [show 4*(p : ZMod 5)+1-4*k-16*G = r by linear_combination -cr]; exact np r pr (by omega))
    (by rw [show 4*(p : ZMod 5)+4*k-16*G-1 = s by linear_combination -cs]
        exact np s ps (by omega))
  dsimp only at h
  rw [←nd,show 4*(p : ZMod 5)+12*k-144*G-3 = t by linear_combination -ct] at h
  constructor
  · intro pt
    have ht := np t pt (by omega)
    have ne := mt h.1 ht
    rw [ZMod.natCast_eq_zero_iff] at ne
    omega
  · intro ht
    have z := h.2 ((ZMod.natCast_eq_zero_iff t 5).mpr ht)
    rcases z with h0|h1|h4
    · rw [ZMod.natCast_eq_zero_iff] at h0
      omega
    · have h1' := (ZMod.natCast_eq_natCast_iff (8*n+1) 1 5).mp (by simpa using h1)
      unfold Nat.ModEq at h1'
      omega
    · have h4' := (ZMod.natCast_eq_natCast_iff (8*n+1) 4 5).mp (by simpa using h4)
      unfold Nat.ModEq at h4'
      omega

theorem no_three (G k p r s n : ℕ) (hg : ∃ e : ℕ, G = 2^e) (hG : 64 ≤ G)
    (uk : k < 32*G) (pp : p.Prime) (lp : 64*G < p)
    (pr : r.Prime) (er : r+4*k+16*G=4*p+1)
    (es : s+16*G+1=4*p+4*k) (ps : s.Prime)
    (en : n=k*(2*k-1)+32*G*p) : n%3=2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have chk : ∀ g a z : ZMod 3, g ≠ 0 → z ≠ 0 →
      4*z+1-4*a-16*g ≠ 0 → 4*z+4*a-16*g-1 ≠ 0 →
      2*a^2-a+32*g*z=2 := by decide +kernel
  have ng : (G : ZMod 3) ≠ 0 := by
    obtain ⟨e,rfl⟩ := hg
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (by decide)
  have np (a : ℕ) (pa : a.Prime) (ha : 3 < a) : (a : ZMod 3) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff a 3).mp (not_multiple (by decide) pa ha)
  have cast {i j : ℕ} (h : i=j) : (i : ZMod 3)=j := congrArg (Nat.cast : ℕ → ZMod 3) h
  have cr := cast er
  have cs := cast es
  have cn := cast en
  have hp := cast (hex_poly k)
  push_cast at cr cs cn hp
  have h := chk G k p ng (np p pp (by omega))
    (by rw [show 4*(p : ZMod 3)+1-4*k-16*G = r by linear_combination -cr]; exact np r pr (by omega))
    (by rw [show 4*(p : ZMod 3)+4*k-16*G-1 = s by linear_combination -cs]; exact np s ps (by omega))
  have hh : (n : ZMod 3)=2 := by linear_combination cn + hp + h
  exact (ZMod.natCast_eq_natCast_iff n 2 3).mp (by simpa using hh)

/-- At k+4G the residue of n excludes a factor 3. The shifts k−16G
and k−24G exclude the factors 5 and 7 respectively. -/
theorem plus_four (G k p q t : ℕ) (hg : ∃ e : ℕ, G = 2^e) (hG : 64 ≤ G)
    (hk : 24*G < k) (uk : k < 32*G) (lp : 64*G < p) (up : 2*p < 4*k+32*G-1)
    (pq : q.Prime) (eq : q+32*G+1=2*p+4*k) (et : t+144*G+3=4*p+12*k)
    (ht : t.Prime ∨ ∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c)
    (res : (k*(2*k-1)+32*G*p)%3=2)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)) :
    ∃ u : ℕ, u+4*k+8*G=8*p+1 ∧ u.Prime := by
  let u := 8*p+1-(4*k+8*G)
  have eu : u+4*k+8*G=8*p+1 := by unfold u; omega
  have en : k*(2*k-1)+32*G*p=4*G*u+(k+4*G)*(2*(k+4*G)-1) := by
    rw [hex_add k (4*G) (by omega)]
    have e : 8*p = u + (4*k+2*(4*G)-1) := by omega
    linear_combination 4*G*e
  have bad : ¬IsPractical (4*G*u) := fun good => fail ⟨_,_,good,en⟩
  have u3 : ¬3 ∣ u := by
    rintro ⟨b,hb⟩
    obtain ⟨i,hi⟩ : ∃ i, k+4*G=i+1 := ⟨k+4*G-1,by omega⟩
    have sq : 8*(k*(2*k-1)+32*G*p)+1 = (4*i+3)^2 + 3*(32*G*b) := by
      rw [en,hi,hb,show 2*(i+1)-1=2*i+1 by omega]
      ring
    have sq3 : (4*i+3)^2 % 3 ≠ 2 := by
      rw [Nat.pow_mod]
      have lt := Nat.mod_lt (4*i+3) (by decide : 0 < 3)
      interval_cases (4*i+3)%3 <;> decide
    omega
  have q5 : ¬5 ∣ q := not_multiple (by decide) pq (by omega)
  have t7 : ¬7 ∣ t := by
    rcases ht with prime | ⟨c,pc,ec,lc⟩
    · exact not_multiple (by decide) prime (by omega)
    have := not_multiple (by decide : Nat.Prime 7) pc (by omega)
    omega
  have large (a : ℕ) (pa : a.Prime) (au : a ∣ u) : 11 ≤ a := by
    by_contra! small
    have primes : ∀ i : Fin 11, i.val.Prime →
        i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by decide
    rcases primes ⟨a,small⟩ pa with h|h|h|h <;> change a = _ at h <;> subst a <;> omega
  have hd : ∃ e : ℕ, 4*G = 2^e := by
    obtain ⟨e,rfl⟩ := hg
    exact ⟨e+2,by rw [pow_add]; ring⟩
  have hi : u ≤ 2*(4*G)*11^2 := by omega
  have sq : u ≤ (2*(4*G))^2 :=
    hi.trans (by rw [pow_two (2*(4*G))]; exact Nat.mul_le_mul_left _ (by omega))
  exact ⟨u,eu,(rough hd (by omega) sq hi large bad).2⟩

/-- At scale 10G the odd quotient is prime in the residue-2 case.
Indeed 3 cannot divide the quotient, since 8n+1 is not a square modulo 3.
Any composite quotient has least factor at least 5, enough for the
divisor-cover argument of Shift.rough. -/
lemma prime_at_five_shift {G n j a : ℕ} (hg : ∃ e : ℕ, G = 2^e) (h : 64 ≤ G)
    (hj : 0 < j) (eq : n = 10*G*a+j*(2*j-1)) (res : n%3=2)
    (odd : a%2=1) (hi : a ≤ 500*G)
    (fail : ¬∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1)) : a.Prime := by
  have n3 : ¬3 ∣ a := by
    rintro ⟨t,rfl⟩
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    have sq : 8*n+1 = (4*i+3)^2 + 3*(80*G*t) := by
      rw [eq, show 2*(i+1)-1=2*i+1 by omega]
      ring
    have sq3 : (4*i+3)^2 % 3 ≠ 2 := by
      rw [Nat.pow_mod]
      have lt := Nat.mod_lt (4*i+3) (by decide : 0 < 3)
      interval_cases (4*i+3)%3 <;> decide
    omega
  have cov : ∀ m : ℕ, m < 2*(10*G) →
      ∃ s ⊆ (10*G).divisors, ∑ d ∈ s, d = m := by
    obtain ⟨e,he⟩ := hg
    have ht : 2*G=2^(e+1) := by rw [he,pow_succ]; ring
    rw [show 10*G=2*G*5 by ring]
    apply extend_cover (by decide) (by omega)
    rw [ht]
    exact binary_cover _
  have bad : ¬IsPractical (10*G*a) := fun good => fail ⟨_,j,good,eq⟩
  have big : 2*(10*G) < a := by
    by_contra! small
    exact bad ⟨Nat.mul_pos (by omega) (by omega),
      fun m hm => extend_cover (by omega) small cov m (by omega)⟩
  by_contra np
  let p := a.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have sq : p^2 ≤ a := Nat.minFac_sq_le_self (by omega) np
  have small : p ≤ 2*(10*G) := by nlinarith
  obtain ⟨b,hb⟩ := Nat.minFac_dvd a
  change a = p*b at hb
  have large : 5 ≤ p := by
    have lo := pp.two_le
    by_contra! tiny
    interval_cases p <;> omega
  have bp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ (show 0 < a by omega) : 0 < p*b)
  have bound : b ≤ 2*(10*G*p) := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    rw [← hb, show p*(2*(10*G*p))=20*G*p^2 by ring]
    exact hi.trans (by nlinarith [Nat.mul_le_mul_left (20*G) (show 25 ≤ p^2 by nlinarith)])
  rw [hb,← mul_assoc] at bad
  exact bad ⟨by positivity, fun m hm =>
    extend_cover bp bound (extend_cover pp.pos small cov) m (by omega)⟩

/-- If 5 divides t, the three shifts −14G, −4G and +6G have prime
quotients at scales 10G, 20G and 10G respectively. -/
theorem five_primes (G k p t : ℕ) (hg : ∃ e : ℕ, G = 2^e) (hG : 64 ≤ G)
    (hk : 24*G < k) (uk : k < 32*G) (lp : 64*G < p) (up : 2*p < 4*k+32*G-1)
    (et : t+144*G+3=4*p+12*k) (ht : 5 ∣ t)
    (res : (k*(2*k-1)+32*G*p)%3=2)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)) :
    (∃ u : ℕ, 5*u+196*G+7=16*p+28*k ∧ u.Prime) ∧
    (∃ v : ℕ, 5*v+8*G+1=8*p+4*k ∧ v.Prime) ∧
    (∃ w : ℕ, 5*w+12*k+36*G=16*p+3 ∧ w.Prime) := by
  refine ⟨?_,?_,?_⟩
  · let u := (16*p+28*k-(196*G+7))/5
    have eu : 5*u+196*G+7=16*p+28*k := by unfold u; omega
    refine ⟨u,eu,prime_at_five_shift hg hG (j:=k-14*G) (by omega) ?_ res
      (by omega) (by omega) fail⟩
    have e := hex_add (k-14*G) (14*G) (by omega)
    rw [show k-14*G+14*G=k by omega] at e
    rw [e]
    have aux : 16*p+7*(4*(k-14*G)+2*(14*G)-1)=5*u := by omega
    linear_combination 2*G*aux
  · let v := (8*p+4*k-(8*G+1))/5
    have ev : 5*v+8*G+1=8*p+4*k := by unfold v; omega
    have hg' : ∃ e : ℕ, 2*G=2^e := by
      obtain ⟨e,he⟩ := hg
      exact ⟨e+1,by rw [pow_succ,he]; ring⟩
    refine ⟨v,ev,prime_at_five_shift hg' (by omega) (j:=k-4*G) (by omega) ?_ res
      (by omega) (by omega) fail⟩
    have e := hex_add (k-4*G) (4*G) (by omega)
    rw [show k-4*G+4*G=k by omega] at e
    rw [e]
    have aux : 8*p+(4*(k-4*G)+2*(4*G)-1)=5*v := by omega
    linear_combination 4*G*aux
  · let w := (16*p+3-(12*k+36*G))/5
    have ew : 5*w+12*k+36*G=16*p+3 := by unfold w; omega
    refine ⟨w,ew,prime_at_five_shift hg hG (j:=k+6*G) (by omega) ?_ res
      (by omega) (by omega) fail⟩
    rw [hex_add k (6*G) (by omega)]
    have aux : 16*p=5*w+3*(4*k+2*(6*G)-1) := by omega
    linear_combination 2*G*aux

end HexCover

namespace QFinite
open OMA.R_oeis_a373443_R2 OMA.S_oeis_a373443

private lemma pass {x : ℕ} (h : x.Prime) (l : 509 < x) :
    x.Coprime (Nat.factorial 509) := by
  exact h.coprime_iff_not_dvd.mpr (by
    intro hd
    have := (h.dvd_factorial).mp hd
    omega)

-- Set a bit for each candidate that survives division by the small primes.
private lemma maskbit {f : ℕ → ℕ} {n i : ℕ} (hi : i < n)
    (h : Nat.gcd (f i) (Nat.factorial 509) = 1) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun a mask =>
      if Nat.gcd (f a) (Nat.factorial 509) = 1 then mask ||| 2^a else mask) n).testBit i
      = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only
    rcases eq_or_lt_of_le (show i ≤ n by omega) with rfl | lt
    · simp [h]
    · split
      · simp [ih lt]
      · exact ih lt

-- Remove the highest set bit at each step. Any nonempty remainder after
-- the specified number of steps causes the finite check to fail.
private lemma every_bit {check : ℕ → Bool} {n mask j : ℕ}
    (ok : Nat.rec (motive := fun _ => ℕ → Bool) (fun m => m == 0)
      (fun _ tail m => if m = 0 then true else check m.log2 && tail (m % 2^m.log2))
      n mask = true) (bit : mask.testBit j = true) : check j = true := by
  induction n generalizing mask with
  | zero =>
    have z : mask = 0 := by simpa using ok
    simp [z] at bit
  | succ n ih =>
    have nz : mask ≠ 0 := by intro h; simp [h] at bit
    simp only [if_neg nz, Bool.and_eq_true] at ok
    rcases lt_trichotomy j mask.log2 with lt | eq | gt
    · exact ih ok.2 (by simp [Nat.testBit_mod_two_pow, lt, bit])
    · exact eq.symm ▸ ok.1
    · rw [Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp gt)] at bit
      contradiction



-- Verify a bounded universal statement with primitive recursion, so each
-- candidate index is a numeral during kernel reduction.
private lemma all_i {P : ℕ → Prop} [DecidablePred P] {n : ℕ}
    (h : Nat.rec (motive := fun _ => Bool) true
      (fun a ok => ok && decide (P a)) n = true) : ∀ i, i < n → P i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    rcases eq_or_lt_of_le (show i ≤ n by omega) with rfl|lt
    · exact h.2
    · exact ih h.1 i lt
/-- Use p = 80G−1−2i and k = 32G−1−j. The strict upper bound on p gives
j < i. Now q, r, s, u are affine in i+j, 2i−j, 2i+j, 4i−j respectively.
Intersect four shifted masks to select the j values worth testing for each i.
The remaining prime tests precede the practical number certificate. -/
private lemma sweep {G k p q r s t w : ℕ}
    (lg : 64 ≤ G)
    (_hk : 24*G < k) (uk : k < 32*G)
    (hp : p.Prime) (lp : 64*G < p) (up : 2*p < 4*k+32*G-1)
    (hq : q.Prime) (eq : q+32*G+1=2*p+4*k)
    (hr : r.Prime) (er : r+4*k+16*G=4*p+1)
    (hw : w.Prime) (ew : w+12*k+72*G=8*p+3)
    (es : s+16*G+1=4*p+4*k) (et : t+144*G+3=4*p+12*k)
    (ht : t.Prime ∨ ∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c)
    (hv : (∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime))
    (hz : 60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime)
    (hs : s.Prime)
    (plus_four : ∃ u : ℕ, u+4*k+8*G=8*p+1 ∧ u.Prime)
    (cert : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ)
    (N : ℕ) (eN : N = 8*G)
    (checked :
    let sieve := fun (m : ℕ) (f : ℕ → ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun a mask =>
        if Nat.gcd (f a) (Nat.factorial 509) = 1 then mask ||| 2^a else mask) m
    let Q := sieve (2*N) (fun a => 256*G-7-4*a)
    let R := sieve (2*N) (fun a => 176*G+1-4*(2*N-1-a))
    let S := sieve (3*N) (fun a => 432*G-9-4*a)
    let U := sieve (4*N) (fun a => 504*G-3-4*(4*N-1-a))
    ∀ i : ℕ, i < N → let p := 80*G-1-2*i
    Nat.gcd p (Nat.factorial 509) = 1 →
    let mask := ((Q >>> i) &&& (R >>> (2*N-1-2*i)) &&&
      (S >>> (2*i)) &&& (U >>> (4*N-1-4*i))) % (2^i)
    let check := fun j : ℕ => let k := 32*G-1-j
      decide (
        Nat.gcd (8*p+3-(12*k+72*G)) (Nat.factorial 509) = 1 →
        (let t := 4*p+12*k-(144*G+3)
         Nat.gcd t (Nat.factorial 509) = 1 ∨
           (t%5 = 0 ∧ Nat.gcd (t/5) (Nat.factorial 509) = 1)) →
        (let v := 16*p+7-(28*k+196*G)
         (4*G < v ∧ (509 < v → Nat.gcd v (Nat.factorial 509) = 1)) ∨
           (v = 0 ∧ 28*G ≤ k ∧ Nat.gcd (8*p+28*k-(392*G+7)) (Nat.factorial 509) = 1)) →
        (let z := 32*p+15-(60*k+450*G)
         0 < z → 2*G < z ∧ (509 < z → Nat.gcd z (Nat.factorial 509) = 1)) →
        let (b,e,a,c) := cert p k
        0 < a ∧ a ≤ 2*2^e ∧ 0 < c ∧ c ≤ 2*(2^e*a) ∧
          k*(2*k-1)+32*G*p = 2^e*a*c + b*(2*b-1))
    Nat.rec (motive := fun _ => ℕ → Bool) (fun m => m == 0)
      (fun _ tail m => if m = 0 then true else check m.log2 && tail (m % 2^m.log2))
      64 mask = true) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1) := by
  obtain ⟨u,eu,hu⟩ := plus_four
  have p2 : p%2 ≠ 0 := fun h =>
    (show 2 ≠ p by clear * - lg lp; omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.dvd_of_mod_eq_zero h))
  let i := (80*G-1-p)/2
  let j := 32*G-1-k
  have pi : 80*G-1 = p+2*i := by clear * - p2 up uk i; dsimp [i]; omega
  have kj : 32*G-1 = k+j := by clear * - uk j; dsimp [j]; omega
  clear_value i j
  clear p2
  have iN : i < N := by clear * - eN pi lp; omega
  have ji : j < i := by clear * - pi kj up; omega
  have eQ : 256*G-7-4*(i+j) = q := by clear * - pi kj eq; omega
  have eR : 176*G+1-4*(2*N-1-(2*N-1-2*i+j)) = r := by clear * - pi kj er iN ji; omega
  have eS : 432*G-9-4*(2*i+j) = s := by clear * - pi kj es; omega
  have Q := maskbit (f := fun a => 256*G-7-4*a) (show i+j < 2*N by clear * - iN ji; omega)
    (by rw [eQ]; exact pass hq (by clear * - lg eq lp; omega))
  have R := maskbit (f := fun a => 176*G+1-4*(2*N-1-a))
    (show 2*N-1-2*i+j < 2*N by clear * - iN ji; omega)
    (by rw [eR]; exact pass hr (by clear * - lg er lp uk; omega))
  have S := maskbit (f := fun a => 432*G-9-4*a) (show 2*i+j < 3*N by clear * - iN ji; omega)
    (by rw [eS]; exact pass hs (by clear * - lg es lp; omega))
  have eU : 504*G-3-4*(4*N-1-(4*N-1-4*i+j)) = u := by clear * - pi kj eu iN ji; omega
  have U := maskbit (f := fun a => 504*G-3-4*(4*N-1-a))
    (show 4*N-1-4*i+j < 4*N by clear * - iN ji; omega)
    (by rw [eU]; exact pass hu (by clear * - lg eu lp uk; omega))
  have hh := checked i iN
  dsimp only at hh
  rw [show 80*G-1-2*i = p by clear * - pi; omega] at hh
  have ok := every_bit (n := 64) (j := j) (check := fun j : ℕ => let k := 32*G-1-j
      decide (
        Nat.gcd (8*p+3-(12*k+72*G)) (Nat.factorial 509) = 1 →
        (let t := 4*p+12*k-(144*G+3)
         Nat.gcd t (Nat.factorial 509) = 1 ∨
           (t%5 = 0 ∧ Nat.gcd (t/5) (Nat.factorial 509) = 1)) →
        (let v := 16*p+7-(28*k+196*G)
         (4*G < v ∧ (509 < v → Nat.gcd v (Nat.factorial 509) = 1)) ∨
           (v = 0 ∧ 28*G ≤ k ∧ Nat.gcd (8*p+28*k-(392*G+7)) (Nat.factorial 509) = 1)) →
        (let z := 32*p+15-(60*k+450*G)
         0 < z → 2*G < z ∧ (509 < z → Nat.gcd z (Nat.factorial 509) = 1)) →
        let (b,e,a,c) := cert p k
        0 < a ∧ a ≤ 2*2^e ∧ 0 < c ∧ c ≤ 2*(2^e*a) ∧
          k*(2*k-1)+32*G*p = 2^e*a*c + b*(2*b-1)))
      (hh (pass hp (by clear * - lg lp; omega))) (by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight,
      Q, R, S, U, decide_eq_true ji, Bool.and_self])
  try dsimp only at ok
  rw [show 32*G-1-j = k by clear * - kj; omega] at ok
  have check := of_decide_eq_true ok
  rw [show 8*p+3-(12*k+72*G) = w by clear * - ew; omega,
    show 4*p+12*k-(144*G+3) = t by clear * - et; omega] at check
  have ta : Nat.gcd t (Nat.factorial 509) = 1 ∨
      (t%5 = 0 ∧ Nat.gcd (t/5) (Nat.factorial 509) = 1) := by
    rcases ht with h|⟨c,hc,ec,lc⟩
    · exact Or.inl (pass h (by clear * - lg et lp; omega))
    · right
      refine ⟨by clear * - ec; omega, ?_⟩
      rw [show t/5=c by clear * - ec; omega]
      exact pass hc (by clear * - lg lc; omega)
  have hcert := check (pass hw (by clear * - lg ew lp uk; omega)) ta (by
    rcases hv with ⟨v,ev,lv,pv⟩|⟨le,lk,y,ey,py⟩
    · left
      rw [show 16*p+7-(28*k+196*G) = v by clear * - ev; omega]
      exact ⟨lv,pass pv⟩
    · right
      refine ⟨by clear * - le; omega, lk, ?_⟩
      rw [show 8*p+28*k-(392*G+7) = y by clear * - ey; omega]
      exact pass py (by clear * - lg lp ey; omega)) (by
    intro pos
    obtain ⟨z,ez,lz,pz⟩ := hz (by clear * - pos; omega)
    rw [show 32*p+15-(60*k+450*G) = z by clear * - ez; omega]
    exact ⟨lz,pass pz⟩)
  obtain ⟨z,e,a,c,h⟩ : ∃ z e a c, cert p k = (z,e,a,c) := by
    obtain ⟨z,e,a,c⟩ := cert p k
    exact ⟨z,e,a,c,rfl⟩
  rw [h] at hcert
  try dsimp only at hcert
  obtain ⟨ha,hA,hc,hC,he⟩ := hcert
  refine ⟨2^e*a*c, z, ⟨by positivity, ?_⟩, he⟩
  intro m hm
  exact extend_cover hc hC (extend_cover ha hA (binary_cover e)) m (by clear * - hm; omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem small {G k p q r s t w : ℕ}
    (lg : 64 ≤ G) (small : G = 64 ∨ G = 128 ∨ G = 256)
    (hk : 24*G < k) (uk : k < 32*G)
    (hp : p.Prime) (lp : 64*G < p) (up : 2*p < 4*k+32*G-1)
    (hq : q.Prime) (eq : q+32*G+1=2*p+4*k)
    (hr : r.Prime) (er : r+4*k+16*G=4*p+1)
    (hw : w.Prime) (ew : w+12*k+72*G=8*p+3)
    (es : s+16*G+1=4*p+4*k) (et : t+144*G+3=4*p+12*k)
    (ht : t.Prime ∨ ∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c)
    (hv : (∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime))
    (hz : 60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime)
    (hs : s.Prime)
    (plus_four : ∃ u : ℕ, u+4*k+8*G=8*p+1 ∧ u.Prime) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1) := by
  -- Rows are (p,k,z,e,a,c), bucketed by k for a short linear search.
  -- A missing entry returns a = 0 and cannot pass the positivity test.
  refine sweep lg hk uk hp lp up hq eq hr er hw ew es et ht hv hz hs plus_four (fun p k =>
    let rows : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :=
    [[(4421,1960,40,7,37,3533), (8867,4008,424,9,689,193), (8537,4008,40,7,127,4127),
      (8447,3360,416,7,113,3929), (8377,4000,160,8,463,559), (8377,3376,48,8,67,3329),
      (8329,3400,72,8,107,2089), (19471,8160,96,7,101,22637), (19421,8080,400,9,163,3467),
      (18133,7856,48,7,113,18803), (17971,7368,200,10,629,397), (17959,7512,600,8,47,21547),
      (17923,7872,704,10,2011,131), (17747,7960,280,9,971,547), (17599,7592,424,10,503,503),
      (17203,6992,208,7,149,12511), (16963,6552,920,9,23,18947), (16607,7744,64,9,31,16127),
      (16573,6656,128,7,179,9791), (16561,7688,8,9,109,4549), (16547,6640,240,8,67,13037)],
     [(4357,1817,473,6,89,2647), (4139,1945,25,7,149,841), (4099,1673,265,7,241,449),
      (9437,3833,313,6,103,10291), (9323,4041,73,7,197,2809), (8849,3825,497,8,181,1403),
      (8807,3641,57,9,451,271), (18251,8113,177,8,149,7369), (18097,7769,89,9,307,1711),
      (17713,7601,433,10,989,257), (17581,8025,217,7,157,13571), (17581,7433,137,7,149,13343),
      (17401,7905,1377,7,97,21241), (17137,7209,41,10,13,18353), (16729,7137,225,8,163,5723),
      (16487,7753,969,7,113,17519), (16487,7633,209,8,461,2131), (16451,7105,65,7,167,11027)],
     [(4507,1962,42,7,109,1213), (4339,2010,26,6,127,2087), (4327,1922,2,7,23,5519),
      (4261,1770,298,6,59,3923), (4211,1666,194,6,109,2021), (4201,1890,98,8,23,2671),
      (9161,3882,42,8,47,5623), (9041,3602,658,7,139,3491), (8419,3538,82,7,59,7879),
      (8387,3650,66,9,383,311), (8297,3266,450,8,191,1123), (8243,3626,42,9,53,2213),
      (19301,7930,122,7,127,17461), (19069,7802,122,9,79,6871), (18919,8066,130,8,139,8011),
      (18913,8106,170,8,67,16691), (18661,8138,202,8,509,2189), (18583,7946,266,9,169,3217),
      (17971,6938,154,7,199,9557), (17497,7514,346,10,1073,233), (17483,7594,170,8,179,5641),
      (17341,8130,578,7,233,9173), (17341,7130,218,8,289,3293), (17209,8042,106,8,401,2633),
      (17167,7074,162,8,53,17737), (17033,8074,394,9,271,1943), (16883,7522,610,8,487,2011),
      (16703,7426,258,10,29,8317), (16673,8122,698,8,59,17713), (16649,8146,210,8,151,6959),
      (16603,6962,1330,9,167,2683), (16519,8138,202,8,479,2183), (16519,7946,266,9,739,691),
      (16477,7274,106,10,23,10223)],
     [(4651,1971,51,7,131,1031), (9533,3947,107,8,239,1147), (9001,3499,43,7,109,4397),
      (8431,3547,91,7,127,3671), (8297,3875,1059,8,101,2389), (19429,7971,35,8,61,18329),
      (19231,7715,547,10,1489,181), (18181,8163,99,7,251,8783), (17827,8003,67,8,313,3421),
      (17659,7731,51,9,347,1487), (17117,6619,219,8,79,11261), (17053,6699,43,9,137,3271),
      (17011,7515,347,10,1879,131), (16453,7139,99,7,251,7367)],
     [(4967,1972,116,6,107,2617), (4951,1980,188,8,13,5381), (4201,1796,4,8,463,127),
      (9227,4028,188,8,67,4091), (8627,3908,196,7,59,8713), (8597,3900,188,7,59,8681),
      (8537,3756,172,9,61,2021), (8263,4012,812,7,71,7121), (18859,7812,132,9,509,1061),
      (18539,8188,124,7,191,11695), (18269,7732,564,10,73,3593), (18049,7356,188,10,89,2809),
      (18013,7476,52,8,211,4801), (17939,7996,60,8,257,4177), (17783,7636,84,7,179,11447),
      (17539,7236,68,10,11,22051), (17341,7260,92,10,1447,167), (17299,6812,156,9,29,15791),
      (17191,7980,300,9,61,8581), (17107,7788,108,9,281,1817), (17107,7644,476,10,17,14737),
      (16811,6628,612,7,247,7111), (16547,7420,252,10,691,347), (16453,7884,204,9,61,8293)],
     [(4621,2045,189,6,113,2455), (4349,1693,413,8,11,5077), (4111,1781,117,7,43,2677),
      (9227,4085,245,8,97,2861), (9059,3933,349,9,17,7789), (8999,3965,125,8,281,949),
      (8221,3277,461,8,181,1181), (19379,8077,141,8,131,8623), (18199,8061,765,7,113,19211),
      (18043,7757,77,9,241,2173), (17839,7541,117,8,67,15149), (17383,7589,1189,8,47,21173),
      (17359,7133,221,8,73,13049), (17167,8189,253,8,89,12053), (16993,6597,69,7,113,15641),
      (16633,6717,317,8,167,5293)],
     [(4261,1710,110,6,59,3853), (4259,1750,86,7,109,1063), (4111,1566,158,7,97,1069),
      (10069,4054,726,8,137,2083), (9157,4078,238,8,299,923), (9049,4078,238,8,41,6689),
      (8573,3486,158,8,43,5393), (8501,3246,110,6,97,8999), (8429,3974,1158,8,109,2273),
      (8311,3574,182,6,103,9029), (8221,3454,254,7,43,10429), (19249,7982,46,8,137,8129),
      (18503,7822,14,7,151,14173), (18493,7662,1774,8,107,9587), (17579,7606,438,10,1613,157),
      (17497,7710,798,8,149,6841), (17443,6806,150,9,23,19997), (17401,7350,182,10,701,349),
      (17377,8094,286,7,167,12781), (17359,7718,38,9,211,2419), (17257,7718,38,9,251,2027),
      (17203,6926,14,8,107,8647), (17041,7158,758,8,233,4039), (16921,7790,110,9,71,7151),
      (16843,6374,358,7,83,20611), (16561,7910,230,9,227,2243)],
     [(4583,1783,375,7,199,607), (8681,4031,447,9,577,229), (8291,3519,63,7,97,4729),
      (18077,7279,111,10,691,359), (17789,7447,23,8,503,1993), (17657,8143,207,8,281,3853),
      (17137,6839,183,9,691,661), (16747,7599,431,10,1723,143), (16573,7607,183,8,167,5881),
      (16561,6903,247,9,203,2221), (16411,7263,863,8,491,1897)]]
    let group := (rows[k%8]?).getD []
    ((group.find? (fun row => row.1 == p && row.2.1 == k)).getD (0,0,0,0,0,0)).2.2)
    _ rfl ?_
  rcases small with rfl|rfl|rfl <;> apply all_i <;> decide +kernel

end QFinite


open HexCover

lemma cutoff {G k p t c : ℕ} (h : 64 ≤ G) (up : 2*p < 4*k+32*G-1)
    (et : t+144*G+3=4*p+12*k) (ec : t=5*c) (lc : 96*G-5 < c) :
    28*G ≤ k := by omega

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a373443_R2_H2_R1.H1 := by
  intro h₁ h₂ G k p q r s t w hg hG hk uk pp lp up pq eq pr er pw ew es et ht hv hz res ps
  by_contra fail
  let n := k*(2*k-1)+32*G*p
  have res3 := no_three G k p r s n hg hG uk pp lp pr er es ps rfl
  have extra := plus_four G k p q t hg hG hk uk lp up pq eq et ht res3 fail
  have bound : 512 ≤ G := by
    by_contra! less
    obtain ⟨e,he⟩ := hg
    have lo : 6 ≤ e := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [←he]
      exact hG
    have high : e < 9 := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [←he]
      exact less
    have small : G=64 ∨ G=128 ∨ G=256 := by
      interval_cases e <;> norm_num at he <;> omega
    exact fail (QFinite.small hG small hk uk pp lp up pq eq pr er pw ew es et ht hv hz ps extra)
  obtain ⟨fst,snd⟩ := classify G k p q r s t n hg hG hk uk pp lp pq eq pr er es ps et rfl res.2
  have avoid : ∀ ℓ D M : ℕ, (∃ e : ℕ, D=2^e) → ℓ.Prime → 2 < ℓ → ℓ ≤ D →
      Odd M → Nat.Coprime ℓ M → M ≤ 2*(ℓ*D) →
      2*(ℓ*D*M)^2 ≤ n → ℓ*n ≤ (2*ℓ+1)*(ℓ*D*M)^2 →
      IsSquare (8*(n : ZMod ℓ)+1) → ¬ IsSquare (8*(n : ZMod M)+1) := by
    intro ℓ D M hD pl ol le mo co um lo hi sq sm
    exact fail (flexible n ℓ D M hD pl ol le mo co um lo hi sq sm)
  apply fail
  rcases ht with pt|⟨c,pc,ec,lc⟩
  · exact h₁ G k p q r s t w hg bound hk uk pp lp up pq eq pr er pw ew es et hv hz ps
      extra ⟨res3,all_exceptions n fail,avoid⟩ pt (fst pt)
  · have ht : 5 ∣ t := ⟨c,ec⟩
    obtain ⟨a₁,a₂,a₃⟩ := five_primes G k p t hg hG hk uk lp up et ht res3 fail
    exact h₂ G k p q r s t w hg bound hk uk pp lp up pq eq pr er pw ew es et hv hz ps
      extra ⟨res3,all_exceptions n fail,avoid⟩ ⟨c,pc,ec,lc⟩ (cutoff hG up et ec lc)
      (snd ht) a₁ a₂ a₃

end OMA.R_oeis_a373443_R2_H2_R1_H1_R1
