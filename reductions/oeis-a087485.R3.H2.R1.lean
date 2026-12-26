import OMAReductions.R_oeis_a087485_R3
import Mathlib

/-!
# Recover three prime powers from the remaining integer

Remove all powers of 3, 7 and 11, including exponent zero. The remaining
integer x is coprime to 2310. Order the shifted powers as
X = p^(i+1) ≤ Y = q^(j+1) ≤ Z = r^(k+1).
With A = 80x and B = 77 sigma(x), the equation becomes

    A X Y Z = B (X-1)(Y-1)(Z-1) + 55440.

The cofactor bound m > 3Z implies A X Y > 55440. Thus
B < (B-A)X < 3B. This interval admits at most one power of p and
determines i by an integer logarithm. Replacing A,B by AX,B(X-1)
does the same for j. A final division recovers Z.

H1 is proved by rescale. The remaining H2 consists of six arithmetic
tests per x. The theorem extract proves completeness of the search.

Source: https://oeis.org/A087485
The parent reduction and its converse are by @retiredrats.
A related two-prime bound appears in DeficiencySix.power_bound
(Left to Solve lemma index 2256577). All arguments are proved here.
-/

-- Credit: @winsid96

namespace OMA.R_oeis_a087485_R3_H2_R1

open OMA.S_oeis_a087485

theorem scaled (n p i : ℕ) (prime : p.Prime) (cop : n.Coprime p) :
    (p-1)*sigma (n*p^i) + sigma n = sigma n * p^(i+1) := by
  have h : sigma (n*p^i) = sigma n * ∑ j ∈ Finset.range (i+1), p^j := by
    simpa only [sigma, ← ArithmeticFunction.sigma_one_apply] using
      ((ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
        (cop.pow_right i)).trans (congrArg (ArithmeticFunction.sigma 1 n * ·)
        (ArithmeticFunction.sigma_one_apply_prime_pow (i := i) prime))
  rw [h]
  have geom : (p-1)*(∑ j ∈ Finset.range (i+1), p^j)+1 = p^(i+1) := by
    have hp : 1 ≤ p := prime.one_lt.le
    clear h
    induction i with
    | zero => simp;omega
    | succ i ih =>
      rw [Finset.sum_range_succ, pow_succ p (i+1)]
      nlinarith only [ih,congrArg (· * p^(i+1)) (Nat.sub_add_cancel hp)]
  rw [← geom]
  ring

set_option maxHeartbeats 1200000 in
theorem largeComplement {n p i : ℕ} (prime : p.Prime)
    (base : p = 3 ∨ p = 7 ∨ p = 11) (cop : n.Coprime p)
    (good : (n*p^i).Coprime 10) (big : 7 < n*p^i)
    (solution : 2*(n*p^i) = sigma (n*p^i)+6) : 3*p^(i+1) < n*p^i := by
  have tab : ∀ x : Fin 121, 7 < x.val → x.val.Coprime 10 →
      2*x.val ≠ sigma x.val+6 := by decide +kernel
  have gt : 120 < n*p^i := by
    by_contra! h
    exact tab ⟨n*p^i,by omega⟩ big good solution
  rw [pow_succ]
  by_cases size : 3*p < n
  · nlinarith only [Nat.mul_lt_mul_of_pos_right size (pow_pos prime.pos i)]
  have t : ∀ a : Fin 34, ∀ b : Fin 12, a.val ≤ 3*b.val →
      (b.val = 3 ∨ b.val = 7 ∨ b.val = 11) → a.val.Coprime 10 →
      a.val.Coprime b.val →
      a.val + 2*b.val*sigma a.val ≤ 4*a.val*(b.val-1) := by decide +kernel
  have g := good.coprime_dvd_left (dvd_mul_right n (p^i))
  have h : n + 2*p*sigma n ≤ 4*n*(p-1) :=
    t ⟨n,by omega⟩ ⟨p,by omega⟩ (by dsimp;omega) base g cop
  have l := scaled n p i prime cop
  rw [pow_succ] at l
  have e := congrArg (fun z => (p-1)*z) solution
  have hp : p-1 ≤ 10 := by omega
  nlinarith only [Nat.mul_le_mul_right (p^i) h,gt,hp,e,l,Nat.zero_le (sigma n)]

/-- A short multiplicative window selects a single possible exponent. -/
theorem window {p i B C : ℕ} (hp : 3 ≤ p)
    (low : B < C*p^(i+1)) (high : C*p^(i+1) < 3*B) :
    Nat.log p (B/C) = i := by
  have hc : 0 < C := by by_contra! h; simp [show C = 0 by omega] at low
  rw [pow_succ] at low high
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · apply (Nat.le_div_iff_mul_le hc).mpr
    nlinarith only [high,Nat.mul_le_mul_left (C*p^i) hp]
  · rw [Nat.div_lt_iff_lt_mul hc,pow_succ]
    linarith only [low]

theorem stepDown {A B X : ℕ} (strong : A*X < B*(X-1)) :
    A < B ∧ B < (B-A)*X := by
  have hx : 0 < X := by by_contra! h; simp [show X = 0 by omega] at strong
  have hh := congrArg (fun t => B*t) (Nat.sub_add_cancel hx)
  have ab : A < B := by
    by_contra! h
    nlinarith only [strong,hh,Nat.mul_le_mul_right X h,Nat.zero_le B]
  exact ⟨ab,by nlinarith only [hh,strong,congrArg (· * X) (Nat.sub_add_cancel ab.le)]⟩

theorem recoverLast {A B Z : ℕ} (large : 55440 < A)
    (eq : A*Z = B*(Z-1)+55440) (hz : 1 < Z) :
    A < B ∧ (B-55440)/(B-A) = Z := by
  have e := congrArg (fun t => B*t) (Nat.sub_add_cancel (show 1 ≤ Z by omega))
  have ab : A < B := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right (Z-1) h,eq,large,
      congrArg (fun t => A*t) (Nat.sub_add_cancel (show 1 ≤ Z by omega))]
  have h : B-55440 = (B-A)*Z := by
    nlinarith only [eq,e,congrArg (· * Z) (Nat.sub_add_cancel ab.le),
      Nat.sub_add_cancel (show 55440 ≤ B by omega)]
  exact ⟨ab,by rw [h,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt ab)]⟩

theorem upperTwo {A B Y Z : ℕ} (ab : A ≤ B) (hy : 1 < Y) (yz : Y ≤ Z)
    (eq : A*Y*Z = B*(Y-1)*(Z-1)+55440) :
    (B-A)*Y < 3*B := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Y ≠ 0)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Z ≠ 0)
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one] at eq ⊢
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (z+1))
  have v := Nat.mul_le_mul_left B (show y ≤ z by omega)
  have w := congrArg (· * (y+1) * (z+1)) (Nat.sub_add_cancel ab)
  nlinarith only [eq,v,w,Nat.zero_le B,Nat.zero_le (B*z)]

theorem upperThree {A B X Y Z : ℕ} (ab : A ≤ B)
    (hx : 1 < X) (xy : X ≤ Y) (yz : Y ≤ Z)
    (eq : A*X*Y*Z = B*(X-1)*(Y-1)*(Z-1)+55440) :
    (B-A)*X < 3*B := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : X ≠ 0)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Y ≠ 0)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Z ≠ 0)
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one] at eq ⊢
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((y+1)*(z+1)))
  have u := Nat.mul_le_mul_left (B*y) (show x ≤ z by omega)
  have v := Nat.mul_le_mul_left (B*z) (show x ≤ y by omega)
  have w := congrArg (· * (x+1) * (y+1) * (z+1)) (Nat.sub_add_cancel ab)
  nlinarith only [eq,u,v,w,Nat.zero_le B,Nat.zero_le (B*y),Nat.zero_le (B*z),
    Nat.mul_le_mul_left B (show x ≤ y by omega)]

theorem decode {p q r i j k A B : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (xy : p^(i+1) ≤ q^(j+1)) (yz : q^(j+1) ≤ r^(k+1))
    (large : 55440 < A*p^(i+1)*q^(j+1))
    (eq : A*p^(i+1)*q^(j+1)*r^(k+1) =
      B*(p^(i+1)-1)*(q^(j+1)-1)*(r^(k+1)-1)+55440) :
    let i' := Nat.log p (B/(B-A))
    let X := p^(i'+1)
    let U := A*X
    let V := B*(X-1)
    let j' := Nat.log q (V/(V-U))
    let Y := q^(j'+1)
    let R := (V*(Y-1)-55440)/(V*(Y-1)-U*Y)
    let k' := Nat.log r R - 1
    i' = i ∧ j' = j ∧ k' = k := by
  have hx : 1 < p^(i+1) := one_lt_pow₀ (by omega) (by omega)
  have hy := lt_of_lt_of_le hx xy
  have hz := lt_of_lt_of_le hy yz
  obtain ⟨t,rz⟩ := recoverLast large eq hz
  obtain ⟨s,by'⟩ := stepDown t
  obtain ⟨h,bx⟩ := stepDown s
  have dx := window hp bx (upperThree h.le hx xy yz eq)
  have dy := window hq by' (upperTwo s.le hy yz eq)
  dsimp only
  rw [dx,dy,rz,Nat.log_pow (show 1 < r by omega)]
  simp

theorem bases {p q r : ℕ} (h : (p=3 ∧ q=7 ∧ r=11) ∨ (p=3 ∧ q=11 ∧ r=7) ∨
      (p=7 ∧ q=3 ∧ r=11) ∨ (p=7 ∧ q=11 ∧ r=3) ∨
      (p=11 ∧ q=3 ∧ r=7) ∨ (p=11 ∧ q=7 ∧ r=3)) :
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p.Coprime q ∧ p.Coprime r ∧ q.Coprime r ∧
    p*q*r = 231 ∧ (p-1)*(q-1)*(r-1) = 120 ∧
    3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ (r = 3 ∨ r = 7 ∨ r = 11) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem productCoprime {x p q r : ℕ} (good : x.Coprime 2310) (prod : p*q*r = 231)
    (i j k : ℕ) : (x*p^i*q^j*r^k).Coprime 10 := by
  have h : (p*q*r).Coprime 10 := by rw [prod]; decide
  simp only [Nat.coprime_mul_iff_left] at h
  have x10 := good.coprime_dvd_right (by decide : 10 ∣ 2310)
  exact ((x10.mul_left (h.1.1.pow_left i)).mul_left (h.1.2.pow_left j)).mul_left (h.2.pow_left k)

theorem scaledPower (n p i : ℕ) (prime : p.Prime) (cop : n.Coprime p) :
    (p-1)*sigma (n*p^i) = sigma n * (p^(i+1)-1) := by
  have hp : 1 ≤ p^(i+1) := Nat.one_le_pow _ _ prime.pos
  have l := scaled n p i prime cop
  nlinarith only [l,congrArg (sigma n * ·) (Nat.sub_add_cancel hp)]

/-- Strip any ordering of the three small prime powers. -/
def H1 : Prop :=
  ∀ x p q r i j k : ℕ, x.Coprime 2310 →
    ((p=3 ∧ q=7 ∧ r=11) ∨ (p=3 ∧ q=11 ∧ r=7) ∨
      (p=7 ∧ q=3 ∧ r=11) ∨ (p=7 ∧ q=11 ∧ r=3) ∨
      (p=11 ∧ q=3 ∧ r=7) ∨ (p=11 ∧ q=7 ∧ r=3)) →
    (2*(x*p^i*q^j*r^k) = sigma (x*p^i*q^j*r^k)+6 ↔
      80*x*p^(i+1)*q^(j+1)*r^(k+1) =
        77*sigma x*(p^(i+1)-1)*(q^(j+1)-1)*(r^(k+1)-1)+55440)

theorem rescale : H1 := by
  intro x p q r i j k good h
  obtain ⟨hp,hq,hr,pq,pr,qr,prod,diff,_⟩ := bases h
  have cx : x.Coprime (p*q*r) := good.coprime_dvd_right (by rw [prod];decide)
  simp only [Nat.coprime_mul_iff_right] at cx
  have cp := scaledPower x p i hp cx.1.1
  have cq := scaledPower (x*p^i) q j hq (cx.1.2.mul_left (pq.pow_left i))
  have cr := scaledPower (x*p^i*q^j) r k hr
    ((cx.2.mul_left (pr.pow_left i)).mul_left (qr.pow_left j))
  have ss : 120*sigma (x*p^i*q^j*r^k) =
      sigma x*(p^(i+1)-1)*(q^(j+1)-1)*(r^(k+1)-1) := by
    rw [← diff,mul_assoc ((p-1)*(q-1)),cr,← mul_assoc, mul_assoc (p-1) (q-1),
      cq,← mul_assoc,cp]
  have f : 80*x*p^(i+1)*q^(j+1)*r^(k+1) = 18480*(x*p^i*q^j*r^k) := by
    rw [pow_succ,pow_succ,pow_succ]
    linear_combination 80*x*p^i*q^j*r^k * prod
  rw [f]
  constructor <;> intro e <;> linarith only [ss,e]

theorem ordered {m : ℕ} (hm : 7 < m) (good : m.Coprime 10) :
    ∃ x p q r i j k : ℕ, x.Coprime 2310 ∧
      ((p=3 ∧ q=7 ∧ r=11) ∨ (p=3 ∧ q=11 ∧ r=7) ∨
      (p=7 ∧ q=3 ∧ r=11) ∨ (p=7 ∧ q=11 ∧ r=3) ∨
      (p=11 ∧ q=3 ∧ r=7) ∨ (p=11 ∧ q=7 ∧ r=3)) ∧
      p^(i+1) ≤ q^(j+1) ∧ q^(j+1) ≤ r^(k+1) ∧ m = x*p^i*q^j*r^k := by
  obtain ⟨a,u,n3,fu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) 3 (by decide)
  have hu : u ≠ 0 := fun h => n3 (h ▸ dvd_zero 3)
  obtain ⟨b,v,n7,fv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu 7 (by decide)
  have hv : v ≠ 0 := fun h => n7 (h ▸ dvd_zero 7)
  obtain ⟨c,x,n11,fx⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv 11 (by decide)
  have xv : x ∣ v := by rw [fx]; exact dvd_mul_left _ _
  have xu : x ∣ u := xv.trans (by rw [fv]; exact dvd_mul_left _ _)
  have xm : x ∣ m := xu.trans (by rw [fu]; exact dvd_mul_left _ _)
  have c3 := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr n3).symm
  have c7 := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr n7).symm
  have c11 := ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr n11).symm
  have clean : x.Coprime 2310 :=
    (((good.coprime_dvd_left xm).mul_right (c3.coprime_dvd_left xu)).mul_right
      (c7.coprime_dvd_left xv)).mul_right c11
  rw [fu,fv,fx]
  rcases le_total (3^(a+1)) (7^(b+1)) with ab|ba
  · rcases le_total (7^(b+1)) (11^(c+1)) with bc|cb
    · exact ⟨x,3,7,11,a,b,c,clean,by decide,ab,bc,by ring⟩
    rcases le_total (3^(a+1)) (11^(c+1)) with ac|ca
    · exact ⟨x,3,11,7,a,c,b,clean,by decide,ac,cb,by ring⟩
    · exact ⟨x,11,3,7,c,a,b,clean,by decide,ca,ab,by ring⟩
  · rcases le_total (3^(a+1)) (11^(c+1)) with ac|ca
    · exact ⟨x,7,3,11,b,a,c,clean,by decide,ba,ac,by ring⟩
    rcases le_total (7^(b+1)) (11^(c+1)) with bc|cb
    · exact ⟨x,7,11,3,b,c,a,clean,by decide,bc,ca,by ring⟩
    · exact ⟨x,11,7,3,c,b,a,clean,by decide,cb,ba,by ring⟩

/-- Six explicit tests on a single integer x coprime to 2310. Each
ordering gives the three exponents by integer arithmetic. -/
def H2 : Prop :=
  ∃ x p q r : ℕ, x.Coprime 2310 ∧
    ((p=3 ∧ q=7 ∧ r=11) ∨ (p=3 ∧ q=11 ∧ r=7) ∨
      (p=7 ∧ q=3 ∧ r=11) ∨ (p=7 ∧ q=11 ∧ r=3) ∨
      (p=11 ∧ q=3 ∧ r=7) ∨ (p=11 ∧ q=7 ∧ r=3)) ∧
    let A := 80*x
    let B := 77*sigma x
    let i := Nat.log p (B/(B-A))
    let X := p^(i+1)
    let U := A*X
    let V := B*(X-1)
    let j := Nat.log q (V/(V-U))
    let Y := q^(j+1)
    let R := (V*(Y-1)-55440)/(V*(Y-1)-U*Y)
    let k := Nat.log r R - 1
    let Z := r^(k+1)
    7 < x*p^i*q^j*r^k ∧ X ≤ Y ∧ Y ≤ Z ∧
      U*Y*Z = V*(Y-1)*(Z-1)+55440

/-- Completeness of the scan. The exponent zero is allowed at all
three primes, so missing primes require no special search. -/
theorem extract {m : ℕ} (hm : 7 < m) (mo : Odd m)
    (win : 2*m = sigma m+6) (m5 : m.Coprime 5) : H2 := by
  have good : m.Coprime 10 := (Nat.coprime_two_right.mpr mo).mul_right m5
  obtain ⟨x,p,q,r,i,j,k,clean,h,xy,yz,rfl⟩ := ordered hm good
  obtain ⟨hp,hq,hr,pq,pr,qr,prod,_,lp,lq,lr,rs⟩ := bases h
  have xcop : x.Coprime r := clean.coprime_dvd_right
    ((dvd_mul_left r (p*q)).trans (by rw [prod];decide))
  have rcop := (xcop.mul_left (pr.pow_left i)).mul_left (qr.pow_left j)
  have gap := largeComplement hr rs rcop good hm win
  have less : 3*r < x*p^i*q^j := by
    rw [pow_succ] at gap
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r^k))
    linarith only [gap]
  have large : 55440 < 80*x*p^(i+1)*q^(j+1) := by
    rw [pow_succ,pow_succ]
    have l := Nat.mul_lt_mul_of_pos_right less (show 0 < 80*p*q by positivity)
    linarith only [prod,l]
  have eq := (rescale x p q r i j k clean h).mp win
  have result := decode lp lq lr xy yz large eq
  refine ⟨x,p,q,r,clean,h,?_⟩
  dsimp only at result ⊢
  obtain ⟨ei,ej,ek⟩ := result
  rw [ei] at ej ek ⊢
  rw [ej] at ek ⊢
  rw [ek]
  exact ⟨hm,xy,yz,eq⟩

theorem construct (test : H1) (solution : H2) :
    ∃ m : ℕ, 7 < m ∧ Odd m ∧ 2*m = sigma m + 6 ∧ m.Coprime 5 := by
  obtain ⟨x,p,q,r,clean,h,row⟩ := solution
  let A := 80*x
  let B := 77*sigma x
  let i := Nat.log p (B/(B-A))
  let X := p^(i+1)
  let U := A*X
  let V := B*(X-1)
  let j := Nat.log q (V/(V-U))
  let Y := q^(j+1)
  let R := (V*(Y-1)-55440)/(V*(Y-1)-U*Y)
  let k := Nat.log r R - 1
  let Z := r^(k+1)
  change 7 < x*p^i*q^j*r^k ∧ X ≤ Y ∧ Y ≤ Z ∧ U*Y*Z = V*(Y-1)*(Z-1)+55440 at row
  have prod := (bases h).2.2.2.2.2.2.1
  have good := productCoprime clean prod i j k
  refine ⟨x*p^i*q^j*r^k,row.1,Nat.coprime_two_right.mp
    (good.coprime_dvd_right (by decide : 2 ∣ 10)),?_,
    good.coprime_dvd_right (by decide : 5 ∣ 10)⟩
  exact (test x p q r i j k clean h).mpr row.2.2.2

theorem main : H1 → H2 → OMA.R_oeis_a087485_R3.H2 := by
  intro identity search
  exact OMA.R_oeis_a087485_R3.converse (construct identity search)

end OMA.R_oeis_a087485_R3_H2_R1
