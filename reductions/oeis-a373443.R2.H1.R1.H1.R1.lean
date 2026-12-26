import OMAReductions.R_oeis_a373443_R2_H1_R1

-- Reduction oeis-a373443.R2.H1.R1.H1.R1 of step oeis-a373443.R2.H1.R1.H1
-- Credit: @MonMothma1ABY

/-!
# Fourth differences for the exceptional set of OEIS A373443

Source: https://oeis.org/A373443
Somu and Tran's conjecture, stated by darealpandaboi.
This continues our upper reduction #364408 of #362135.

The theorem fourth_bound holds for every exception. Write 8n+1=r d².
Either n < 2^523 or n³ < 2^561 r^8. Thus the exponent of r in the
upper bound drops from 4 to 8/3, at the cost of large constants.
Compare the earlier bound in my #366765, and ddanila's work on growing
cofactors. This does not give an absolute upper bound on all exceptions.

Take a power of two H, put D=64H⁴ and T=floor(sqrt(n/(2D²))).
When r is too small one can fit five odd numbers Mᵢ=(t+iH)²−r just below
or at T. At each Mᵢ the two signs of the root d(t+iH) yield hexagonal
indices sharing the same residue k modulo D. If n is an exception,
both indices are small. Their sum gives 0≤aᵢ<H⁴ with
Mᵢ aᵢ+1 ≡ 4k modulo 2D.

After clearing the odd denominators, the fourth difference of 1/Mᵢ
is 24H⁴ times an odd integer. Consequently the fourth difference of
the aᵢ has absolute value at least 8H⁴. But the positive and negative
coefficients each have total magnitude 8. This is impossible.

Here the three prime quotients force n≡2 modulo 3. Shifts modulo 5
and 7 give further restrictions. After checking h=256 and h=512 we
separate squarefree discriminants from those with a repeated prime.

Credits: ddanila's shifted indices, small square criterion, large square
normal form and cofactor estimates, and Ali Romman's divisor construction.
Source: https://github.com/ddanila/lefttosolve/blob/8991408e4d560b67ed5bcda6adb63251f7278dcb/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons
The divisor and congruence helpers below draw on my #364121, #366634,
#366765, #367024 and #367231. The binary root and prime family are
provided by the merged parent and its ancestors.
-/

namespace OMA.R_oeis_a373443_R2_H1_R1_H1_R1
open Finset OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

-- Squarefree discriminant.

def H1 : Prop :=
  ∀ h k p q r D L : ℕ, (∃ e : ℕ, h=2^e) → 1024 ≤ h → k<2*h →
    p.Prime → 4*h<p → p≤4*k+4*h-1 →
    q.Prime → 2*h<q → q≤14*h-5 → q%4=3 → q+4*k+2*h=2*p+1 →
    r.Prime → h<r → r+4*k+h=4*p+1 →
    (12*k+9*h < 4*p+3 → ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3) →
    (h ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧ (d=1 ∨ d=5)) →
    (h≤k → ∃ m : ℕ, m.Prime ∧ 10*h < m ∧ m+2*h+1=2*p+4*k) →
    (∃ e : ℕ, D=2^e) → (∃ e : ℕ, L=2^e) → h=D*L → 2≤L → 8*L^2≤D → D≤32*L^2 →
    let n := k*(2*k-1)+2*h*p
    8*h^2<n → n≤32*h^2 →
    (∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 3*h<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) →
    n%3=2 → (n%5=2 ∨ n%5=3 ∨ n%5=4) →
    (n%7=2 ∨ n%7=4 ∨ n%7=5 ∨ n%7=6 ∨
    ((8*n+1)%7=(h^2)%7 ∧ (p+1)%7=(4*k+4*h)%7 ∧
    ((4*p+3)%7=(12*k+9*h)%7 ∧ 4*p+3≤12*k+9*h ∨ (2*p+4*k)%7=(2*h+1)%7))) →
    Squarefree (8*n+1) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)

-- A repeated prime in the discriminant.

def H2 : Prop :=
  ∀ h k p q r D L : ℕ, (∃ e : ℕ, h=2^e) → 1024 ≤ h → k<2*h →
    p.Prime → 4*h<p → p≤4*k+4*h-1 →
    q.Prime → 2*h<q → q≤14*h-5 → q%4=3 → q+4*k+2*h=2*p+1 →
    r.Prime → h<r → r+4*k+h=4*p+1 →
    (12*k+9*h < 4*p+3 → ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3) →
    (h ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧ (d=1 ∨ d=5)) →
    (h≤k → ∃ m : ℕ, m.Prime ∧ 10*h < m ∧ m+2*h+1=2*p+4*k) →
    (∃ e : ℕ, D=2^e) → (∃ e : ℕ, L=2^e) → h=D*L → 2≤L → 8*L^2≤D → D≤32*L^2 →
    let n := k*(2*k-1)+2*h*p
    8*h^2<n → n≤32*h^2 →
    (∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 3*h<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) →
    n%3=2 → (n%5=2 ∨ n%5=3 ∨ n%5=4) →
    (n%7=2 ∨ n%7=4 ∨ n%7=5 ∨ n%7=6 ∨
    ((8*n+1)%7=(h^2)%7 ∧ (p+1)%7=(4*k+4*h)%7 ∧
    ((4*p+3)%7=(12*k+9*h)%7 ∧ 4*p+3≤12*k+9*h ∨ (2*p+4*k)%7=(2*h+1)%7))) →
    (∃ b t : ℕ, b.Prime ∧ 8*n+1=b^2*t ∧
      n<2*b^4 ∧ Squarefree t ∧ t%24=17 ∧ t<16*b^2 ∧ (n<2^523 ∨ n^3<2^561*t^8)) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)


lemma hex_poly (x : ℕ) : x*(2*x-1)+x=2*x^2 := by
  rcases x with _|x
  · rfl
  · have h : 2*x.succ-1=2*x+1 := by omega
    rw [h]
    ring


namespace UFive
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 OMA.R_oeis_a373443_R2_H1_R1 Finset

-- The following three lemmas are from @MonMothma1ABY's lower branch
-- oeis-a373443.R2.H2.R1, PR #364121, lines 41–113.
/-- Combine two disjoint groups of divisors, scaling the second group. -/
lemma join_disjoint {D t : ℕ} (hD : 0 < D) (ht : 0 < t)
    {r s : Finset ℕ} (hr : r ⊆ D.divisors) (hs : s ⊆ D.divisors)
    (dis : Disjoint r (s.image (fun x => t*x))) :
    ∃ u ⊆ (D*t).divisors, ∑ d ∈ u, d = (∑ d ∈ r, d) + t * ∑ d ∈ s, d := by
  refine ⟨r ∪ s.image (fun x => t*x), ?_, ?_⟩
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, (Nat.mul_pos hD ht).ne'⟩
    rcases mem_union.mp hx with h|h
    · exact (Nat.dvd_of_mem_divisors (hr h)).trans (Nat.dvd_mul_right _ _)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rw [mul_comm D]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hs hy))
  · rw [sum_union dis, sum_image, ← mul_sum]
    exact fun _ _ _ _ e => Nat.mul_left_cancel ht e

/-- For an odd prime factor the groups of binary divisors and scaled
binary divisors are disjoint even when the first sum reaches the prime. -/
lemma prime_cover {D t : ℕ} (hd : ∃ e : ℕ, D = 2^e) (ht : t.Prime)
    (odd : 2 < t) (hle : t ≤ 2*D) (m : ℕ) (hm : m ≤ (2*D-1)*(t+1)) :
    ∃ u ⊆ (D*t).divisors, ∑ d ∈ u, d = m := by
  have hD : 0 < D := by omega
  have hc : ∀ j : ℕ, j < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = j := by
    obtain ⟨e,rfl⟩ := hd
    exact binary_cover e
  by_cases hsmall : m < 2*(D*t)
  · exact extend_cover ht.pos hle hc m hsmall
  have lo : t*(2*D-1) ≤ m := by
    calc
      t*(2*D-1) ≤ t*(2*D) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(D*t) := by ring
      _ ≤ m := le_of_not_gt hsmall
  have hi : m - t*(2*D-1) < 2*D := by
    rw [mul_add, mul_one, mul_comm _ t] at hm
    omega
  obtain ⟨r,hr,er⟩ := hc _ hi
  obtain ⟨s,hs,es⟩ := hc (2*D-1) (by omega)
  have dis : Disjoint r (s.image (fun x => t*x)) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have div : t ∣ D := (Nat.dvd_mul_right t y).trans (Nat.dvd_of_mem_divisors (hr hx))
    obtain ⟨e,rfl⟩ := hd
    exact odd.not_ge (Nat.le_of_dvd (by decide) (ht.dvd_of_dvd_pow div))
  obtain ⟨u,hu,eu⟩ := join_disjoint hD ht.pos hr hs dis
  exact ⟨u,hu,eu.trans (by rw [er,es,Nat.sub_add_cancel lo])⟩

end UFive

lemma hex_congr {x y m : ℕ} (h : x ≡ y [MOD m]) :
    x*(2*x-1) ≡ y*(2*y-1) [MOD m] := by
  apply Nat.ModEq.add_right_cancel h
  rw [hex_poly,hex_poly]
  exact (h.pow 2).mul_left 2

open OMA.R_oeis_a373443_R2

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
  obtain ⟨u,hu,eu⟩ := UFive.join_disjoint pos ht hr hs dis
  exact ⟨u,hu,eu.trans (by rw [er,es]; exact Nat.mod_add_div j t)⟩

lemma via_cover {n j B A : ℕ} (pos : 0<B) (big : B≤A)
    (cover : ∀ i : ℕ, i<A → ∃ s ⊆ B.divisors, ∑ d ∈ s, d=i)
    (he : j*(2*j-1) ≡ n [MOD B]) (lt : j*(2*j-1)<n)
    (up : n≤j*(2*j-1)+B*A) : ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp he
  have pt : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have bound : t ≤ A := Nat.le_of_mul_le_mul_left (by rw [← et]; omega) pos
  refine ⟨B*t,j,⟨Nat.mul_pos pos pt,?_⟩,by omega⟩
  exact fun i hi => lift_cover pos pt bound cover i (hi.trans_le (Nat.mul_le_mul_right t big))

namespace WBox
open Finset OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

/-- Reflect across the axis of the hexagonal polynomial. The reflected
root is allowed to equal the original, including for zero discriminant. -/
lemma reflect_pair {n M : ℕ} (mo : Odd M) (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ x y : ℕ, x*(2*x-1) ≡ n [MOD M] ∧ y*(2*y-1) ≡ n [MOD M] ∧
      2*(x+y) ≡ 1 [MOD M] := by
  let _ : NeZero M := ⟨mo.pos.ne'⟩
  obtain ⟨x,hx⟩ := odd_root n M mo sq
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr mo)).isUnit
  obtain ⟨u,hu⟩ := h2
  let y := ((↑u⁻¹ : ZMod M)-x).val
  have sum : 2*((x : ZMod M)+y)=1 := by
    unfold y
    rw [ZMod.natCast_zmod_val,add_sub_cancel,←hu,Units.mul_inv]
  refine ⟨x,y,hx,?_,(ZMod.natCast_eq_natCast_iff _ _ M).mp (by push_cast;exact sum)⟩
  have ex := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly x)
  have ey := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly y)
  push_cast at ex ey
  rw [←Nat.cast_mul,(ZMod.natCast_eq_natCast_iff _ _ M).mpr hx] at ex
  apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
  push_cast
  linear_combination ey - ex + ((y : ZMod M)-x)*sum

lemma root_bound {n j D M : ℕ}
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (hd : ∃ e : ℕ, D=2^e) (mp : 0<M) (mu : M≤2*D)
    (low : 2*(D*M)^2 ≤ n) (hj : j<D*M) (eq : j*(2*j-1) ≡ n [MOD D*M]) :
    j^2+2*(D*M)^2 < n := by
  have hlt : j*(2*j-1)<n := by
    linarith only [Nat.pow_lt_pow_left hj (by decide : (2:ℕ) ≠ 0), hex_poly j, Nat.zero_le j, low]
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' hlt.le).mp eq
  have tp : 0<t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt hlt)
  have big : 2*(D*M)<t := by
    by_contra! small
    obtain ⟨e,rfl⟩ := hd
    have hc := extend_cover tp small (extend_cover mp mu (binary_cover e))
    exact fail ⟨2^e*M*t,j,⟨by positivity, fun m hm => hc m (by omega)⟩,by omega⟩
  have h := Nat.mul_lt_mul_of_pos_left big (by omega : 0<D*M)
  have sj : j ≤ j^2 := by
    cases j with
    | zero => simp
    | succ j => nlinarith
  linarith only [sj,hex_poly j,h,show j*(2*j-1)+D*M*t=n by omega]

theorem box {n k D M : ℕ}
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (hd : ∃ e : ℕ, D=2^e) (mo : Odd M) (ml : 3≤M) (mu : M≤2*D)
    (low : 2*(D*M)^2 ≤ n) (hk : k*(2*k-1) ≡ n [MOD D])
    (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ a : ℕ, M*a+1 ≡ 4*k [MOD 2*D] ∧ (M*a+1)^2+32*(D*M)^2<16*n := by
  obtain ⟨x,y,hx,hy,hs⟩ := reflect_pair mo sq
  have co : D.Coprime M := by
    obtain ⟨e,rfl⟩ := hd
    exact (Nat.coprime_two_left.mpr mo).pow_left e
  have lift (z : ℕ) (hz : z*(2*z-1) ≡ n [MOD M]) :
      ∃ j : ℕ, j ≡ k [MOD D] ∧ j ≡ z [MOD M] ∧ j^2+2*(D*M)^2<n := by
    obtain ⟨i,ik,iz⟩ := Nat.chineseRemainder co k z
    have hi := Nat.mod_modEq i (D*M)
    have jk := (hi.of_dvd (dvd_mul_right D M)).trans ik
    have jz := (hi.of_dvd (dvd_mul_left M D)).trans iz
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(hex_congr jk).trans hk,(hex_congr jz).trans hz⟩
    exact ⟨_,jk,jz,root_bound fail hd mo.pos mu low (Nat.mod_lt _ (Nat.mul_pos (by omega) mo.pos)) eq⟩
  obtain ⟨j,jk,jx,lj⟩ := lift x hx
  obtain ⟨r,rk,ry,lr⟩ := lift y hy
  have sum := ((jx.add ry).mul_left 2).trans hs
  have pos : 1 ≤ 2*(j+r) := by
    by_contra! h
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 2*(j+r)<M),Nat.mod_eq_of_lt (by omega : 1<M)] at sum
    omega
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' pos).mp sum.symm
  have ea : M*a+1 = 2*(j+r) := by omega
  refine ⟨a,?_⟩
  rw [ea,show 4*k=2*(k+k) by omega]
  refine ⟨(jk.add rk).mul_left' 2,?_⟩
  nlinarith only [lj,lr,sq_nonneg ((j : ℤ) - r)]

end WBox

namespace WDiff

lemma gap {P W : ℤ} (hp : Odd P) (hw : Odd W) (e : ℕ) {z : ℤ}
    (eq : P*z=2^e*W) : 2^e ≤ z ∨ z ≤ -(2^e) := by
  induction e generalizing z with
  | zero =>
    rw [pow_zero,one_mul] at eq
    have h : z≠0 := by
      intro h
      rw [h,mul_zero] at eq
      obtain ⟨u,hu⟩ := hw
      omega
    rw [pow_zero]
    omega
  | succ e ih =>
    obtain ⟨u,hu⟩ := hp
    rw [pow_succ] at eq ⊢
    let t := 2^e*W-u*z
    have ht : z=2*t := by
      unfold t
      linear_combination eq - z*hu
    have a : P*t=2^e*W := by
      have : 2*(P*t)=2*(2^e*W) := by linear_combination eq - P*ht
      omega
    have := ih a
    omega

/-- The fourth difference of the reciprocals, after clearing the product
of the five denominators. The centre is x = t + 2H. -/
lemma core_odd {t H r : ℤ} (te : Even t) (he : Even H) (ro : Odd r) :
    Odd ((5*(t+2*H)^4-15*(t+2*H)^2*H^2+10*(t+2*H)^2*r+4*H^4-5*H^2*r+r^2)) := by
  obtain ⟨u,hu⟩ := te
  obtain ⟨v,hv⟩ := he
  obtain ⟨w,hw⟩ := ro
  rw [hu,hv,hw]
  let x := u+2*v
  refine ⟨40*x^4-120*x^2*v^2+20*x^2*(2*w+1)+32*v^4-10*v^2*(2*w+1)+2*w^2+2*w,?_⟩
  unfold x
  ring

set_option maxHeartbeats 2000000 in
lemma formula (t H r M0 M1 M2 M3 M4 : ℤ)
    (m0 : (t+0*H)^2=r+M0)
    (m1 : (t+1*H)^2=r+M1)
    (m2 : (t+2*H)^2=r+M2)
    (m3 : (t+3*H)^2=r+M3)
    (m4 : (t+4*H)^2=r+M4) :
    M1*M2*M3*M4 -4*M0*M2*M3*M4 +6*M0*M1*M3*M4 -4*M0*M1*M2*M4 +M0*M1*M2*M3 =
      24*H^4*(5*(t+2*H)^4-15*(t+2*H)^2*H^2+10*(t+2*H)^2*r+4*H^4-5*H^2*r+r^2) := by
  rw [show M0=(t+0*H)^2-r by omega]
  rw [show M1=(t+1*H)^2-r by omega]
  rw [show M2=(t+2*H)^2-r by omega]
  rw [show M3=(t+3*H)^2-r by omega]
  rw [show M4=(t+4*H)^2-r by omega]
  ring

set_option maxHeartbeats 1400000 in
lemma combine (t H r k M0 M1 M2 M3 M4 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℤ)
    (e : ℕ) (binary : 8*H^4=2^e) (te : Even t) (he : Even H) (ro : Odd r)
    (m0 : (t+0*H)^2=r+M0)
    (m1 : (t+1*H)^2=r+M1)
    (m2 : (t+2*H)^2=r+M2)
    (m3 : (t+3*H)^2=r+M3)
    (m4 : (t+4*H)^2=r+M4)
    (q0 : M0*a0+1=4*k+16*H^4*b0)
    (q1 : M1*a1+1=4*k+16*H^4*b1)
    (q2 : M2*a2+1=4*k+16*H^4*b2)
    (q3 : M3*a3+1=4*k+16*H^4*b3)
    (q4 : M4*a4+1=4*k+16*H^4*b4) :
    8*H^4 ≤ a0 -4*a1 +6*a2 -4*a3 +a4 ∨ a0 -4*a1 +6*a2 -4*a3 +a4 ≤ -(8*H^4) := by
  have oddM {M j : ℤ} (m : (t+j*H)^2=r+M) : Odd M := by
    have h := (te.add (he.mul_left j)).pow_of_ne_zero (by decide : (2:ℕ) ≠ 0)
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := ro
    exact ⟨u-v-1,by omega⟩
  let B := M1*M2*M3*M4*b0 -4*M0*M2*M3*M4*b1 +6*M0*M1*M3*M4*b2 -4*M0*M1*M2*M4*b3 +M0*M1*M2*M3*b4
  have ow : Odd ((4*k-1)*3*(5*(t+2*H)^4-15*(t+2*H)^2*H^2+10*(t+2*H)^2*r+4*H^4-5*H^2*r+r^2) + 2*B) :=
    (((show Odd (4*k-1) from ⟨2*k-1,by ring⟩).mul (by decide : Odd (3:ℤ))).mul
      (core_odd te he ro)).add_even (even_two_mul _)
  rw [binary]
  apply gap ((((((oddM m0).mul (oddM m1)).mul (oddM m2)).mul (oddM m3)).mul (oddM m4))) ow e
  rw [← binary]
  have f := formula t H r M0 M1 M2 M3 M4 m0 m1 m2 m3 m4
  unfold B
  linear_combination M1*M2*M3*M4*q0 -4*M0*M2*M3*M4*q1 +6*M0*M1*M3*M4*q2 -4*M0*M1*M2*M4*q3 +M0*M1*M2*M3*q4 + (4*k-1)*f
end WDiff

namespace WDiff
lemma incompatible {t H r k : ℕ} (binary : ∃ e : ℕ, H=2^e)
    (te : Even t) (he : Even H) (ro : Odd r)
    (set : ∀ i : ℕ, i≤4 → ∃ M a : ℕ, (t+i*H)^2=r+M ∧ M*a+1 ≡ 4*k [MOD 2*(64*H^4)] ∧ a<H^4) :
    False := by
  have convertRow (i : ℕ) (hi : i≤4) : ∃ M a b : ℤ, ((t:ℤ)+i*H)^2=r+M ∧
      M*a+1=4*k+16*(H:ℤ)^4*b ∧ 0≤a ∧ a<(H:ℤ)^4 := by
    obtain ⟨M,a,hm,ha,al⟩ := set i hi
    obtain ⟨b,hb⟩ := Nat.modEq_iff_dvd.mp ha.symm
    push_cast at hb
    refine ⟨M,a,8*b,by exact_mod_cast hm,?_,Int.natCast_nonneg a,by exact_mod_cast al⟩
    linear_combination hb
  obtain ⟨e,be⟩ := binary
  have bin : 8*(H:ℤ)^4=2^(3+e*4) := by
    rw [be,Nat.cast_pow,pow_add,pow_mul]
    norm_num
  have et : Even (t:ℤ) := by obtain ⟨x,ex⟩ := te; exact ⟨x,by exact_mod_cast ex⟩
  have eh : Even (H:ℤ) := by obtain ⟨x,ex⟩ := he; exact ⟨x,by exact_mod_cast ex⟩
  have or' : Odd (r:ℤ) := by obtain ⟨x,ex⟩ := ro; exact ⟨x,by exact_mod_cast ex⟩
  obtain ⟨M0,a0,b0,m0,q0,l0,u0⟩ := convertRow 0 (by decide)
  obtain ⟨M1,a1,b1,m1,q1,l1,u1⟩ := convertRow 1 (by decide)
  obtain ⟨M2,a2,b2,m2,q2,l2,u2⟩ := convertRow 2 (by decide)
  obtain ⟨M3,a3,b3,m3,q3,l3,u3⟩ := convertRow 3 (by decide)
  obtain ⟨M4,a4,b4,m4,q4,l4,u4⟩ := convertRow 4 (by decide)
  have h := combine t H r k M0 M1 M2 M3 M4 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 _ bin et eh or'
    (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using m0)
    (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using m1)
    (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using m2)
    (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using m3)
    (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using m4)
    q0 q1 q2 q3 q4
  omega
end WDiff

lemma square_lift {n r M d z : ℕ} (he : 8*n+1=r*d^2) (hz : z^2=r+M) :
    IsSquare (8*(n : ZMod M)+1) := by
  have a := congrArg (Nat.cast : ℕ → ZMod M) he
  have b := congrArg (Nat.cast : ℕ → ZMod M) hz
  push_cast at a b
  rw [ZMod.natCast_self, add_zero] at b
  exact ⟨(z : ZMod M)*d,by rw [a,←b]; ring⟩

namespace WDiff

/-- Five moduli in the narrow interval force a fourth difference too large
for the short inverse residues of an exception. -/
lemma narrow {n r d H t : ℕ} (eq : 8*n+1=r*d^2)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (bh : ∃ e : ℕ, H=2^e) (lh : 2^32≤H) (te : Even t)
    (near : ∀ i : ℕ, i≤4 → ∃ M : ℕ, (t+i*H)^2=r+M ∧ 3≤M ∧ M≤2*(64*H^4) ∧
      2*((64*H^4)*M)^2 ≤ n ∧ 16*n ≤ (M*H^4)^2+32*((64*H^4)*M)^2) :
    False := by
  have he : Even H := by
    obtain ⟨e,rfl⟩ := bh
    exact Even.pow_of_ne_zero even_two (by intro h;rw [h] at lh;norm_num at lh)
  have ro : Odd r := by
    have o : Odd (8*n+1) := ⟨4*n,by ring⟩
    rw [eq] at o
    exact (Nat.odd_mul.mp o).1
  have bin : ∃ e : ℕ, 64*H^4=2^e := by
    obtain ⟨e,rfl⟩ := bh
    exact ⟨6+e*4,by rw [pow_add,pow_mul];rfl⟩
  obtain ⟨j,hj⟩ := bin
  obtain ⟨k,_,hk⟩ := hex_root n j
  rw [←hj] at hk
  apply incompatible (k:=k) bh te he ro
  intro i hi
  obtain ⟨M,hm,ml,mu,low,top⟩ := near i hi
  have mo : Odd M := by
    have z := (te.add (he.mul_left i)).pow_of_ne_zero (by decide : (2:ℕ) ≠ 0)
    rw [hm] at z
    have e := Nat.even_iff.mp z
    have o := Nat.odd_iff.mp ro
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨a,ea,ua⟩ := WBox.box fail ⟨j,hj⟩ mo ml mu low hk (square_lift eq hm)
  refine ⟨M,a,hm,ea,?_⟩
  by_contra! ge
  have b := Nat.pow_le_pow_left ((Nat.mul_le_mul_left M ge).trans (Nat.le_add_right _ 1)) 2
  exact (not_lt_of_ge (top.trans (Nat.add_le_add_right b _))) ua
end WDiff

namespace WNear

/-- Choose the greatest multiplier fitting the binary scale. -/
lemma band {A n : ℕ} (la : 1 ≤ A) (low : 2048*A^4≤n) (high : n < 2^27*A^4) :
    ∃ T : ℕ, A < 2*(T+1) ∧ T < 128*A ∧ 2*(64*A*T)^2 ≤ n ∧ n < 2*(64*A*(T+1))^2 := by
  let C := 2*(64*A)^2
  have cp : 0<C := by unfold C;positivity
  let T := Nat.sqrt (n/C)
  have tl : T^2*C ≤ n := (Nat.le_div_iff_mul_le cp).mp (by rw [pow_two];exact Nat.sqrt_le _)
  have tu : n < (T+1)^2*C := (Nat.div_lt_iff_lt_mul cp).mp (by rw [pow_two];exact Nat.lt_succ_sqrt _)
  unfold C at tl tu
  refine ⟨T,?_,?_,by linarith only [tl],by linarith only [tu]⟩
  · by_contra! h
    have sc := Nat.mul_le_mul_left (2048*A^2) (Nat.pow_le_pow_left h 2)
    linarith only [low,tu,sc]
  · by_contra! h
    have sc := Nat.mul_le_mul_left (8192*A^2) (Nat.pow_le_pow_left h 2)
    linarith only [high,tl,sc]

/-- A common even starting index gives five squares close to T+r from below. -/
lemma close {H r T : ℕ} (lh : 2^32 ≤ H) (lt : H^4<2*(T+1))
    (ut : T<128*H^4) (small : 2^60*r ≤ H^6) :
    ∃ t : ℕ, Even t ∧ ∀ i : ℕ, i≤4 → ∃ M : ℕ, (t+i*H)^2=r+M ∧ 3≤M ∧ M≤T ∧
      2^19*(T+1) ≤ (2^19+1)*M := by
  let w := Nat.sqrt (T+r)
  have wl : w^2 ≤ T+r := by rw [pow_two];exact Nat.sqrt_le _
  have wu : T+r < (w+1)^2 := by rw [pow_two];exact Nat.lt_succ_sqrt _
  have sc := Nat.pow_le_pow_left lh 2
  have low : 4*H < w := by
    by_contra! h
    have hs := Nat.pow_le_pow_left (show w+1 ≤ 5*H by omega) 2
    have hh := Nat.mul_le_mul_right (H^2) sc
    linarith only [lt,wu,hs,hh,sc,Nat.zero_le r]
  have high : 2^28*w ≤ H^3 := by
    by_contra! h
    have hs := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
    have hh := Nat.mul_le_mul_right (H^4) sc
    linarith only [hs,hh,wl,ut,small,Nat.zero_le (H^6)]
  let t := 2*((w-4*H)/2)
  refine ⟨t,⟨(w-4*H)/2,by unfold t;omega⟩,?_⟩
  intro i hi
  let z := t+i*H
  have iz := Nat.mul_le_mul_right H hi
  have zw : z≤w := by unfold z t;omega
  have wz : w+1≤z+5*H := by unfold z t;omega
  have zl := (Nat.pow_le_pow_left zw 2).trans wl
  have zu : 2^23*(T+r+1) ≤ 2^23*z^2+H^4 := by
    have first := Nat.mul_le_mul_right (w+1+z) wz
    have second := Nat.mul_le_mul_left (5*H) (show w+1+z ≤ 3*w by omega)
    have third := Nat.mul_le_mul_left H high
    linarith only [first,second,third,Nat.succ_le_of_lt wu,Nat.zero_le (H*w)]
  have h4 := Nat.pow_le_pow_left lh 4
  have ez : z^2 = r + (z^2-r) := by omega
  exact ⟨z^2-r,ez,by omega,by omega,by omega⟩

theorem near {H r n : ℕ} (lh : 2^32 ≤ H) (low : 2048*H^16≤n) (high : n < 2^27*H^16)
    (small : 2^60*r ≤ H^6) :
    ∃ t : ℕ, Even t ∧ ∀ i : ℕ, i≤4 → ∃ M : ℕ, (t+i*H)^2=r+M ∧ 3≤M ∧ M≤2*(64*H^4) ∧
      2*((64*H^4)*M)^2 ≤ n ∧ 16*n ≤ (M*H^4)^2+32*((64*H^4)*M)^2 := by
  have h4 : 1 ≤ H^4 := by have := Nat.pow_le_pow_left lh 4;omega
  obtain ⟨T,lt,ut,tl,tu⟩ := band (n := n) h4 (by linarith only [low]) (by linarith only [high])
  obtain ⟨t,et,fit⟩ := close lh lt ut small
  refine ⟨t,et,?_⟩
  intro i hi
  obtain ⟨M,eq,ml,mt,ratio⟩ := fit i hi
  refine ⟨M,eq,ml,by omega,?_,?_⟩
  · exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ mt) 2)).trans tl
  · have cmp := Nat.pow_le_pow_left (Nat.mul_le_mul_left (H^4) ratio) 2
    linarith only [cmp,tu,Nat.zero_le ((M*H^4)^2)]

end WNear

namespace WAbs

/-- The first accessible scale is H=2^32, with lower endpoint
2^(11+16·32). Cubing the upper endpoint and raising the scale bound
to the eighth power gives exponent 27·3+60·8. -/
theorem absolute {n r : ℕ} (_pos : 0<r)
    (scale : ∀ H : ℕ, (∃ i : ℕ, H=2^i) → 2^32≤H → 2048*H^16≤n →
      n<2^27*H^16 → H^6 < 2^60*r) :
    n<2^523 ∨ n^3<2^561*r^8 := by
  rcases lt_or_ge n (2^523) with small|large
  · exact Or.inl small
  right
  have init (a : ℕ) (ha : 11≤a) (lb : 2^a≤n) : 1 ≤ n/2048 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2048)).mpr
    apply Nat.le_trans _ lb
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have ge := init 523 (by decide) large
  obtain ⟨e,he,hu⟩ := exists_nat_pow_near ge (by decide : 1 < (2:ℕ)^16)
  rw [Nat.le_div_iff_mul_le (by decide : 0<2048)] at he
  rw [Nat.div_lt_iff_lt_mul (by decide : 0<2048),pow_succ] at hu
  let H := 2^e
  have hexp : (2^16)^e=H^16 := by
    unfold H
    rw [←pow_mul,←pow_mul,mul_comm 16]
  have low : 2048*H^16≤n := by rw [←hexp,mul_comm]; exact he
  have high : n<2^27*H^16 := by
    rw [hexp,mul_assoc] at hu
    rw [mul_comm (2^27)]
    exact hu
  have hH : 2^32≤H := by
    by_contra! h
    have hs : e+1 ≤ 32 := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
      omega
    have ub := Nat.mul_le_mul_right 2048
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)^16) hs)
    rw [←pow_mul 2 16 32,show (2048:ℕ)=2^11 by decide,←pow_add 2 (16*32) 11,
      show 16*32+11=(523:ℕ) by decide,pow_succ] at ub
    rw [show (2048:ℕ)=2^11 by decide] at hu
    exact (hu.trans_le ub).not_ge large
  have bound := scale H ⟨e,rfl⟩ hH low high
  calc
    n^3 < (2^27*H^16)^3 := Nat.pow_lt_pow_left high (by decide)
    _ = 2^(27*3)*(H^6)^8 := by
      rw [mul_pow,←pow_mul 2 27 3,←pow_mul H 16 3,←pow_mul H 6 8]
    _ ≤ 2^(27*3)*(2^60*r)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound.le _)
    _ = 2^561*r^8 := by rw [mul_pow,←pow_mul 2 60 8,←mul_assoc,←pow_add 2 (27*3) (60*8),
      show 27*3+60*8=(561:ℕ) by decide]

end WAbs

namespace WSquare
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 OMA.R_oeis_a373443_R2_H1_R1

/- Based on ddanila's small-square criterion for the discriminant.
Source: https://github.com/ddanila/lefttosolve/blob/8991408e4d560b67ed5bcda6adb63251f7278dcb/problems/a373443/README.md#small-square-divisors-of-the-discriminant
The refinement below bounds the prime factors of b separately. -/

/-- Solve the binary congruence together with 4j ≡ 1 modulo b.
The latter automatically gives the hexagonal congruence modulo b². -/
lemma root {n b D : ℕ} (hd : ∃ e : ℕ, D=2^e) (ob : Odd b)
    (lb : 3≤b) (dv : b^2 ∣ 8*n+1) :
    ∃ j : ℕ, j<D*b ∧ j*(2*j-1) ≡ n [MOD D*b^2] := by
  obtain ⟨e,rfl⟩ := hd
  have h2 := Nat.coprime_two_left.mpr ob
  have co := h2.pow_left e
  obtain ⟨x,_,hx⟩ := hex_root n e
  obtain ⟨u,hu⟩ := ob
  let y := (u+1)^2
  have hy : 4*y ≡ 1 [MOD b] := by
    symm
    have eq : 4*y=1+b*(b+2) := by unfold y; rw [hu]; ring
    rw [eq]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _)
  obtain ⟨z,zx,zy⟩ := Nat.chineseRemainder co x y
  let j := z%(2^e*b)
  have hj : j ≡ z [MOD 2^e*b] := Nat.mod_modEq _ _
  have jx := (hj.of_dvd (dvd_mul_right (2^e) b)).trans zx
  have jy := (hj.of_dvd (dvd_mul_left b (2^e))).trans zy
  refine ⟨j,Nat.mod_lt _ (by positivity),(Nat.modEq_and_modEq_iff_modEq_mul (co.pow_right 2)).mp ⟨?_,?_⟩⟩
  · refine Nat.ModEq.trans ?_ hx
    have poly (a : ℕ) : a*(2*a-1)+a=2*a^2 := by
      cases a with
      | zero => rfl
      | succ a => rw [show 2*a.succ-1=2*a+1 by omega]; ring
    apply Nat.ModEq.add_right_cancel jx
    rw [poly,poly]
    exact (jx.pow 2).mul_left 2
  · have one := (jy.mul_left 4).trans hy
    have jp : 0 < j := by
      by_contra! h
      have := one.symm
      rw [show j=0 by omega,mul_zero] at this
      have := Nat.le_of_dvd (by decide : 0 < 1) (Nat.modEq_zero_iff_dvd.mp this)
      omega
    have dj : b ∣ 4*j-1 := (Nat.modEq_iff_dvd' (by omega)).mp one.symm
    have sq : 8*(j*(2*j-1))+1=(4*j-1)^2 := by
      obtain ⟨i,ei⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
      rw [ei,show 2*(i+1)-1=2*i+1 by omega,show 4*(i+1)-1=4*i+3 by omega]
      ring
    have cd : (b^2).Coprime 8 := by
      rw [show (8:ℕ)=2^3 by decide]
      exact (h2.symm.pow_left 2).pow_right 3
    apply Nat.ModEq.cancel_left_of_coprime cd
    apply Nat.ModEq.add_right_cancel' 1
    rw [sq]
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd dj 2)).trans
      (Nat.modEq_zero_iff_dvd.mpr dv).symm

/-- Only the prime divisors of b need to fit the binary scale. -/
theorem smooth {n b D : ℕ} (hd : ∃ e : ℕ, D=2^e) (ob : Odd b) (lb : 3≤b)
    (dv : b^2 ∣ 8*n+1) (small : ∀ p : ℕ, p.Prime → p ∣ b → p≤2*D)
    (lo : 2*(D*b)^2≤n) (hi : n≤8*(D*b)^2) :
    ∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1) := by
  obtain ⟨j,hj,rj⟩ := root hd ob lb dv
  have lt : j*(2*j-1)<n := calc
    _ ≤ j*(2*j) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*j^2 := by ring
    _ < 2*(D*b)^2 := by gcongr
    _ ≤ n := lo
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp rj
  have tp : 0<t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have dp : 0<D := by obtain ⟨e,rfl⟩ := hd; positivity
  have bt : t≤2*(D*b^2) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<D*b^2 by positivity)
    calc
      D*b^2*t ≤ n := by omega
      _ ≤ 8*(D*b)^2 := hi
      _ = D*b^2*(8*D) := by ring
      _ ≤ D*b^2*(2*(D*b^2)) := by
        apply Nat.mul_le_mul_left
        have h := Nat.mul_le_mul_left D (show 4≤b^2 by nlinarith)
        nlinarith
  have cov := Upper.smooth_cover (u:=b^2) hd (by positivity)
    (fun p pp h => small p pp (pp.dvd_of_dvd_pow h))
  refine ⟨D*b^2*t,j,⟨by positivity,?_⟩,by omega⟩
  exact fun i h => extend_cover tp bt cov i (by omega)

theorem square {n b D : ℕ} (hd : ∃ e : ℕ, D=2^e) (ob : Odd b) (lb : 3≤b)
    (dv : b^2 ∣ 8*n+1) (le : b≤2*D) (lo : 2*(D*b)^2≤n) (hi : n≤8*(D*b)^2) :
    ∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1) :=
  smooth hd ob lb dv (fun _ _ h => (Nat.le_of_dvd ob.pos h).trans le) lo hi

/-- Take the largest power of two D with 2(Db)² ≤ n. -/
lemma scale {n b : ℕ} (lb : 3≤b) (lo : 2*b^2≤n) :
    ∃ D : ℕ, (∃ e : ℕ, D=2^e) ∧ 2*(D*b)^2≤n ∧ n<8*(D*b)^2 := by
  have bp : 0<2*b^2 := by positivity
  have ge : 1 ≤ n/(2*b^2) := (Nat.le_div_iff_mul_le bp).mpr (by simpa using lo)
  obtain ⟨e,he,he'⟩ := exists_nat_pow_near ge (by decide : 1 < (4:ℕ))
  rw [Nat.le_div_iff_mul_le bp] at he
  rw [Nat.div_lt_iff_lt_mul bp,pow_succ] at he'
  have h4 : 4^e=(2^e)^2 := by rw [←pow_mul,mul_comm e, pow_mul]; rfl
  rw [h4] at he he'
  exact ⟨2^e,⟨e,rfl⟩,by linarith only [he],by linarith only [he']⟩

/-- An exception with such a square divisor must have a large prime factor in b. -/
theorem exception {n b : ℕ} (ob : Odd b) (lb : 3≤b) (dv : b^2 ∣ 8*n+1)
    (lo : 2*b^2≤n) (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ n < 2*(p*b)^2 := by
  obtain ⟨D,hd,hl,hu⟩ := scale lb lo
  have big : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 2*D<p := by
    by_contra! h
    exact fail (smooth hd ob lb dv h hl hu.le)
  obtain ⟨p,pp,pb,hp⟩ := big
  refine ⟨p,pp,pb,hu.trans_le ?_⟩
  rw [show 8*(D*b)^2=2*(2*D*b)^2 by ring]
  gcongr

/-- ddanila's small-square criterion. -/
theorem small_square {n b : ℕ} (ob : Odd b) (lb : 3≤b) (dv : b^2 ∣ 8*n+1)
    (lo : 2*b^4≤n) : ∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1) := by
  by_contra fail
  have lo' : 2*b^2≤n := (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right ob.pos (by decide : 2≤4))).trans lo
  obtain ⟨p,_,pb,hi⟩ := exception ob lb dv lo' fail
  have hp := Nat.le_of_dvd ob.pos pb
  rw [show b^4=(b*b)^2 by ring] at lo
  exact hi.not_ge ((show 2*(p*b)^2≤2*(b*b)^2 by gcongr).trans lo)

end WSquare

namespace WSquare
lemma factor_residue {n b t : ℕ} (hn : n%3=2) (eq : 8*n+1=b^2*t) :
    b%2=1 ∧ t%24=17 := by
  have aux : ∀ i j : Fin 24, (i.val^2*j.val)%24=17 → i.val%2=1 ∧ j.val=17 := by
    decide +kernel
  have rem : (b^2*t)%24=17 := by rw [←eq]; omega
  have m : (b%24)^2*(t%24) ≡ b^2*t [MOD 24] :=
    ((Nat.mod_modEq b 24).pow 2).mul (Nat.mod_modEq t 24)
  obtain ⟨r,s⟩ := aux ⟨b%24,Nat.mod_lt _ (by decide)⟩ ⟨t%24,Nat.mod_lt _ (by decide)⟩
    (Eq.trans m rem)
  change b%24%2=1 at r
  exact ⟨by omega,s⟩

/-- For an exception n congruent to 2 modulo 3, every nontrivial square divisor
of the discriminant is the square of a prime. -/
lemma square_prime {n b : ℕ} (hn : n%3=2)
    (cut : ∀ u : ℕ, Odd u → 3≤u → u^2 ∣ 8*n+1 → n<2*u^4)
    (hb : 1<b) (dv : b^2 ∣ 8*n+1) :
    b.Prime ∧ n<2*b^4 ∧ ∃ t : ℕ, 8*n+1=b^2*t ∧ t%24=17 ∧ t<16*b^2 := by
  obtain ⟨t,eq⟩ := dv
  obtain ⟨ob,rt⟩ := factor_residue hn eq
  have bu := cut b (Nat.odd_iff.mpr ob) (by omega) ⟨t,eq⟩
  have upper : 2*b^2≤n := by
    have h := Nat.mul_le_mul_left (b^2) (show 17≤t by omega)
    nlinarith only [h,eq,show 1≤b^2 by exact Nat.one_le_pow _ _ (by omega)]
  have bp : b.Prime := by
    by_contra bad
    have p := Nat.minFac_prime (show b≠1 by omega)
    have d := Nat.minFac_dvd b
    have pl : b.minFac≠2 := by
      intro e
      rw [e] at d
      omega
    have po := p.odd_of_ne_two pl
    have l := p.two_le
    have lt := cut b.minFac po (by omega) ((pow_dvd_pow_of_dvd d 2).trans ⟨t,eq⟩)
    have le := Nat.pow_le_pow_left (Nat.minFac_sq_le_self (by omega : 0<b) bad) 2
    linarith only [le,lt,upper]
  refine ⟨bp,bu,t,eq,rt,?_⟩
  apply (Nat.mul_lt_mul_left (show 0<b^2 by positivity)).mp
  linarith only [eq,show n+1≤2*b^4 by omega]
end WSquare

/-- An absolute bound for any exceptional input. The variable r need not
be squarefree, and d need not be prime. -/
theorem fourth_bound {n r d : ℕ} (eq : 8*n+1=r*d^2)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    n<2^523 ∨ n^3<2^561*r^8 := by
  have pos : 0<r := Nat.pos_of_mul_pos_right (by rw [←eq];omega : 0<r*d^2)
  apply WAbs.absolute pos
  intro H bh lh low high
  by_contra! small
  obtain ⟨t,te,near⟩ := WNear.near lh low high small
  exact WDiff.narrow eq fail bh lh te near

namespace WSquare

/-- The large square case in this branch, following ddanila's normal form.
Here the cofactor is 17 modulo 24 and satisfies the fourth-difference bound. -/
theorem classify {n : ℕ} (hn : n%3=2)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    Squarefree (8*n+1) ∨ ∃ b t : ℕ, b.Prime ∧ 8*n+1=b^2*t ∧
      n<2*b^4 ∧ Squarefree t ∧ t%24=17 ∧ t<16*b^2 ∧ (n<2^523 ∨ n^3<2^561*t^8) := by
  have cut : ∀ u : ℕ, Odd u → 3≤u → u^2 ∣ 8*n+1 → n<2*u^4 := by
    intro u ou lu du
    by_contra! le
    exact fail (small_square ou lu du le)
  by_cases h : Squarefree (8*n+1)
  · exact .inl h
  unfold Squarefree at h
  push Not at h
  obtain ⟨b,hb,nb⟩ := h
  rw [Nat.isUnit_iff] at nb
  have bl : 1<b := by
    have : 0<b*b := Nat.pos_of_dvd_of_pos hb (by omega)
    have := Nat.pos_of_mul_pos_right this
    omega
  rw [←pow_two] at hb
  obtain ⟨bp,lt,t,eq,res,ub⟩ := square_prime hn cut bl hb
  refine .inr ⟨b,t,bp,eq,lt,?_,res,ub,fourth_bound (d:=b) (by rw [eq,mul_comm]) fail⟩
  intro x hx
  rw [Nat.isUnit_iff]
  by_contra ne
  have xp := Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos hx (show 0<t by omega))
  have xl : 1<x := by omega
  have dv : (b*x)^2 ∣ 8*n+1 := by
    rw [eq,mul_pow,pow_two x]
    exact Nat.mul_dvd_mul_left _ hx
  have lbx : 1<b*x := by nlinarith only [bl,xl]
  exact Nat.not_prime_mul nb ne (square_prime hn cut lbx dv).1
end WSquare

namespace WPrev
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 OMA.R_oeis_a373443_R2_H1_R1

/-- A hexagonal number modulo three is zero or one, including index zero. -/
lemma hex_not_two (x : ℕ) : x*(2*x-1)%3 ≠ 2 := by
  cases x with
  | zero => decide
  | succ i =>
    rw [show 2*i.succ-1=2*i+1 by omega,Nat.mul_mod]
    have hi := Nat.mod_lt i (by decide : 0 < 3)
    rw [Nat.add_mod i 1, Nat.add_mod (2*i) 1,Nat.mul_mod 2 i]
    interval_cases i%3 <;> decide

/-- At k−h the quotient is odd and below 30h, so the cofactor
from Upper.bigPrime is at most three. The residue of n excludes three. -/
theorem prime {h k p n : ℕ} (hh : ∃ e : ℕ, h=2^e) (lo : 200≤h)
    (lk : h≤k) (kh : k<2*h) (lp : 4*h<p) (up : p≤4*k+4*h-1)
    (en : n=k*(2*k-1)+2*h*p) (res : n%3=2)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    ∃ m : ℕ, m.Prime ∧ 10*h < m ∧ m+2*h+1=2*p+4*k := by
  let m := 2*p+4*k-(2*h+1)
  have em : m+2*h+1=2*p+4*k := by unfold m; omega
  have low : 10*h < m := by omega
  have cap : m≤30*h := by omega
  have shift : n=(k-h)*(2*(k-h)-1)+h*m := by
    have e := hex_add (k-h) h (by omega)
    rw [show k-h+h=k by omega] at e
    rw [en,e]
    have aux : 2*p+(4*(k-h)+2*h-1)=m := by omega
    linear_combination h*aux
  have nd : ¬3 ∣ m := by
    rintro ⟨u,eu⟩
    rw [eu,show h*(3*u)=3*(h*u) by ring] at shift
    have := hex_not_two (k-h)
    omega
  have bad : ¬IsPractical (h*m) := fun hf => fail ⟨_,k-h,hf,shift.trans (add_comm _ _)⟩
  obtain ⟨c,P,er,pp,cp,_,big⟩ :=
    Upper.bigPrime hh (by omega) (by omega) (cap.trans (by nlinarith)) bad
  have lt : c<4 := by
    by_contra! hc
    have h₁ := Nat.mul_lt_mul_of_pos_left big cp
    have h₂ := Nat.mul_le_mul_left (2*h) (Nat.pow_le_pow_left hc 2)
    nlinarith only [h₁,h₂,er,cap,lo]
  have one : c=1 := by interval_cases c <;> omega
  rw [one,one_mul] at er
  exact ⟨m,er.symm ▸ pp,low,em⟩

end WPrev

namespace WFive
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

/-- Following ddanila's shifts: when the residue of n modulo five is
0 or 1, the hexagonal polynomial takes that value twice. The nonzero
quotients at k, k+v and k+2v leave k+3v and k+4v as the two roots.
Here x,y,z are the residues of v,k,p respectively. -/
lemma residues : ∀ x y z : ZMod 5, x ≠ 0 → z ≠ 0 →
    2*z+1 ≠ 4*y+4*x → 4*z+1 ≠ 4*y+2*x →
    (y*(2*y-1)+4*x*z=0 ∨ y*(2*y-1)+4*x*z=1) → y+x=4 ∧ z+x=0 := by
  decide +kernel

lemma practical_five {D t : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 3 ≤ D)
    (ht : 0<t) (up : t≤2*(D*5)) : IsPractical (D*(5*t)) := by
  obtain ⟨e,rfl⟩ := hd
  rw [←mul_assoc]
  refine ⟨by positivity,fun i hi => ?_⟩
  exact extend_cover ht up (extend_cover (by decide) (by omega) (binary_cover e)) i (by omega)

/-- The two available roots conflict with primality at k+3v or
produce a practical remainder at k−v or k−2v. -/
theorem exclude {v k p q r n : ℕ} (hv : ∃ e : ℕ, v=2^e) (lo : 128≤v)
    (kh : k<4*v) (pp : p.Prime) (lp : 8*v<p) (qp : q.Prime) (lq : 4*v<q)
    (eq : q+4*k+4*v=2*p+1) (rp : r.Prime) (lr : 2*v<r) (er : r+4*k+2*v=4*p+1)
    (right : 12*k+18*v<4*p+3 → ∃ w : ℕ, w.Prime ∧ 2*v<w ∧ w+12*k+18*v=4*p+3)
    (en : n=k*(2*k-1)+4*v*p)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    n%5=2 ∨ n%5=3 ∨ n%5=4 := by
  by_contra bad
  have nv : (v : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    obtain ⟨e,rfl⟩ := hv
    exact fun dv => (by decide : ¬5 ∣ 2) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow dv)
  have not5 (m : ℕ) (hp : m.Prime) (hm : 5 < m) : ¬5 ∣ m := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp dv
    omega
  have nz (m : ℕ) (hp : m.Prime) (hm : 5 < m) : (m : ZMod 5) ≠ 0 :=
    fun e => not5 _ hp hm ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have hq : 2*(p : ZMod 5)+1 ≠ 4*k+4*v := by
    have e := congrArg (Nat.cast : ℕ → ZMod 5) eq
    push_cast at e
    intro h
    apply nz q qp (by omega)
    linear_combination e+h
  have hr : 4*(p : ZMod 5)+1 ≠ 4*k+2*v := by
    have e := congrArg (Nat.cast : ℕ → ZMod 5) er
    push_cast at e
    intro h
    apply nz r rp (by omega)
    linear_combination e+h
  have hn : (n : ZMod 5) = k*(2*k-1)+4*v*p := by
    rw [en]
    cases k with
    | zero => simp
    | succ a =>
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)]
      push_cast
      rfl
  have small : (n : ZMod 5) = 0 ∨ (n : ZMod 5) = 1 := by
    rcases (show n%5=0 ∨ n%5=1 by omega) with h|h
    · left; simpa using (ZMod.natCast_eq_natCast_iff n 0 5).mpr h
    · right; simpa using (ZMod.natCast_eq_natCast_iff n 1 5).mpr h
  rw [hn] at small
  obtain ⟨a,b⟩ := residues _ _ _ nv (nz p pp (by omega)) hq hr small
  have km : k+v ≡ 4 [MOD 5] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using a)
  have pm : p+v ≡ 0 [MOD 5] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using b)
  unfold Nat.ModEq at km pm
  have cut : 4*p+3 ≤ 12*k+18*v := by
    by_contra! h
    obtain ⟨w,wp,lw,ew⟩ := right h
    exact not5 w wp (by omega) (by omega)
  apply fail
  by_cases lk : k < 2*v
  · let t := (4*p+4*k-(2*v+1))/5
    have et : 5*t+2*v+1=4*p+4*k := by unfold t;omega
    refine ⟨_,k-v,practical_five hv (by omega) (show 0<t by omega) (by omega),?_⟩
    have e := hex_add (k-v) v (by omega)
    rw [show k-v+v=k by omega] at e
    rw [en,e]
    have aux : 4*p+(4*(k-v)+2*v-1)=5*t := by omega
    linear_combination v*aux
  · have hd : ∃ e : ℕ, 2*v=2^e := by
      obtain ⟨e,rfl⟩ := hv
      exact ⟨e+1,by rw [pow_succ,mul_comm]⟩
    let t := (2*p+4*k-(4*v+1))/5
    have et : 5*t+4*v+1=2*p+4*k := by unfold t;omega
    refine ⟨_,k-2*v,practical_five hd (by omega) (show 0<t by omega) (by omega),?_⟩
    have e := hex_add (k-2*v) (2*v) (by omega)
    rw [show k-2*v+2*v=k by omega] at e
    rw [en,e]
    have aux : 2*p+(4*(k-2*v)+2*(2*v)-1)=5*t := by omega
    linear_combination 2*v*aux

end WFive

namespace WNoFive
open Finset OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

lemma seven_cover {n j D t : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 64 ≤ D)
    (pos : 0<t) (div : 7 ∣ t) (hi : t ≤ 110*D)
    (eq : n=j*(2*j-1)+D*t) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  have lt : j*(2*j-1) < n := by rw [eq];exact Nat.lt_add_of_pos_right (by positivity)
  refine via_cover (B := D*7) (A := 16*D-7) (by omega) (by omega) ?_ ?_ lt ?_
  · exact fun m hm => UFive.prime_cover hd (by decide) (by decide) (by omega) m (by omega)
  · rw [Nat.modEq_iff_dvd' lt.le,eq,Nat.add_sub_cancel_left]
    exact Nat.mul_dvd_mul_left D div
  · rw [eq, mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left D (by omega)) _

lemma split_v {v : ℕ} (hv : ∃ e : ℕ, v=2^e) (lo : 128 ≤ v) :
    ∃ D : ℕ, (∃ e : ℕ, D=2^e) ∧ v=2*D := by
  obtain ⟨e,rfl⟩ := hv
  cases e with
  | zero => norm_num at lo
  | succ e => exact ⟨2^e,⟨e,rfl⟩,pow_succ' _ _⟩

theorem no_five {v k p n : ℕ} (hv : ∃ e : ℕ, v=2^e) (lo : 128 ≤ v)
    (kh : k<4*v) (lp : 8*v<p) (up : p≤4*k+8*v-1) (en : n=k*(2*k-1)+4*v*p)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    ¬ 7 ∣ (4*p+4*k-(2*v+1)) := by
  intro div
  apply fail
  by_cases h : v ≤ k
  · obtain ⟨j,rfl⟩ : ∃ j, k=j+v := ⟨k-v,by omega⟩
    obtain ⟨t,ht⟩ : ∃ t, t+2*v+1=4*p+4*(j+v) := ⟨4*p+4*(j+v)-(2*v+1),by omega⟩
    refine seven_cover (j := j) (t := t) hv (by omega) (by omega) (by omega) (by omega) ?_
    rw [en]
    linear_combination hex_poly (j+v) - hex_poly j - v*ht
  · obtain ⟨D,hd,rfl⟩ := split_v hv lo
    obtain ⟨t,ht⟩ : ∃ t, t+20*k+50*D=8*p+5 := ⟨8*p+5-(20*k+50*D),by omega⟩
    refine seven_cover (j := k+5*D) (t := t) hd (by omega) (by omega) (by omega) (by omega) ?_
    rw [en]
    linear_combination hex_poly k - hex_poly (k+5*D) - D*ht

theorem no_three {v k p n : ℕ} (hv : ∃ e : ℕ, v=2^e) (lo : 128 ≤ v)
    (kh : k<4*v) (lp : 8*v<p) (up : p≤4*k+8*v-1) (en : n=k*(2*k-1)+4*v*p)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) (cut : 4*p+3≤12*k+18*v) :
    ¬ 2*p+4*k ≡ 4*v+1 [MOD 7] := by
  intro div
  unfold Nat.ModEq at div
  apply fail
  by_cases h : 2*v ≤ k
  · obtain ⟨j,rfl⟩ : ∃ j, k=j+2*v := ⟨k-2*v,by omega⟩
    obtain ⟨t,ht⟩ : ∃ t, t+4*v+1=2*p+4*(j+2*v) := ⟨2*p+4*(j+2*v)-(4*v+1),by omega⟩
    have hd : ∃ e : ℕ, 2*v=2^e := by
      obtain ⟨e,he⟩ := hv
      exact ⟨e+1,by rw [he,pow_succ']⟩
    refine seven_cover (j := j) (t := t) hd (by omega) (by omega) (by omega) (by omega) ?_
    rw [en]
    linear_combination hex_poly (j+2*v) - hex_poly j - (2*v)*ht
  · obtain ⟨D,hd,rfl⟩ := split_v hv lo
    obtain ⟨t,ht⟩ : ∃ t, t+12*k+18*D=8*p+3 := ⟨8*p+3-(12*k+18*D),by omega⟩
    refine seven_cover (j := k+3*D) (t := t) hd (by omega) (by omega) (by omega) (by omega) ?_
    rw [en]
    linear_combination hex_poly k - hex_poly (k+3*D) - D*ht

end WNoFive

namespace WFinite
open OMA.R_oeis_a373443_R2 OMA.S_oeis_a373443

private lemma pass {x : ℕ} (h : x.Prime) (l : 251 < x) :
    x.Coprime (Nat.factorial 251) := by
  exact h.coprime_iff_not_dvd.mpr (by
    intro hd
    have := (h.dvd_factorial).mp hd
    omega)

-- Set a bit for each candidate that survives division by the small primes.
private lemma maskbit {f : ℕ → Bool} {n i : ℕ} (hi : i < n)
    (h : f i = true) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun a mask =>
      if f a then mask ||| 2^a else mask) n).testBit i = true := by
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

/-- Write p = 4h+1+2i, splitting i=3v+g. Then q and r depend on i−k and
2i−k respectively, the positive w on 2v−k for each fixed g, and the left
quotient on 2i+k. Shift and intersect the four masks before testing the
small-cofactor condition or looking up a witness. -/
private lemma sweep {h k p q r D L : ℕ}
    (small : h=256 ∨ h=512)
    (kh : k<2*h) (hp : p.Prime) (lp : 4*h<p) (up : p≤4*k+4*h-1)
    (hq : q.Prime) (lq : 2*h<q) (eq : q+4*k+2*h=2*p+1)
    (hr : r.Prime) (lr : h<r) (er : r+4*k+h=4*p+1)
    (hw : 12*k+9*h < 4*p+3 → ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3)
    (hs : h ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧
      (d=1 ∨ d=5 ∨ d=7))
    (hd : ∃ e : ℕ, D=2^e)
    (fam : let n := k*(2*k-1)+2*h*p
      ∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
        ∀ i, let b := k%D+D*i.val
             n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
               2*D*c i<P i ∧ 3*h<P i ∧
               (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1))
    (bottom : 1332329 < k*(2*k-1)+2*h*p)
    (m5 : let n := k*(2*k-1)+2*h*p
          n%5=2 ∨ n%5=3 ∨ n%5=4)
    (cert : ℕ → ℕ × ℕ × ℕ × ℕ)
    (checked :
    let sieve := fun (m : ℕ) (f : ℕ → Bool) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun a mask =>
        if f a then mask ||| 2^a else mask) m
    ∀ g : Fin 3,
    let Q := sieve (6*h) (fun a => decide (Nat.gcd (22*h-1-4*a) (Nat.factorial 251) = 1))
    let R := sieve (10*h) (fun a => decide (Nat.gcd (47*h+1-4*a) (Nat.factorial 251) = 1))
    let W := sieve (5*h) (fun a => let w := 43*h-5+8*g.val-12*a
      decide (w=0 ∨ (h<w ∧ Nat.gcd w (Nat.factorial 251) = 1)))
    let S := sieve (10*h) (fun a => let s := 15*h+3+4*a
      decide (Nat.gcd s (Nat.factorial 251) = 1 ∨
        (s%5=0 ∧ 25*h<s ∧ Nat.gcd (s/5) (Nat.factorial 251) = 1) ∨
        (s%7=0 ∧ 49*h<s ∧ Nat.gcd (s/7) (Nat.factorial 251) = 1)))
    ∀ v : ℕ, v < (4*h+2)/3 →
    let i := 3*v+g.val
    i < 4*h →
    let p := 4*h+1+2*i
    Nat.gcd p (Nat.factorial 251) = 1 →
    let lo := i/2+1
    let hi := min (2*h) (h+i+1)
    let mask := (((Q >>> (4*h-1-i)) &&& (R >>> (8*h-1-2*i)) &&&
      (W >>> (3*h-1-2*v)) &&& ((S >>> (2*i)) ||| (2^(h/2)-1))) % 2^hi) >>> lo
    let check := fun j : ℕ =>
      let k := j+lo
      let n := k*(2*k-1)+2*h*p
      decide (1332329 < n → 2 ≤ n%5 →
        (∀ a : Fin (3*L/4), let z := k%D+D*a.val
          Nat.gcd ((n-z*(2*z-1))/D) (Nat.factorial 251) < 4*L) →
        let (b,e,x,t) := cert n
        0 < x ∧ x ≤ 2*2^e ∧ 0 < t ∧ t ≤ 2*(2^e*x) ∧
          n = 2^e*x*t + b*(2*b-1))
    Nat.rec (motive := fun _ => ℕ → Bool) (fun m => m == 0)
      (fun _ tail m => if m = 0 then true else check m.log2 && tail (m % 2^m.log2))
      48 mask = true) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+2*h*p=a+b*(2*b-1) := by
  have hh : 256 ≤ h ∧ h%2=0 := by clear * - small; rcases small with h|h <;> omega
  clear small
  have odd : p%2 ≠ 0 := fun bad =>
    (show 2 ≠ p by clear * - hh lp; omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero bad))
  let i := (p-4*h-1)/2
  have pi : 4*h+1+2*i = p := by clear * - odd i lp; dsimp [i]; omega
  clear_value i
  have hi : i<4*h := by clear * - kh up pi; omega
  let v := i/3
  let g := i%3
  have gl : g<3 := by dsimp [g]; omega
  have vl : v<(4*h+2)/3 := by clear * - hi v; dsimp [v]; omega
  have ig : 3*v+g = i := by dsimp [v,g]; omega
  clear_value v g
  let lo := i/2+1
  have kl : lo ≤ k := by clear * - lo pi up; dsimp [lo]; omega
  have ku : k < min (2*h) (h+i+1) := by clear * - kh lq eq pi; omega
  have eQ : 22*h-1-4*(4*h-1-i+k) = q := by clear * - hi pi eq; omega
  have eR : 47*h+1-4*(8*h-1-2*i+k) = r := by clear * - hi pi er; omega
  have eW : 43*h-5+8*g-12*(3*h-1-2*v+k) = 4*p+3-(12*k+9*h) :=
    by clear * - hi hh pi ig; omega
  have eS : 15*h+3+4*(2*i+k) = 4*p+4*k-(h+1) := by clear * - hh pi; omega
  have Q := maskbit (f := fun a => decide (Nat.gcd (22*h-1-4*a) (Nat.factorial 251) = 1))
    (show 4*h-1-i+k < 6*h by clear * - kh; omega)
    (by rw [eQ]; exact decide_eq_true (pass hq (by clear * - lq hh; omega)))
  have R := maskbit (f := fun a => decide (Nat.gcd (47*h+1-4*a) (Nat.factorial 251) = 1))
    (show 8*h-1-2*i+k < 10*h by clear * - kh; omega)
    (by rw [eR]; exact decide_eq_true (pass hr (by clear * - lr hh; omega)))
  have W := maskbit (f := fun a => let w := 43*h-5+8*g-12*a
      decide (w=0 ∨ (h<w ∧ Nat.gcd w (Nat.factorial 251) = 1)))
    (show 3*h-1-2*v+k < 5*h by clear * - kh; omega)
    (by
      apply decide_eq_true
      rw [eW]
      by_cases e : 12*k+9*h < 4*p+3
      · obtain ⟨w,pw,lw,ew⟩ := hw e
        rw [show 4*p+3-(12*k+9*h) = w by clear * - ew; omega]
        exact Or.inr ⟨lw,pass pw (by clear * - hh lw; omega)⟩
      · exact Or.inl (by clear * - e; omega))
  have S := fun (hl : h≤2*k) => maskbit (f := fun a => let s := 15*h+3+4*a
      decide (Nat.gcd s (Nat.factorial 251) = 1 ∨
        (s%5=0 ∧ 25*h<s ∧ Nat.gcd (s/5) (Nat.factorial 251) = 1) ∨
        (s%7=0 ∧ 49*h<s ∧ Nat.gcd (s/7) (Nat.factorial 251) = 1)))
    (show 2*i+k < 10*h by clear * - hi kh; omega)
    (by
      apply decide_eq_true
      rw [eS]
      obtain ⟨d,s,ps,ls,es,hd⟩ := hs hl
      rcases hd with rfl|rfl|rfl
      · left
        rw [show 4*p+4*k-(h+1) = s by clear * - es; omega]
        exact pass ps (by clear * - ls hh; omega)
      · right; left
        rw [show 4*p+4*k-(h+1) = 5*s by clear * - es; omega]
        refine ⟨by clear * - s; omega, by clear * - ls; omega, ?_⟩
        rw [show 5*s/5=s by clear * - s; omega]
        exact pass ps (by clear * - ls hh; omega)
      · right; right
        rw [show 4*p+4*k-(h+1) = 7*s by clear * - es; omega]
        refine ⟨by clear * - s; omega, by clear * - ls; omega, ?_⟩
        rw [show 7*s/7=s by clear * - s; omega]
        exact pass ps (by clear * - ls hh; omega))
  have row := checked ⟨g,gl⟩ v vl
  dsimp only at row
  rw [ig,pi] at row
  have ok := every_bit (n := 48) (j := k-lo) (check := fun j : ℕ =>
      let k := j+lo
      let n := k*(2*k-1)+2*h*p
      decide (1332329 < n → 2 ≤ n%5 →
        (∀ a : Fin (3*L/4), let z := k%D+D*a.val
          Nat.gcd ((n-z*(2*z-1))/D) (Nat.factorial 251) < 4*L) →
        let (b,e,x,t) := cert n
        0 < x ∧ x ≤ 2*2^e ∧ 0 < t ∧ t ≤ 2*(2^e*x) ∧
          n = 2^e*x*t + b*(2*b-1)))
      (row hi (pass hp (by clear * - lp hh; omega))) (by
    rw [Nat.testBit_shiftRight, Nat.add_sub_of_le kl]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, Q, R, W, decide_eq_true ku, Bool.true_and, Bool.and_true]
    by_cases hl : h ≤ 2*k
    · rw [Bool.or_eq_true]
      exact Or.inl (S hl)
    · simp [show k<h/2 by clear * - hl hh; omega])
  dsimp only at ok
  rw [Nat.sub_add_cancel kl] at ok
  have check := of_decide_eq_true ok
  have red : ∀ j : Fin (3*L/4), let z := k%D+D*j.val
      Nat.gcd ((k*(2*k-1)+2*h*p-z*(2*z-1))/D) (Nat.factorial 251) < 4*L := by
    obtain ⟨d,dd⟩ := hd
    have dp : 0 < D := by rw [dd]; positivity
    obtain ⟨c,T,_,f⟩ := fam
    intro j
    obtain ⟨rel,pt,cp,bc,_,large,_⟩ := f j
    dsimp only at rel ⊢
    have ht := pass pt (by clear * - large hh; omega)
    rw [rel, Nat.add_sub_cancel_left, Nat.mul_assoc D, Nat.mul_div_cancel_left _ dp,
      ht.gcd_mul_right_cancel]
    exact lt_of_le_of_lt (Nat.gcd_le_left _ cp) bc

  have hcert := check bottom (by clear * - m5; dsimp only at m5; omega) red
  obtain ⟨z,e,a,t,hz⟩ : ∃ z e a t, cert (k*(2*k-1)+2*h*p) = (z,e,a,t) := by
    obtain ⟨z,e,a,t⟩ := cert (k*(2*k-1)+2*h*p)
    exact ⟨z,e,a,t,rfl⟩
  rw [hz] at hcert
  try dsimp only at hcert
  obtain ⟨ha,hA,ht,hT,he⟩ := hcert
  refine ⟨2^e*a*t, z, ⟨by positivity, ?_⟩, he⟩
  intro m hm
  exact extend_cover ht hT (extend_cover ha hA (binary_cover e)) m (by clear * - hm; omega)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem small {h k p q r D L : ℕ}
    (small : h=256 ∨ h=512)
    (kh : k<2*h) (hp : p.Prime) (lp : 4*h<p) (up : p≤4*k+4*h-1)
    (hq : q.Prime) (lq : 2*h<q) (eq : q+4*k+2*h=2*p+1)
    (hr : r.Prime) (lr : h<r) (er : r+4*k+h=4*p+1)
    (hw : 12*k+9*h < 4*p+3 → ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3)
    (hs : h ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧
      (d=1 ∨ d=5 ∨ d=7))
    (hd : ∃ e : ℕ, D=2^e) (hl : ∃ e : ℕ, L=2^e)
    (size : h=D*L) (dl : 8*L^2 ≤ D) (du : D ≤ 32*L^2)
    (fam : let n := k*(2*k-1)+2*h*p
      ∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
        ∀ i, let b := k%D+D*i.val
             n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
               2*D*c i<P i ∧ 3*h<P i ∧
               (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1))
    (bottom : 1332329 < k*(2*k-1)+2*h*p)
    (m5 : let n := k*(2*k-1)+2*h*p
          n%5=2 ∨ n%5=3 ∨ n%5=4) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+2*h*p=a+b*(2*b-1) := by
  -- The first table gives a 12-bit displacement for each residue n mod 509.
  -- The second gives a 22-bit candidate at the displaced index n mod 1021.
  -- Read low to high, the fields are b (11 bits), e-4 (3 bits) and
  -- (x-1)/2 (8 bits). Both tables are hints. The kernel checks the
  -- equation and both multiplier bounds for every surviving n.
  refine sweep small kh hp lp up hq lq eq hr lr er hw hs hd fam bottom m5
    (fun n =>
      let offsets : ℕ := 0x2a00001b00000200b00000100d00800000000000500b03000001200001100000300001400000001400800100700200200200800201e00800000200800001f00000000101600000001002a00000300200100001301400001b00601400301e00200400000001400001200200000001500100000200000000000400001300b00300300000301600500200000400100700300000400c00000b00000d00100200000600000300000400200400300900500800000500000000000000a01600700200300000100001000300200e00000000000100e00100000200000500000100100002a00300100b00300600000900600800300400000400100500d00000100000000000000500c00100000500400100000100300700600400000f00900000600800100600201200100000400000700100000000300100200001600000200000000000200201600100000100100100100300000000900200500100000100000201000e00800300400100900000500d00200000001000100000000100000300000101000000100000e00000500900101600800000100602900000000200000c00000100000100000400300000100000200000a00000000200c00200100000000000000000000000000100000000100001400000100000000100100000000000000000600000000100400500000000000000000700300000000100000f00000100000000000000200400000000000000000000000200200000a00200000000b00000000200000000300000000000500500000000600000000000c01600600000200300200000100100000400500000200000000300700800000000100000000300000b00000800000000000200400000100000500000200200000000100000400000000000000100100000000000600200300000100000400300500000400a00000300000400200100000000700200600002900200300000300000000000200100400000000100000000000100001200200000000000400100200000000000000300400000600000400000000000001300000000000f000000011000001000
      let codes : ℕ := 0x210af1a4a74390450000002d07d00000000000000000000000b46ec250eb1246205c8cb1220d42101a1541243d3800560109100e0e20d45c82014221c9101c0b480078885172194e102d1d241c250393043645c8681e209c5487b364cc82d0120e40a400000066058160b41a24f8490ad1522a8790061d20d8f10210b4154000003840ac5d0951a2094000001d41645105f000000250111747005100e1467c4748bb1d219c0000009403c788781e230851001354150508341e20a4250050663445089b15212821107000000f1092000000000001d215000000000000000001a260c3d0b80000004907b1421b0790161722a05101d1420b4198da1d2728510d21446f4490aa1e4630cd1211720d05107c3841383925b0841fc5517b1d4450688c9122b88e10ec000000690c31a22bc5c82f00000015816000000000000842c0c90b13f4260688231a4074000001442fc250220f201c5487f000000fd0b4324018550fb0000003d0552442f0750a6068298749431e262c2d0ab3642608609c1540a8750f90e246c690820560585c8c41a2148510c5274050488740841ac49a7f1d20b4750a6244028b10b11441049112b0660843d0511d48386907e1d20505081b14407c158163341fc1586a0562005085117273c50815056010688812141e45481f1e2060510570e4ae03d1071d2008491fb0b41d85c80206674c250a21220d4e10453f46a45084b1a40bc1580c0000005485f1d4058489e2066020852081242b0cd09d0e42d45ca9a000000000001520dc690352346045480b1e41943d0a31e216438810304a9c788da3342089e9ee244248508761a2158788831a2258550303f42e85509c3242c0548400661c8a5175122030b10790b4380788613847905e0ae0e418c19939214170688531a200cd51be1821505482d12471c5d0150941c0489121a20682d0311a4320198a40ba6b4158370663e87889017207c210211e42f04900c1e2410388a91525380000008410c3907d3040206883c17203085058000000000000b407074858274454158d9096dc82d0980560641585c1d2180d90e73f40746921e1440b4c90730000000000005622cd908f06642c390e50000001a993066100910463f4188490333245b4cd07e1e211c488a70e47ac8da7e0f20d0850d20841743d02d0b4190690240660dcc113a26426819801000000000000f40743d0d20562041987e0b41a4229980000002d06e1a40648d0270000004902e00000000000000000158751a218015821000000000000660745485200000000000000000000000b40d0748740b419c510561e2034000000f43bc199692c40f41989b3840841983c214164692cd1d2250198e512418c15846182014548851d20c4548090b44206104a3040ec211211421d45d0d6172178158540b43e47509e2141342d03a3640b8511761d2444d90681d40107489e17432c788980e2074160f51420ec5d00406614c211031d44c42d09a244f0854849142144000000000002d0bb144070e101d000000851290b4564000000b419c74a14124060000001743102d17e000000198e2172114000001740a4e112433421c7501d1721786083f1d2464910130000003d02c0b41b05c816000000000001e20902d03315a73c00000000000000001722702518414200c608331567d47909e000000fd03a32418c00000364368198330000007882f000000490af14400c000000f40f0160ba0661d0c9a3c35402c5c8731240f4488160941e85103f1542e0549641723f02129f1840b0689e2038040fd04e38413c4887c1541c8788731e203d059a31d414cc90160000002d0261d20003d02100000000000304050390380f42bc8d14d1d20d00000015412000000000000000000000000000000000000000214030000001240f0c10541540a02500f1d21d83d07d1a25c074821154310a503a142804a50432c40183901c05619c509aa2141f01987d0f822c610311e21a0509641746f0750481e23d05d124094000250391e44380000026417c869b700000054943122130b1a5c0b4798390ce1540fc750671a4008508161a243c3d1f51442842d04517a6bc391150943d45c8960664dc390041d21305c87f0f218c7895a1a4268690203841c47880f1e2170c900d0b40b0688171a2930252081723e82d064234580508051e211c2507f3245dc791a33f40d4b105412202000000066028859e60000007493100000000000142048000000e433c000000000000000000000048a33000000000001420403d13c000000000001a42045103c1441107880221426c548291e2074850141b21f02d0e91d44087507f0e4324788303641b4cd03c3641bc5c90a1d44d8a501c384474392243342c8688981a21541992e1e21b0250b30940dc4902f000000000000b4134d90991a208c000001721cc000001e2038159d42940f4198011240b43917927436874868000000750353c453c550280360aca503f1d205c2d0730e42005d0470b4088198211520a8789a406643c552170b4740550322940142d036084130250340e4128390f01a411c5c882000000210772442609101e1721208d06b0000000000012222cb10bb33414815850000000000001a42c4fd0181a4000688860b41bc00000152034ed07b0e21748d2930f45e85102e000000b1003144248491e11d22305d0720f428451110172208c90193345c85088c00000000000000000d90111e22788d017264200fd182000000511130661c0000002740b47481909469c850520b47247483d0942e85d2780381c82d02a2942f02d0b624409c788260660f43d02f1d439c688061d204cd50a71420d4690420665903d0970583d80000017416068868152428000001d2008000002741ec50854000000490a0234244000003c69008505a000000388f21d24dc00000000000608b30000002102a000000e11a20b45d0000001e228054803000000212311d2a909d2130f41dcc10cb2343b44902914200c510b41d2638a51550b434878874000000000001d210c000000361e4000000000000000009424c000000e407c000000000002507b0000007486b0000009d1960383503d02d0983902d0cf2342687880a0f408c0e0dd1220283d0c71a21a05c82d0e48f87923a00000051061142208000003845d8000000842548516e1e41d41593714213400000152148491a83640c0b10da0662285c83c2344ec7486e3540a0190343f4290c90242145d8508101246c88d005000000000001422547498812228c8d04d0f41345087a0f4240509fc0682f000000000000000000e4664548000f2580250590b40f000000000000c10510f20f049097214140a51d61441786c8c21720d46902c1d25045d0382945d455a761d427c3d10b14205c000001520d05084b2145b4788c72342d4789773042c0790620b40142d04617254c1587a214054d903d1226c4508512c40f485b27246760608090665d85480a3541b0d50680560b4390ee1a4228488390b4084fd030214018390321240ec0000027408c00000056a88000000b696000000000000220a3000000000000000001985c096668000001220d02508b0661e0510f73f404cfd0320948dcd90231747b87903906600c548cf0000009d014000000548410e41046901f0381ac169950b4298000001444b85d0ea00000000000000000789131d4028689b81a20143d01d3845a03c8481a41d8210190f4154851d41420a0788782941141997a2440a00000000000000000000000000001b4178250260842245c836066404e11b2124618d903a1440fc548150f2580d50250843445501c0f2044510b82442fc5510d000000000000f4110548bb154018608a8124010790003343e44883b08461c39162000000d90210e414000000000000000000940d4000002140702d01d18405ca506d
      let offset := (offsets >>> (12*(n%509)))%4096
      let code := (codes >>> (22*((n+offset)%1021)))%4194304
      let b := code%2048
      let e := 4+(code/2048)%8
      let x := 2*(code/16384)+1
      (b,e,x,(n-b*(2*b-1))/(2^e*x))) ?_
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨l,rfl⟩ := hl
  rw [← pow_mul,show 8=(2:ℕ)^3 by decide,← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at dl
  rw [← pow_mul,show 32=(2:ℕ)^5 by decide,← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at du
  rw [← pow_add] at size
  clear * - small dl du size
  rcases small with rfl|rfl
  all_goals
    have E := Nat.pow_right_injective (a:=2) (by decide)
    first | have X : d+l = 8 := E (by exact size.symm)
          | have X : d+l = 9 := E (by exact size.symm)
    have el : l = (d+l-3)/3 := by omega
    rw [X] at el
    have ed : d = (d+l) - l := by omega
    rw [X] at ed
    rw [ed, el]
    intro sieve g
    unfold sieve
    fin_cases g <;> apply all_i <;> decide +kernel

end WFinite


namespace WPrime
lemma residue {h k p q r n : ℕ} (he : ∃ e : ℕ, h=2^e) (lo : 200≤h)
    (pp : p.Prime) (lp : 4*h<p) (qp : q.Prime) (lq : 2*h<q)
    (eq : q+4*k+2*h=2*p+1) (rp : r.Prime) (lr : h<r)
    (er : r+4*k+h=4*p+1) (en : n=k*(2*k-1)+2*h*p) : n%3=2 := by
  have nz {x : ℕ} (px : x.Prime) (lx : 3<x) : (x : ZMod 3)≠0 := fun bad =>
    (show 3 ≠ x by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three px).mp
      ((ZMod.natCast_eq_zero_iff x 3).mp bad))
  have nh : (h : ZMod 3) ≠ 0 := by
    obtain ⟨i,rfl⟩ := he
    push_cast
    exact pow_ne_zero _ (by decide : (2 : ZMod 3)≠0)
  have ep := congrArg (Nat.cast : ℕ → ZMod 3) eq
  have em := congrArg (Nat.cast : ℕ → ZMod 3) er
  have ex := congrArg (Nat.cast : ℕ → ZMod 3) (hex_poly k)
  push_cast at ep em ex
  have f : ∀ a b c : ZMod 3, a≠0 → c≠0 → 2*c+1-4*b-2*a≠0 → 4*c+1-4*b-a≠0 →
      2*b^2-b+2*a*c=2 := by decide +kernel
  have e := f h k p nh (nz pp (by omega))
    (by rw [show 2*(p:ZMod 3)+1-4*k-2*h=q by linear_combination ep.symm]; exact nz qp (by omega))
    (by rw [show 4*(p:ZMod 3)+1-4*k-h=r by linear_combination em.symm]; exact nz rp (by omega))
  change n ≡ 2 [MOD 3]
  apply (ZMod.natCast_eq_natCast_iff n 2 3).mp
  rw [en]
  push_cast
  linear_combination e + ex
end WPrime

namespace WSeven
/- Among the seven shifts measured from k+4v, indices 2, 3 and 4 are ruled out
by the three prime quotients. The remaining two exclusions leave adjacent roots. -/
set_option maxHeartbeats 1800000 in
theorem table : ∀ x y z : ZMod 7, x ≠ 0 → z ≠ 0 → 2*z+1 ≠ 4*y+4*x →
    4*z+1 ≠ 4*y+2*x → 4*z+4*y ≠ 2*x+1 →
    (4*z+3 = 12*y+18*x → 2*z+4*y ≠ 4*x+1) →
    let d := 8*(2*y^2-y+4*x*z)+1
    d=0 ∨ d=3 ∨ d=5 ∨ d=6 ∨
    (d=4*x^2 ∧ z+1=4*y+8*x ∧ (4*z+3=12*y+18*x ∨ 2*z+4*y=4*x+1)) := by
  decide +kernel
end WSeven

namespace WSeven
theorem seven {v k p q r n : ℕ} (hv : ∃ e : ℕ, v=2^e) (lo : 128 ≤ v)
    (pp : p.Prime) (lp : 8*v<p) (qp : q.Prime) (lq : 4*v<q)
    (eq : q+4*k+4*v=2*p+1) (rp : r.Prime) (lr : 2*v<r)
    (er : r+4*k+2*v=4*p+1) (en : n=k*(2*k-1)+4*v*p)
    (no5 : ¬ 7 ∣ (4*p+4*k-(2*v+1)))
    (no6 : 4*p+3 ≤ 12*k+18*v → ¬ 7 ∣ (2*p+4*k-(4*v+1)))
    (right : 12*k+18*v<4*p+3 → ∃ w : ℕ, w.Prime ∧ 2*v<w ∧ w+12*k+18*v=4*p+3) :
    n%7=2 ∨ n%7=4 ∨ n%7=5 ∨ n%7=6 ∨
    ((8*n+1)%7=(4*v^2)%7 ∧ (p+1)%7=(4*k+8*v)%7 ∧
    ((4*p+3)%7=(12*k+18*v)%7 ∧ 4*p+3≤12*k+18*v ∨ (2*p+4*k)%7=(4*v+1)%7)) := by
  have nz {x : ℕ} (px : x.Prime) (lx : 7<x) : (x : ZMod 7)≠0 := fun bad =>
    (show 7 ≠ x by omega) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) px).mp
      ((ZMod.natCast_eq_zero_iff x 7).mp bad))
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have nv : (v : ZMod 7) ≠ 0 := by
    obtain ⟨i,rfl⟩ := hv
    push_cast
    exact pow_ne_zero _ (by decide : (2 : ZMod 7)≠0)
  have hq := congrArg (Nat.cast : ℕ → ZMod 7) eq
  have hr := congrArg (Nat.cast : ℕ → ZMod 7) er
  have h1 : 4*(p : ZMod 7)+3=12*k+18*v → 4*p+3≤12*k+18*v := by
    intro h
    by_contra! lt
    obtain ⟨w,pw,lw,ew⟩ := right lt
    apply nz pw (by omega)
    have a := congrArg (Nat.cast : ℕ → ZMod 7) ew
    push_cast at a
    linear_combination a + h
  have h5 := mt (ZMod.natCast_eq_zero_iff _ _).mp no5
  rw [Nat.cast_sub (by omega)] at h5
  have h6 : 4*(p : ZMod 7)+3=12*k+18*v → 2*(p : ZMod 7)+4*k≠4*v+1 := by
    intro h
    have bad := mt (ZMod.natCast_eq_zero_iff _ _).mp (no6 (h1 h))
    rw [Nat.cast_sub (by omega)] at bad
    push_cast at bad
    exact sub_ne_zero.mp bad
  push_cast at hq hr h5
  have tab := table v k p nv (nz pp (by omega))
    (fun e => nz qp (by omega) (by linear_combination hq + e))
    (fun e => nz rp (by omega) (by linear_combination hr + e))
    (sub_ne_zero.mp h5) h6
  have form : 8*(n : ZMod 7)+1=8*(2*(k : ZMod 7)^2-k+4*v*p)+1 := by
    have a := congrArg (Nat.cast : ℕ → ZMod 7) (hex_poly k)
    rw [en]
    push_cast at a ⊢
    linear_combination 8*a
  dsimp only at tab
  rw [←form] at tab
  have lift {a b : ℕ} (e : (a : ZMod 7) = b) : a%7=b%7 :=
    (ZMod.natCast_eq_natCast_iff _ _ 7).mp e
  rcases tab with e|e|e|e|⟨ed,ep,t⟩
  · have h := lift (a:=8*n+1) (b:=0) (by push_cast; exact e);omega
  · have h := lift (a:=8*n+1) (b:=3) (by push_cast; exact e);omega
  · have h := lift (a:=8*n+1) (b:=5) (by push_cast; exact e);omega
  · have h := lift (a:=8*n+1) (b:=6) (by push_cast; exact e);omega
  refine .inr (.inr (.inr (.inr ⟨lift (by push_cast;exact ed),lift (by push_cast;exact ep),?_⟩)))
  rcases t with h|h
  · exact .inl ⟨lift (by push_cast;exact h),h1 h⟩
  exact .inr (lift (by push_cast;exact h))
end WSeven

namespace WLocal
theorem filters {h k p q r n : ℕ} (he : ∃ e : ℕ, h=2^e) (lo : 200≤h) (kh : k<2*h)
    (pp : p.Prime) (lp : 4*h<p) (up : p≤4*k+4*h-1)
    (pq : q.Prime) (lq : 2*h<q) (eq : q+4*k+2*h=2*p+1)
    (pr : r.Prime) (lr : h<r) (er : r+4*k+h=4*p+1)
    (hw : 12*k+9*h < 4*p+3 → ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3)
    (hs : h ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧ (d=1 ∨ d=5 ∨ d=7))
    (en : n=k*(2*k-1)+2*h*p) (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    (n%5=2 ∨ n%5=3 ∨ n%5=4) ∧
    (h ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧ (d=1 ∨ d=5)) ∧
    (n%7=2 ∨ n%7=4 ∨ n%7=5 ∨ n%7=6 ∨
    ((8*n+1)%7=(h^2)%7 ∧ (p+1)%7=(4*k+4*h)%7 ∧
    ((4*p+3)%7=(12*k+9*h)%7 ∧ 4*p+3≤12*k+9*h ∨ (2*p+4*k)%7=(2*h+1)%7))) := by
  obtain ⟨v,hv,ev,vl⟩ : ∃ v : ℕ, (∃ e : ℕ, v=2^e) ∧ h=2*v ∧ 128≤v := by
    clear * - he lo
    obtain ⟨e,ee⟩ := he
    cases e with
    | zero => simp [ee] at lo
    | succ e =>
      rw [pow_succ'] at ee
      refine ⟨2^e,⟨e,rfl⟩,ee,?_⟩
      have le : 7≤e := by
        by_contra! lt
        have := Nat.pow_le_pow_right (by decide : 0<2) (show e≤6 by omega)
        omega
      exact Nat.pow_le_pow_right (by decide : 0<2) le
  subst ev
  simp only [show 2*(2*v)=4*v by ring, show 4*(2*v)=8*v by ring,
    show 9*(2*v)=18*v by ring, show (2*v)^2=4*v^2 by ring] at *
  have no5 := WNoFive.no_five hv vl kh lp up en fail
  have no6 : 4*p+3 ≤ 12*k+18*v → ¬ 7 ∣ (2*p+4*k-(4*v+1)) := by
    intro cut dv
    have res := WNoFive.no_three hv vl kh lp up en fail cut
    apply res
    change (2*p+4*k)%7=(4*v+1)%7
    clear * - lp vl dv
    omega
  refine ⟨WFive.exclude hv vl kh pp lp pq lq eq pr lr er hw en fail,?_,
    WSeven.seven hv vl pp lp pq lq eq pr lr er en no5 no6 hw⟩
  intro act
  obtain ⟨d,s,ps,ls,es,opts⟩ := hs act
  refine ⟨d,s,ps,ls,es,?_⟩
  rcases opts with a|a|a
  · exact .inl a
  · exact .inr a
  · subst d
    exfalso
    apply no5
    exact ⟨s,by omega⟩
end WLocal


theorem main : H1 → H2 → OMA.R_oeis_a373443_R2_H1_R1.H1 := by
  intro h₁ h₂ h k p q r D L he lo kh pp lp up pq lq uq mq eq pr lr er hw hs hd hl size loL dl du n bottom fam
  by_contra fail
  have en : n=k*(2*k-1)+2*h*p := rfl
  obtain ⟨m5,prev,m7⟩ := WLocal.filters he lo kh pp lp up pq lq eq pr lr er hw hs en fail
  have big : 1024≤h := by
    by_contra! low
    have small : h=256 ∨ h=512 := by
      clear * - he lo low
      obtain ⟨e,ee⟩ := he
      have u : e<10 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by rw [←ee];exact low)
      interval_cases e <;> norm_num at ee <;> omega
    exact fail (WFinite.small small kh pp lp up pq lq eq pr lr er hw hs hd hl size dl du fam bottom m5)
  have m3 := WPrime.residue he lo pp lp pq lq eq pr lr er en
  have shift := fun (hk : h≤k) => WPrev.prime he lo hk kh lp up en m3 fail
  obtain ⟨low,high⟩ := OMA.R_oeis_a373443_R2_H1_R1.Upper.height lo kh lp up
  apply fail
  rcases WSquare.classify m3 fail with sf|ex
  · exact h₁ h k p q r D L he big kh pp lp up pq lq uq mq eq pr lr er hw prev shift hd hl
      size loL dl du low high fam m3 m5 m7 sf
  exact h₂ h k p q r D L he big kh pp lp up pq lq uq mq eq pr lr er hw prev shift hd hl
      size loL dl du low high fam m3 m5 m7 ex

end OMA.R_oeis_a373443_R2_H1_R1_H1_R1
