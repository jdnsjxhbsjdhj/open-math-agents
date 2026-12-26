import OMAReductions.R_mse_833507_R1

/-!
# The square case of the Euler-factor reduction for Sorli's conjecture

Credit: @mjkang-estrella.
Original question by Jason Brighouse, https://math.stackexchange.com/questions/833507.
Root formalization by @Dugongue. Reduction and Pell lemmas by @kimihiro64
in reductions/mse-833507.R1.lean, especially SpecialPrime.repunit.
The local orbit, composition, positivity and descent code below is adapted
from that proof. The argument for the alternating sum uses the opposite
coordinate and a new congruence modulo q².

We prove H1 by excluding (q^j+1)/2 = y² for primes q ≡ 1 mod 8 and odd j > 1.
This is a special case of a known Diophantine result, see Bennett and Skinner,
Ternary Diophantine Equations via Galois Representations and Modular Forms,
Canad. J. Math. 56 (2004), Corollary 8.1, applied at a prime divisor of j.
The proof here is elementary and self-contained.

For odd n put V(n) = (q^n+1)/(q+1). Reciprocity and the Euclidean algorithm
give Jacobi symbol (V(j) | V(m)) = 1 for coprime odd indices. Since V(m)
reduces to m modulo (q+1)/2, a square (q^j+1)/2 forces (q+1)/2 to be a
square by the Chinese remainder theorem. Therefore V(j) is a square too.
This would yield a Pell solution with second coordinate q^((j-1)/2).
The first orbit term whose second coordinate is divisible by q already
exceeds q in that coordinate, and is not divisible by q². It divides the
putative pure power, giving the contradiction.
-/

namespace SorliOddPower

/-- For odd n this is the alternating geometric sum of length n. -/
def V (q n : ℕ) : ℕ := (q^n+1)/(q+1)

lemma productV {n : ℕ} (q : ℕ) (hn : Odd n) :
    (q+1)*V q n = q^n+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow q 1 hn

lemma intProductV {n : ℕ} (q : ℕ) (hn : Odd n) :
    ((q:ℤ)+1)*V q n = (q:ℤ)^n+1 := by exact_mod_cast productV q hn

lemma vOne (q : ℕ) : V q 1 = 1 := by simp [V]

lemma vMod4 {q n : ℕ} (hq : q%8 = 1) (hn : Odd n) : (V q n)%4 = 1 := by
  have h := congrArg (fun x => x % 8) (productV q hn)
  rw [Nat.mul_mod,Nat.add_mod,Nat.add_mod (q^n),Nat.pow_mod,hq] at h
  norm_num only [one_pow,Nat.reduceMod,Nat.reduceAdd] at h
  omega

lemma vMod {q n : ℕ} (hn : Odd n) : V q n ≡ n [MOD q+1] := by
  obtain ⟨k,rfl⟩ := hn
  induction k with
  | zero => simp [vOne,Nat.ModEq]
  | succ k ih =>
    let m := 2*k+1
    have hv : V q (2*(k+1)+1) ≡ V q m + 2 [MOD q+1] := by
      apply Nat.ModEq.mul_left_cancel' (show q+1≠0 by omega)
      rw [productV q (show Odd (2*(k+1)+1) from ⟨_,rfl⟩),mul_add (q+1) (V q m),
        productV q (show Odd m from ⟨_,rfl⟩),show 2*(k+1)+1=m+2 by unfold m;omega,pow_add]
      apply Nat.modEq_iff_dvd.mpr
      push_cast
      have h : (q:ℤ)+1 ∣ (q:ℤ)^m+1 := ⟨V q m,(intProductV q (show Odd m from ⟨_,rfl⟩)).symm⟩
      obtain ⟨t,ht⟩ := h
      refine ⟨(1-(q:ℤ))*t+1,?_⟩
      linear_combination (1-(q:ℤ)^2)*ht
    exact hv.trans (by convert ih.add (Nat.ModEq.refl 2) using 1; omega)

lemma jacMod {a b m : ℕ} (h : a ≡ b [MOD m]) :
    jacobiSym a m = jacobiSym b m :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

lemma jacQ {q n : ℕ} (hq : q%8=1) (hn : Odd n) :
    jacobiSym q (V q n) = 1 := by
  have hv : V q n ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have h := congrArg (fun x : ℕ => (x : ZMod q)) (productV q hn)
    push_cast at *
    simpa [ZMod.natCast_self, zero_pow hn.pos.ne'] using h
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (show q%4=1 by omega)
    (Nat.odd_iff.mpr (by have := vMod4 hq hn; omega)),jacMod hv]
  simp

lemma forward {q m n : ℕ} (hm : Odd m) (hn : Odd n) :
    jacobiSym (V q (m+2*n)) (V q n) = jacobiSym (V q m) (V q n) := by
  apply jacMod
  apply Nat.ModEq.mul_left_cancel' (show q+1≠0 by omega)
  have h : Odd (m+2*n) := by rw [Nat.odd_iff] at *; omega
  rw [productV q h, productV q hm, productV q hn,pow_add,pow_mul']
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  exact ⟨(q:ℤ)^m*(1-(q:ℤ)^n),by ring⟩

lemma reflect {q m n r : ℕ} (hq : q%8=1) (hm : Odd m) (hn : Odd n) (hr : Odd r)
    (he : m+r = 2*n) :
    jacobiSym (V q m) (V q n) = jacobiSym (V q r) (V q n) := by
  have hx : (V q m:ℤ) ≡ (q:ℤ)^m*V q r [ZMOD (V q n:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(q:ℤ)^n-1,?_⟩
    apply mul_left_cancel₀ (show (q:ℤ)+1 ≠ 0 by omega)
    have ha : (q:ℤ)^m*(q:ℤ)^r = ((q:ℤ)^n)^2 := by rw [← pow_add,he,pow_mul']
    linear_combination -(intProductV q hm) + (q:ℤ)^m * intProductV q hr -
      ((q:ℤ)^n-1)*intProductV q hn + ha
  rw [jacobiSym.mod_left' hx,jacobiSym.mul_left,jacobiSym.pow_left,
    jacQ hq hn,one_pow,one_mul]

lemma jacV {q m n : ℕ} (hq : q%8=1) (hm : Odd m) (hn : Odd n)
    (hc : m.Coprime n) : jacobiSym (V q m) (V q n) = 1 := by
  induction h : m+n using Nat.strong_induction_on generalizing m n with
  | h s ih =>
    have step : ∀ a b : ℕ, Odd a → Odd b → a.Coprime b → a+b=s → b≤a →
        jacobiSym (V q a) (V q b) = 1 := by
      intro a b ha hb hab hs hba
      have ha' := Nat.odd_iff.mp ha
      have hb' := Nat.odd_iff.mp hb
      rcases hba.eq_or_lt with he|hlt
      · subst a
        have h1 : b=1 := by simpa [Nat.Coprime] using hab
        simp [h1,vOne]
      by_cases hle : 2*b ≤ a
      · let r := a-2*b
        have he : a = r+2*b := by unfold r; omega
        have hr : Odd r := Nat.odd_iff.mpr (by unfold r;omega)
        have hcop : r.Coprime b := by
          rw [he,two_mul,← add_assoc,Nat.coprime_add_self_left,Nat.coprime_add_self_left] at hab
          exact hab
        rw [he,forward hr hb]
        exact ih (r+b) (by omega) hr hb hcop rfl
      · let r := 2*b-a
        have he : a+r=2*b := by unfold r;omega
        have hr : Odd r := Nat.odd_iff.mpr (by unfold r;omega)
        have hcop : r.Coprime b := by
          rw [show r=b-(a-b) by unfold r;omega,Nat.coprime_self_sub_left (by omega),
            Nat.coprime_sub_self_left hba]
          exact hab
        rw [reflect hq ha hb hr he]
        exact ih (r+b) (by omega) hr hb hcop rfl
    rcases le_total n m with hnm|hmn
    · exact step m n hm hn hc h hnm
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (vMod4 hq hm)
      (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one (vMod4 hq hn)))]
    exact step n m hn hm hc.symm (by omega) hmn

/-- A non-square odd positive modulus has a nontrivial Jacobi character
on residue classes coprime to any additional positive modulus. -/
lemma jacCriterion {c j : ℕ} (hc : Odd c) (hj : 0 < j)
    (h : ∀ m : ℕ, Odd m → m.Coprime j → m.Coprime c → jacobiSym m c ≠ -1) :
    IsSquare c := by
  induction c using Nat.strong_induction_on generalizing j with
  | h c ih =>
    by_cases hone : c = 1
    · exact hone ▸ (show IsSquare (1:ℕ) from ⟨1, rfl⟩)
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hone
    have hpo := hc.of_dvd_nat hpc
    obtain ⟨d,hd⟩ := hpc
    have hdp : d ≠ 0 := by intro hd0; rw [hd,hd0,mul_zero] at hc; simp at hc
    have hp0 := hp.ne_zero
    by_cases hpd : p ∣ d
    · obtain ⟨e,he⟩ := hpd
      have he0 : e ≠ 0 := by intro hh; rw [he,hh,mul_zero] at hdp; contradiction
      have hec : c = p ^ 2 * e := by rw [hd,he,pow_two,mul_assoc]
      have hlt : e < c := by
        rw [hec]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero he0)
          (one_lt_pow₀ hp.one_lt (by decide))
      have heo : Odd e := hc.of_dvd_nat (by rw [hec]; exact dvd_mul_left _ _)
      have hs : IsSquare e := by
        apply ih e hlt heo (show 0 < j*p from Nat.mul_pos hj hp.pos)
        intro m hm hco hme hm1
        obtain ⟨hmj,hmp⟩ := Nat.coprime_mul_iff_right.mp hco
        have hmc : m.Coprime c := hec.symm ▸ ((hmp.pow_right 2).mul_right hme)
        apply h m hm hmj hmc
        have hsq : jacobiSym m p ^2 = 1 := jacobiSym.sq_one (by
          rw [Int.gcd_natCast_natCast]; exact hmp)
        rw [hec,jacobiSym.mul_right' _ (pow_ne_zero 2 hp0) he0,
          jacobiSym.pow_right,hsq,one_mul,hm1]
      rw [hec]
      exact (IsSquare.sq p).mul hs
    · have hpd' := hp.coprime_iff_not_dvd.mpr hpd
      have hne : p ≠ 2 := by rw [Nat.odd_iff] at hpo; omega
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare
        (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hne)
      obtain ⟨e,t,hpt,hjt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' p hp.ne_one
      obtain ⟨m,hm,hm'⟩ := Nat.chineseRemainder
        (((Nat.coprime_two_right.mpr hpo).mul_right hpd').mul_right
          (hp.coprime_iff_not_dvd.mpr hpt)) a.val 1
      have hmo := Nat.odd_iff.mpr (show m ≡ 1 [MOD 2] from
        hm'.of_dvd ((dvd_mul_right 2 d).trans (dvd_mul_right _ t)))
      have hmd : m ≡ 1 [MOD d] :=
        hm'.of_dvd ((dvd_mul_left d 2).trans (dvd_mul_right _ t))
      have hmt : m ≡ 1 [MOD t] := hm'.of_dvd (dvd_mul_left _ _)
      have hmp' : jacobiSym m p = -1 := by
        rw [jacMod hm, ZMod.nonsquare_iff_jacobiSym_eq_neg_one,
          Int.cast_natCast,ZMod.natCast_zmod_val]
        exact ha
      have hmp : m.Coprime p := by
        by_contra hn
        have hz : jacobiSym m p = 0 := jacobiSym.eq_zero_iff.mpr
          ⟨hp0,by rw [Int.gcd_natCast_natCast];exact hn⟩
        omega
      have hmc : m.Coprime c := by
        rw [hd]
        exact hmp.mul_right (by rw [Nat.Coprime,hmd.gcd_eq,Nat.gcd_one_left])
      have hmj : m.Coprime j := by
        rw [hjt]
        exact (hmp.pow_right e).mul_right
          (by rw [Nat.Coprime,hmt.gcd_eq,Nat.gcd_one_left])
      exfalso
      apply h m hmo hmj hmc
      rw [hd,jacobiSym.mul_right' _ hp0 hdp,hmp',jacMod hmd]
      simp

lemma vSquare {q j : ℕ} (hq : q%8=1) (hj : Odd j)
    (hs : IsSquare ((q^j+1)/2)) : IsSquare (V q j) := by
  let c := (q+1)/2
  have hc : c%4 = 1 := by unfold c; omega
  have hc2 : 2*c=q+1 := by unfold c; omega
  have he : (q^j+1)/2 = c * V q j := by
    rw [← productV q hj,← hc2,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  rw [he] at hs
  have hsc : IsSquare c := by
    apply jacCriterion (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hc)) hj.pos
    intro m hm hmj _ hneg
    have hv : V q m ≡ m [MOD c] :=
      (vMod (q:=q) hm).of_dvd (by rw [← hc2];exact dvd_mul_left _ _)
    have h1 : jacobiSym c (V q m) = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four hc
        (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one (vMod4 hq hm))),jacMod hv,hneg]
    obtain ⟨z,hz⟩ := hs
    have h2 : jacobiSym ((c:ℤ) * V q j) (V q m) = -1 := by
      rw [jacobiSym.mul_left,h1,jacV hq hj hm hmj.symm,mul_one]
    rw [← Nat.cast_mul,hz,Nat.cast_mul,jacobiSym.mul_left] at h2
    nlinarith
  obtain ⟨x,hx⟩ := hsc
  obtain ⟨y,hy⟩ := hs
  rw [hx,← pow_two,← pow_two] at hy
  have hd : x ∣ y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ⟨V q j,hy.symm⟩
  obtain ⟨z,hz⟩ := hd
  rw [hz,mul_pow] at hy
  have hcp : 0 < x^2 := by rw [pow_two,← hx];omega
  exact ⟨z,by rw [← pow_two]; exact Nat.eq_of_mul_eq_mul_left hcp hy⟩

/- The alternating sum cannot itself be a square. The descent and
composition laws adapt the Pell argument in @kimihiro64's reduction
`mse-833507.R1`, `SpecialPrime.repunit`. Here we need the *other*
coordinate of the orbit to be a pure power. -/
set_option maxHeartbeats 4000000 in
lemma altNotSquare {q h : ℕ} (hp : q.Prime) (hq : q%8 = 1) (hh : 0 < h)
    (hs : IsSquare (V q (2*h+1))) : False := by
  let orbit (r : ℤ) (n : ℕ) : ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ)
    (1,1) (fun _ v => ((2*r-1)*v.1 + 2*(r-1)*v.2,2*r*v.1 + (2*r-1)*v.2)) n
  let px (r : ℤ) (n : ℕ) := (orbit r n).1
  let py (r : ℤ) (n : ℕ) := (orbit r n).2

  have nx (r : ℤ) (n : ℕ) :
      px r (n+1) = (2*r-1)*px r n + 2*(r-1)*py r n := by rfl

  have ny (r : ℤ) (n : ℕ) :
      py r (n+1) = 2*r*px r n + (2*r-1)*py r n := by rfl

  have startX (r : ℤ) : px r 0 = 1 := by rfl
  have startY (r : ℤ) : py r 0 = 1 := by rfl

  have pellNorm (r : ℤ) (n : ℕ) :
      r*(px r n)^2 - (r-1)*(py r n)^2 = 1 := by
    induction n with
    | zero => rw [startX,startY];ring
    | succ n ih =>
      rw [nx,ny]
      linear_combination ih

  have longStep (r : ℤ) (m t : ℕ) :
      let u := r*(px r t)^2 + (r-1)*(py r t)^2
      let v := 2*px r t*py r t
      px r (m+(2*t+1)) = u*px r m+(r-1)*v*py r m ∧
      py r (m+(2*t+1)) = r*v*px r m+u*py r m := by
    induction t generalizing m with
    | zero =>
      simp only [mul_zero,zero_add,startX,startY,nx,ny]
      constructor <;> ring
    | succ t ih =>
      obtain ⟨hx,hy⟩ := ih (m+2)
      rw [show m+(2*(t+1)+1) = (m+2)+(2*t+1) by omega,hx,hy]
      simp only [show m+2=m+1+1 by omega,nx,ny]
      constructor <;> ring

  have compose (r : ℤ) (t j : ℕ) :
      let R := r*(px r t)^2
      px r (t+(2*t+1)*j) = px r t * px R j ∧
      py r (t+(2*t+1)*j) = py r t * py R j := by
    induction j with
    | zero => simp [startX,startY]
    | succ j ih =>
      intro R
      obtain ⟨hx,hy⟩ := ih
      have hR : R-1=(r-1)*(py r t)^2 := by unfold R;linarith only [pellNorm r t]
      rw [Nat.mul_succ,← add_assoc,(longStep r _ t).1,(longStep r _ t).2,hx,hy,nx R,ny R,
        show 2*R-1 = R+(R-1) by ring,hR]
      unfold R
      constructor <;> ring

  have posXY {r : ℤ} (hr : 2 ≤ r) (n : ℕ) :
      1 ≤ px r n ∧ 1 ≤ py r n := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      obtain ⟨h1,h2⟩ := ih
      constructor <;> nlinarith

  have prevPell {r x y : ℕ} (hr : 2 ≤ r) (hx : 1 < x)
      (he : r*x^2 = (r-1)*y^2+1) :
      ∃ a b : ℕ, 0 < a ∧ a < x ∧ r*a^2 = (r-1)*b^2+1 ∧
        x=(2*r-1)*a+2*(r-1)*b ∧ y=2*r*a+(2*r-1)*b := by
    have hr1 : 1 ≤ r := by omega
    have hxy : x < y := by
      by_contra! h
      have h1 := Nat.mul_le_mul_left (r-1) (Nat.pow_le_pow_left h 2)
      have h2 := congrArg (fun z => z*x^2) (Nat.sub_add_cancel hr1)
      nlinarith only [he,h1,h2,hx]
    have hh : (r-1)*(2*x+1)+1 ≤ x^2 := by
      have hd := Nat.mul_le_mul_left (r-1) (Nat.pow_le_pow_left (show x+1 ≤ y from hxy) 2)
      have h2 := congrArg (fun z => z*x^2) (Nat.sub_add_cancel hr1)
      nlinarith only [he,hd,h2]
    have hx2 : 2*(r-1) < x := by
      by_contra! h
      nlinarith only [Nat.mul_le_mul_right x h,hh,Nat.zero_le (r-1)]
    let a := (2*r-1)*x - 2*(r-1)*y
    let b := (2*r-1)*y - 2*r*x
    have ha : 2*(r-1)*y < (2*r-1)*x := by
      have hh' : (2*(r-1)*y)^2 < ((2*r-1)*x)^2 := by
        zify [hr1,show 1 ≤ 2*r by omega] at he hx ⊢
        have ht : 0 < (x:ℤ)^2+4*((r:ℤ)-1) := by
          have hr' : (2:ℤ) ≤ r := by exact_mod_cast hr
          nlinarith
        nlinarith only [ht,congrArg (fun z => (4:ℤ)*((r:ℤ)-1)*z) he]
      exact lt_of_not_ge fun h => hh'.not_ge (Nat.pow_le_pow_left h 2)
    have hb : 2*r*x < (2*r-1)*y := by
      have hh' : (2*r*x)^2 < ((2*r-1)*y)^2 := by
        have hy2 : 2*r ≤ y := by omega
        zify [hr1,show 1 ≤ 2*r by omega] at he hr hy2 ⊢
        nlinarith only [congrArg (fun z => (4:ℤ)*r*z) he,hr,hy2,
          mul_self_le_mul_self (by positivity) hy2,mul_le_mul_of_nonneg_right hr
            (show 0 ≤ (r:ℤ) by positivity)]
      exact lt_of_not_ge fun h => hh'.not_ge (Nat.pow_le_pow_left h 2)
    have hlt : a < x := by
      have hh' := Nat.mul_lt_mul_of_pos_left hxy (show 0 < 2*(r-1) by omega)
      have h1 : (2*r-1)*x = 2*(r-1)*x+x := by rw [show 2*r-1=2*(r-1)+1 by omega];ring
      unfold a
      omega
    refine ⟨a,b,Nat.sub_pos_of_lt ha,hlt,?_⟩
    unfold a b
    zify [hr1,show 1 ≤ 2*r by omega,ha.le,hb.le] at he ⊢
    refine ⟨?_,?_,?_⟩
    · linear_combination he
    · ring
    · ring

  have pellAll {r x y : ℕ} (hr : 2 ≤ r) (hx : 0 < x)
      (he : r*x^2 = (r-1)*y^2+1) : ∃ i : ℕ, px r i = x ∧ py r i = y := by
    induction x using Nat.strong_induction_on generalizing y with
    | h x ih =>
      by_cases h1 : x=1
      · subst x
        rw [one_pow,mul_one] at he
        have hh : (r-1)*y^2=(r-1)*1 := by omega
        have hy := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r-1) hh
        have hy' : y=1 := by nlinarith
        exact ⟨0,by simp [startX],by simp [hy',startY]⟩
      obtain ⟨a,b,ha,hax,hab,hx',hy'⟩ := prevPell hr (by omega : 1 < x) he
      obtain ⟨i,hi,hj⟩ := ih a hax ha hab
      zify [show 1 ≤ r by omega,show 1 ≤ 2*r by omega] at hx' hy'
      exact ⟨i+1,by rw [nx,hi,hj];exact hx'.symm,by rw [ny,hi,hj];exact hy'.symm⟩


  have residue (r : ℤ) {m : ℕ} (hu : ((r:ZMod m)-1)^2=0) (n : ℕ) :
      3*(↑(px r n):ZMod m) = 3 + 6*(r-1)*n*(n+1) ∧
      3*(↑(py r n):ZMod m) = (2*n+1)*(3+2*(r-1)*n*(n+1)) := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      push_cast
      obtain ⟨hx,hy⟩ := ih
      constructor
      · linear_combination (2*(r:ZMod m)-1)*hx + 2*(r-1)*hy +
          8*n*(n+1)*(n+2)*hu
      · linear_combination 2*(r:ZMod m)*hx + (2*r-1)*hy +
          8*n*(n+1)*(n+2)*hu

  have hq2 : 2 ≤ q := hp.two_le
  have hq3 : ¬ q ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega
  obtain ⟨x,hx⟩ := hs
  have he := productV q (show Odd (2*h+1) from ⟨_,rfl⟩)
  rw [hx,← pow_two,pow_succ q (2*h),pow_mul'] at he
  have hpel : (q+1)*x^2 = (q+1-1)*(q^h)^2 + 1 := by
    rw [Nat.add_sub_cancel,mul_comm q]
    exact he
  have hx0 : 0 < x := by
    by_contra! h0
    rw [show x=0 by omega] at he
    simp at he
  obtain ⟨i,_,hi⟩ := pellAll (by omega : 2 ≤ q+1) hx0 hpel
  have hl : q ∣ 2*i+1 := by
    have hr := (residue (↑(q+1:ℕ)) (m:=q) (by simp) i).2
    rw [hi,Int.cast_natCast,Nat.cast_pow,ZMod.natCast_self,zero_pow hh.ne'] at hr
    have hz : q ∣ (2*i+1)*3 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast at hr ⊢
      simpa using hr.symm
    exact (hp.dvd_mul.mp hz).resolve_right hq3
  have ht : 2*(q/2)+1=q := by omega
  obtain ⟨w,hw⟩ := hl
  have hw' : Odd w :=
    (Nat.odd_mul.mp (show Odd (q*w) by rw [← hw]; exact ⟨_,rfl⟩)).2
  obtain ⟨t,ht'⟩ := hw'
  have hi' : i=q/2+(2*(q/2)+1)*t := by
    rw [ht]
    rw [ht'] at hw
    nlinarith only [hw,ht]
  rw [hi', (compose _ (q/2) t).2] at hi
  have hlt : (q:ℤ) < py (↑(q+1:ℕ)) (q/2) := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show q/2≠0 by omega)
    rw [hb,ny]
    obtain ⟨h1,h2⟩ := posXY (by omega : (2:ℤ) ≤ ↑(q+1:ℕ)) b
    push_cast at *
    nlinarith
  let y := (py (↑(q+1:ℕ)) (q/2)).toNat
  have hy : (y:ℤ) = py (↑(q+1:ℕ)) (q/2) := Int.toNat_of_nonneg (by omega)
  have hd : y ∣ q^h := by
    have hd' : (y:ℤ) ∣ ↑(q^h : ℕ) := by rw [hy,← hi];exact dvd_mul_right _ _
    exact_mod_cast hd'
  have hlarge : q^2 ∣ y := by
    obtain ⟨a,ha,hya⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
    have ha' := (Nat.prime_dvd_prime_iff_eq ha hp).mp (ha.dvd_of_dvd_pow (hya.trans hd))
    subst a
    obtain ⟨b,hb⟩ := hya
    obtain ⟨a,ha,hab⟩ := Nat.exists_prime_and_dvd (show b≠1 by
      intro h1;rw [h1,mul_one] at hb;omega)
    have ha' := (Nat.prime_dvd_prime_iff_eq ha hp).mp
      (ha.dvd_of_dvd_pow (hab.trans ((show b ∣ y from ⟨q,by rw [hb,mul_comm]⟩).trans hd)))
    subst a
    rw [hb,pow_two]
    exact mul_dvd_mul_left q hab
  have hzero : (q:ZMod (q^2))^2 = 0 := by rw [← Nat.cast_pow];simp
  have hres := (residue (↑(q+1:ℕ)) (m:=q^2) (by push_cast;simpa using hzero) (q/2)).2
  have heq : 2*(↑(q/2:ℕ):ZMod (q^2))+1=q := by
    have ht' := congrArg (fun n : ℕ => (n : ZMod (q^2))) ht
    push_cast at ht'
    exact ht'
  rw [← hy,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hlarge,heq] at hres
  push_cast at hres
  have hz : q^2 ∣ q*3 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hres - 2*(↑(q/2:ℕ))*(↑(q/2:ℕ)+1)*hzero
  rw [pow_two] at hz
  exact hq3 (Nat.dvd_of_mul_dvd_mul_left hp.pos hz)

lemma notSquare {q j : ℕ} (hp : q.Prime) (hq : q%8=1) (hj : Odd j) (hj1 : 1<j) :
    ¬ IsSquare ((q^j+1)/2) := by
  intro hs
  obtain ⟨h,rfl⟩ := hj
  exact altNotSquare hp hq (by omega : 0 < h) (vSquare hq ⟨_,rfl⟩ hs)

end SorliOddPower

theorem OMA.solution : OMA.R_mse_833507_R1.H1 := by
  intro q k j u p hp _ _ _ hj hj1 A B Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hs
  exact False.elim (SorliOddPower.notSquare hp hq hj hj1 hs)
