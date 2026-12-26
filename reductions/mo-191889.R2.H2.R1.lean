import OMAReductions.R_mo_191889_R2
import Mathlib

-- Credit: @bigdegenenergy
-- Gaussian descent adapted from mo-191889.R1.H3.R1 and mo-191889.R1.H1.R1.
-- The number theoretic approach is due to Noam D. Elkies and Gaurav Goel.

namespace OMA.R_mo_191889_R2_H2_R1


theorem not_four {x y : ℕ} (hc : x.Coprime y) : ¬ 4 ∣ x^4+y^4 := by
  intro h
  have tab : ∀ i j : Fin 4, (i.val^4+j.val^4)%4 = 0 →
      i.val%2 = 0 ∧ j.val%2 = 0 := by decide
  have congr := ((Nat.mod_modEq x 4).pow 4).add ((Nat.mod_modEq y 4).pow 4)
  have h0 : ((x%4)^4+(y%4)^4)%4 = 0 := congr.trans h.modEq_zero_nat
  obtain ⟨hx,hy⟩ := tab ⟨x%4, Nat.mod_lt _ (by decide)⟩ ⟨y%4, Nat.mod_lt _ (by decide)⟩ h0
  change (x%4)%2 = 0 at hx
  change (y%4)%2 = 0 at hy
  rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)] at hx
  rw [Nat.mod_mod_of_dvd y (by decide : 2 ∣ 4)] at hy
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
  rw [show x.gcd y = 1 from hc] at hd
  norm_num at hd

private theorem gunit_fourth (u : GaussianIntˣ) : (u:GaussianInt)^4=1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (show (-1:ℤ)≤0 by decide) (u:GaussianInt)).mpr u.isUnit
  generalize eq : (u:GaussianInt)=v at h ⊢
  obtain ⟨a,b⟩ := v
  change a*a-(-1)*b*b=1 at h
  have al : -1≤a := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ -a-2 by omega) (show 0≤ -a+2 by omega)]
  have ah : a≤1 := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ a-2 by omega) (show 0≤ a+2 by omega)]
  have bl : -1≤b := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ -b-2 by omega) (show 0≤ -b+2 by omega)]
  have bh : b≤1 := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ b-2 by omega) (show 0≤ b+2 by omega)]
  interval_cases a <;> interval_cases b <;> norm_num at h <;> decide

theorem quartic_coprime {x y b z : ℕ} (hc : x.Coprime y) (hb : Odd b)
    (he : x^4+y^4=b*z^2) :
    let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
    IsCoprime a (star a) := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  let i : GaussianInt := ⟨0,1⟩
  change IsCoprime a (star a)
  have hz : Odd z := by
    rcases Nat.even_or_odd z with ev|od
    · have h4 : 2^2 ∣ z^2 := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ev) 2
      exact (not_four hc (he ▸ dvd_mul_of_dvd_right h4 b)).elim
    · exact od
  have plus : a+star a=2*(x:GaussianInt)^2 := by
    ext <;> simp [a,star,pow_two]
    ring
  have minus : (-i)*(a-star a)=2*(y:GaussianInt)^2 := by
    ext <;> simp [a,i,star,pow_two]
    ring
  have prod : a*star a=((b*z^2:ℕ):GaussianInt) := by
    rw [← he,Zsqrtd.natCast_val]
    ext <;> simp [a,star] <;> ring
  have cps := ((hc.pow_left 2).pow_right 2).isCoprime.map (Int.castRingHom GaussianInt)
  have oddN := Nat.coprime_two_left.mpr (hb.mul (hz.pow (n:=2)))
  have cp2 := oddN.isCoprime.map (Int.castRingHom GaussianInt)
  simp only [Int.coe_castRingHom, Nat.cast_pow, Int.cast_pow, Int.cast_natCast] at cps
  change IsCoprime (2:GaussianInt) ((b*z^2:ℕ):GaussianInt) at cp2
  apply IsRelPrime.isCoprime
  intro d da dc
  have dx := plus ▸ dvd_add da dc
  have dy := minus ▸ dvd_mul_of_dvd_right (dvd_sub da dc) (-i)
  have d2 : d ∣ 2 := by
    obtain ⟨j,k,eq⟩ := cps
    have ds := dvd_add (dvd_mul_of_dvd_left dx j) (dvd_mul_of_dvd_left dy k)
    convert ds using 1
    linear_combination -2*eq
  exact cp2.isRelPrime d2 (prod ▸ dvd_mul_of_dvd_left da _)

theorem quartic_norm (x y : ℕ) :
    (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt).norm = ((x^4+y^4 : ℕ):ℤ) := by
  simp [Zsqrtd.norm]
  ring

/-- A scalar square in a primitive Gaussian norm can be removed as a Gaussian square. -/
private theorem strip_norm_square {a : GaussianInt} {b z : ℕ}
    (cp : IsCoprime a (star a)) (hz : 0<z) (he : a.norm=(b:ℤ)*(z:ℤ)^2) :
    ∃ B W : GaussianInt, a=B*W^2 ∧ B.norm=b ∧ W.norm=z := by
  have prod : a*star a=(b:GaussianInt)*(z:GaussianInt)^2 := by
    rw [← Zsqrtd.norm_eq_mul_conj, he]
    push_cast
    rfl
  have scalar : (z:GaussianInt)^2 ∣ a*star a := prod ▸ dvd_mul_left _ _
  obtain ⟨d,e,da,ec,hde⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self (z:GaussianInt) (by decide : 2≠0)).trans scalar)
  have sd : star d ∣ star a := map_dvd (starRingEnd GaussianInt) da
  have se : star e ∣ a := by
    have h := map_dvd (starRingEnd GaussianInt) ec
    simpa only [starRingEnd_apply,star_star] using h
  have rev : (z:GaussianInt)=star e*star d := by
    simpa only [star_natCast,star_mul] using congrArg star hde
  have cpd := cp.of_isCoprime_of_dvd_left da
  have cpe := cp.of_isCoprime_of_dvd_left se
  have dse : d ∣ star e :=
    (cpd.of_isCoprime_of_dvd_right sd).dvd_of_dvd_mul_right
      (rev ▸ hde.symm ▸ dvd_mul_right d e)
  have sed : star e ∣ d :=
    (cpe.of_isCoprime_of_dvd_right ec).dvd_of_dvd_mul_right
      (hde ▸ rev.symm ▸ dvd_mul_right (star e) (star d))
  have en : d.norm=e.norm := by
    simpa using Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ)≤0)
      (associated_of_dvd_dvd dse sed)
  have normZ := congrArg Zsqrtd.norm hde
  rw [Zsqrtd.norm_natCast,Zsqrtd.norm_mul,←en] at normZ
  have dn : d.norm=(z:ℤ) := (sq_eq_sq₀ (GaussianInt.norm_nonneg d) (by positivity)).mp
    (by simpa [pow_two] using normZ.symm)
  have d2 : d^2 ∣ a := cpd.pow_left.dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (hde ▸ dvd_mul_right d e) 2).trans scalar)
  obtain ⟨B,hab⟩ := d2
  have n := congrArg Zsqrtd.norm hab
  simp only [Zsqrtd.norm_mul,pow_two,dn,he] at n
  have bn : B.norm=(b:ℤ) := by
    have zz : (z:ℤ)*(z:ℤ)≠0 := by positivity
    exact mul_right_cancel₀ zz (by linear_combination -n)
  exact ⟨B,d,hab.trans (mul_comm _ _),bn,dn⟩

theorem cube_of_norm {a : GaussianInt} {b : ℕ} (hc : IsCoprime a (star a))
    (hn : a.norm=(b:ℤ)^3) : ∃ B : GaussianInt, a=B^3 ∧ B.norm=b := by
  have prod : a*star a=(b:GaussianInt)^3 := by
    rw [← Zsqrtd.norm_eq_mul_conj,hn]
    push_cast
    rfl
  obtain ⟨d,⟨u,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hc prod
  let B := d*(u:GaussianInt)^3
  have cube : a=B^3 := by
    rw [←hu]
    dsimp [B]
    rw [mul_pow]
    have e := gunit_fourth u
    calc d^3*(u:GaussianInt) = d^3*(((u:GaussianInt)^4)^2*(u:GaussianInt)) := by rw [e]; ring
         _ = d^3*((u:GaussianInt)^3)^3 := by ring
  refine ⟨B,cube,(Odd.strictMono_pow (by decide : Odd 3)).injective ?_⟩
  rw [← hn,cube]
  simp [pow_succ]

/-- The condition b ∣ z gives the stronger factorization with Gaussian exponents 3 and 2. -/
theorem powerful_descent {b k x y : ℕ} (hb : Odd b) (hk : 0<k) (hc : x.Coprime y)
    (he : x^4+y^4=b^3*k^2) :
    ∃ B W : GaussianInt, (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B^3*W^2 ∧
      B.norm=b ∧ W.norm=k := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  have cp : IsCoprime a (star a) :=
    quartic_coprime hc hb (he.trans (by ring : b^3*k^2=b*(b*k)^2))
  have hn : a.norm=((b^3:ℕ):ℤ)*(k:ℤ)^2 := by
    rw [quartic_norm,he]
    push_cast
    rfl
  obtain ⟨D,W,eq,dn,wn⟩ := strip_norm_square cp hk hn
  have da : D ∣ a := eq ▸ dvd_mul_right _ _
  have dc : star D ∣ star a := map_dvd (starRingEnd GaussianInt) da
  obtain ⟨B,cube,bn⟩ := cube_of_norm
    ((cp.of_isCoprime_of_dvd_left da).of_isCoprime_of_dvd_right dc) (by simpa using dn)
  exact ⟨B,W,eq.trans (by rw [cube]),bn,wn⟩


private theorem triangle {d m x y : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hx : 0 < x) (hxy : x < y) (heq : x^4 + y^4 = d^3 * m^2) :
    (∃ a b c t : ℤ, 0 < a ∧ 0 < b ∧ 0 < t ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 4 * (d : ℤ) * t ^ 2) :=  by
  let X : ℤ := x
  let Y : ℤ := y
  let D : ℤ := d
  let M : ℤ := m
  let P := X^4 + Y^4
  let Q := 2 * X^2 * Y^2
  let W := Y^4 - X^4
  have hX : 0 < X := by change 0 < (x : ℤ); exact_mod_cast hx
  have hY : 0 < Y := by change 0 < (y : ℤ); exact_mod_cast (hx.trans hxy)
  have hD : 0 < D := by change 0 < (d : ℤ); exact_mod_cast hd
  have hM : 0 < M := by change 0 < (m : ℤ); exact_mod_cast hm
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hW : 0 < W := by
    dsimp [W]
    have hXY : X < Y := by change (x : ℤ) < (y : ℤ); exact_mod_cast hxy
    exact sub_pos.mpr (pow_lt_pow_left₀ hXY hX.le (by decide : 4 ≠ 0))
  have hpeq : P = D^3*M^2 := by
    dsimp [P, D, M, X, Y]
    exact_mod_cast heq
  have hsq : W^2 = P^2 - Q^2 := by dsimp [W, P, Q]; ring
  refine ⟨W^2, 2*P*Q, P^2+Q^2, W*X*Y*D*M, pow_pos hW _, by positivity,
    by positivity, ?_, ?_⟩
  · rw [hsq]
    ring
  · dsimp [Q]
    rw [hpeq]
    ring

private theorem residue_gate {p n x y : ℕ} {values : List ℕ} (hp : 1 < p)
    (cop : x.Coprime y) (he : x^4 + y^4 = n)
    (ok : ∀ i j : ZMod p, (i ≠ 0 ∨ j ≠ 0) → (i^4+j^4).val ∈ values) :
    n % p ∈ values := by
  have nz : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 := by
    by_contra! both
    exact (Nat.not_coprime_of_dvd_of_dvd hp
      ((ZMod.natCast_eq_zero_iff _ _).mp both.1)
      ((ZMod.natCast_eq_zero_iff _ _).mp both.2)) cop
  have cast : (x : ZMod p)^4 + (y : ZMod p)^4 = (n : ZMod p) := by
    simpa using congrArg (fun k : ℕ => (k : ZMod p)) he
  simpa only [cast, ZMod.val_natCast] using ok (x : ZMod p) (y : ZMod p) nz

/-- Both coordinates of the Gaussian square class must be squares at every prime of b. -/
private theorem local_square_coordinates {b p x y : ℕ} {B W : GaussianInt}
    (hp : p.Prime) (hpb : p∣b) (hc : x.Coprime y) (hd : p∣x^4+y^4)
    (hb : B.norm=b) (he : (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B*W^2) :
    ∃ t u : ZMod p, t^2=(B.re:ZMod p) ∧ u^2=(B.im:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,n⟩ := B
  obtain ⟨r,s⟩ := W
  have hsum := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hsum
  have nonzero (a c : ℕ) (cop : a.Coprime c)
      (h : (a:ZMod p)^4+(c:ZMod p)^4=0) : (a:ZMod p)≠0 := by
    intro ha
    have hz : (c:ZMod p)=0 := by simpa [ha] using h
    have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp ha)
      ((ZMod.natCast_eq_zero_iff c p).mp hz)
    rw [show a.gcd c=1 from cop] at d
    exact hp.not_dvd_one d
  have hx := nonzero x y hc hsum
  have hy := nonzero y x hc.symm (by rwa [add_comm])
  have E := congrArg Zsqrtd.re he
  have F := congrArg Zsqrtd.im he
  simp [pow_two] at E F
  change m*m-(-1)*n*n=(b:ℤ) at hb
  have row : m*(x:ℤ)^2=(m*r-n*s)^2-(b:ℤ)*s^2 := by
    linear_combination m*E-s^2*hb
  have col : n*(y:ℤ)^2=(n*r+m*s)^2-(b:ℤ)*s^2 := by
    linear_combination n*F-s^2*hb
  have R := congrArg (fun v : ℤ => (v:ZMod p)) row
  have C := congrArg (fun v : ℤ => (v:ZMod p)) col
  have bz := (ZMod.natCast_eq_zero_iff b p).mpr hpb
  push_cast at R C
  simp only [bz,zero_mul,sub_zero] at R C
  refine ⟨((m:ZMod p)*r-n*s)/x,((n:ZMod p)*r+m*s)/y,?_,?_⟩
  · rw [div_pow,div_eq_iff (pow_ne_zero _ hx)]
    exact R.symm
  · rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
    exact C.symm

/-- A bounded range that can be checked directly. -/
def H1 : Prop :=
  ∀ d m x y : ℕ, 17 ≤ d → d % 16 = 1 → 0 < m →
    (∀ p : ℕ, p.Prime → p ∣ d → p % 8 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) →
    ((d ^ 3 * m ^ 2) % 5 = 1 ∨ (d ^ 3 * m ^ 2) % 5 = 2) →
    10 ^ 7 ≤ d ^ 3 * m ^ 2 → 0 < x → x < y → y ≤ 64 →
    x ^ 4 + y ^ 4 ≠ d ^ 3 * m ^ 2

/-- The primitive cube case of Proposition 2 of Elkies and Goel. -/
def H2 : Prop :=
  ∀ d x y : ℕ, 0 < x → 0 < y → x.Coprime y → x ^ 4 + y ^ 4 ≠ d ^ 3

/-- The finite cofactor census below 89. -/
def H3 : Prop :=
  ∀ d m x y : ℕ, d ≤ 220261480241 → 17 ≤ m → m < 89 →
    (∀ p ∈ m.primeFactors, p % 8 = 1) → x.Coprime y →
    x ^ 4 + y ^ 4 = d ^ 3 * m ^ 2 →
    d ^ 3 * m ^ 2 < 3088257489493360278725196965477359217 → False

/-- The remaining Gaussian search with the nontrivial square factor. -/
def H4 : Prop :=
  ∀ d m x y : ℕ, 17 ≤ d → d ≤ 73054083499 → Squarefree d → d % 16 = 1 →
    89 ≤ m → m ≤ 25071676161582496 →
    (∀ p : ℕ, p.Prime → p ∣ d → p % 8 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) →
    ((d ^ 3 * m ^ 2) % 5 = 1 ∨ (d ^ 3 * m ^ 2) % 5 = 2) →
    (d ^ 3 * m ^ 2) % 13 ∈ ([1,2,3,4,5,6,9,10,12] : List ℕ) →
    (d ^ 3 * m ^ 2) % 29 ∈ ([1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27] : List ℕ) →
    d ^ 3 * m ^ 2 < 3088257489493360278725196965477359217 →
    0 < x → x < y → 64 < y → x ≤ 1114733048 → y ≤ 1325648472 →
    x % 2 ≠ y % 2 → x.Coprime y → (∃ a b c t : ℤ, 0 < a ∧ 0 < b ∧ 0 < t ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 4 * (d : ℤ) * t ^ 2) →
    ∀ a b : GaussianInt, a.norm = d → b.norm = m →
      IsCoprime (a * b) (star (a * b)) →
      (∀ p : ℕ, p.Prime → p ∣ d →
        ∃ u v : ZMod p, u^2 = (a.re : ZMod p) ∧ v^2 = (a.im : ZMod p)) →
      (⟨(x : ℤ) ^ 2, (y : ℤ) ^ 2⟩ : GaussianInt) ≠ a ^ 3 * b ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R2.H2 := by
  intro small cube smallCofactors mixed d m x y hd _hdmax hsf hd16 hm hmmax hpd hpm hm5 hlo hhi
    hx hxy hxmax hymax hpar hcop heq
  by_cases hy : y ≤ 64
  · exact small d m x y hd hd16 hm hpd hpm hm5 hlo hx hxy hy heq
  by_cases hm1 : m = 1
  · exact cube d x y hx (hx.trans hxy) hcop (by simpa [hm1] using heq)
  have hm17 : 17 ≤ m := by
    obtain ⟨p, hp, hpm'⟩ := Nat.exists_prime_and_dvd hm1
    have hp8 := hpm p hp hpm'
    have hp2 := hp.two_le
    have hp9 : p ≠ 9 := by
      intro hp9
      subst p
      exact (by decide : ¬ Nat.Prime 9) hp
    exact (show 17 ≤ p by omega).trans (Nat.le_of_dvd hm hpm')
  have hdsmall : d ≤ 220261480241 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left (show 220261480242 ≤ d by omega) 3
    have hmul := Nat.mul_le_mul hpow (Nat.pow_le_pow_left hm17 2)
    omega
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  obtain ⟨a, b, hab, ha, hb⟩ := powerful_descent hdodd hm hcop heq
  have hm89 : 89 ≤ m := by
    by_contra! h
    apply smallCofactors d m x y hdsmall hm17 h _ hcop heq hhi
    intro p hp
    obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hpm p pp pd
  have hd89 : d ≤ 73054083499 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left (show 73054083500 ≤ d by omega) 3
    have hmul := Nat.mul_le_mul hpow (Nat.pow_le_pow_left hm89 2)
    omega
  have h13 := residue_gate (p := 13)
    (values := [1,2,3,4,5,6,9,10,12]) (by decide) hcop heq (by decide +kernel)
  have h29 := residue_gate (p := 29)
    (values := [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27])
    (by decide) hcop heq (by decide +kernel)
  let A : GaussianInt := ⟨(x : ℤ)^2, (y : ℤ)^2⟩
  have hA : A = a * (a*b)^2 := hab.trans (by ring)
  have hdiv : a * b ∣ A := ⟨a^2*b, hab.trans (by ring)⟩
  have hcopA : IsCoprime A (star A) :=
    quartic_coprime hcop hdodd (heq.trans (by ring : d^3*m^2 = d*(d*m)^2))
  have hcopAB := hcopA.mono hdiv (map_dvd (starRingEnd GaussianInt) hdiv)
  have hlocal (p : ℕ) (hp : p.Prime) (hpd' : p ∣ d) :
      ∃ u v : ZMod p, u^2 = (a.re : ZMod p) ∧ v^2 = (a.im : ZMod p) := by
    have hpn : p ∣ x^4+y^4 :=
      heq ▸ ((hpd'.trans (dvd_pow_self d (by decide : 3 ≠ 0))).trans (dvd_mul_right _ _))
    exact local_square_coordinates hp hpd' hcop hpn ha hA
  exact mixed d m x y hd hd89 hsf hd16 hm89 hmmax hpd hpm hm5 h13 h29 hhi hx hxy
    (by omega) hxmax hymax hpar hcop (triangle (by omega) hm hx hxy heq) a b ha hb hcopAB hlocal hab

end OMA.R_mo_191889_R2_H2_R1
