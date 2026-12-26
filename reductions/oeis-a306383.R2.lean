import OMAStatements.S_oeis_a306383
import Mathlib

-- Reduction oeis-a306383.R2
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A306383
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/205406

/-!
# Three polygonal sums via an arithmetic condition on the index sum

Zhi-Wei Sun's first three conjectures in A306383 (statement by @azmiozgen).
The earlier R1 proposal by @QYshen-0521 also considers the sum of the
indices. Here the large-input hypotheses use only a prime-exponent
condition and elementary constraints on two natural numbers. In particular
they ask for no representation by any quadratic form.

For a coordinate sum s and sum of squares Q put 2m = 3Q - s².
The local condition gives a² + 3b² = m. The choice of sign of a
solves a congruence modulo three. In the cone 4m ≤ s² this gives a
nonnegative triple, simultaneously for all three transformations.
Conversely, balanced_iff gives the exact condition for a triple with
2Q ≤ s². It does not require a prime factorization as a witness.

A separate coefficient calculation certifies every required input below
2²² and proves that none of the three thresholds can be lowered. No data
or verification outside the kernel are used.
-/
namespace OMA.R_oeis_a306383_R2

private theorem root_three {p : ℕ} (hp : p.Prime) (h : p%3 = 1) :
    ∃ w : ℕ, p ∣ w^2+3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have d : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card 3 d
  let z : ZMod p := v
  have ne : z-1 ≠ 0 := by
    intro e
    have k : v = 1 := Units.ext (sub_eq_zero.mp e)
    rw [k,orderOf_one] at hv
    omega
  have cube : z ^ 3 = 1 := by
    have a := pow_orderOf_eq_one v
    rw [hv] at a
    exact congrArg Units.val a
  have zero : z^2 + z + 1 = 0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by
      rw [show (z-1)*(z^2+z+1)=z^3-1 by ring,cube,sub_self])).resolve_left ne
  refine ⟨(2*z+1).val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_ofNat]
  linear_combination 4 * zero

private theorem square_diff {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    ((x : ℤ) - y)^2 ≤ (m : ℤ)^2 := by
  have b : (0:ℤ) ≤ m - ((x:ℤ)-y) := by omega
  have c : (0:ℤ) ≤ m + ((x:ℤ)-y) := by omega
  nlinarith only [mul_nonneg b c]

private theorem small_multiple (d w : ℕ) (hd : 0 < d) (hs : d.sqrt^2 < d) (hw : d ∣ w^2+3) :
    ∃ X Y : ℤ, 0 < X^2+3*Y^2 ∧ X^2+3*Y^2 < 4*d ∧ (d:ℤ) ∣ X^2+3*Y^2 := by
  let a := d.sqrt
  let b := d.sqrt
  let F : Fin (a+1) × Fin (b+1) → Fin d :=
    fun ij => ⟨(ij.1.val+w*ij.2.val)%d,Nat.mod_lt _ hd⟩
  have more : Fintype.card (Fin d) < Fintype.card (Fin (a+1) × Fin (b+1)) := by
    simp only [Fintype.card_fin,Fintype.card_prod]
    simpa only [a,b,pow_two] using (Nat.lt_succ_sqrt' d)
  obtain ⟨⟨i,j⟩,⟨k,l⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F more
  let X := (i.val : ℤ)-k.val
  let Y := (j.val : ℤ)-l.val
  refine ⟨X,Y,?_,?_⟩
  · have nxy : X ≠ 0 ∨ Y ≠ 0 := by
      by_contra! z
      apply ne
      exact Prod.ext (Fin.ext (show i.val=k.val by dsimp [X] at z;omega))
        (Fin.ext (show j.val=l.val by dsimp [Y] at z;omega))
    rcases nxy with q|q
    · nlinarith only [sq_pos_of_ne_zero q, sq_nonneg Y]
    · nlinarith only [sq_pos_of_ne_zero q, sq_nonneg X]
  · have xx : X^2 ≤ (a:ℤ)^2 := square_diff (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ k.isLt)
    have yy : Y^2 ≤ (b:ℤ)^2 := square_diff (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ l.isLt)
    have ha : (a:ℤ)^2 < d := by exact_mod_cast hs
    have hb : (b:ℤ)^2 < d := by exact_mod_cast hs
    refine ⟨by omega,?_⟩
    have hm : (i.val+w*j.val)%d=(k.val+w*l.val)%d := congrArg Fin.val eq
    have hn : i.val+w*j.val+d*((k.val+w*l.val)/d) =
        k.val+w*l.val+d*((i.val+w*j.val)/d) := by
      have hleft := Nat.mod_add_div (i.val+w*j.val) d
      have := Nat.mod_add_div (k.val+w*l.val) d
      omega
    have hz : (i.val:ℤ)+w*j.val+d*((((k.val+w*l.val)/d):ℕ):ℤ) =
        k.val+(w:ℤ)*l.val+d*((((i.val+w*j.val)/d):ℕ):ℤ) := by exact_mod_cast hn
    have dv : (d:ℤ) ∣ X + w*Y := by
      refine ⟨((i.val+w*j.val)/d:ℕ)-(((k.val+w*l.val)/d:ℕ):ℤ),?_⟩
      rw [mul_sub, mul_sub]
      omega
    have dv' : (d:ℤ) ∣ (w:ℤ)^2+3 := by exact_mod_cast hw
    rw [show X^2+3*Y^2=(X+w*Y)*(X-w*Y)+((w:ℤ)^2+3)*Y^2 by ring]
    obtain ⟨s,hs⟩ := dv
    obtain ⟨r,hr⟩ := dv'
    refine ⟨s*(X-w*Y)+r*Y^2,?_⟩
    rw [hs,hr]
    ring


private theorem modfour (x : ℤ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
  rw [pow_two, Int.mul_emod]
  have hi := Int.emod_lt_of_pos x (show (0:ℤ) < 4 by decide)
  have lo := Int.emod_nonneg x (show (4:ℤ) ≠ 0 by decide)
  interval_cases x%4 <;> decide

private theorem modthree (x : ℤ) : (x^2%3 = 0 ↔ x%3 = 0) := by
  rw [pow_two, Int.mul_emod]
  have hi := Int.emod_lt_of_pos x (show (0:ℤ) < 3 by decide)
  have lo := Int.emod_nonneg x (show (3:ℤ) ≠ 0 by decide)
  interval_cases x%3 <;> decide

theorem prime_norm {p : ℕ} (hp : p.Prime) (h : p%3 ≠ 2) :
    ∃ x y : ℤ, x^2+3*y^2 = p := by
  by_cases z : p%3 = 0
  · have e : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
        (Nat.dvd_of_mod_eq_zero z)).symm
    exact ⟨0,1,by rw [e]; norm_num⟩
  obtain ⟨r,hr⟩ := root_three hp (by omega)
  have hs : p.sqrt^2 < p := by
    apply lt_of_le_of_ne (Nat.sqrt_le' p)
    intro e
    have g : p ∣ p.sqrt := hp.dvd_of_dvd_pow (by rw [e])
    have hs' : 0 < p.sqrt := by by_contra! hh; rw [show p.sqrt = 0 by omega] at e; have := hp.pos; norm_num at e; omega
    have w := Nat.pow_le_pow_left (Nat.le_of_dvd hs' g) 2
    nlinarith [hp.two_le]
  obtain ⟨X,Y,pos,lt,m,e⟩ := small_multiple p r hp.pos hs hr
  have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
  have lo : 0 < m := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos pp.le bad
    omega
  have hi : m < 4 := by
    by_contra! bad
    nlinarith only [mul_le_mul_of_nonneg_left bad pp.le,e,lt]
  interval_cases m
  · exact ⟨X,Y,by simpa using e⟩
  · have odd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have u := modfour X
    have v := modfour Y
    omega
  · have dv : X%3 = 0 := (modthree X).mp (by omega)
    refine ⟨Y,X/3,?_⟩
    have hX : X = 3*(X/3) := by omega
    rw [hX] at e
    nlinarith only [e]


private theorem mul_norm (a b : ℕ)
    (ha : ∃ x y : ℤ, x^2+3*y^2 = a)
    (hb : ∃ x y : ℤ, x^2+3*y^2 = b) :
    ∃ x y : ℤ, x^2+3*y^2 = ↑(a*b) := by
  obtain ⟨u,v,h⟩ := ha
  obtain ⟨s,t,g⟩ := hb
  refine ⟨u*s-3*v*t,u*t+s*v,?_⟩
  rw [Nat.cast_mul, ← h, ← g]
  ring

/-- A sufficient local criterion for the norm x² + 3y². -/
theorem norm {m : ℕ} (h : ∀ p ∈ m.primeFactors, p%3 = 2 → Even (padicValNat p m)) :
    ∃ x y : ℤ, x^2+3*y^2 = m := by
  rcases m.eq_zero_or_pos with rfl|pos
  · exact ⟨0,0,by norm_num⟩
  obtain ⟨b,a,hb,ha,eq,f⟩ := Nat.sq_mul_squarefree_of_pos pos
  have forB (p : ℕ) (hp : p ∈ b.primeFactors) : p%3 ≠ 2 := by
    intro bad
    have prime := Nat.prime_of_mem_primeFactors hp
    have hi := f.natFactorization_le_one p
    have lo := (prime.dvd_iff_one_le_factorization hb.ne').mp (Nat.dvd_of_mem_primeFactors hp)
    have ev := h p (Nat.primeFactors_mono (Dvd.intro_left _ eq) pos.ne' hp) bad
    rw [← Nat.factorization_def m prime, ← eq, Nat.factorization_mul (pow_ne_zero 2 ha.ne') hb.ne',
      Nat.factorization_pow, Finsupp.add_apply,Finsupp.smul_apply, smul_eq_mul] at ev
    obtain ⟨u,hu⟩ := ev
    omega
  rw [← eq]
  apply mul_norm
  · exact ⟨a,0,by push_cast;ring⟩
  · have t := Finset.prod_induction (s:=b.primeFactors) (fun p => p)
      (fun d => ∃ x y : ℤ, x^2+3*y^2 = d) mul_norm ⟨1,0,by norm_num⟩
      (fun p hp => prime_norm (Nat.prime_of_mem_primeFactors hp) (forB p hp))
    simpa only [Nat.prod_primeFactors_of_squarefree f] using t

private theorem triple {s m : ℕ} (hs : 4*m ≤ s^2) (he : s^2%3 = m%3)
    (hn : ∃ a b : ℤ, a^2+3*b^2 = m) :
    ∃ x y z : ℕ, x+y+z=s ∧ 3*(x^2+y^2+z^2)=s^2+2*m := by
  obtain ⟨u,b,hu⟩ := hn
  have hd : (3 : ℤ) ∣ (s:ℤ)^2-u^2 := by
    have h : (s:ℤ)^2%3 = (m:ℤ)%3 := by exact_mod_cast he
    omega
  rw [show (s:ℤ)^2-u^2=(s-u)*(s+u) by ring] at hd
  have adjust : ∃ a : ℤ, (3:ℤ) ∣ (s:ℤ)-a ∧ a^2+3*b^2=m := by
    have p : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases p.dvd_or_dvd hd with h|h
    · exact ⟨u,h,hu⟩
    · exact ⟨-u,by simpa only [sub_neg_eq_add] using h,by rw [neg_sq,hu]⟩
  obtain ⟨a,⟨d,heq⟩,ha⟩ := adjust
  have hsq : 4*(a^2+3*b^2) ≤ (s:ℤ)^2 := by rw [ha];exact_mod_cast hs
  have upper (k : ℤ) (h : k^2 ≤ (s:ℤ)^2) : k ≤ s := by
    nlinarith [(show (0:ℤ) ≤ s by omega)]
  have h1 := upper (a+3*b) (by nlinarith only [hsq,sq_nonneg (a-b)])
  have h2 := upper (a-3*b) (by nlinarith only [hsq,sq_nonneg (a+b)])
  have h3 := upper (-2*a) (by nlinarith only [hsq,sq_nonneg b])
  refine ⟨(d-b).toNat,(d+b).toNat,(d+a).toNat,?_,?_⟩
  · omega
  · have eq : (s:ℤ) = 3*d+a := by omega
    have spec : (3:ℤ)*(((d-b).toNat:ℤ)^2+((d+b).toNat:ℤ)^2+((d+a).toNat:ℤ)^2) =
        (s:ℤ)^2+2*m := by
      rw [Int.toNat_of_nonneg (show 0 ≤ d-b by omega),
        Int.toNat_of_nonneg (show 0 ≤ d+b by omega),
        Int.toNat_of_nonneg (show 0 ≤ d+a by omega),eq,←ha]
      ring
    exact_mod_cast spec

/-- Recover all three nonnegative indices, for a chosen coordinate sum. -/
theorem lift_three {s m : ℕ} (hs : 4*m ≤ s^2) (he : s^2%3 = m%3)
    (hm : ∀ p ∈ m.primeFactors, p%3 = 2 → Even (padicValNat p m)) :
    ∃ x y z : ℕ,
      3*(x*(2*x+1)+y*(2*y+1)+z*(2*z+1)) = 2*s^2+4*m+3*s ∧
      3*(x*(2*x-1)+y*(2*y-1)+z*(2*z-1))+3*s = 2*s^2+4*m ∧
      2*(x*(3*x-1)/2+y*(3*y-1)/2+z*(3*z-1)/2)+s = s^2+2*m := by
  obtain ⟨x,y,z,rfl,h⟩ := triple hs he (norm hm)
  have less (j : ℕ) : j*(2*j-1)+j=2*j^2 := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by cases j <;> nlinarith)]
    ring
  have pent (j : ℕ) : 2*(j*(3*j-1)/2)+j=3*j^2 := by
    have h : j*(3*j-1)+j=3*j^2 := by
      rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by cases j <;> nlinarith)]
      ring
    have u : j^2%2=j%2 := by
      rw [pow_two, Nat.mul_mod]
      have a := Nat.mod_lt j (show 0 < 2 by decide)
      interval_cases j%2 <;> decide
    omega
  have plus (j : ℕ) : j*(2*j+1)=2*j^2+j := by ring
  refine ⟨x,y,z,?_,?_,?_⟩
  · rw [plus x,plus y,plus z]
    omega
  · have := less x
    have := less y
    have := less z
    omega
  · have := pent x
    have := pent y
    have := pent z
    omega

private theorem anisotropic {p : ℕ} (hp : p.Prime) (h : p%3=2)
    (x y : ZMod p) (e : x^2+x*y+y^2=0) : x=0 ∧ y=0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases zero : y=0
  · simp only [zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at e
    exact ⟨sq_eq_zero_iff.mp e,zero⟩
  let z := x/y
  have eq : z^2+z+1 = 0 := by
    unfold z
    field_simp
    linear_combination e
  have cube : z^3 = 1 := by linear_combination (z-1)*eq
  have u : z^2 = z := by
    calc
      _ = (z^3)^(p/3)*z^2 := by rw [cube,one_pow,one_mul]
      _ = z^p := by rw [←pow_mul,←pow_add, show 3*(p/3)+2 = p by omega]
      _ = z := ZMod.pow_card z
  have uz : z ≠ 0 := by intro h;rw [h] at eq;norm_num at eq
  have one : z=1 := mul_left_cancel₀ uz (show z*z=z*1 by rw [←pow_two,u,mul_one])
  have bad : ((3:ℕ):ZMod p)=0 := by
    rw [one] at eq
    push_cast
    linear_combination eq
  have v : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp bad
  have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp v
  omega

private theorem norm_even {p : ℕ} (hp : p.Prime) (h : p%3=2) (m : ℕ)
    (x y : ℤ) (e : x^2+x*y+y^2 = m) : Even (padicValNat p m) := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    have : Fact p.Prime := ⟨hp⟩
    by_cases z : m = 0
    · rw [z,padicValNat_zero_right]
      exact Even.zero
    by_cases v : p ∣ m
    · have r := (ZMod.natCast_eq_zero_iff m p).mpr v
      have cast := congrArg (fun t : ℤ => (t:ZMod p)) e
      push_cast at cast
      obtain ⟨xx,yy⟩ := anisotropic hp h _ _ (cast.trans r)
      obtain ⟨a,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp xx
      obtain ⟨b,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp yy
      let d := a^2+a*b+b^2
      have pos : 0 ≤ d := by
        unfold d
        nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg (a+b)]
      have id : m=p^2*d.toNat := by
        have eq : (m:ℤ)=(p:ℤ)^2*(d.toNat:ℤ) := by
          rw [Int.toNat_of_nonneg pos,←e]
          unfold d
          ring
        exact_mod_cast eq
      have nd : d.toNat ≠ 0 := fun zero => z (by rw [id,zero,mul_zero])
      have sd : d.toNat < m := by
        rw [id]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero nd)
          (one_lt_pow₀ hp.one_lt (by decide))
      obtain ⟨k,hk⟩ := ih d.toNat sd a b (Int.toNat_of_nonneg pos).symm
      rw [id,padicValNat.mul (pow_ne_zero 2 hp.ne_zero) nd,padicValNat.pow,padicValNat.self hp.one_lt]
      exact ⟨k+1,by omega⟩
    · rw [padicValNat.eq_zero_of_not_dvd v]
      exact Even.zero


/-- Eisenstein divisibility recognizes the two-variable norm, including 0. -/
theorem norm_iff (m : ℕ) :
    (∃ a b : ℤ, a^2 + 3*b^2 = m) ↔
      ∀ p ∈ m.primeFactors, p%3 = 2 → Even (padicValNat p m) := by
  refine ⟨?_,norm⟩
  rintro ⟨a,b,h⟩ p hp h3
  exact norm_even (Nat.prime_of_mem_primeFactors hp) h3 m (a-b) (2*b)
    (by linear_combination h)

/-- In the cone 4m ≤ s² the exact integer feasibility condition is
a congruence and the parity of the indicated prime exponents. -/
theorem coordinate_iff {s m : ℕ} (hs : 4*m ≤ s^2) :
    (∃ x y z : ℕ, x+y+z=s ∧ 3*(x^2+y^2+z^2)=s^2+2*m) ↔
      s^2%3=m%3 ∧ ∀ p ∈ m.primeFactors, p%3=2 → Even (padicValNat p m) := by
  refine ⟨?_,fun ⟨h,g⟩ => triple hs h (norm g)⟩
  rintro ⟨x,y,z,rfl,h⟩
  refine ⟨by omega,fun p hp h3 => ?_⟩
  have h' : (3:ℤ)*((x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2) =
      ((x:ℤ)+y+z)^2+2*(m:ℤ) := by exact_mod_cast h
  apply norm_even (Nat.prime_of_mem_primeFactors hp) h3 m ((x:ℤ)-y) ((y:ℤ)-z)
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination h'

/-- The cone constraint can equally be imposed on a triple by comparing
the square of the sum with twice the sum of the squares. -/
theorem balanced_iff (s m : ℕ) :
    (∃ x y z : ℕ, x+y+z=s ∧ 3*(x^2+y^2+z^2)=s^2+2*m ∧
        2*(x^2+y^2+z^2) ≤ s^2) ↔
      4*m ≤ s^2 ∧ s^2%3=m%3 ∧ ∀ p ∈ m.primeFactors, p%3=2 → Even (padicValNat p m) := by
  constructor
  · rintro ⟨x,y,z,e,u,v⟩
    have h : 4*m ≤ s^2 := by omega
    exact ⟨h,(coordinate_iff h).mp ⟨x,y,z,e,u⟩⟩
  · rintro ⟨h,q⟩
    obtain ⟨x,y,z,e,u⟩ := (coordinate_iff h).mpr q
    exact ⟨x,y,z,e,u,by omega⟩

open Finset

/-- Use 23-bit slots for the coefficients of the cube of a polynomial.
Fixing two coordinates leaves at most one choice of the third coordinate,
so a coefficient is at most 2048². -/
private theorem limit (f : ℕ → ℕ) (K : ℕ) (hk : K ≤ 2048) (strict : StrictMono f) (t : ℕ) :
    (((range K ×ˢ range K) ×ˢ range K).filter
      (fun p : (ℕ × ℕ) × ℕ => f p.1.1 + f p.1.2 + f p.2 = t)).card ≤ 4194304 := by
  apply le_trans (b:=(range K ×ˢ range K).card) _ (by rw [card_product,card_range];exact (Nat.mul_le_mul hk hk))
  apply card_le_card_of_injOn Prod.fst
  · intro i hi
    exact (mem_product.mp (mem_filter.mp hi).1).1
  · intro i hi j hj same
    apply Prod.ext same
    apply strict.injective
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    rw [same] at a
    exact Nat.add_left_cancel (a.trans b.symm)

private theorem product_adder (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range k, (8388608:ℕ)^f i)^3 =
      ∑ p ∈ (range k ×ˢ range k) ×ˢ range k,
        (8388608:ℕ)^(f p.1.1 + f p.1.2 + f p.2) := by
  have h : (∑ i ∈ range k, (8388608:ℕ)^f i)^2 =
      ∑ p ∈ range k ×ˢ range k,(8388608:ℕ)^(f p.1+f p.2) := by
    rw [pow_two,sum_product,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    simp only [pow_add]
  rw [pow_succ,h,sum_product (range k ×ˢ range k) (range k),sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  simp only [pow_add]

private theorem shift_pow (x i : ℕ) : x <<< (23*i) = x*8388608^i := by
  rw [Nat.shiftLeft_eq,pow_mul]
  rfl

private theorem polynomial (f : ℕ → ℕ) (mono : Monotone f)
    (P : ℕ → ℕ → ℕ) (zero : ∀ a, P 0 a = 1)
    (step : ∀ k a, let b := a+2^k
                   P (k+1) a = P k a + (P k b <<< (23*(f b - f a)))) (h a : ℕ) :
    P h a * 8388608^(f a) = ∑ i ∈ range (2^h), (8388608:ℕ)^f (a+i) := by
  induction h generalizing a with
  | zero => simp [zero]
  | succ h ih =>
    let b := a+2^h
    have ge : f a ≤ f b := mono (Nat.le_add_right _ _)
    rw [step]
    change (P h a + (P h b <<< (23*(f b-f a)))) * _ = _
    rw [Nat.add_mul, ih,shift_pow,mul_assoc, ← pow_add,Nat.sub_add_cancel ge,
      ih b, pow_succ, mul_two, sum_range_add]
    simp [b,add_assoc]

private theorem geometric (g : ℕ → ℕ) (zero : g 0 = 1)
    (step : ∀ k, g (k+1) = g k + (g k <<< (23 * 2^k))) (h : ℕ) :
    g h = ∑ i ∈ range (2^h), (8388608:ℕ)^i := by
  induction h with
  | zero => simp [zero]
  | succ h ih =>
    rw [step,shift_pow,ih,pow_succ,mul_two,sum_range_add]
    simp only [pow_add, sum_mul, mul_comm]

/-- One bit every 23 positions, indexed by a subset of an interval. -/
private theorem spaced (p : ℕ → Prop) [DecidablePred p] (L : ℕ) :
    let v := ∑ i ∈ range L with p i, (8388608:ℕ)^i
    v < 8388608^L ∧ ∀ j : ℕ, v.testBit j=true ↔ ∃ i < L, p i ∧ 23*i=j := by
  induction L with
  | zero => simp
  | succ L ih =>
    let v := ∑ i ∈ range L with p i, (8388608:ℕ)^i
    have small : v < 8388608^L := ih.1
    have cut : ∑ i ∈ range (L+1) with p i, (8388608:ℕ)^i =
        v + if p L then (8388608:ℕ)^L else 0 := by
      simp only [v,sum_filter,sum_range_succ]
    rw [cut]
    dsimp only
    refine ⟨?_,fun j => ?_⟩
    · rw [pow_succ]; split <;> omega
    by_cases last : p L
    · rw [if_pos last, Nat.add_comm]
      have bp : (8388608:ℕ)^L=2^(23*L) := by rw [pow_mul];rfl
      have eq := Nat.two_pow_add_eq_or_of_lt (show v < 2^(23*L) by rw [← bp];exact small) 1
      simp only [mul_one] at eq
      rw [bp,eq,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      have inv : v.testBit j=true ↔ ∃ i < L, p i ∧ 23*i=j := ih.2 j
      rw [inv]
      constructor
      · rintro (h|⟨i,lt,t,e⟩)
        · exact ⟨L,by omega,last,h⟩
        · exact ⟨i,by omega,t,e⟩
      · rintro ⟨i,lt,q,e⟩
        by_cases iL : i=L
        · exact .inl (by omega)
        exact .inr ⟨i,by omega,q,e⟩
    · rw [if_neg last,add_zero]
      have inv : v.testBit j=true ↔ ∃ i < L, p i ∧ 23*i=j := ih.2 j
      rw [inv]
      exact ⟨fun ⟨i,a,b,e⟩ => ⟨i,by omega,b,e⟩,
        fun ⟨i,a,b,e⟩ => ⟨i,by have : i ≠ L := fun h => last (h ▸ b);omega,b,e⟩⟩

private theorem carry {α : Type} (s : Finset α) (f : α → ℕ) (L : ℕ) :
    (∑ i ∈ s, (8388608:ℕ)^f i)+4194303*(∑ i ∈ range (L+1), (8388608:ℕ)^i) =
    (s.filter (fun i => f i=0)).card + 4194303 +
    8388608*((∑ i ∈ s with f i≠0, (8388608:ℕ)^(f i-1)) + 4194303*(∑ i ∈ range L, (8388608:ℕ)^i)) := by
  classical
  have z : ∑ i ∈ s with f i=0, (8388608:ℕ)^f i = (s.filter (fun i => f i=0)).card := by
    calc
      _ = ∑ i ∈ s with f i=0, (1:ℕ) := by
        refine sum_congr rfl ?_
        intro i hi
        rw [(mem_filter.mp hi).2,pow_zero]
      _ = _ := by simp
  have a : ∑ i ∈ s with ¬ f i=0, (8388608:ℕ)^f i =
      8388608*(∑ i ∈ s with f i≠0, (8388608:ℕ)^(f i-1)) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (mem_filter.mp hi).2)]
  rw [← sum_filter_add_sum_filter_not s (fun i => f i=0),z,a,sum_range_succ']
  simp only [pow_zero,pow_succ',← mul_sum]
  ring

/-- Coefficients up to 4194304 fit after adding 4194303. Hence the top bit of
each 23-bit digit is a Boolean existence test without carries. -/
private theorem digit {α : Type} (s : Finset α) (f : α → ℕ) (L n : ℕ)
    (hn : n < L) (bound : ∀ t, (s.filter (fun i => f i=t)).card ≤ 4194304) :
    ((∑ i ∈ s, (8388608:ℕ)^f i)+4194303*(∑ i ∈ range L,(8388608:ℕ)^i))/8388608^n%8388608 =
      (s.filter (fun i => f i=n)).card+4194303 := by
  induction n generalizing s f L with
  | zero =>
    cases L with
    | zero => omega
    | succ L =>
      rw [carry,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
      have := bound 0
      omega
  | succ n ih =>
    cases L with
    | zero => omega
    | succ L =>
      have shifted (t : ℕ) :
          (s.filter (fun i => f i≠0)).filter (fun i => f i-1=t) = s.filter (fun i => f i=t+1) := by
        ext i
        by_cases hi : i ∈ s
        · simp only [mem_filter,hi,true_and]
          omega
        · simp [hi]
      have smaller (t : ℕ) :
          ((s.filter (fun i => f i≠0)).filter (fun i => f i-1=t)).card ≤ 4194304 := by
        rw [shifted];exact bound _
      have top := bound 0
      rw [carry,pow_succ',← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (show (s.filter (fun i => f i=0)).card+4194303 < 8388608 by omega),zero_add]
      simpa only [shifted] using ih (s.filter (fun i => f i≠0)) (fun i => f i-1) L (by omega) smaller

private theorem extract {α : Type} (s : Finset α) (f : α → ℕ) (L n : ℕ)
    (hn : n < L) (bound : ∀ t, (s.filter (fun i => f i=t)).card ≤ 4194304) :
    ((∑ i ∈ s,(8388608:ℕ)^f i)+4194303*(∑ i ∈ range L,(8388608:ℕ)^i)).testBit (23*n+22)=true ↔
    ∃ i∈s, f i=n := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,pow_add, pow_mul,
    show (2:ℕ)^23=8388608 by decide,show (2:ℕ)^22=4194304 by decide,
    ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self,show (4194304:ℕ)*2=8388608 by decide,
    digit s f L n hn bound]
  have := bound n
  rw [← Finset.filter_nonempty_iff, ← Finset.card_pos]
  omega

set_option maxHeartbeats 1200000 in
/-- One packed computation certifies every number strictly above the
cutoff up to 2²²−1. The cutoff itself is a genuine exception. -/
private theorem verify (f : ℕ → ℕ) (N k r : ℕ) (hk : 2^k ≤ 2048) (strict : StrictMono f)
    (hz : f 0 = 0) (gt : N < f (2^k)) (lt : N < (2^r))
    (cert : (fun (f : ℕ → ℕ) (k : ℕ) (r : ℕ) (N : ℕ) =>
    let g := Nat.rec (motive := fun _ => ℕ) 1
      (fun i m => m + (m <<< (23*2^i))) r
    let p := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun i P a =>
        let b := a + 2^i
        P a + (P b <<< (23*(f b-f a)))) k 0
    let test := (p^3 + 4194303*g)
    let hi := g <<< 22
    ((test &&& hi) >>> (23*(N+1))) = hi >>> (23*(N+1)) ∧
      test.testBit (23*N+22) = false) f k r N) :
    (∀ n : ℕ, N < n → n < (2^r) → ∃ x y z : ℕ, f x+f y+f z=n) ∧
    ¬ ∃ x y z : ℕ, f x+f y+f z=N := by
  let G := Nat.rec (motive := fun _ => ℕ) 1
      (fun i m => m + (m <<< (23*2^i)))
  let P := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun i p a =>
        let b := a + 2^i
        p a + (p b <<< (23*(f b-f a))))
  let V := (P k 0)^3+4194303*G r
  let A := G r <<< 22
  change ((V &&& A) >>> (23*(N+1))) = A >>> (23*(N+1)) ∧
      V.testBit (23*N+22) = false at cert
  have form : G r = ∑ i ∈ range (2^r), (8388608:ℕ)^i :=
    geometric G rfl (fun _ => rfl) r
  have first := polynomial f strict.monotone P (fun _ => rfl) (fun _ _ => rfl) k 0
  simp only [hz,pow_zero,mul_one,zero_add] at first
  let S := (range (2^k) ×ˢ range (2^k)) ×ˢ range (2^k)
  let F := fun p : (ℕ × ℕ) × ℕ => f p.1.1 + f p.1.2 + f p.2
  have read (n : ℕ) (hn : n < (2^r)) :
      V.testBit (23*n+22)=true ↔ ∃ p∈S, F p=n := by
    unfold V
    rw [first, product_adder, form]
    exact extract S F (2^r) n hn (limit f _ hk strict)
  constructor
  · intro n lo high
    have present : (G r).testBit (23*n) = true := by
      rw [form]
      have hr := (spaced (fun _ => True) (2^r)).2 (23*n)
      simp only [Finset.filter_true] at hr
      exact hr.mpr ⟨n,high,trivial,rfl⟩
    have bit := congrArg (fun t : ℕ => t.testBit (23*n+22-23*(N+1))) cert.1
    change ((V &&& A) >>> _).testBit _ = (A >>> _).testBit _ at bit
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show 23*(N+1)+(23*n+22-23*(N+1)) = 23*n+22 by omega, Nat.testBit_and] at bit
    have abit : A.testBit (23*n+22)=true := by
      rw [show A = G r <<< 22 from rfl,Nat.testBit_shiftLeft,
        Nat.add_sub_cancel,decide_eq_true (show 22 ≤ 23*n+22 by omega), Bool.true_and,present]
    rw [abit,Bool.and_true] at bit
    obtain ⟨⟨⟨x,y⟩,z⟩,_,e⟩ := (read n high).mp bit
    exact ⟨x,y,z,e⟩
  · rintro ⟨x,y,z,e⟩
    have small (i : ℕ) (bound : f i ≤ N) : i ∈ range (2^k) :=
      mem_range.mpr (strict.lt_iff_lt.mp (lt_of_le_of_lt bound gt))
    have eq := (read N lt).mpr ⟨((x,y),z), mem_product.mpr
      ⟨mem_product.mpr ⟨small x (by omega),small y (by omega)⟩,small z (by omega)⟩,e⟩
    rw [cert.2] at eq
    contradiction

set_option maxRecDepth 7000 in
set_option maxHeartbeats 20000000 in
theorem plus_range :
    (∀ n : ℕ, 138158 < n → n < 4194304 →
      ∃ x y z : ℕ, x*(2*x+1)+y*(2*y+1)+z*(2*z+1)=n) ∧
    ¬ ∃ x y z : ℕ, x*(2*x+1)+y*(2*y+1)+z*(2*z+1)=138158 := by
  refine verify (fun x => x*(2*x+1)) 138158 11 22 (by decide) ?_ rfl (by decide) (by decide) ?_
  · apply strictMono_nat_of_lt_succ
    intro x
    nlinarith
  · decide +kernel

private theorem hx (x : ℕ) : x*(2*x-1)+x=2*x^2 := by
  rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by cases x <;> nlinarith)]
  ring

set_option maxRecDepth 7000 in
set_option maxHeartbeats 20000000 in
theorem minus_range :
    (∀ n : ℕ, 146858 < n → n < 4194304 →
      ∃ x y z : ℕ, x*(2*x-1)+y*(2*y-1)+z*(2*z-1)=n) ∧
    ¬ ∃ x y z : ℕ, x*(2*x-1)+y*(2*y-1)+z*(2*z-1)=146858 := by
  refine verify (fun x => x*(2*x-1)) 146858 11 22 (by decide) ?_ rfl (by decide) (by decide) ?_
  · apply strictMono_nat_of_lt_succ
    intro x
    nlinarith [hx x,hx (x+1)]
  · decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 20000000 in
theorem pent_range :
    (∀ n : ℕ, 33066 < n → n < 4194304 →
      ∃ x y z : ℕ, x*(3*x-1)/2+y*(3*y-1)/2+z*(3*z-1)/2=n) ∧
    ¬ ∃ x y z : ℕ, x*(3*x-1)/2+y*(3*y-1)/2+z*(3*z-1)/2=33066 := by
  refine verify (fun x => x*(3*x-1)/2) 33066 11 22 (by decide) ?_ rfl (by decide) (by decide) ?_
  · apply strictMono_nat_of_lt_succ
    intro x
    have h (i : ℕ) : i*(3*i-1)+i=3*i^2 := by
      rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by cases i <;> nlinarith)]
      ring
    have ge : x*(3*x-1)+2 ≤ (x+1)*(3*(x+1)-1) := by
      nlinarith [h x,h (x+1)]
    omega
  · decide +kernel


/-- A coordinate sum for the second hexagonal numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, 4194304 ≤ n →
    ∃ s m : ℕ, 3*n = 2*s^2+4*m+3*s ∧ 4*m ≤ s^2 ∧ s^2%3 = m%3 ∧
      ∀ p ∈ m.primeFactors, p%3 = 2 → Even (padicValNat p m)

/-- A coordinate sum for the hexagonal numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 4194304 ≤ n →
    ∃ s m : ℕ, 3*n+3*s = 2*s^2+4*m ∧ 4*m ≤ s^2 ∧ s^2%3 = m%3 ∧
      ∀ p ∈ m.primeFactors, p%3 = 2 → Even (padicValNat p m)

/-- A coordinate sum for the pentagonal numbers. -/
def H3 : Prop :=
  ∀ n : ℕ, 4194304 ≤ n →
    ∃ s m : ℕ, 2*n+s = s^2+2*m ∧ 4*m ≤ s^2 ∧ s^2%3 = m%3 ∧
      ∀ p ∈ m.primeFactors, p%3 = 2 → Even (padicValNat p m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a306383.main := by
  intro h1 h2 h3
  refine ⟨?_,?_,?_⟩
  · intro n hn
    rcases lt_or_ge n 4194304 with h|h
    · exact plus_range.1 n hn h
    obtain ⟨s,m,e,a,b,c⟩ := h1 n h
    obtain ⟨x,y,z,r,_,_⟩ := lift_three a b c
    exact ⟨x,y,z,by omega⟩
  · intro n hn
    rcases lt_or_ge n 4194304 with h|h
    · exact minus_range.1 n hn h
    obtain ⟨s,m,e,a,b,c⟩ := h2 n h
    obtain ⟨x,y,z,_,r,_⟩ := lift_three a b c
    exact ⟨x,y,z,by omega⟩
  · intro n hn
    rcases lt_or_ge n 4194304 with h|h
    · exact pent_range.1 n hn h
    obtain ⟨s,m,e,a,b,c⟩ := h3 n h
    obtain ⟨x,y,z,_,_,r⟩ := lift_three a b c
    exact ⟨x,y,z,by omega⟩

end OMA.R_oeis_a306383_R2
