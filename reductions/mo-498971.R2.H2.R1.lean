import OMAReductions.R_mo_498971_R2

/-!
# A shorter common Chebyshev index for two Wagstaff divisors

Let r and s be distinct passing primes of N = W_p, with r = 3 mod 8.
Write M = W_(p-2) and N = rst. No pass is required at t.

Take the gcds d and e of M with the two group sizes, q+1 in the
inert case and q-1 in the split case. Set D = lcm(d,e), g = gcd(d,e).
Then rs divides T_D(3), where D divides M and 3 ≤ D < M/p².

* If s = 3 mod 8 then 4g divides t+1. Cancellation at r=s=t=1
  modulo p gives M/D = 4g²a + p²b with both a and b positive.
* If s = 1 mod 8 then 8pg divides t-1, and M/D exceeds 2p².
  For t=1 the two gcds agree and Chebyshev growth gives p ≤ 3D.

For prime M, prime_index proves uniqueness. Theorem prime_index_criterion
formalizes the original criterion in that case (Dolotov's proposition
on self-supporting exponents), using T_1(3) = 3 for both residues.
H1 and H2 ask for nondivisibility at the shortened index in each case.

The local conditions are from the parent reduction of
https://mathoverflow.net/questions/498971 and Dolotov's analysis at
https://github.com/dolonet/wagstaff-chebyshev. The group and growth
lemmas below come from mo-498971.R3.H2.R1, which treats a pass at N.
-/

-- Credit: @winsid96

namespace OMA.R_mo_498971_R2_H2_R1

open OMA.R_mo_498971_R2 Polynomial
open scoped QuadraticAlgebra

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/543a585365743b37d855081c20460a3fe0b537bd/reductions/mo-498971.R3.H2.R1.lean#L246 (via LTS Wiki)
lemma exponent_congruence {p N : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hN : 3*N=2^p+1) (hn : 1 < N) : p ∣ N-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have nz : (3 : ZMod p) ≠ 0 := by
    intro bad
    have d := (ZMod.natCast_eq_zero_iff 3 p).mp (by norm_num;exact bad)
    have := Nat.le_of_dvd (by norm_num : 0 < 3) d
    omega
  have modp := congrArg (fun z : ℕ => (z:ZMod p)) hN
  push_cast at modp
  rw [ZMod.pow_card] at modp
  have eq : (N:ZMod p)=1 := by
    apply mul_left_cancel₀ nz
    rw [modp]
    ring
  apply (ZMod.natCast_eq_zero_iff (N-1) p).mp
  rw [Nat.cast_sub (by omega),eq,Nat.cast_one,sub_self]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/543a585365743b37d855081c20460a3fe0b537bd/reductions/mo-498971.R3.H2.R1.lean#L284 (via LTS Wiki)
lemma amplify_modulus {p R N y : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (po : Odd p) (pn : p ∣ N-1)
    (hn : 1 < N) (mult : 4*R ∣ N+1) (odd : Odd R)
    (py : p ∣ y-1) (hy : y%8=1) (dy : 4*R ∣ y-1) :
    8*p*R ∣ y-1 := by
  have cop : p.Coprime R := by
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have ep : p ∣ N+1 := (dvd_mul_of_dvd_right d 4).trans mult
    have sub := Nat.dvd_sub ep pn
    rw [show N+1-(N-1)=2 by omega] at sub
    have := Nat.le_of_dvd (by decide : 0 < 2) sub
    omega
  have eight : 8 ∣ y-1 := by omega
  have cr : Nat.Coprime 8 (p*R) := by
    have h := (po.mul odd).coprime_two_left.pow_left 3
    exact h
  rw [mul_assoc]
  exact cr.mul_dvd_of_dvd_of_dvd eight
    (cop.mul_dvd_of_dvd_of_dvd py ((dvd_mul_left R 4).trans dy))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/543a585365743b37d855081c20460a3fe0b537bd/reductions/mo-498971.R3.H2.R1.lean#L326 (via LTS Wiki)
lemma frob_group {q : ℕ} (hq : q.Prime) (rest : q%8=1 ∨ q%8=3) :
    (q%8=1 ∧ orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod q) 2 0) ∣ q-1) ∨
    (q%8=3 ∧ orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod q) 2 0) ∣ q+1) := by
  have : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 2 0
  let t : A := QuadraticAlgebra.omega
  let a : A := ⟨3,2⟩
  have : CharP A q := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := ZMod q) (a := 2) (b := 0)) q
  have ht : t ^ 2 = 2 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_ofNat, map_zero, zero_mul, add_zero]
  have u : (1+t)^2=a := by ext <;> norm_num [pow_two,t,a,A]
  have hp := hq.two_le
  have h2 : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n];omega)
  have child : t^q=(2:A)^(q/2)*t := calc
    t^q = t^(2*(q/2)+1) := by congr 1;omega
    _ = (2:A)^(q/2)*t := by rw [pow_succ,pow_mul,ht]
  rcases rest with h|h
  · have sq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (by omega)
    have p2 := (ZMod.euler_criterion q h2).mp sq
    have lift : (2:A)^(q/2)=1 := by
      simpa only [map_pow,map_ofNat,map_one] using congrArg (algebraMap (ZMod q) A) p2
    have hf : (1+t)^q=1+t := by rw [add_pow_char,one_pow,child,lift,one_mul]
    have unit : (1+t)*(t-1)=1 := by linear_combination ht
    have sub : (1+t)^(q-1)=1 := by
      have v := congrArg (fun z : A => z*(t-1)) hf
      have hq' : (1+t)^q=(1+t)^(q-1)*(1+t) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      change (1+t)^q*(t-1)=(1+t)*(t-1) at v
      rwa [hq',mul_assoc,unit,mul_one] at v
    left
    refine ⟨h,orderOf_dvd_of_pow_eq_one ?_⟩
    change a^(q-1)=1
    rw [← u,pow_right_comm,sub,one_pow]
  · have p2 : (2 : ZMod q) ^ (q / 2) = -1 := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one q h2 with g|g
      · have a' := (ZMod.exists_sq_eq_two_iff (p:=q) (by omega)).mp
          ((ZMod.euler_criterion q h2).mpr g)
        omega
      · exact g
    have lift : (2:A)^(q/2)= -1 := by
      simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (algebraMap (ZMod q) A) p2
    have hf : (1+t)^q=1-t := by rw [add_pow_char,one_pow,child,lift,neg_one_mul,sub_eq_add_neg]
    have next : (1+t)^(q+1)= -1 := by rw [pow_succ,hf];linear_combination -ht
    right
    refine ⟨h,orderOf_dvd_of_pow_eq_one ?_⟩
    change a^(q+1)=1
    rw [← u,pow_right_comm,next]
    norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/543a585365743b37d855081c20460a3fe0b537bd/reductions/mo-498971.R3.H2.R1.lean#L485 (via LTS Wiki)
lemma odd_dvd {m d : ℕ} (hm : Odd m) (hd : d ∣ m) : Odd d := by
  obtain ⟨e,he⟩ := hd
  rw [he,Nat.odd_mul] at hm
  exact hm.1

/-- A passing prime divides the Chebyshev value at every odd multiple
of the gcd of M with the appropriate group size. -/
lemma pinned {q p v M D : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hi : Odd (p-2)) (hm : 3*M = 2^(p-2)+1) (ho : Odd D)
    (group : orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod q) 2 0) ∣ v)
    (pass : ∃ d : ℕ, orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod q) 2 0) = 4*d ∧
      orderOf (-2 : ZMod (3*d)) ∣ p-2)
    (bound : Nat.gcd M v ∣ D) :
    (q : ℤ) ∣ (Chebyshev.T ℤ (D : ℤ)).eval 3 := by
  obtain ⟨d, hd, test⟩ := pass
  rw [orderOf_dvd_iff_pow_eq_one, neg_two_power _ _ hi, ← hm,
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)] at test
  rw [hd] at group
  obtain ⟨k, hk⟩ := (Nat.dvd_gcd test ((dvd_mul_left d 4).trans group)).trans bound
  rw [hk, Nat.odd_mul] at ho
  have pos : 0 < d := by obtain ⟨j, hj⟩ := ho.1; omega
  apply (local_trace _ _ hq hq2).mpr
  rw [hk, ← Nat.mul_assoc, pow_mul, half_order hq hq2 pos hd, ho.2.neg_one_pow]

lemma datum {q p N : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (po : Odd p)
    (hN : 3*N = 2^p+1) (hq : q.Prime) (ord : orderOf (-2 : ZMod q) = p) :
    q ≠ 2 ∧ q ∣ N ∧ p ∣ q-1 ∧ (q%8=1 ∨ q%8=3) := by
  have q2 : q ≠ 2 := by
    rintro rfl
    have nz := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ord)
    rw [show (-2 : ZMod 2) = 0 by decide, zero_pow hp.ne_zero] at nz
    exact zero_ne_one nz
  have q3 : q ≠ 3 := by
    rintro rfl
    rw [show (-2 : ZMod 3) = 1 by decide, orderOf_one] at ord
    omega
  have : Fact q.Prime := ⟨hq⟩
  have nz : (-2:ZMod q) ≠ 0 := neg_ne_zero.mpr
    (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n]))
  exact ⟨q2,(base_order hp po hq q3 hN).mpr ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nz,
    factor_residue hq q2 po ord⟩

/-- Cancel a factor congruent to minus one in a product congruent to minus one. -/
lemma cofactor_sign {a q c : ℕ} (hq : a ∣ q+1) (hn : a ∣ q*c+1) : a ∣ c-1 := by
  have h := Nat.dvd_sub (dvd_mul_of_dvd_left hq c) hn
  rwa [add_mul, one_mul, Nat.add_sub_add_left] at h

lemma cofactor_neg {a q c : ℕ} (hp : 0 < q) (hc : 0 < c) (hq : a ∣ q+1)
    (hn : a ∣ q*c-1) : a ∣ c+1 := by
  have v := Nat.dvd_sub (dvd_mul_of_dvd_left hq c) hn
  have : 0 < q*c := Nat.mul_pos hp hc
  rw [add_mul, one_mul] at v
  rwa [show q*c+c-(q*c-1) = c+1 by omega] at v

lemma cancel_one {a q c : ℕ} (hq : 0 < q) (hc : 0 < c) (dq : a ∣ q-1)
    (hn : a ∣ q*c-1) : a ∣ c-1 := by
  have h := Nat.dvd_sub hn (dvd_mul_of_dvd_left dq c)
  have hle := Nat.le_mul_of_pos_left c hq
  rw [Nat.sub_mul, one_mul] at h
  rwa [show q*c-1-(q*c-c) = c-1 by omega] at h

lemma lift_four {M v : ℕ} (hm : Odd M) (hv : 4 ∣ v) :
    4 * Nat.gcd M v ∣ v := by
  have h := (hm.of_dvd_nat (Nat.gcd_dvd_left M v)).coprime_two_left.pow_left 2
  exact h.mul_dvd_of_dvd_of_dvd hv (Nat.gcd_dvd_right _ _)

/-- The linear terms in the expansion at (1,1,1) cancel.
The remainder is positive even when the third factor is composite. -/
lemma cancellation {p r s t : ℕ} (hr : 1 < r) (hs : 1 < s) (ht : 1 < t)
    (pr : p ∣ r-1) (ps : p ∣ s-1) (pt : p ∣ t-1) :
    (r+1)*(s+1)*(t+1) < 4*(r*s*t+1) ∧
      p^2 ∣ 4*(r*s*t+1)-(r+1)*(s+1)*(t+1) := by
  obtain ⟨x, hx⟩ := pr
  obtain ⟨y, hy⟩ := ps
  obtain ⟨z, hz⟩ := pt
  have h : 4*(r*s*t+1) = (r+1)*(s+1)*(t+1) +
      p^2 * (2*(x*y+x*z+y*z)+3*p*x*y*z) := by
    rw [show r=p*x+1 by omega, show s=p*y+1 by omega, show t=p*z+1 by omega]
    ring
  have hp : 0 < p := (by by_contra! h; rw [show p = 0 by omega, zero_mul] at hx; omega)
  have x0 : 0 < x := (by by_contra! h; rw [show x = 0 by omega, mul_zero] at hx; omega)
  have y0 : 0 < y := (by by_contra! h; rw [show y = 0 by omega, mul_zero] at hy; omega)
  rw [h, Nat.add_sub_cancel_left]
  exact ⟨Nat.lt_add_of_pos_right (by positivity), dvd_mul_right _ _⟩

/-- An arithmetic obstruction to large joint indices. The expression
for M/D is a sum of *positive* multiples of 4g² and p². -/
lemma gain {p N M d e B : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (pn : p ∣ N-1)
    (hn : 1 < N) (hm : N+1 = 4*M) (dm : Nat.lcm d e ∣ M)
    (bd : 4*d * (4*e) * (4 * Nat.gcd d e) ∣ B)
    (lo : 0 < B) (hi : B < 4*(N+1)) (sq : p^2 ∣ 4*(N+1)-B) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      M = Nat.lcm d e * (4 * Nat.gcd d e ^ 2 * a + p^2*b) := by
  let D := Nat.lcm d e
  let g := Nat.gcd d e
  have rel : g*D = d*e := Nat.gcd_mul_lcm d e
  have f : 4*d * (4*e) * (4*g) = 16*D * (4*g^2) := calc
    _ = 64 * (d*e) * g := by ring
    _ = _ := by rw [← rel]; ring
  change 4*d * (4*e) * (4*g) ∣ B at bd
  rw [f] at bd
  obtain ⟨a, ha⟩ := bd
  have cop : p.Coprime (N+1) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have two := Nat.dvd_sub h pn
    rw [show N+1-(N-1) = 2 by omega] at two
    have := Nat.le_of_dvd (by decide : 0 < 2) two
    omega
  have cp : p.Coprime (16*D) := by
    have c : p.Coprime 4 := cop.of_dvd_right ⟨M,hm⟩
    have c' : p.Coprime (4*D) :=
      cop.of_dvd_right (by rw [hm]; exact Nat.mul_dvd_mul_left _ dm)
    rw [show 16*D = 4*(4*D) by ring]
    exact c.mul_right c'
  have dx : 16*D ∣ 4*(N+1) := by
    rw [hm, ← mul_assoc]
    exact Nat.mul_dvd_mul_left 16 dm
  have db : 16*D ∣ B := ⟨4*g^2*a, by rw [ha, mul_assoc]⟩
  obtain ⟨b,hb⟩ := (cp.pow_left 2).mul_dvd_of_dvd_of_dvd sq (Nat.dvd_sub dx db)
  have ea : 0 < a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
  have eb : 0 < b := by by_contra! h; rw [show b=0 by omega,mul_zero] at hb; omega
  refine ⟨a,b,ea,eb,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
  change 16*M = 16*(D*(4*g^2*a+p^2*b))
  calc
    _ = B + (4*(N+1)-B) := by omega
    _ = _ := by rw [hb,ha]; ring

/-- With two primes 3 mod 8, the leftover factor must absorb their
common divisor. No local test on t is assumed. -/
lemma inert {p N M r s t d e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (pn : p ∣ N-1) (hm : N+1=4*M) (hn8 : N%8=3) (eq : N=r*s*t)
    (hr : 1 < r) (hs : 1 < s) (ht : 0 < t)
    (hr8 : r%8=3) (hs8 : s%8=3)
    (pr : p ∣ r-1) (ps : p ∣ s-1) (pt : p ∣ t-1)
    (dm : d ∣ M) (em : e ∣ M) (dr : 4*d ∣ r+1) (es : 4*e ∣ s+1) :
    t%8=3 ∧ 4 * Nat.gcd d e ∣ t+1 ∧
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        M = Nat.lcm d e * (4 * Nat.gcd d e ^ 2 * a + p^2*b) := by
  have t8 : t%8=3 := by
    rw [eq, Nat.mul_mod, Nat.mul_mod r s, hr8, hs8] at hn8
    omega
  let g := Nat.gcd d e
  have gr : 4*g ∣ r+1 := (Nat.mul_dvd_mul_left 4 (Nat.gcd_dvd_left _ _)).trans dr
  have gs : 4*g ∣ s+1 := (Nat.mul_dvd_mul_left 4 (Nat.gcd_dvd_right _ _)).trans es
  have gn : 4*g ∣ r*(s*t)+1 := by
    rw [← mul_assoc, ← eq, hm]
    exact Nat.mul_dvd_mul_left 4 ((Nat.gcd_dvd_left _ _).trans dm)
  have gt := cofactor_neg (by omega) ht gs (cofactor_sign gr gn)
  obtain ⟨hi,sq⟩ := cancellation hr hs (by omega : 1 < t) pr ps pt
  rw [← eq] at hi sq
  exact ⟨t8,gt,gain hp h5 pn (by omega) hm (Nat.lcm_dvd dm em)
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul dr es) gt) (by positivity) hi sq⟩

/-- In the mixed case, both s and t are 1 modulo 8p. Their respective
moduli have the extra factors e and gcd(d,e). When t=1 the two gcds agree. -/
lemma mixed {p N M r s t : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (pn : p ∣ N-1) (hm : N+1=4*M) (hn8 : N%8=3) (eq : N=r*s*t)
    (hr : 1 < r) (hs : 1 < s) (ht : 0 < t)
    (hr8 : r%8=3) (hs8 : s%8=1)
    (pr : p ∣ r-1) (ps : p ∣ s-1) (pt : p ∣ t-1) :
    let d := Nat.gcd M (r+1)
    let e := Nat.gcd M (s-1)
    8*p*e ∣ s-1 ∧ 8*p*Nat.gcd d e ∣ t-1 ∧
      (t=1 → d=e) ∧ 7*p*Nat.lcm d e*Nat.gcd d e*t < M := by
  intro d e
  have po := hp.odd_of_ne_two (by omega)
  have mo : Odd M := Nat.odd_iff.mpr (by omega)
  have dm : d ∣ M := Nat.gcd_dvd_left _ _
  have em : e ∣ M := Nat.gcd_dvd_left _ _
  have dr : 4*d ∣ r+1 := lift_four mo (by omega)
  have es : 4*e ∣ s-1 := lift_four mo (by omega)
  have dn : 4*d ∣ r*(s*t)+1 := by
    rw [← mul_assoc, ← eq, hm]
    exact Nat.mul_dvd_mul_left _ dm
  have dst := cofactor_sign dr dn
  have inc := Nat.mul_dvd_mul_left 4 (Nat.gcd_dvd_left d e)
  have inc' := Nat.mul_dvd_mul_left 4 (Nat.gcd_dvd_right d e)
  have gt := cancel_one (by omega) ht (inc'.trans es) (inc.trans dst)
  have t8 : t%8=1 := by
    rw [eq, Nat.mul_mod, Nat.mul_mod r s, hr8, hs8] at hn8
    omega
  have en : 4*e ∣ N+1 := by rw [hm]; exact Nat.mul_dvd_mul_left 4 em
  have s8 := amplify_modulus hp h5 po pn (by omega) en (odd_dvd mo em) ps hs8 es
  have t8' := amplify_modulus hp h5 po pn (by omega) (inc'.trans en)
    (odd_dvd mo ((Nat.gcd_dvd_right d e).trans em)) pt t8 gt
  refine ⟨s8,t8',?_,?_⟩
  · intro one
    rw [one, mul_one] at eq dst
    have de : d ∣ e := Nat.dvd_gcd dm ((dvd_mul_left d 4).trans dst)
    have h := Nat.dvd_sub en (dvd_mul_of_dvd_left es r)
    rw [eq, Nat.sub_mul, one_mul, mul_comm s r] at h
    have le := Nat.le_mul_of_pos_right r (by omega : 0 < s)
    rw [show r*s+1-(r*s-r)=r+1 by omega] at h
    exact Nat.dvd_antisymm de (Nat.dvd_gcd em ((dvd_mul_left e 4).trans h))
  · have dl := Nat.le_of_dvd (by omega : 0 < r+1) dr
    have sl := Nat.le_of_dvd (by omega : 0 < s-1) s8
    have pl := Nat.le_of_dvd (by omega : 0 < r-1) pr
    have left : 7*d ≤ 2*r := by omega
    have right : 8*p*e ≤ s := by omega
    have lower : 8*(7*p*Nat.lcm d e*Nat.gcd d e*t) ≤ 2*N := calc
      _ = 56*p*(Nat.gcd d e * Nat.lcm d e)*t := by ring
      _ = 7*d*(8*p*e)*t := by rw [Nat.gcd_mul_lcm]; ring
      _ ≤ 2*r*s*t := Nat.mul_le_mul (Nat.mul_le_mul left right) (le_refl _)
      _ = 2*N := by rw [eq]; ring
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/543a585365743b37d855081c20460a3fe0b537bd/reductions/mo-498971.R3.H2.R1.lean#L462 (via LTS Wiki)
lemma size_bounds (n : ℕ) :
    0 < (Chebyshev.T ℤ (n:ℤ)).eval 3 ∧
    (Chebyshev.T ℤ (n:ℤ)).eval 3 < (Chebyshev.T ℤ ((n+1:ℕ):ℤ)).eval 3 ∧
    (Chebyshev.T ℤ ((n+1:ℕ):ℤ)).eval 3 ≤ 3*6^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have step : (Chebyshev.T ℤ ((n+1+1:ℕ):ℤ)).eval 3 =
        6*(Chebyshev.T ℤ ((n+1:ℕ):ℤ)).eval 3-(Chebyshev.T ℤ (n:ℤ)).eval 3 := by
      rw [show ((n+1+1:ℕ):ℤ)=(n:ℤ)+2 by omega,Chebyshev.T_add_two,
        eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,Nat.cast_add,Nat.cast_one]
      ring
    rw [step,pow_succ]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/543a585365743b37d855081c20460a3fe0b537bd/reductions/mo-498971.R3.H2.R1.lean#L477 (via LTS Wiki)
lemma small_index {N a : ℕ} (ha : 0 < a) (pass : (N:ℤ) ∣ (Chebyshev.T ℤ (a:ℤ)).eval 3) :
    N ≤ 3*6^(a-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h := size_bounds k
  have le := Int.le_of_dvd (lt_trans h.1 h.2.1) pass
  rw [Nat.succ_sub_one]
  exact_mod_cast le.trans h.2.2

lemma large_enough {p N D : ℕ} (hn : 3*N = 2^p+1) (hd : 0 < D)
    (h : N ≤ 3*6^(D-1)) : p ≤ 3*D := by
  by_contra! bad
  have powers : 2^(3*(D-1)+4) ≤ (2:ℕ)^p :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add, pow_mul, show (2:ℕ)^3=8 by decide,
    show (2:ℕ)^4=16 by decide] at powers
  have inc : (6:ℕ)^(D-1) ≤ 8^(D-1) := Nat.pow_le_pow_left (by decide) _
  omega

/-- If there is no residual factor, use the growth of T at the common
index. Otherwise the progression for t already gives a stronger bound. -/
lemma mixed_bound {p N M d e t : ℕ} (hn : 3*N = 2^p+1) (ht : 0 < t)
    (gd : 0 < Nat.gcd d e) (hd : 0 < Nat.lcm d e)
    (mt : 8*p*Nat.gcd d e ∣ t-1) (same : t=1 → d=e)
    (lower : 7*p*Nat.lcm d e*Nat.gcd d e*t < M)
    (small : t=1 → N ≤ 3*6^(Nat.lcm d e-1)) :
    2*p^2*Nat.lcm d e < M := by
  have core : 2*p ≤ 7*Nat.gcd d e*t := by
    by_cases one : t=1
    · have b := large_enough hn hd (small one)
      rw [same one, Nat.lcm_self] at b
      rw [same one, Nat.gcd_self, one, mul_one]
      omega
    · have b := Nat.le_of_dvd (by omega : 0 < t-1) mt
      have x := Nat.le_mul_of_pos_right (8*p) gd
      have y := Nat.le_mul_of_pos_left t gd
      rw [mul_assoc]
      omega
  apply lt_of_le_of_lt _ lower
  calc
    _ = 2*p*(p*Nat.lcm d e) := by ring
    _ ≤ 7*Nat.gcd d e*t*(p*Nat.lcm d e) := Nat.mul_le_mul_right _ core
    _ = _ := by ring

lemma joint {r s D : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (od : Odd D)
    (vr : (r:ℤ) ∣ (Chebyshev.T ℤ (D:ℤ)).eval 3)
    (vs : (s:ℤ) ∣ (Chebyshev.T ℤ (D:ℤ)).eval 3) :
    3 ≤ D ∧ r*s ≤ 3*6^(D-1) ∧
      ((r*s:ℕ):ℤ) ∣ (Chebyshev.T ℤ (D:ℤ)).eval 3 := by
  have v := Int.natCast_dvd.mpr (((Nat.coprime_primes hr hs).mpr ne).mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp vr) (Int.natCast_dvd.mp vs))
  obtain ⟨j,hj⟩ := od
  have small := small_index (by omega : 0 < D) v
  have le := Nat.mul_le_mul hr.two_le hs.two_le
  refine ⟨?_,small,v⟩
  by_contra! bad
  rw [show D-1=0 by omega, pow_zero] at small
  omega

/-- A proper passing prime would have gcd 1 with the preceding prime
index and hence would divide T_1(3) = 3. -/
lemma only_whole {p N M q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hn : 3*N = 2^p+1) (hm : 3*M = 2^(p-2)+1) (four : N+1 = 4*M)
    (hM : M.Prime) (hq : q.Prime) (qn : q ∣ N)
    (pass : (q:ℤ) ∣ (Chebyshev.T ℤ (M:ℤ)).eval 3) : q=N := by
  have po := hp.odd_of_ne_two (by omega)
  have hi : Odd (p-2) := by obtain ⟨k,hk⟩ := po; exact ⟨k-1,by omega⟩
  have h8 : N%8=3 := by
    have : 8 ∣ 2^p := (show 2^3 ∣ 2^p from pow_dvd_pow 2 (by omega))
    omega
  have mo : Odd M := Nat.odd_iff.mpr (by omega)
  have q2 : q ≠ 2 := by rintro rfl; omega
  have q3 : q ≠ 3 := by rintro rfl; exact three_not_dvd hp h5 po hn qn
  have ord := (base_order hp po hq q3 hn).mp qn
  have l := (local_orders hi mo hq q2 hm).mp pass
  have bound (v : ℕ) (hv : 4 ∣ v) (pos : 0 < v)
      (group : orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod q) 2 0) ∣ v) :
      4*M ≤ v := by
    rcases (Nat.dvd_prime hM).mp (Nat.gcd_dvd_left M v) with one|all
    · have hit := pinned hq q2 hi hm (show Odd 1 from ⟨0,rfl⟩) group l (dvd_of_eq one)
      have le := small_index (by decide : 0 < 1) hit
      have := hq.two_le
      norm_num at le
      omega
    · have dvd := lift_four mo hv
      rw [all] at dvd
      exact Nat.le_of_dvd pos dvd
  have le := Nat.le_of_dvd (by omega : 0 < N) qn
  have := hq.two_le
  rcases frob_group hq (factor_residue hq q2 po ord) with ⟨res,g⟩|⟨res,g⟩
  · have := bound (q-1) (by omega) (by omega) g
    omega
  · have := bound (q+1) (by omega) (by omega) g
    omega

/-- The original criterion holds whenever the preceding Wagstaff number
W_(p-2) is prime, without either residual hypothesis. -/
theorem prime_index_criterion {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hM : ((2^(p-2)+1)/3).Prime) :
    let N : ℕ := (2^p+1)/3
    let M : ℕ := (2^(p-2)+1)/3
    N.Prime ↔ (N:ℤ) ∣ (Chebyshev.T ℤ (M:ℤ)).eval 3 := by
  intro N M
  have po := hp.odd_of_ne_two (by omega)
  have hi : Odd (p-2) := by obtain ⟨k,hk⟩ := po; exact ⟨k-1,by omega⟩
  have hn : 3*N = 2^p+1 := times_three p po
  have hm : 3*M = 2^(p-2)+1 := times_three (p-2) hi
  have h8 : N%8=3 := by
    have : 8 ∣ 2^p := (show 2^3 ∣ 2^p from pow_dvd_pow 2 (by omega))
    omega
  have four : N+1 = 4*M := by
    have pow : 2^p = 2^(p-2)*4 := calc
      _ = 2^((p-2)+2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_add]; norm_num
    omega
  refine ⟨fun h => prime_passes N M h h8 four, ?_⟩
  intro pass
  obtain ⟨q,hq,qn,_⟩ := prime_three_mod_four N (by omega)
  have dq : (q:ℤ) ∣ (N:ℤ) := by exact_mod_cast qn
  have eq := only_whole hp h5 hn hm four hM hq qn (dq.trans pass)
  exact eq ▸ hq

/-- A distinct passing pair forces a single proper, nontrivial index D
for the product rs, regardless of the other prime factors of N. -/
lemma compress {p r s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : r.Prime) (hs : s.Prime) (hr8 : r%8=3) (ne : r ≠ s)
    (pass : (∀ q : ℕ, q = r ∨ q = s →
      orderOf (-2 : ZMod q) = p ∧
      ∃ d : ℕ, orderOf (⟨3, 2⟩ : QuadraticAlgebra (ZMod q) 2 0) = 4 * d ∧
        orderOf (-2 : ZMod (3 * d)) ∣ p - 2)) :
    let N := (2^p+1)/3
    let M := (2^(p-2)+1)/3
    let d := Nat.gcd M (r+1)
    ∃ t D : ℕ, 0 < t ∧ N=r*s*t ∧ p ∣ r-1 ∧ p ∣ s-1 ∧ p ∣ t-1 ∧
      3 ≤ D ∧ D ∣ M ∧ p^2*D < M ∧ r*s ≤ 3*6^(D-1) ∧
      ((r*s:ℕ):ℤ) ∣ (Chebyshev.T ℤ (D:ℤ)).eval 3 ∧
      ((let e := Nat.gcd M (s+1)
        s%8=3 ∧ D=Nat.lcm d e ∧ t%8=3 ∧ 4 * Nat.gcd d e ∣ t+1 ∧
          ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ M = D*(4 * Nat.gcd d e ^ 2 * a + p^2*b)) ∨
       (let e := Nat.gcd M (s-1)
        s%8=1 ∧ D=Nat.lcm d e ∧ 8*p*e ∣ s-1 ∧ 8*p*Nat.gcd d e ∣ t-1 ∧
          (t=1 → d=e) ∧ 7*p*D*Nat.gcd d e*t < M ∧ 2*p^2*D < M)) := by
  intro N M d
  have po := hp.odd_of_ne_two (by omega)
  have hi : Odd (p-2) := by obtain ⟨k,hk⟩ := po; exact ⟨k-1,by omega⟩
  have hn : 3*N = 2^p+1 := times_three p po
  have hm : 3*M = 2^(p-2)+1 := times_three (p-2) hi
  have hn8 : N%8=3 := by
    have : 8 ∣ 2^p := (show 2^3 ∣ 2^p from pow_dvd_pow 2 (by omega))
    omega
  have four : N+1 = 4*M := by
    have pow : 2^p = 2^(p-2)*4 := calc
      _ = 2^((p-2)+2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_add]; norm_num
    omega
  have mo : Odd M := Nat.odd_iff.mpr (by omega)
  have pn := exponent_congruence hp h5 hn (by omega)
  obtain ⟨or',lr⟩ := pass r (.inl rfl)
  obtain ⟨os,ls⟩ := pass s (.inr rfl)
  obtain ⟨r2,rn,pr,rr⟩ := datum hp h5 po hn hr or'
  obtain ⟨s2,sn,ps,sr⟩ := datum hp h5 po hn hs os
  obtain ⟨t,eq⟩ := ((Nat.coprime_primes hr hs).mpr ne).mul_dvd_of_dvd_of_dvd rn sn
  have ht : 0 < t := by by_contra! z; rw [show t=0 by omega, mul_zero] at eq; omega
  have r1 := hr.one_lt
  have s1 := hs.one_lt
  have pt : p ∣ t-1 := by
    rw [eq, mul_assoc] at pn
    exact cancel_one hs.pos ht ps (cancel_one hr.pos (Nat.mul_pos hs.pos ht) pr pn)
  have dm : d ∣ M := Nat.gcd_dvd_left _ _
  have dr : 4*d ∣ r+1 := lift_four mo (by omega)
  have rg := (frob_group hr rr).resolve_left (fun h => by have := h.1; omega)
  have both (v : ℕ) (gv : orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod s) 2 0) ∣ v) :
      let D := Nat.lcm d (Nat.gcd M v)
      3 ≤ D ∧ D ∣ M ∧ r*s ≤ 3*6^(D-1) ∧
        ((r*s:ℕ):ℤ) ∣ (Chebyshev.T ℤ (D:ℤ)).eval 3 := by
    intro D
    have div : D ∣ M := Nat.lcm_dvd dm (Nat.gcd_dvd_left _ _)
    have od := odd_dvd mo div
    have vr := pinned hr r2 hi hm od rg.2 lr (Nat.dvd_lcm_left _ _)
    have vs := pinned hs s2 hi hm od gv ls (Nat.dvd_lcm_right _ _)
    obtain ⟨lower,small,hit⟩ := joint hr hs ne od vr vs
    exact ⟨lower,div,small,hit⟩
  rcases frob_group hs sr with ⟨s8,sg⟩ | ⟨s8,sg⟩
  · let e := Nat.gcd M (s-1)
    let D := Nat.lcm d e
    obtain ⟨lo,div,small,hit⟩ := both (s-1) sg
    obtain ⟨se,gt,same,lower⟩ := mixed hp h5 pn four hn8 eq r1 s1 ht hr8 s8 pr ps pt
    have gd : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (by omega))
    have bd : 2*p^2*D < M := mixed_bound hn ht gd (lt_of_lt_of_le (by decide : 0 < 3) lo) gt same lower (by
      intro one
      rw [eq,one,mul_one]
      exact small)
    refine ⟨t,D,ht,eq,pr,ps,pt,lo,div,?_,small,hit,.inr ⟨s8,rfl,se,gt,same,lower,bd⟩⟩
    rw [mul_assoc] at bd
    omega
  · let e := Nat.gcd M (s+1)
    let D := Nat.lcm d e
    obtain ⟨lo,div,small,hit⟩ := both (s+1) sg
    have es : 4*e ∣ s+1 := lift_four mo (by omega)
    obtain ⟨t8,gt,a,b,ha,hb,id⟩ := inert hp h5 pn four hn8 eq r1 s1 ht hr8 s8 pr ps pt
      dm (Nat.gcd_dvd_left _ _) dr es
    refine ⟨t,D,ht,eq,pr,ps,pt,lo,div,?_,small,hit,
      .inl ⟨s8,rfl,t8,gt,a,b,ha,hb,id⟩⟩
    have gd : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (by omega))
    have more : p^2 < 4 * Nat.gcd d e ^ 2 * a + p^2*b := by
      have := Nat.le_mul_of_pos_right (p^2) hb
      have : 0 < 4 * Nat.gcd d e ^ 2 * a := by positivity
      omega
    rw [id, mul_comm (p^2) D]
    exact Nat.mul_lt_mul_of_pos_left more (lt_of_lt_of_le (by decide : 0 < 3) lo)

/-- In particular, uniqueness holds whenever W_(p-2) is prime. -/
theorem prime_index : ∀ p r s : ℕ, p.Prime → 5 ≤ p → ((2^(p-2)+1)/3).Prime → r.Prime → s.Prime → r % 8 = 3 →
    (∀ q : ℕ, q = r ∨ q = s →
      orderOf (-2 : ZMod q) = p ∧
      ∃ d : ℕ, orderOf (⟨3, 2⟩ : QuadraticAlgebra (ZMod q) 2 0) = 4 * d ∧
        orderOf (-2 : ZMod (3 * d)) ∣ p - 2) → r = s := by
  intro p r s hp h5 hM hr hs hr8 pass
  by_contra ne
  obtain ⟨_,D,_,_,_,_,_,lo,div,bd,_⟩ := compress hp h5 hr hs hr8 ne pass
  have h := Nat.le_mul_of_pos_left D (show 0 < p^2 by positivity)
  rcases (Nat.dvd_prime hM).mp div with e|e <;> omega

/-- Two inert primes, with a constrained quotient M/D. -/
def H1 : Prop := ∀ p r s t : ℕ, p.Prime → 5 ≤ p → r.Prime → s.Prime → r ≠ s →
    r%8=3 → s%8=3 → ((2^p+1)/3)=r*s*t → t%8=3 →
    p ∣ r-1 → p ∣ s-1 → p ∣ t-1 →
    let M := (2^(p-2)+1)/3
    let d := Nat.gcd M (r+1)
    let e := Nat.gcd M (s+1)
    let D := Nat.lcm d e
    4 * Nat.gcd d e ∣ t+1 → 3 ≤ D → D ∣ M → p^2*D < M →
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ M = D*(4 * Nat.gcd d e ^ 2 * a + p^2*b)) →
    r*s ≤ 3*6^(D-1) → ¬ ((r*s:ℕ):ℤ) ∣ (Chebyshev.T ℤ (D:ℤ)).eval 3

/-- An inert and a split prime, with a stronger bound and a progression for t. -/
def H2 : Prop := ∀ p r s t : ℕ, p.Prime → 5 ≤ p → r.Prime → s.Prime →
    r%8=3 → s%8=1 → ((2^p+1)/3)=r*s*t → 0 < t →
    p ∣ r-1 → p ∣ s-1 → p ∣ t-1 →
    let M := (2^(p-2)+1)/3
    let d := Nat.gcd M (r+1)
    let e := Nat.gcd M (s-1)
    let D := Nat.lcm d e
    8*p*e ∣ s-1 → 8*p*Nat.gcd d e ∣ t-1 → (t=1 → d=e) →
    3 ≤ D → D ∣ M → 7*p*D*Nat.gcd d e*t < M → 2*p^2*D < M →
    r*s ≤ 3*6^(D-1) → ¬ ((r*s:ℕ):ℤ) ∣ (Chebyshev.T ℤ (D:ℤ)).eval 3

theorem main : H1 → H2 → OMA.R_mo_498971_R2.H2 := by
  intro ii mix p r s hp h5 hr hs hr8 pass
  by_contra ne
  obtain ⟨t,D,ht,eq,pr,ps,pt,lo,div,bd,small,hit,cases⟩ :=
    compress hp h5 hr hs hr8 ne pass
  rcases cases with ⟨s8,rfl,t8,gt,gain⟩ | ⟨s8,rfl,se,gt,same,lower,bound⟩
  · exact ii p r s t hp h5 hr hs ne hr8 s8 eq t8 pr ps pt gt lo div bd gain small hit
  · exact mix p r s t hp h5 hr hs hr8 s8 eq ht pr ps pt se gt same lo div lower bound small hit

end OMA.R_mo_498971_R2_H2_R1
