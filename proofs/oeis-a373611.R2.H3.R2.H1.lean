import OMAReductions.R_oeis_a373611_R2_H3_R2

/-!
# Practical plus nonagonal numbers in the classes divisible by three

For this leaf it suffices to prove the stronger assertion for all n > 325808
with n divisible by 3. For the unbounded part, use the two roots modulo 27 in
distinct residue classes modulo 3 and both parity families of the 2-adic root.
Fourteen scale-normalized intervals certify all dyadic scales g >= 4.
The finite part is certified by 219 practical-remainder progressions.
All coverage and interval data are checked by the Lean kernel.

Uses the merged practical-product lemma and binary root lemma from
@jh005479-sudo (A373611.R2), and the target reduction of @qtyan0721.
The independently constructed joint-root covering is inspired by the method
of @wzwzwz9394 for the different 17-gonal problem in PR #275964.
-/


namespace A373611H1
open OMA.S_oeis_a373611

private abbrev F (x : ℕ) := x*(14*x-5)
private abbrev G (x : ℕ) := x*(14*x+9)+1

theorem odd_index (y : ℕ) : polygonal (2*y+1) = G y := by
  unfold polygonal G
  rw [show 7*(2*y+1)-5 = 2*(7*y+1) by omega]
  rw [show (2*y+1)*(2*(7*y+1))=2*((2*y+1)*(7*y+1)) by ring]
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  ring

theorem F_add (x : ℕ) : F x + 5*x = 14*x^2 := by
  by_cases hz : x=0
  · simp [hz]
  have h : 5 ≤ 14*x := by omega
  dsimp [F]
  rw [Nat.mul_comm 5 x, ← Nat.mul_add, Nat.sub_add_cancel h]
  ring

theorem odd_cast (M y : ℕ) :
    (polygonal (2*y+1) : ZMod M) = (2*(y:ZMod M)+1)*(7*(y:ZMod M)+1) := by
  rw [odd_index]
  dsimp [G]
  push_cast
  ring

theorem even_congr {m x y : ℕ} (h : x ≡ y [MOD m]) :
    polygonal (2*x) ≡ polygonal (2*y) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [PracticalNonagonal.even_index, PracticalNonagonal.even_index,
    PracticalNonagonal.cast_index, PracticalNonagonal.cast_index,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]

theorem odd_reflect {m x y : ℕ} (h : m ∣ 7*(x+y)+1) :
    polygonal (2*y+1) ≡ polygonal (2*x) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [odd_cast, PracticalNonagonal.even_index, PracticalNonagonal.cast_index]
  push_cast at hh
  linear_combination (2*(y:ZMod m)-2*(x:ZMod m)+1)*hh

theorem mod7_even {x w : ℕ} (h : 2*x ≡ w [MOD 7]) :
    polygonal (2*x) ≡ w [MOD 7] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [PracticalNonagonal.even_index, PracticalNonagonal.cast_index]
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at hh
  rw [show (14:ZMod 7)=0 by decide, zero_mul, zero_sub, show (-5:ZMod 7)=2 by decide]
  simpa [mul_comm] using hh

theorem mod7_odd {x w : ℕ} (h : 2*x+1 ≡ w [MOD 7]) :
    polygonal (2*x+1) ≡ w [MOD 7] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [odd_cast]
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at hh
  rw [show (7:ZMod 7)=0 by decide]
  simpa using hh

theorem linear_phase {g m : ℕ} (hm : 0 < m) (co : g.Coprime m) (x r : ℕ) :
    ∃ a < m, x+g*a ≡ r [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime g m).2 co
  let z : ZMod m := (↑u⁻¹ : ZMod m) * ((r:ZMod m) - (x:ZMod m))
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val, ← hu]
  dsimp [z]
  rw [← mul_assoc, Units.mul_inv, one_mul]
  ring

theorem roots27 (n : ℕ) (h : n%3=0) :
    ∃ r s : ℕ, r%3=0 ∧ s%3=1 ∧ F r ≡ n [MOD 27] ∧ F s ≡ n [MOD 27] := by
  have table : ∀ a : Fin 27, a.val%3=0 → ∃ r s : Fin 27,
      r.val%3=0 ∧ s.val%3=1 ∧ F r.val%27=a.val ∧ F s.val%27=a.val := by decide +kernel
  have ha : n%27%3=0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27),h]
  obtain ⟨r,s,hr,hs,er,es⟩ := table ⟨_, Nat.mod_lt _ (by decide)⟩ ha
  exact ⟨r,s,hr,hs,er,es⟩

theorem scale_reflection (a : ℕ) : ∃ z K : ℕ, (z=1 ∨ z=2 ∨ z=4) ∧ 7*K+1=z*2^a := by
  have ha : (2:ℕ)^a%7=1 ∨ (2:ℕ)^a%7=2 ∨ (2:ℕ)^a%7=4 := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h|h|h <;> (rw [h]; decide)
  rcases ha with ha|ha|ha
  · refine ⟨1,2^a/7,.inl rfl,?_⟩
    have h := Nat.mod_add_div (2^a) 7
    omega
  · refine ⟨4,4*(2^a/7)+1,.inr (.inr rfl),?_⟩
    have h := Nat.mod_add_div (2^a) 7
    omega
  · refine ⟨2,2*(2^a/7)+1,.inr (.inl rfl),?_⟩
    have h := Nat.mod_add_div (2^a) 7
    omega

def sg3 (c : ℕ) : ℕ := (3*3^c-1)/2

def sg7 (b : ℕ) : ℕ := (7*7^b-1)/6

def seed (g e c b : ℕ) : ℕ := g*2^e*3^c*7^b

theorem sum_seed (a e c b : ℕ) :
    (∑ d ∈ (seed (2^a) e c b).divisors,d) =
      (2*(2^a*2^e)-1)*sg3 c*sg7 b := by
  unfold seed
  rw [← pow_add]
  have h23 : Nat.Coprime (2^(a+e)) (3^c) := (by decide : Nat.Coprime 2 3).pow (a+e) c
  have h27 : Nat.Coprime (2^(a+e)) (7^b) := (by decide : Nat.Coprime 2 7).pow (a+e) b
  have h37 : Nat.Coprime (3^c) (7^b) := (by decide : Nat.Coprime 3 7).pow c b
  rw [Nat.Coprime.sum_divisors_mul (h27.mul_left h37), Nat.Coprime.sum_divisors_mul h23,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7),
    Nat.geomSum_eq (by decide : 2 ≤ 2), Nat.geomSum_eq (by decide : 2 ≤ 3),
    Nat.geomSum_eq (by decide : 2 ≤ 7), pow_succ, pow_succ, pow_succ]
  norm_num [sg3,sg7,Nat.mul_comm]

theorem seed_isPractical {a e c b : ℕ} (ha : 2 ≤ a) (hb : b ≤ 1) :
    IsPractical (seed (2^a) e c b) := by
  have hpow : 4 ≤ (2:ℕ)^(a+e) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a+e by omega)
  have hfirst : IsPractical (2^(a+e)*3^c) := by
    induction c with
    | zero => simpa using PracticalNonagonal.practical_two_pow (a+e)
    | succ c ih =>
      rw [pow_succ, ← Nat.mul_assoc]
      apply PracticalNonagonal.practical_mul ih (by decide)
      have hp : (2^ (a+e) : ℕ) ≤ 2^(a+e)*3^c := Nat.le_mul_of_pos_right _ (by positivity)
      have hd : (2^(a+e)*3^c) ∈ (2^(a+e)*3^c).divisors :=
        Nat.mem_divisors_self _ (by positivity)
      have hs := Finset.single_le_sum (f := fun d : ℕ => d) (fun i _ => Nat.zero_le i) hd
      omega
  unfold seed
  rw [← pow_add]
  interval_cases b
  · simpa using hfirst
  · simp only [pow_one]
    refine PracticalNonagonal.practical_mul hfirst (by decide) ?_
    have hd : 4 ∣ 2^(a+e)*3^c :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ a+e by omega)) (3^c)
    let m := (2^(a+e)*3^c : ℕ)
    have hm : 0 < m := by dsimp [m]; positivity
    change 4 ∣ m at hd
    obtain ⟨q,hq⟩ := hd
    have hq' : 0 < q := by omega
    have hs := PracticalNonagonal.sigma_mul_lower q 4 hq' (by decide)
    have h4 : (∑ d ∈ (4:ℕ).divisors,d) = 7 := by decide +kernel
    rw [h4, Nat.mul_comm q 4, ← hq] at hs
    exact (show 7 ≤ (∑ d ∈ m.divisors,d)+1 by omega)

theorem merge  {m r x y : ℕ} (h : m.Coprime r) (hm : x ≡ y [MOD m])
    (hr : x ≡ y [MOD r]) (hl : x ≤ y) : x ≡ y [MOD m*r] := by
  apply (Nat.modEq_iff_dvd' hl).2
  exact h.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hl).1 hm) ((Nat.modEq_iff_dvd' hl).1 hr)

theorem from_bounds {n k a e c b : ℕ} (ha : 2 ≤ a) (hb : b ≤ 1)
    (hs : polygonal k ≡ n [MOD seed (2^a) e c b]) (pos : polygonal k < n)
    (upper : n ≤ polygonal k + seed (2^a) e c b *
      ((2*(2^a*2^e)-1)*sg3 c*sg7 b)) :
    IsRepresentable n := by
  let m := seed (2^a) e c b
  have hm : 0 < m := by dsimp [m,seed]; positivity
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' pos.le).mp hs
  have en : m*q+polygonal k=n := by
    change n - polygonal k = m*q at hq
    omega
  refine ⟨m*q,k,PracticalNonagonal.practical_mul (seed_isPractical ha hb) (by
    by_contra! h
    have hz : q=0 := by omega
    simp [hz] at en
    omega) ?_, en⟩
  rw [sum_seed]
  change n ≤ polygonal k + m * ((2*(2^a*2^e)-1)*sg3 c*sg7 b) at upper
  have ul : q ≤ (2*(2^a*2^e)-1)*sg3 c*sg7 b :=
    Nat.le_of_mul_le_mul_left (by omega) hm
  omega

end A373611H1

namespace A373611H1

def L (o : Bool) (z i j : ℕ) : ℕ :=
  if o then 28*j+4*z-7*(i+1) else 28*j+7*i

def H (o : Bool) (z i j : ℕ) : ℕ :=
  if o then 28*j+4*z-7*i else 28*j+7*(i+1)

-- The small odd factors and exact (arithmetic) divisor sums.
def d0 (e c b : ℕ) : ℕ := 2^e*3^c*7^b

def budget (e c b : ℕ) : ℕ :=
  784*d0 e c b*(8*2^e-1)*((3*3^c-1)/2)*((7*7^b-1)/6)

def geom (J Y z i j e c b : ℕ) (o : Bool) : Bool :=
  let lo := L o z i j
  let hi := H o z i j
  decide ((o=true → 7*(i+1) < 28*j+4*z) ∧
    56*hi^2+(if o then 140*hi else 0) < 56*784*J^2 ∧
    56*784*Y^2+(if o then 0 else 140*hi) ≤ 56*lo^2+budget e c b)


end A373611H1

namespace A373611H1
open OMA.S_oeis_a373611

def index (g K x j : ℕ) (o : Bool) : ℕ :=
  if o then 2*(K+g*j-x)+1 else 2*(x+g*j)

theorem cut_nonneg {g K z i x j : ℕ} (hg:4 ≤ g) (hK:7*K+1=z*g) (hx : 4*x ≤ g*(i+1))
    (hh:7*(i+1) < 28*j+4*z) : x ≤ K+g*j := by
  have t1 := Nat.mul_le_mul_left 7 hx
  have t2 := Nat.mul_le_mul_left g (show 7*(i+1)+1 ≤ 28*j+4*z by omega)
  have t3 : g*(28*j+4*z) = 4*(7*(K+g*j)+1) := by
    calc
      g*(28*j+4*z) = 28*(g*j)+4*(z*g) := by ring
      _ = _ := by rw [← hK]; ring
  rw [t3, Nat.mul_add] at t2
  have e : 7 * (g * (i + 1)) = g*(7*(i+1)) := by ring
  rw [e] at t1
  omega

private theorem room_budget {a e c b : ℕ} (hg : 4 ≤ (2:ℕ)^a) :
    (2^a)^2*budget e c b ≤ (4*784)*(seed (2^a) e c b*((2*(2^a*2^e)-1)*sg3 c*sg7 b)) := by
  let g := (2:ℕ)^a
  have hu : 0 < (2:ℕ)^e := by positivity
  have na : 1 ≤ 8*(2:ℕ)^e := by omega
  have gp : 0 < g := by dsimp [g]; positivity
  have nb : 1 ≤ 2*(g*(2:ℕ)^e) := Nat.succ_le_of_lt (by positivity)
  have hgi : (4:ℤ) ≤ (g:ℤ) := by exact_mod_cast hg
  have hh : g*(8*(2:ℕ)^e-1) ≤ 4*(2*(g*2^e)-1) := by
    zify [na,nb] at ⊢
    nlinarith only [hgi]
  have hm := Nat.mul_le_mul_left (784*g*d0 e c b*sg3 c*sg7 b) hh
  unfold budget d0 seed sg3 sg7 at *
  change g^2 * (784 * (2^e*3^c*7^b) * (8*2^e-1) * ((3*3^c-1)/2) * ((7*7^b-1)/6)) ≤ _
  change _ ≤ (4*784)*(g*2^e*3^c*7^b*((2*(g*2^e)-1)*((3*3^c-1)/2)*((7*7^b-1)/6)))
  convert hm using 1 <;> ring

theorem geometry {a J Y z K i j x e c b n : ℕ} {o : Bool}
    (ha:2 ≤ a) (hK:7*K+1=z*2^a)
    (hxl:(2^a)*i ≤ 4*x) (hxh:4*x ≤ (2^a)*(i+1))
    (hnl:14*(2^a*J)^2 ≤ n) (hnh:n ≤ 14*(2^a*Y)^2)
    (hgeom:geom J Y z i j e c b o=true) :
    let k := index (2^a) K x j o
    polygonal k < n ∧ n ≤ polygonal k + seed (2^a) e c b*((2*(2^a*2^e)-1)*sg3 c*sg7 b) := by
  dsimp only
  let g := (2:ℕ)^a
  have gp : 0 < g := by dsimp [g]; positivity
  have gb : 4 ≤ g := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  let B := seed g e c b*((2*(g*2^e)-1)*sg3 c*sg7 b)
  let k := index g K x j o
  let m := polygonal k
  let l := L o z i j
  let h := H o z i j
  change m < n ∧ n ≤ m+B
  have hm : g^2*budget e c b ≤ (4*784)*B := room_budget gb
  have hc :
      (o=true → 7*(i+1) < 28*j+4*z) ∧
      56*h^2+(if o then 140*h else 0) < 56*784*J^2 ∧
      56*784*Y^2+(if o then 0 else 140*h) ≤ 56*l^2+budget e c b := by
    exact decide_eq_true_eq.mp hgeom
  have hnLo : g^2*(56*784*J^2) ≤ (4*784)*n := by
    calc
      _ = (4*784)*(14*(g*J)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hnl
  have hnHi : (4*784)*n ≤ g^2*(56*784*Y^2) := by
    calc
      _ ≤ (4*784)*(14*(g*Y)^2) := Nat.mul_le_mul_left _ hnh
      _ = _ := by ring
  have transfer (A C : ℕ)
      (h1 : (4*784)*m ≤ g^2*A)
      (h2 : g^2*C ≤ (4*784)*m+g^2*(if o then 0 else 140*h))
      (hA : A < 56*784*J^2) (hC : 56*784*Y^2+(if o then 0 else 140*h) ≤ C+budget e c b) :
      m < n ∧ n ≤ m+B := by
    have hl := Nat.mul_lt_mul_of_pos_left hA (show 0 < g^2 by positivity)
    have hh := Nat.mul_le_mul_left (g^2) hC
    rw [Nat.mul_add, Nat.mul_add] at hh
    exact ⟨by omega,by omega⟩
  cases o with
  | false =>
    have hl : l = 28*j+7*i := rfl
    have hh : h = 28*j+7*(i+1) := rfl
    let t := x+g*j
    have hmod : m=t*(14*t-5) := by
      dsimp [m,k,index,t]
      exact PracticalNonagonal.even_index _
    have htl : g*l ≤ 28*t := by
      rw [hl]
      have hv := Nat.mul_le_mul_left 7 hxl
      dsimp [t]
      calc
        _ = 28*(g*j)+7*(g*i) := by ring
        _ ≤ 28*(g*j)+7*(4*x) := Nat.add_le_add_left hv _
        _ = _ := by ring
    have hth : 28*t ≤ g*h := by
      rw [hh]
      have hv := Nat.mul_le_mul_left 7 hxh
      dsimp [t]
      calc
        _ = 28*(g*j)+7*(4*x) := by ring
        _ ≤ 28*(g*j)+7*(g*(i+1)) := Nat.add_le_add_left hv _
        _ = _ := by ring
    have heq : 784*m + 140*(28*t) = 14*(28*t)^2 := by
      rw [hmod]
      have hm := congrArg ((784:ℕ) * ·) (F_add t)
      rw [Nat.mul_add] at hm
      convert hm using 1 <;> ring
    have hscaled1 := Nat.mul_le_mul_left 56 (Nat.pow_le_pow_left hth 2)
    have hscaled2 := Nat.mul_le_mul_left 56 (Nat.pow_le_pow_left htl 2)
    have hcross : 4*(140*(28*t)) ≤ g^2*(140*h) := by
      calc
        _ ≤ 4*(140*(g*h)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 140 hth)
        _ = 4*(g*(140*h)) := by ring
        _ ≤ g*(g*(140*h)) := Nat.mul_le_mul_right _ gb
        _ = _ := by ring
    have hH : 56*(g*h)^2 = g^2*(56*h^2) := by ring
    have hL : 56*(g*l)^2 = g^2*(56*l^2) := by ring
    have hQ : 56*(28*t)^2 = 4*(14*(28*t)^2) := by ring
    rw [hQ,hH,← heq,Nat.mul_add] at hscaled1
    rw [hQ,hL,← heq,Nat.mul_add] at hscaled2
    exact transfer (56*h^2) (56*l^2) (by omega) (by simpa using (show
      g^2*(56*l^2) ≤ (4*784)*m+g^2*(140*h) by omega)) hc.2.1 hc.2.2
  | true =>
    have guard := hc.1 rfl
    have hxK : x ≤ K+g*j := cut_nonneg gb hK hxh guard
    let y := K+g*j-x
    let t := 4*(7*y+1)
    have heqT : t+28*x=g*(28*j+4*z) := by
      have yy : y+x=K+g*j := Nat.sub_add_cancel hxK
      calc
        _ = 28*(y+x)+4 := by dsimp [t]; ring
        _ = 28*(K+g*j)+4 := by rw [yy]
        _ = 28*(g*j)+4*(7*K+1) := by ring
        _ = _ := by rw [hK]; ring
    have hl : l+7*(i+1)=28*j+4*z := by
      dsimp [l,L]
      omega
    have hh : h+7*i=28*j+4*z := by
      dsimp [h,H]
      omega
    have hlm := congrArg (g*·) hl
    have hhm := congrArg (g*·) hh
    rw [Nat.mul_add,← heqT] at hlm hhm
    have hx1 := Nat.mul_le_mul_left 7 hxl
    have hx2 := Nat.mul_le_mul_left 7 hxh
    have e1 : 7*(g*i)=g*(7*i) := by ring
    have e2 : 7*(g*(i+1))=g*(7*(i+1)) := by ring
    rw [e1] at hx1
    rw [e2] at hx2
    have htl : g*l ≤ t := by omega
    have hth : t ≤ g*h := by omega
    have heq : 784*m = 14*t^2+140*t := by
      dsimp [m,k,index,t,y]
      rw [odd_index]
      ring
    have hscaled1 := Nat.mul_le_mul_left 56 (Nat.pow_le_pow_left hth 2)
    have hscaled2 := Nat.mul_le_mul_left 56 (Nat.pow_le_pow_left htl 2)
    have hcross : 4*(140*t) ≤ g^2*(140*h) := by
      calc
        _ ≤ 4*(140*(g*h)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 140 hth)
        _ = 4*(g*(140*h)) := by ring
        _ ≤ g*(g*(140*h)) := Nat.mul_le_mul_right _ gb
        _ = _ := by ring
    have hH : 56*(g*h)^2 = g^2*(56*h^2) := by ring
    have hL : 56*(g*l)^2 = g^2*(56*l^2) := by ring
    have hQ : 56*t^2 = 4*(14*t^2) := by ring
    have h2 : (4*784)*m = 4*(14*t^2)+4*(140*t) := by rw [Nat.mul_assoc,heq,Nat.mul_add]
    rw [hQ,hH] at hscaled1
    rw [hQ,hL] at hscaled2
    refine transfer (56*h^2+140*h) (56*l^2) ?_ (by simp; omega) hc.2.1 hc.2.2
    rw [Nat.mul_add]
    omega

end A373611H1

namespace A373611H1
open OMA.S_oeis_a373611
open scoped Finset

def repeatMask (step a : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n=0 then 0 else a
  | fuel+1, n =>
      if n ≤ 1 then (if n=0 then 0 else a)
      else
        let k := n/2
        let p := repeatMask step a fuel k
        (p ||| (p <<< (step*k))) ||| (if n%2=1 then a <<< (step*(n-1)) else 0)

theorem repeatMask_ok {step a : ℕ} (fuel n x : ℕ)
    (h : (repeatMask step a fuel n).testBit x=true) :
    ∃ j < n, ∃ r : ℕ, x=r+step*j ∧ a.testBit r=true := by
  induction fuel generalizing n x with
  | zero =>
    unfold repeatMask at h
    split at h
    · simp at h
    next hn => exact ⟨0,by omega,x,by simp,h⟩
  | succ fuel IH =>
    unfold repeatMask at h
    split at h
    next hn =>
      split at h
      · simp at h
      · exact ⟨0,by omega,x,by simp,h⟩
    next hn =>
      simp only [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with (h|h)|h
      · obtain ⟨j,hj,r,he,hr⟩ := IH (n/2) x h
        exact ⟨j,by omega,r,he,hr⟩
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨j,hj,r,he,hr⟩ := IH (n/2) (x-step*(n/2)) h.2
        refine ⟨j+n/2,by omega,r,?_ ,hr⟩
        rw [Nat.mul_add]
        omega
      · split at h
        next hodd =>
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨n-1,by omega,x-step*(n-1),by omega,h.2⟩
        · simp at h

structure FinLine where
  k : ℕ
  a : ℕ
  c : ℕ
  b : ℕ
  q : ℕ
  s : ℕ
  len : ℕ

private def fseed (r : FinLine) := seed (2^r.a) 0 r.c r.b
private def fsum (r : FinLine) := (2*(2^r.a)-1)*sg3 r.c*sg7 r.b
private def startN (r : FinLine) := fseed r*r.q+polygonal r.k
private def stepN (r : FinLine) := fseed r*r.s

private def fline (r : FinLine) : ℕ :=
  if 2 ≤ r.a ∧ r.b ≤ 1 ∧ 0 < r.q ∧ 0 < r.len ∧ r.q+r.s*(r.len-1) ≤ fsum r ∧
    108603 ≤ startN r/3 ∧ startN r%3=0 ∧ stepN r%3=0 then
    (repeatMask (stepN r/3) 1 11 r.len) <<< (startN r/3-108603)
  else 0

set_option maxRecDepth 8192 in
private theorem fline_ok {r : FinLine} {i : ℕ} (hh : (fline r).testBit i=true) :
    IsRepresentable (3*(108603+i)) := by
  unfold fline at hh
  split at hh
  next hv =>
    obtain ⟨ha,hb,hq,hl,hmax,hfirst,hstart,hstep⟩ := hv
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨j,hj,t,he,ht⟩ := repeatMask_ok 11 r.len _ hh.2
    have ht0 : t=0 := by
      by_contra h
      have ht' : 0 < t := Nat.pos_of_ne_zero h
      have hbit := Nat.testBit_lt_two_pow (x:=1) (i:=t)
        (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) ht'))
      rw [hbit] at ht
      exact Bool.noConfusion ht
    subst t
    let q := r.q+r.s*j
    have hQ : q ≤ fsum r := Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show j ≤ r.len-1 by omega)) _) hmax
    have hm := seed_isPractical (a:=r.a) (e:=0) (c:=r.c) (b:=r.b) ha hb
    have basis := sum_seed r.a 0 r.c r.b
    simp only [pow_zero, Nat.mul_one] at basis
    have hx1 : 3*(startN r/3)=startN r := by have a := Nat.mod_add_div (startN r) 3; omega
    have hx2 : 3*(stepN r/3)=stepN r := by have a := Nat.mod_add_div (stepN r) 3; omega
    have sh : 108603+i = startN r/3+(stepN r/3)*j := by omega
    refine ⟨fseed r*q,r.k,PracticalNonagonal.practical_mul hm (by dsimp [q]; omega) ?_,?_⟩
    · unfold fseed
      rw [sum_seed]
      simp only [pow_zero, Nat.mul_one]
      exact hQ.trans (Nat.le_succ _)
    · calc
        _ = startN r+stepN r*j := by unfold startN stepN q; ring
        _ = 3*(startN r/3+(stepN r/3)*j) := by rw [Nat.mul_add,← Nat.mul_assoc,hx1,hx2]
        _ = _ := by rw [sh]
  next => simp at hh

private def frows : List FinLine := [
  ⟨306,6,1,0,1,1,508⟩,
  ⟨308,6,1,0,1,1,508⟩,
  ⟨309,6,1,0,1,1,508⟩,
  ⟨305,6,1,0,6,1,503⟩,
  ⟨296,3,3,0,93,1,499⟩,
  ⟨297,3,3,0,83,1,499⟩,
  ⟨299,3,3,0,64,1,499⟩,
  ⟨300,3,3,0,54,1,499⟩,
  ⟨294,3,3,0,112,1,489⟩,
  ⟨303,6,1,0,28,1,481⟩,
  ⟨302,6,1,0,39,1,470⟩,
  ⟨291,3,3,0,140,1,461⟩,
  ⟨311,3,3,0,1,1,444⟩,
  ⟨288,3,3,0,168,1,433⟩,
  ⟨312,3,3,0,1,1,433⟩,
  ⟨314,3,1,1,1,1,480⟩,
  ⟨317,3,1,1,1,1,480⟩,
  ⟨318,6,1,0,1,1,419⟩,
  ⟨320,4,2,0,1,1,403⟩,
  ⟨303,3,3,0,25,1,499⟩,
  ⟨311,6,1,0,1,1,499⟩,
  ⟨305,3,3,0,5,1,499⟩,
  ⟨306,3,3,0,1,1,493⟩,
  ⟨252,5,2,0,362,1,375⟩,
  ⟨257,5,2,0,331,1,375⟩,
  ⟨258,5,2,0,325,1,375⟩,
  ⟨261,5,2,0,306,1,375⟩,
  ⟨263,5,2,0,293,1,375⟩,
  ⟨240,5,2,0,434,1,374⟩,
  ⟨255,5,2,0,344,1,374⟩,
  ⟨260,5,2,0,313,1,374⟩,
  ⟨293,6,1,0,136,1,373⟩,
  ⟨308,3,3,0,1,1,474⟩,
  ⟨285,3,3,0,196,1,405⟩,
  ⟨236,5,2,0,457,1,363⟩,
  ⟨314,3,3,0,1,1,413⟩,
  ⟨317,4,2,0,1,1,403⟩,
  ⟨326,4,2,0,1,1,403⟩,
  ⟨269,2,2,1,291,1,428⟩,
  ⟨278,2,2,1,223,1,428⟩,
  ⟨290,3,3,0,149,1,452⟩,
  ⟨329,4,2,0,1,1,386⟩,
  ⟨282,3,3,0,224,1,377⟩,
  ⟨249,5,2,0,380,1,375⟩,
  ⟨216,2,4,0,504,1,333⟩,
  ⟨219,2,4,0,490,1,333⟩,
  ⟨224,2,4,0,466,1,333⟩,
  ⟨227,2,4,0,451,1,333⟩,
  ⟨243,2,4,0,370,1,333⟩,
  ⟨251,2,4,0,327,1,333⟩,
  ⟨281,3,3,0,233,1,368⟩,
  ⟨309,2,2,1,1,1,397⟩,
  ⟨302,3,3,0,35,1,499⟩,
  ⟨293,3,3,0,121,1,480⟩,
  ⟨231,2,4,0,431,1,333⟩,
  ⟨242,2,4,0,375,1,333⟩,
  ⟨239,2,4,0,391,1,333⟩,
  ⟨218,2,4,0,494,1,333⟩,
  ⟨200,2,4,0,576,1,272⟩,
  ⟨212,2,4,0,522,1,326⟩,
  ⟨312,4,2,0,1,1,403⟩,
  ⟨327,4,2,0,1,1,403⟩,
  ⟨267,5,2,0,268,1,374⟩,
  ⟨222,2,4,0,475,1,333⟩,
  ⟨324,3,3,0,1,1,310⟩,
  ⟨192,2,4,0,609,1,239⟩,
  ⟨204,2,4,0,558,1,290⟩,
  ⟨254,5,2,0,350,1,374⟩,
  ⟨314,6,1,0,1,1,465⟩,
  ⟨273,3,3,0,304,1,297⟩,
  ⟨300,4,2,0,81,1,323⟩,
  ⟨102,3,2,1,575,1,214⟩,
  ⟨125,3,2,1,539,1,214⟩,
  ⟨294,3,1,1,143,1,338⟩,
  ⟨287,5,2,0,133,1,375⟩,
  ⟨245,5,2,0,404,1,375⟩,
  ⟨323,6,1,0,1,1,361⟩,
  ⟨164,4,3,0,538,1,249⟩,
  ⟨156,4,3,0,558,1,250⟩,
  ⟨180,4,3,0,493,1,250⟩,
  ⟨131,6,2,0,462,1,188⟩,
  ⟨33,6,2,0,560,1,187⟩,
  ⟨111,6,2,0,492,1,187⟩,
  ⟨113,6,2,0,489,1,187⟩,
  ⟨119,6,2,0,481,1,187⟩,
  ⟨275,5,2,0,215,1,375⟩,
  ⟨299,6,1,0,72,1,437⟩,
  ⟨122,6,2,0,476,1,187⟩,
  ⟨266,5,2,0,274,1,375⟩,
  ⟨309,3,3,0,1,1,464⟩,
  ⟨296,6,1,0,104,1,405⟩,
  ⟨3,3,4,0,503,1,167⟩,
  ⟨35,3,4,0,497,1,166⟩,
  ⟨297,6,1,0,93,1,416⟩,
  ⟨342,4,2,0,1,1,174⟩,
  ⟨23,3,4,0,501,1,166⟩,
  ⟨6,3,4,0,503,1,167⟩,
  ⟨27,3,4,0,499,1,167⟩,
  ⟨11,3,4,0,503,1,166⟩,
  ⟨273,5,2,0,228,1,375⟩,
  ⟨248,5,2,0,386,1,375⟩,
  ⟨15,3,4,0,502,1,167⟩,
  ⟨18,3,4,0,502,1,166⟩,
  ⟨2,3,4,0,503,1,167⟩,
  ⟨129,4,3,0,621,1,249⟩,
  ⟨198,5,2,0,657,1,163⟩,
  ⟨318,3,3,0,1,1,372⟩,
  ⟨26,3,4,0,500,1,166⟩,
  ⟨137,4,3,0,603,1,250⟩,
  ⟨153,4,3,0,566,1,250⟩,
  ⟨243,5,2,0,416,1,375⟩,
  ⟨152,4,3,0,568,1,250⟩,
  ⟨14,4,3,0,753,1,250⟩,
  ⟨149,4,3,0,576,1,249⟩,
  ⟨264,5,2,0,287,1,375⟩,
  ⟨140,4,3,0,597,1,249⟩,
  ⟨165,4,3,0,535,1,250⟩,
  ⟨332,3,3,0,1,1,225⟩,
  ⟨30,4,3,0,748,1,249⟩,
  ⟨32,6,2,0,560,1,187⟩,
  ⟨51,6,2,0,551,1,187⟩,
  ⟨282,5,2,0,168,1,374⟩,
  ⟨120,4,3,0,639,1,249⟩,
  ⟨294,6,1,0,126,1,383⟩,
  ⟨42,6,2,0,556,1,187⟩,
  ⟨144,4,3,0,588,1,249⟩,
  ⟨305,5,2,0,4,1,374⟩,
  ⟨182,5,2,0,731,1,89⟩,
  ⟨189,5,2,0,699,1,121⟩,
  ⟨20,4,3,0,752,1,249⟩,
  ⟨47,4,3,0,737,1,250⟩,
  ⟨215,5,2,0,572,1,248⟩,
  ⟨45,6,2,0,554,1,187⟩,
  ⟨132,4,3,0,614,1,250⟩,
  ⟨195,5,2,0,671,1,149⟩,
  ⟨159,4,3,0,551,1,249⟩,
  ⟨59,6,2,0,545,1,187⟩,
  ⟨24,6,2,0,563,1,187⟩,
  ⟨294,4,1,1,72,1,321⟩,
  ⟨182,4,1,1,626,1,321⟩,
  ⟨110,6,2,0,493,1,187⟩,
  ⟨9,4,3,0,754,1,250⟩,
  ⟨303,2,3,0,49,1,232⟩,
  ⟨170,4,3,0,522,1,249⟩,
  ⟨83,6,2,0,525,1,187⟩,
  ⟨6,4,3,0,754,1,250⟩,
  ⟨0,6,2,0,566,1,187⟩,
  ⟨285,5,2,0,147,1,375⟩,
  ⟨93,3,2,1,587,1,214⟩,
  ⟨233,2,4,0,421,1,333⟩,
  ⟨273,2,4,0,203,1,333⟩,
  ⟨90,4,3,0,690,1,249⟩,
  ⟨179,3,4,0,331,1,166⟩,
  ⟨284,6,1,0,231,1,278⟩,
  ⟨272,5,2,0,235,1,375⟩,
  ⟨168,6,2,0,395,1,188⟩,
  ⟨227,5,2,0,508,1,312⟩,
  ⟨323,3,3,0,1,1,320⟩,
  ⟨21,4,3,0,751,1,250⟩,
  ⟨186,5,2,0,713,1,107⟩,
  ⟨296,5,2,0,70,1,374⟩,
  ⟨101,6,2,0,505,1,187⟩,
  ⟨171,3,4,0,346,1,166⟩,
  ⟨314,5,2,0,1,1,310⟩,
  ⟨104,6,2,0,501,1,187⟩,
  ⟨228,6,2,0,251,1,188⟩,
  ⟨311,4,2,0,1,1,403⟩,
  ⟨197,5,2,0,662,1,158⟩,
  ⟨86,6,2,0,522,1,187⟩,
  ⟨150,6,2,0,430,1,187⟩,
  ⟨201,5,2,0,643,1,177⟩,
  ⟨81,4,3,0,702,1,250⟩,
  ⟨233,5,2,0,474,1,346⟩,
  ⟨92,6,2,0,515,1,187⟩,
  ⟨177,6,2,0,377,1,187⟩,
  ⟨333,4,2,0,1,1,322⟩,
  ⟨294,5,2,0,84,1,374⟩,
  ⟨302,2,1,1,88,1,137⟩,
  ⟨99,4,3,0,676,1,250⟩,
  ⟨50,6,2,0,551,1,187⟩,
  ⟨348,3,2,0,1,1,148⟩,
  ⟨321,6,1,0,1,1,384⟩,
  ⟨63,4,3,0,723,1,250⟩,
  ⟨351,2,2,0,1,1,91⟩,
  ⟨15,4,3,0,753,1,250⟩,
  ⟨242,5,2,0,422,1,375⟩,
  ⟨306,5,2,0,1,1,370⟩,
  ⟨326,6,1,0,1,1,325⟩,
  ⟨345,2,3,0,1,1,166⟩,
  ⟨36,4,3,0,744,1,250⟩,
  ⟨78,4,3,0,706,1,250⟩,
  ⟨15,2,5,0,335,1,111⟩,
  ⟨62,4,3,0,724,1,250⟩,
  ⟨6,6,2,0,566,1,187⟩,
  ⟨129,6,2,0,466,1,187⟩,
  ⟨282,4,2,0,335,1,69⟩,
  ⟨330,5,1,0,1,1,252⟩,
  ⟨344,2,3,0,1,1,188⟩,
  ⟨183,5,2,0,726,1,94⟩,
  ⟨18,6,2,0,564,1,187⟩,
  ⟨350,4,1,0,1,1,120⟩,
  ⟨23,6,2,0,563,1,187⟩,
  ⟨332,4,2,0,1,1,338⟩,
  ⟨276,5,2,0,208,1,375⟩,
  ⟨60,6,2,0,545,1,187⟩,
  ⟨284,5,2,0,154,1,375⟩,
  ⟨282,2,2,1,192,1,428⟩,
  ⟨327,3,2,0,1,1,195⟩,
  ⟨12,4,3,0,754,1,249⟩,
  ⟨57,4,3,0,729,1,249⟩,
  ⟨159,6,2,0,413,1,187⟩,
  ⟨146,2,4,0,777,1,71⟩,
  ⟨305,3,1,0,41,1,20⟩,
  ⟨26,4,3,0,749,1,250⟩,
  ⟨329,6,1,0,1,1,289⟩,
  ⟨300,2,2,1,46,1,428⟩,
  ⟨303,2,2,1,21,1,428⟩,
  ⟨26,2,3,1,428,1,143⟩,
  ⟨215,2,4,0,508,1,333⟩
]

private def fcovered : ℕ := frows.foldr (fun r m => fline r ||| m) 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem fcertificate :
    fcovered &&& ((1 <<< 35952)-1) = (1 <<< 35952)-1 := by
  decide +kernel

private theorem ffold {rs : List FinLine} {i : ℕ}
    (h : (rs.foldr (fun r m => fline r ||| m) 0).testBit i=true) :
    IsRepresentable (3*(108603+i)) := by
  induction rs with
  | nil => simp at h
  | cons a rs IH =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim fline_ok IH

set_option maxRecDepth 8192 in
theorem finite_closed {n : ℕ} (hlo:325808 < n) (hhi:n < 433664) (hm:n%3=0) :
    IsRepresentable n := by
  let i := n/3-108603
  have hi : i < 35952 := by dsimp [i]; omega
  have hex : n=3*(108603+i) := by
    dsimp [i]
    have h := Nat.mod_add_div n 3
    omega
  rw [hex]
  apply ffold (rs:=frows)
  have ht := congrArg (fun v : ℕ => v.testBit i) fcertificate
  have bits (b j : ℕ) : ((1 <<< b)-1:ℕ).testBit j=decide (j < b) := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  have hf : ((1 <<< 35952)-1:ℕ).testBit i=true := (bits 35952 i).trans (decide_eq_true_eq.mpr hi)
  rw [Nat.testBit_and,hf,Bool.and_true] at ht
  change fcovered.testBit i=true
  exact ht

end A373611H1

namespace A373611H1

private def ones (n : ℕ) := (1 <<< n)-1

private theorem ones_bit {n x : ℕ} : (ones n).testBit x=true ↔ x < n := by
  unfold ones
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

private theorem fold_has {ℓ : List ℕ} {f : ℕ → ℕ} {x : ℕ}
    (h : (ℓ.foldr (fun j m => f j ||| m) 0).testBit x=true) :
    ∃ j ∈ ℓ, (f j).testBit x=true := by
  induction ℓ with
  | nil => simp at h
  | cons a l IH =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha|hl
    · exact ⟨a, by simp, ha⟩
    obtain ⟨j,hj,hs⟩ := IH hl
    exact ⟨j,by simp [hj],hs⟩

set_option maxRecDepth 8192 in
theorem geom_between {J Y z i l r j e c b : ℕ} {o : Bool}
    (hlj:l ≤ j) (hjr:j ≤ r)
    (hl:geom J Y z i l e c b o = true) (hr:geom J Y z i r e c b o = true) :
    geom J Y z i j e c b o = true := by
  unfold geom at hl hr ⊢
  simp only [decide_eq_true_eq] at hl hr ⊢
  cases o with
  | false =>
    simp only [Bool.false_eq_true, false_implies, true_and] at hl hr ⊢
    simp only [L,H, Bool.false_eq_true, if_false] at hl hr ⊢
    refine ⟨(Nat.mul_le_mul_left 56 (Nat.pow_le_pow_left (by omega) 2)).trans_lt hr.1,?_⟩
    by_cases he : j=l
    · simpa [he] using hl.2
    let u := 28*l+7*i
    let v := 28*j+7*i
    have huv : u ≤ v := by dsimp [u,v]; omega
    have hv : 28 ≤ v := by dsimp [v]; omega
    have hcross := Nat.mul_le_mul_left (v-u) (show 140 ≤ 56*(v+u) by omega)
    have hh : v^2 = u^2+(v-u)*(v+u) := by
      zify [huv]
      ring
    have hzh : 56*u^2+140*(v-u) ≤ 56*v^2 := by
      rw [hh,Nat.mul_add]
      exact Nat.add_le_add_left (by convert hcross using 1 <;> ring) _
    have hea : 28*j+7*(i+1)=v+7 := by dsimp [v]; omega
    have heb : 28*l+7*(i+1)=u+7 := by dsimp [u]; omega
    have hvu : v-u+u=v := Nat.sub_add_cancel huv
    have hlow := hl.2
    rw [heb] at hlow
    rw [hea]
    change _ ≤ 56*v^2+_
    change _ ≤ 56*u^2+_ at hlow
    calc
      _ = (56*784*Y^2+140*(u+7))+140*(v-u) := by omega
      _ ≤ (56*u^2+budget e c b)+140*(v-u) :=
        Nat.add_le_add_right hlow _
      _ = (56*u^2+140*(v-u))+budget e c b := by ring
      _ ≤ _ := Nat.add_le_add_right hzh _
  | true =>
    simp only [true_implies] at hl hr ⊢
    have hguard : 7*(i+1) < 28*j+4*z := by omega
    have hH : H true z i j ≤ H true z i r := by
      dsimp [H]
      omega
    have hL : L true z i l ≤ L true z i j := by
      dsimp [L]
      omega
    refine ⟨hguard, ?_, ?_⟩
    · exact (Nat.add_le_add (Nat.mul_le_mul_left 56 (Nat.pow_le_pow_left hH 2))
        (Nat.mul_le_mul_left 140 hH)).trans_lt hr.2.1
    · exact hl.2.2.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 56 (Nat.pow_le_pow_left hL 2)) _)

def encodePhase (o : Bool) (z j : ℕ) : ℕ :=
  if o then (864-(j+247*z)%864)%864 else j%864

private def codeResidue (p z v b l r : ℕ) (o : Bool) : ℕ :=
  (List.range (r-l+1)).foldr (fun t m =>
    let j := l+t
    if j%(7^b)=v%(7^b) then (1 <<< ((encodePhase o z j)%p)) ||| m else m
  ) 0

private def tile (J Y z i v code : ℕ) (o : Bool) : ℕ :=
  let l := code%128
  let r := code/128%128
  let e := code/16384%6
  let c := code/98304%4
  let b := code/393216
  let p := 2^e*3^c
  if b ≤ 1 && geom J Y z i l e c b o && geom J Y z i r e c b o
  then repeatMask p (codeResidue p z v b l r o) 10 (864/p)
  else 0

def plane (J Y z i v : ℕ) (o : Bool) (row : List ℕ) : ℕ :=
  row.foldr (fun a m => tile J Y z i v a o ||| m) 0

private theorem residue_ok {p z v b l r q : ℕ} {o : Bool}
    (hb : (codeResidue p z v b l r o).testBit q=true) (hlr:l ≤ r) :
    ∃ j : ℕ, l ≤ j ∧ j ≤ r ∧ j%(7^b)=v%(7^b) ∧ (encodePhase o z j)%p=q := by
  have he : codeResidue p z v b l r o =
      (List.range (r-l+1)).foldr (fun t m =>
       (if (l+t)%7^b=v%7^b then (1:ℕ) <<< (encodePhase o z (l+t)%p) else 0) ||| m) 0 := by
    unfold codeResidue
    congr 1
    funext t m
    split <;> simp_all
  rw [he] at hb
  obtain ⟨t,ht,hs⟩ := fold_has hb
  rw [List.mem_range] at ht
  split at hs
  next hm =>
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hs
    have hev : q=encodePhase o z (l+t)%p := by
      have hs1 : q-encodePhase o z (l+t)%p=0 := by
        by_contra hn
        have hp : 0 < q-encodePhase o z (l+t)%p := Nat.pos_of_ne_zero hn
        have hh := Nat.testBit_lt_two_pow (x:=1) (i:=q-encodePhase o z (l+t)%p)
          (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hp))
        rw [hh] at hs
        simp at hs
      omega
    exact ⟨l+t,by omega,by omega,hm,hev.symm⟩
  next => simp at hs

-- Data always has l ≤ r. The additional comparison keeps the soundness independent of the generator.
abbrev validCode (code : ℕ) : Prop := code%128 ≤ code/128%128

theorem plane_ok {J Y z i v q : ℕ} {o : Bool} {row : List ℕ}
    (hr : ∀ code ∈ row, validCode code)
    (h : (plane J Y z i v o row).testBit q=true) :
    ∃ j e c b : ℕ, e ≤ 5 ∧ c ≤ 3 ∧ b ≤ 1 ∧ geom J Y z i j e c b o=true ∧
      j%7^b=v%7^b ∧ encodePhase o z j ≡ q [MOD 2^e*3^c] := by
  obtain ⟨x,hx,hq⟩ := fold_has h
  unfold tile at hq
  let l := x%128
  let r := x/128%128
  let e := x/16384%6
  let c := x/98304%4
  let b := x/393216
  let p := 2^e*3^c
  change (if (decide (b ≤ 1) && geom J Y z i l e c b o && geom J Y z i r e c b o)
    then repeatMask p (codeResidue p z v b l r o) 10 (864/p) else 0).testBit q=true at hq
  split at hq
  next hh =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨hb,hl⟩,hR⟩ := hh
    obtain ⟨f,_,u,eq,hu⟩ := repeatMask_ok 10 (864/p) q hq
    obtain ⟨j,hL,hR',hv,he⟩ := residue_ok hu (hr x hx)
    refine ⟨j,e,c,b,by dsimp [e]; omega,by dsimp [c]; omega,hb,
      geom_between hL hR' hl hR,hv,?_⟩
    change _%p=q%p
    rw [eq,Nat.mul_comm p f,Nat.add_mul_mod_self_right,← he,Nat.mod_mod]
  next => simp at hq

private def marker (r : ℕ) := (((1 <<< 864)-1)/7) <<< r

set_option maxRecDepth 8192 in
private theorem marker_bit {r s : ℕ} (hr:r < 3) (hs:s < 864) :
    (marker r).testBit s=true ↔ s%3=r := by
  have t : ∀ x : Fin 3, ∀ y : Fin 864, (marker x.val).testBit y.val=true ↔ y.val%3=x.val := by
    decide +kernel
  exact t ⟨r,hr⟩ ⟨s,hs⟩

private def squash : ℕ → ℕ → ℕ
  | 0, b => b
  | t+1, b =>
    let v := squash t b
    v ||| (v >>> (32*2^t))

private theorem squash_ok {b x k : ℕ} (t : ℕ) (hk : k < 2^t)
    (hb : b.testBit (x+32*k)=true) :
    (squash t b).testBit x=true := by
  induction t generalizing x k with
  | zero =>
    have e : k=0 := by simp at hk; omega
    simpa [squash,e] using hb
  | succ t ih =>
    rw [squash,Nat.testBit_or,Bool.or_eq_true]
    by_cases hot : k < 2^t
    · exact .inl (ih hot hb)
    · right
      rw [Nat.testBit_shiftRight]
      apply ih (k:=k-2^t)
      · rw [pow_succ] at hk
        omega
      · convert hb using 2
        calc
          _ = x+32*(k-2^t+2^t) := by ring
          _ = _ := by rw [Nat.sub_add_cancel (by omega)]

private def missing (m r : ℕ) :=
  squash 5 ((ones 864 ^^^ m) &&& marker r) &&& ones 32

private theorem missing_ok {m r s w : ℕ} (hs:s < 864) (he:s%32=w) (hr:r < 3)
    (hsc:s%3=r) (hm:m.testBit s=false) :
    (missing m r).testBit w=true := by
  unfold missing
  rw [Nat.testBit_and,Bool.and_eq_true]
  refine ⟨squash_ok 5 (k:=s/32) (by omega) ?_, ones_bit.mpr (by rw [← he]; exact Nat.mod_lt _ (by decide))⟩
  have er : w+32*(s/32)=s := by have hh := Nat.mod_add_div s 32; omega
  rw [er,Nat.testBit_and,Nat.testBit_xor,ones_bit.mpr hs,hm,(marker_bit hr hs).mpr hsc]
  decide

def compatible (m : ℕ) : Bool :=
  let a := missing m 0
  let b := missing m 1
  let c := missing m 2
  (a&&&b==0) && (a&&&c==0) && (b&&&c==0)

theorem compatible_ok {m s t w : ℕ} (h:compatible m=true)
    (hs:s < 864) (ht:t < 864) (hsw:s%32=w) (htw:t%32=w) (hd:s%3 ≠ t%3) :
    m.testBit s=true ∨ m.testBit t=true := by
  by_contra! hb
  simp only [Bool.not_eq_true] at hb
  have hx:=missing_ok hs hsw (Nat.mod_lt _ (by decide : 0 < 3)) rfl hb.1
  have hy:=missing_ok ht htw (Nat.mod_lt _ (by decide : 0 < 3)) rfl hb.2
  have hm : missing m (s%3) &&& missing m (t%3)=0 := by
    have h0 : s%3 < 3 := Nat.mod_lt _ (by decide)
    have h1 : t%3 < 3 := Nat.mod_lt _ (by decide)
    simp only [compatible,Bool.and_eq_true] at h
    have comm (a b : ℕ) : a &&& b = b &&& a := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp [Nat.testBit_and,Bool.and_comm]
    rcases h with ⟨⟨h01,h02⟩,h12⟩
    have h01' : missing m 0 &&& missing m 1 = 0 := by simpa using h01
    have h02' : missing m 0 &&& missing m 2 = 0 := by simpa using h02
    have h12' : missing m 1 &&& missing m 2 = 0 := by simpa using h12
    interval_cases hx' : s%3 <;> interval_cases hy' : t%3 <;>
      first | contradiction | assumption | rw [comm]; assumption
  have hp := congrArg (fun x:ℕ => x.testBit w) hm
  simp [Nat.testBit_and,hx,hy] at hp

def checkPair (J Y z i : ℕ) (even odd : List ℕ) : Bool :=
  let ev := (List.range 7).map (fun v => plane J Y z i v false even)
  let ov := (List.range 7).map (fun v => plane J Y z i v true odd)
  ev.all (fun m => ov.all (fun n => compatible (m ||| n)))

theorem checkPair_ok {J Y z i v0 v1 s t w : ℕ} {even odd : List ℕ}
    (hc:checkPair J Y z i even odd=true) (hv0:v0 < 7) (hv1:v1 < 7)
    (hs:s < 864) (ht:t < 864) (hsw:s%32=w) (htw:t%32=w) (hd:s%3 ≠ t%3) :
    ∃ o : Bool, ∃ q : ℕ, (q=s ∨ q=t) ∧
      (plane J Y z i (if o then v1 else v0) o (if o then odd else even)).testBit q=true := by
  simp only [checkPair,List.all_eq_true,List.mem_map,List.mem_range] at hc
  obtain h|h := compatible_ok
    (hc _ ⟨v0,hv0,rfl⟩ _ ⟨v1,hv1,rfl⟩) hs ht hsw htw hd
  · rw [Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun h => ⟨false,s,.inl rfl,h⟩) (fun h => ⟨true,s,.inl rfl,h⟩)
  · rw [Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun h => ⟨false,t,.inr rfl,h⟩) (fun h => ⟨true,t,.inr rfl,h⟩)

end A373611H1

namespace A373611H1
open OMA.S_oeis_a373611

private theorem cancelPhase (z j : ℕ) :
    864 ∣ encodePhase true z j + j+247*z := by
  let a := j+247*z
  have ha := Nat.mod_add_div a 864
  have hb := Nat.mod_lt a (by decide : 0 < 864)
  rw [Nat.add_assoc]
  change 864 ∣ (864-a%864)%864 + a
  by_cases e : a%864=0
  · rw [e]
    exact ⟨a/864,by simp; omega⟩
  · have hh : 864-a%864 < 864 := by omega
    rw [Nat.mod_eq_of_lt hh]
    exact ⟨a/864+1,by dsimp [a] at *; omega⟩

private theorem phase_even {m z j q : ℕ} (hd : m∣864)
    (hc : encodePhase false z j ≡ q [MOD m]) : j ≡ q [MOD m] :=
  ((Nat.mod_modEq j 864).of_dvd hd).symm.trans hc

private theorem phase_odd {m z j q : ℕ} (hd : m∣864)
    (hc : encodePhase true z j ≡ q [MOD m]) : m ∣ z+7*(j+q) := by
  have hdv := Nat.dvd_trans hd (cancelPhase z j)
  have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr hdv
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  have hz : (864:ZMod m)=0 := by
    exact_mod_cast ((ZMod.natCast_eq_zero_iff 864 m).mpr hd)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast at h1 ⊢
  linear_combination 7*h1-(2*(z:ZMod m))*hz - 7*h2

private theorem phase2G {e g K z x w j q u n : ℕ} {o: Bool}
    (hK : 7*K+1=z*g) (hx : o=true → x ≤ K+g*j)
    (he:e ≤ 5) (hu : polygonal (2*(x+g*u)) ≡ n [MOD g*32])
    (hwu:w≡u [MOD 32]) (hqw:q≡w [MOD 32])
    (hPh : encodePhase o z j ≡ q [MOD 2^e*3^0] ) :
    polygonal (index g K x j o) ≡ n [MOD g*2^e] := by
  have he32 : 2^e∣32 := pow_dvd_pow 2 he
  have hp864 : 2^e∣864 := he32.trans (by decide)
  have hu2 := hu.of_dvd (Nat.mul_dvd_mul_left g he32)
  have hqu := (hqw.trans hwu).of_dvd he32
  simp only [pow_zero, Nat.mul_one] at hPh
  cases o with
  | false =>
    have hj := (phase_even hp864 hPh).trans hqu
    have heq : x+g*j ≡ x+g*u [MOD g*2^e] := (hj.mul_left' g).add_left x
    exact (even_congr heq).trans hu2
  | true =>
    have hj := phase_odd hp864 hPh
    have hmod : z+7*(j+u) ≡ z+7*(j+q) [MOD 2^e] :=
      ((hqu.symm.add_left j).mul_left 7).add_left z
    have hdv := (Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hj)))
    have eq : 7*((x+g*u)+(K+g*j-x))+1=g*(z+7*(j+u)) := by
      have heq : (K+g*j-x)+x=K+g*j := Nat.sub_add_cancel (hx rfl)
      rw [show x+g*u+(K+g*j-x)=(K+g*j-x)+x+g*u by omega,heq]
      calc
        _ = 7*K+1+g*(7*(j+u)) := by ring
        _ = _ := by rw [hK]; ring
    have hh : g*2^e ∣ 7*((x+g*u)+(K+g*j-x))+1 := by
      rw [eq]
      exact Nat.mul_dvd_mul_left g hdv
    exact (odd_reflect hh).trans hu2

private theorem phase3G {g K z x j q R n c : ℕ} {o:Bool}
    (hK:7*K+1=z*g) (hx:o=true → x ≤ K+g*j) (hc:c ≤ 3)
    (hR : polygonal (2*R) ≡ n [MOD 27]) (hrp : x+g*q ≡ R [MOD 27])
    (hPh : encodePhase o z j ≡ q [MOD 3^c]) :
    polygonal (index g K x j o) ≡ n [MOD 3^c] := by
  have hc27 : 3^c∣27 := pow_dvd_pow 3 hc
  have hp864 : 3^c∣864 := hc27.trans (by decide)
  have hrn := hR.of_dvd hc27
  have hrr := hrp.of_dvd hc27
  cases o with
  | false =>
    have hj := phase_even hp864 hPh
    exact (even_congr (((hj.mul_left g).add_left x).trans hrr)).trans hrn
  | true =>
    have hj := phase_odd hp864 hPh
    let y := K+g*j-x
    have he : 7*((x+g*q)+y)+1=g*(z+7*(j+q)) := by
      have yy : y+x=K+g*j := Nat.sub_add_cancel (hx rfl)
      rw [show x+g*q+y=y+x+g*q by omega,yy]
      calc
        _ = 7*K+1+g*(7*(j+q)) := by ring
        _ = _ := by rw [hK]; ring
    have hh : 7*(R+y)+1 ≡ g*(z+7*(j+q)) [MOD 3^c] := by
      rw [← he]
      exact ((hrr.symm.add_right y).mul_left 7).add_right 1
    have hd := Nat.modEq_zero_iff_dvd.mp
      (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hj g)))
    exact (odd_reflect hd).trans hrn

private theorem phase7G {g K x j n b v : ℕ} {o:Bool} (hb:b ≤ 1)
    (hx:o=true → x ≤ K+g*j) (hv:j≡v [MOD 7^b])
    (hv0 : o=false → 2*x+(2*g)*v ≡ n [MOD 7])
    (hv1 : o=true → 2*K+1+(2*g)*v ≡ n+2*x [MOD 7]) :
    polygonal (index g K x j o) ≡ n [MOD 7^b] := by
  interval_cases b
  · simp [Nat.ModEq, Nat.mod_one]
  simp only [pow_one] at hv ⊢
  cases o with
  | false =>
    apply mod7_even
    have hh := ((hv.mul_left (2*g)).add_left (2*x)).trans (hv0 rfl)
    rw [show 2*x+(2*g)*j=2*(x+g*j) by ring] at hh
    exact hh
  | true =>
    apply mod7_odd
    have hh := ((hv.mul_left (2*g)).add_left (2*K+1)).trans (hv1 rfl)
    have he : 2*(K+g*j-x)+1+2*x = 2*K+1+(2*g)*j := by
      calc
        _ = 2*((K+g*j-x)+x)+1 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (hx rfl)]; ring
    rw [← he] at hh
    exact hh.add_right_cancel' (2*x)

theorem interval_rep {n a J Y : ℕ}
    (ha:2 ≤ a) (hn:n%3=0) (hlo:14*(2^a*J)^2 ≤ n) (hhi:n ≤ 14*(2^a*Y)^2)
    (cert : ∀ z i : ℕ, (z=1 ∨ z=2 ∨ z=4) → i < 4 →
      ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
        (∀ x ∈ odd, validCode x) ∧ checkPair J Y z i even odd=true) :
    IsRepresentable n := by
  let g := (2:ℕ)^a
  have gp : 0 < g := by dsimp [g]; positivity
  obtain ⟨z,K,hz,hK⟩ := scale_reflection a
  obtain ⟨t0,ht0⟩ := PracticalNonagonal.root_two (a+5) n
  let x := t0%g
  let u := t0/g
  let w := u%32
  have ht : t0=x+g*u := (Nat.mod_add_div t0 g).symm
  have htu : polygonal (2*(x+g*u)) ≡ n [MOD g*32] := by
    rw [← ht, PracticalNonagonal.even_index]
    simpa only [g,pow_add,show (2:ℕ)^5=32 by decide] using ht0
  let i := 4*x/g
  have hxi := Nat.mod_add_div (4*x) g
  have hxm := Nat.mod_lt (4*x) gp
  have hxl : g*i ≤ 4*x := by dsimp [i]; omega
  have hxh : 4*x ≤ g*(i+1) := by dsimp [i]; rw [Nat.mul_add]; omega
  have hi : i < 4 := (Nat.div_lt_iff_lt_mul gp).mpr (by dsimp [x]; have := Nat.mod_lt t0 gp; omega)
  obtain ⟨r,s,hr,hs,hrn,hsn⟩ := roots27 n hn
  have co27 : g.Coprime 27 := (by decide : Nat.Coprime 2 27).pow_left a
  obtain ⟨x0,hx0,hr0⟩ := linear_phase (by decide : 0 < 27) co27 x r
  obtain ⟨x1,hx1,hr1⟩ := linear_phase (by decide : 0 < 27) co27 x s
  have hdist : x0%3 ≠ x1%3 := by
    intro he
    have he3 : x0 ≡ x1 [MOD 3] := he
    have hh := ((hr0.of_dvd (by decide : 3∣27)).symm.trans
      (((he3.mul_left g).add_left x).trans (hr1.of_dvd (by decide : 3∣27))))
    change r%3=s%3 at hh
    omega
  have co7 : (2*g).Coprime 7 := (by decide : Nat.Coprime 2 7).mul_left
    ((by decide : Nat.Coprime 2 7).pow_left a)
  obtain ⟨v0,hv0,hv0'⟩ := linear_phase (by decide : 0 < 7) co7 (2*x) n
  obtain ⟨v1,hv1,hv1'⟩ := linear_phase (by decide : 0 < 7) co7 (2*K+1) (n+2*x)
  let co : Nat.Coprime 32 27 := by decide
  let q0 := Nat.chineseRemainder co w x0
  let q1 := Nat.chineseRemainder co w x1
  have hq0 : q0.val < 864 := Nat.chineseRemainder_lt_mul co _ _ (by decide) (by decide)
  have hq1 : q1.val < 864 := Nat.chineseRemainder_lt_mul co _ _ (by decide) (by decide)
  have hq0w : q0.val%32=w := q0.prop.1.trans (Nat.mod_eq_of_lt (Nat.mod_lt u (by decide)))
  have hq1w : q1.val%32=w := q1.prop.1.trans (Nat.mod_eq_of_lt (Nat.mod_lt u (by decide)))
  have hdist' : q0.val%3 ≠ q1.val%3 := by
    have he0 := q0.prop.2.of_dvd (by decide : 3∣27)
    have he1 := q1.prop.2.of_dvd (by decide : 3∣27)
    change q0.val%3=x0%3 at he0
    change q1.val%3=x1%3 at he1
    rwa [he0,he1]
  obtain ⟨even,odd,he,ho,hw⟩ := cert z i hz hi
  obtain ⟨o,q,hq,hqbit⟩ := checkPair_ok hw hv0 hv1 hq0 hq1 hq0w hq1w hdist'
  have hrw : ∀ j ∈ (if o then odd else even), validCode j := by cases o <;> assumption
  obtain ⟨j,e,c,b,hE,hC,hB,hgeom,hv,hph⟩ := plane_ok hrw hqbit
  have hxK : o=true → x ≤ K+g*j := by
    intro h
    have hh := (decide_eq_true_eq.mp hgeom :
      (o=true → 7*(i+1) < 28*j+4*z) ∧ _ ∧ _).1 h
    exact cut_nonneg (Nat.pow_le_pow_right (by decide : 0 < 2) ha) hK hxh hh
  obtain ⟨hl,hu⟩ := geometry ha hK hxl hxh hlo hhi hgeom
  have hP2 := hph.of_dvd (dvd_mul_right ((2:ℕ)^e) ((3:ℕ)^c))
  have hP3 := hph.of_dvd (dvd_mul_left ((3:ℕ)^c) ((2:ℕ)^e))
  have hq32 : q ≡ w [MOD 32] := by
    rcases hq with h|h
    · rw [h]; exact q0.prop.1
    · rw [h]; exact q1.prop.1
  have h2 : polygonal (index g K x j o) ≡ n [MOD g*2^e] :=
    phase2G hK hxK hE htu (Nat.mod_modEq _ _) hq32 (by simpa using hP2)
  have h3 : polygonal (index g K x j o) ≡ n [MOD 3^c] := by
    rcases hq with rfl|rfl
    · have hR := ((q0.prop.2.mul_left g).add_left x).trans hr0
      exact phase3G hK hxK hC (by simpa only [PracticalNonagonal.even_index] using hrn) hR hP3
    · have hR := ((q1.prop.2.mul_left g).add_left x).trans hr1
      exact phase3G hK hxK hC (by simpa only [PracticalNonagonal.even_index] using hsn) hR hP3
  have h7 : polygonal (index g K x j o) ≡ n [MOD 7^b] := by
    apply phase7G hB hxK (show j ≡ (if o then v1 else v0) [MOD 7^b] from hv)
    · intro h
      simpa [h] using hv0'
    · intro h
      simpa [h] using hv1'
  have co23 : (g*2^e).Coprime (3^c) := by
    dsimp [g]; rw [← pow_add]
    exact (by decide : Nat.Coprime 2 3).pow (a+e) c
  have co27' : (g*2^e).Coprime (7^b) := by
    dsimp [g]; rw [← pow_add]
    exact (by decide : Nat.Coprime 2 7).pow (a+e) b
  have co37 : (3^c).Coprime (7^b) := (by decide : Nat.Coprime 3 7).pow c b
  have full := merge (co27'.mul_left co37) (merge co23 h2 h3 hl.le) h7 hl.le
  exact from_bounds ha hB full hl hu

end A373611H1

namespace A373611H1
open OMA.S_oeis_a373611

private def Cert (J Y : ℕ) : Prop :=
  ∀ z i : ℕ, (z=1 ∨ z=2 ∨ z=4) → i < 4 →
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair J Y z i even odd=true

private theorem entry {J Y z i : ℕ} (even odd : List ℕ)
    (he : even.all (fun x => decide (validCode x))=true)
    (ho : odd.all (fun x => decide (validCode x))=true)
    (hc:checkPair J Y z i even odd = true) :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair J Y z i even odd=true :=
  ⟨even,odd,fun x h => decide_eq_true_eq.mp ((List.all_eq_true.mp he) x h),
    fun x h => decide_eq_true_eq.mp ((List.all_eq_true.mp ho) x h),hc⟩


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 1 0 even odd=true := by
  exact entry [185748, 251297, 316840, 333184, 546176, 595365, 611712] [185748, 251297, 267649, 316840, 333185, 464266, 546177, 595365, 611713] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 1 1 even odd=true := by
  exact entry [185747, 251297, 316840, 333184, 546176, 595364, 611712] [185876, 251425, 267777, 316968, 333313, 464394, 546305, 595493, 611841] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 1 2 even odd=true := by
  exact entry [185747, 251297, 316839, 333184, 546176, 595364, 611712] [185876, 251426, 267777, 316968, 333313, 464394, 546305, 595493, 611841] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 1 3 even odd=true := by
  exact entry [185619, 251168, 316711, 333056] [185877, 251426, 267777, 316969, 333313, 464395, 546305, 595493, 611841, 693761] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 2 0 even odd=true := by
  exact entry [185748, 267648] [185748, 251297, 267648, 546176, 595364, 611712] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 2 1 even odd=true := by
  exact entry [185747, 267648] [185748, 251297, 267649, 546177, 595365, 611713] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 2 2 even odd=true := by
  exact entry [267648, 464265, 546176, 611712] [185876, 251426, 267777, 316968, 333313, 448041, 464394, 546305, 595493, 611841, 693761] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 2 3 even odd=true := by
  exact entry [267520, 464137, 546048, 611584] [185876, 251426, 267777, 316968, 333313, 448041, 464394, 546305, 595493, 611841, 693761] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 4 0 even odd=true := by
  exact entry [185748, 333184, 464266, 546176, 595365, 611712] [267648, 316839, 333184, 464265, 546176, 595364, 611712, 693632] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 4 1 even odd=true := by
  exact entry [185747, 333184, 464265, 546176, 595364, 611712] [267648, 333184, 464266, 546176, 595364, 611712, 693632] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 4 2 even odd=true := by
  exact entry [185747, 333184, 464265, 546176, 595364, 611712] [267649, 333185, 464266, 546177, 595365, 611713, 693633] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_44_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 44 46 4 3 even odd=true := by
  exact entry [185619, 333056, 464137, 546048, 595236, 611584] [267777, 316968, 333313, 464394, 546305, 595493, 611841, 693761] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_44 : Cert 44 46 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_44_1_0
    · exact cell_44_1_1
    · exact cell_44_1_2
    · exact cell_44_1_3
  · interval_cases i
    · exact cell_44_2_0
    · exact cell_44_2_1
    · exact cell_44_2_2
    · exact cell_44_2_3
  · interval_cases i
    · exact cell_44_4_0
    · exact cell_44_4_1
    · exact cell_44_4_2
    · exact cell_44_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 1 0 even odd=true := by
  exact entry [186008, 267904, 317098, 333440, 530077, 546432, 595623, 611968] [186008, 251556, 317098, 333441, 464529, 546433, 595623, 611969, 693889] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 1 1 even odd=true := by
  exact entry [186008, 267904, 317098, 333440, 530077, 546432, 595623, 611968] [186136, 251684, 317226, 333569, 464657, 546561, 595751, 612097, 694017] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 1 2 even odd=true := by
  exact entry [186008, 267904, 317098, 333440, 530077, 546432, 595623, 611968] [186137, 251684, 317227, 333569, 464658, 546561, 595752, 612097, 694017] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 1 3 even odd=true := by
  exact entry [185879, 267776, 316969, 333312, 529948, 546304, 595494, 611840] [186137, 251685, 317227, 333569, 464658, 546561, 595752, 612097, 694017] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 2 0 even odd=true := by
  exact entry [186008, 267904, 333440, 464529, 546432, 693888] [186008, 251556, 267904, 317098, 464529, 513709, 546432, 595623, 611968, 693888] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 2 1 even odd=true := by
  exact entry [186008, 267904, 333440, 464529, 546432, 693888] [186008, 251556, 267905, 317098, 464529, 513709, 546433, 595623, 611969, 693889] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 2 2 even odd=true := by
  exact entry [186008, 267904, 464529, 546432, 693888] [186137, 251684, 268033, 317227, 333569, 464657, 513837, 546561, 595751, 612097, 694017] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 2 3 even odd=true := by
  exact entry [185879, 267776, 464400, 546304, 693760] [186137, 251685, 268033, 317227, 333569, 464658, 513837, 546561, 595752, 612097, 694017] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 4 0 even odd=true := by
  exact entry [333440, 464529, 611968] [267904, 317098, 333440, 464529, 546432, 595623, 611968, 693888] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 4 1 even odd=true := by
  exact entry [333440, 464529, 611968] [267904, 317098, 333440, 464529, 546432, 595623, 611968, 693888] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 4 2 even odd=true := by
  exact entry [333440, 464529, 611968] [267905, 317098, 333441, 464529, 546433, 595623, 611969, 693889] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_46_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 46 48 4 3 even odd=true := by
  exact entry [333312, 464400, 611840] [268033, 317226, 333569, 464657, 546561, 595751, 612097, 694017] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_46 : Cert 46 48 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_46_1_0
    · exact cell_46_1_1
    · exact cell_46_1_2
    · exact cell_46_1_3
  · interval_cases i
    · exact cell_46_2_0
    · exact cell_46_2_1
    · exact cell_46_2_2
    · exact cell_46_2_3
  · interval_cases i
    · exact cell_46_4_0
    · exact cell_46_4_1
    · exact cell_46_4_2
    · exact cell_46_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 1 0 even odd=true := by
  exact entry [251815, 317356, 333707, 464790, 546688, 694144] [251815, 268161, 317356, 333707, 350081, 464790, 546689, 595882, 612225, 694145] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 1 1 even odd=true := by
  exact entry [251814, 333707, 464790, 546688, 595881, 612224, 694144] [251943, 268289, 317485, 333835, 350209, 546817, 596010, 612353, 694273] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 1 2 even odd=true := by
  exact entry [251814, 333706, 464790, 546688, 595881, 612224, 694144] [251943, 268289, 317485, 333836, 350209, 546817, 596010, 612353, 694273] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 1 3 even odd=true := by
  exact entry [251686, 333578, 464661, 546560, 595753, 612096, 694016] [251943, 268289, 317485, 333836, 350209, 546817, 596010, 612353, 694273] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 2 0 even odd=true := by
  exact entry [186268, 268160, 464790, 546688, 595882, 612224] [186268, 251815, 268160, 464790, 546688, 595881, 612224] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 2 1 even odd=true := by
  exact entry [186268, 268160, 464790, 546688, 595881, 612224] [186268, 251815, 268161, 464790, 546689, 595882, 612225] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 2 2 even odd=true := by
  exact entry [186267, 268160, 464790, 546688, 612224] [186396, 251943, 268289, 448558, 464919, 514095, 546817, 596010, 612353] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 2 3 even odd=true := by
  exact entry [186139, 268032, 464661, 546560, 612096] [186397, 251943, 268289, 448558, 464919, 514095, 546817, 596010, 612353] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 4 0 even odd=true := by
  exact entry [268160, 333707, 546688, 612224] [186268, 251814, 268160, 333707, 350080, 464790, 481152, 546688, 612224, 694144] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 4 1 even odd=true := by
  exact entry [268160, 333707, 546688, 612224] [186268, 251814, 268160, 333707, 350080, 464790, 481152, 546688, 612224, 694144] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 4 2 even odd=true := by
  exact entry [268160, 333706, 546688, 612224] [186268, 251815, 268161, 333707, 350081, 464790, 481153, 546689, 612225, 694145] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_48_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 48 50 4 3 even odd=true := by
  exact entry [268032, 333578, 546560, 612096] [186396, 251943, 268289, 333835, 350209, 464919, 481281, 546817, 612353, 694273] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_48 : Cert 48 50 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_48_1_0
    · exact cell_48_1_1
    · exact cell_48_1_2
    · exact cell_48_1_3
  · interval_cases i
    · exact cell_48_2_0
    · exact cell_48_2_1
    · exact cell_48_2_2
    · exact cell_48_2_3
  · interval_cases i
    · exact cell_48_4_0
    · exact cell_48_4_1
    · exact cell_48_4_2
    · exact cell_48_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 1 0 even odd=true := by
  exact entry [252073, 333970, 465050, 546944, 596140, 612480, 694400] [252073, 268417, 350337, 465051, 546945, 596140, 612481, 694401] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 1 1 even odd=true := by
  exact entry [252073, 350336, 546944, 612480, 694400] [252201, 268545, 334099, 465179, 547073, 596268, 612609, 694529] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 1 2 even odd=true := by
  exact entry [252073, 333970, 465050, 546944, 596139, 612480, 694400] [252202, 268545, 350465, 547073, 612609, 694529] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 1 3 even odd=true := by
  exact entry [251944, 333841, 464922, 546816, 596011, 612352, 694272] [252202, 268545, 350465, 465179, 547073, 596269, 612609, 694529] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 2 0 even odd=true := by
  exact entry [268416, 317615, 448687, 481408, 546944, 596140, 612480, 694400] [186527, 268416, 317615, 333970, 448687, 481408, 530595, 546944, 596140, 612480, 694400] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 2 1 even odd=true := by
  exact entry [268416, 317614, 448687, 481408, 546944, 596140, 612480, 694400] [186528, 268417, 317615, 350337, 448688, 481409, 530596, 546945, 596140, 612481, 694401] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 2 2 even odd=true := by
  exact entry [268416, 481408, 546944, 596139, 612480] [186656, 252202, 268545, 317743, 334099, 448816, 481537, 514353, 547073, 596268, 612609, 694529] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 2 3 even odd=true := by
  exact entry [268288, 317486, 448559, 481280, 546816, 596011, 612352, 694272] [186656, 268545, 317743, 334099, 448816, 481537, 530724, 547073, 596269, 612609, 694529] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 4 0 even odd=true := by
  exact entry [268416, 333970, 350336, 546944, 612480] [252073, 268416, 333970, 350336, 465050, 546944, 612480, 694400] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 4 1 even odd=true := by
  exact entry [268416, 333970, 350336, 546944, 612480] [252073, 268416, 333970, 350336, 465050, 546944, 612480, 694400] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 4 2 even odd=true := by
  exact entry [268416, 333970, 350336, 546944, 612480] [252073, 268417, 333970, 350337, 465051, 546945, 612481, 694401] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_50_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 50 52 4 3 even odd=true := by
  exact entry [268288, 333841, 350208, 546816, 612352] [252202, 268545, 334099, 350465, 465179, 547073, 612609, 694529] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_50 : Cert 50 52 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_50_1_0
    · exact cell_50_1_1
    · exact cell_50_1_2
    · exact cell_50_1_3
  · interval_cases i
    · exact cell_50_2_0
    · exact cell_50_2_1
    · exact cell_50_2_2
    · exact cell_50_2_3
  · interval_cases i
    · exact cell_50_4_0
    · exact cell_50_4_1
    · exact cell_50_4_2
    · exact cell_50_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 1 0 even odd=true := by
  exact entry [252330, 268672, 350592, 465308, 547200, 596397, 612736, 694656] [252331, 268673, 350593, 465308, 547201, 596397, 612737, 694657] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 1 1 even odd=true := by
  exact entry [252330, 268672, 350592, 465308, 547200, 596397, 612736, 694656] [252459, 268801, 350721, 465437, 547329, 596525, 612865, 694785] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 1 2 even odd=true := by
  exact entry [252330, 268672, 334228, 465308, 547200, 596397, 612736, 694656] [252459, 268801, 350721, 465437, 530981, 547329, 596526, 612865, 694785] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 1 3 even odd=true := by
  exact entry [252202, 268544, 350464, 465180, 547072, 596268, 612608, 694528] [252459, 268801, 350721, 465437, 547329, 596526, 612865, 694785] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 2 0 even odd=true := by
  exact entry [268672, 514482, 530853, 547200, 612736] [186785, 252330, 268672, 317872, 334229, 448944, 481664, 514482, 547200, 596397, 612736, 694656] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 2 1 even odd=true := by
  exact entry [268672, 514482, 530853, 547200, 612736] [186785, 252331, 268673, 317872, 334229, 448945, 481665, 514482, 547201, 596397, 612737, 694657] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 2 2 even odd=true := by
  exact entry [268672, 547200, 612736] [186914, 252459, 268801, 318000, 334357, 449073, 481793, 514610, 547329, 596526, 612865, 694785] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 2 3 even odd=true := by
  exact entry [268544, 547072, 612608] [186914, 252459, 268801, 318000, 334358, 449073, 481793, 514611, 547329, 596526, 612865, 694785] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 4 0 even odd=true := by
  exact entry [334229, 350592, 547200, 612736] [252330, 317871, 334229, 350592, 514482, 547200, 596397, 612736, 694656] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 4 1 even odd=true := by
  exact entry [268672, 334229, 350592, 547200, 612736] [268672, 334229, 350592, 465308, 547200, 612736, 694656] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 4 2 even odd=true := by
  exact entry [268672, 334228, 350592, 547200, 612736] [268673, 334229, 350593, 465309, 547201, 612737, 694657] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_52_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 52 53 4 3 even odd=true := by
  exact entry [334100, 350464, 547072, 612608] [252459, 318000, 334357, 350721, 514610, 547329, 596526, 612865, 694785] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_52 : Cert 52 53 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_52_1_0
    · exact cell_52_1_1
    · exact cell_52_1_2
    · exact cell_52_1_3
  · interval_cases i
    · exact cell_52_2_0
    · exact cell_52_2_1
    · exact cell_52_2_2
    · exact cell_52_2_3
  · interval_cases i
    · exact cell_52_4_0
    · exact cell_52_4_1
    · exact cell_52_4_2
    · exact cell_52_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 1 0 even odd=true := by
  exact entry [252460, 268800, 350720, 465438, 547328, 596526, 612864, 694784] [252460, 268801, 350721, 465438, 547329, 596526, 612865, 694785] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 1 1 even odd=true := by
  exact entry [268800, 350720, 465438, 547328, 596526, 612864, 694784] [268929, 350849, 465567, 547457, 596655, 612993, 694913] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 1 2 even odd=true := by
  exact entry [268800, 350720, 465438, 547328, 596526, 612864, 694784] [268929, 350849, 465567, 547457, 596655, 612993, 694913] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 1 3 even odd=true := by
  exact entry [252331, 268672, 350592, 465310, 547200, 596398, 612736, 694656] [252589, 268929, 350849, 465567, 547457, 596655, 612993, 694913] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 2 0 even odd=true := by
  exact entry [268800, 334359, 547328, 612864, 694784] [186915, 252460, 268800, 334359, 481792, 514611, 547328, 596526, 612864, 694784] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 2 1 even odd=true := by
  exact entry [186914, 268800, 334359, 547328, 612864, 694784] [252460, 268801, 334360, 481793, 514611, 547329, 596527, 612865, 694785] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 2 2 even odd=true := by
  exact entry [268800, 547328, 612864, 694784] [187043, 252588, 268929, 318129, 334488, 449202, 481921, 514740, 547457, 596655, 612993, 694913] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 2 3 even odd=true := by
  exact entry [268672, 334231, 547200, 612736, 694656] [187043, 252588, 268929, 334488, 481921, 514740, 547457, 596655, 612993, 694913] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 4 0 even odd=true := by
  exact entry [268800, 334359, 547328, 612864] [186914, 268800, 350720, 465438, 481792, 530982, 547328, 596526, 612864, 694784] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 4 1 even odd=true := by
  exact entry [268800, 334359, 547328, 612864] [186915, 268800, 350720, 465438, 481792, 530982, 547328, 596526, 612864, 694784] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 4 2 even odd=true := by
  exact entry [268800, 334359, 547328, 612864] [186915, 268801, 350721, 465438, 481793, 530982, 547329, 596526, 612865, 694785] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_53_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 53 54 4 3 even odd=true := by
  exact entry [268672, 334231, 547200, 612736] [187043, 268929, 350849, 465567, 481921, 531111, 547457, 596655, 612993, 694913] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_53 : Cert 53 54 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_53_1_0
    · exact cell_53_1_1
    · exact cell_53_1_2
    · exact cell_53_1_3
  · interval_cases i
    · exact cell_53_2_0
    · exact cell_53_2_1
    · exact cell_53_2_2
    · exact cell_53_2_3
  · interval_cases i
    · exact cell_53_4_0
    · exact cell_53_4_1
    · exact cell_53_4_2
    · exact cell_53_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 1 0 even odd=true := by
  exact entry [268928, 350848, 465571, 547456, 596658, 612992, 694912] [268929, 350849, 465571, 547457, 596658, 612993, 694913] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 1 1 even odd=true := by
  exact entry [268928, 350848, 465571, 547456, 596658, 612992, 694912] [269057, 350977, 465700, 547585, 596786, 613121, 695041] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 1 2 even odd=true := by
  exact entry [268928, 350848, 465571, 547456, 596657, 612992, 694912] [269057, 350977, 465700, 547585, 596786, 613121, 695041] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 1 3 even odd=true := by
  exact entry [268800, 350720, 465443, 547328, 596529, 612864, 694784] [269057, 350977, 465700, 547585, 596787, 613121, 695041] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 2 0 even odd=true := by
  exact entry [187047, 268928, 350848, 547456, 612992, 694912] [187047, 252591, 268928, 350848, 481920, 547456, 694912] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 2 1 even odd=true := by
  exact entry [187047, 268928, 350848, 481920, 547456, 694912] [187047, 268929, 350849, 481921, 547457, 612993, 694913] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 2 2 even odd=true := by
  exact entry [187047, 268928, 350848, 481920, 547456, 694912] [187176, 269057, 350977, 482049, 547585, 613121, 695041] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 2 3 even odd=true := by
  exact entry [186919, 268800, 350720, 481792, 547328, 694784] [187176, 269057, 350977, 482049, 547585, 613121, 695041] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 4 0 even odd=true := by
  exact entry [268928, 350848, 481920, 547456, 612992, 694912] [187047, 268928, 334493, 350848, 547456, 612992, 694912] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 4 1 even odd=true := by
  exact entry [268928, 350848, 481920, 547456, 612992, 694912] [187047, 268928, 334494, 350848, 547456, 612992, 694912] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 4 2 even odd=true := by
  exact entry [268928, 350848, 481920, 547456, 612992, 694912] [187047, 268929, 334494, 350849, 547457, 612993, 694913] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_54_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 54 57 4 3 even odd=true := by
  exact entry [268800, 350720, 481792, 547328, 612864, 694784] [187176, 269057, 334622, 350977, 547585, 613121, 695041] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_54 : Cert 54 57 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_54_1_0
    · exact cell_54_1_1
    · exact cell_54_1_2
    · exact cell_54_1_3
  · interval_cases i
    · exact cell_54_2_0
    · exact cell_54_2_1
    · exact cell_54_2_2
    · exact cell_54_2_3
  · interval_cases i
    · exact cell_54_4_0
    · exact cell_54_4_1
    · exact cell_54_4_2
    · exact cell_54_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 1 0 even odd=true := by
  exact entry [269312, 351232, 482304, 547840, 613401, 629760, 695296] [269313, 351233, 482305, 547841, 613401, 629761, 695297] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 1 1 even odd=true := by
  exact entry [269312, 351232, 482304, 547840, 613401, 629760, 695296] [269441, 351361, 482433, 547969, 613529, 629889, 695425] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 1 2 even odd=true := by
  exact entry [269312, 351232, 482304, 547840, 613400, 629760, 695296] [269441, 351361, 482433, 547969, 613529, 629889, 695425] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 1 3 even odd=true := by
  exact entry [269184, 351104, 482176, 547712, 613272, 629632, 695168] [269441, 351361, 482433, 547969, 613530, 629889, 695425] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 2 0 even odd=true := by
  exact entry [187441, 269312, 351232, 482304, 547840, 695296] [187441, 269312, 334890, 351232, 482304, 531508, 547840, 613401, 629760, 695296] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 2 1 even odd=true := by
  exact entry [187441, 269312, 351232, 482304, 547840, 695296] [187441, 269313, 334890, 351233, 482305, 531508, 547841, 613401, 629761, 695297] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 2 2 even odd=true := by
  exact entry [269312, 351232, 482304, 547840, 695296] [269441, 335018, 351361, 482433, 531636, 547969, 613529, 629889, 695425] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 2 3 even odd=true := by
  exact entry [187312, 269184, 351104, 482176, 547712, 695168] [187570, 269441, 335019, 351361, 482433, 531636, 547969, 613529, 629889, 695425] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 4 0 even odd=true := by
  exact entry [269312, 334890, 351232, 547840, 613401, 695296] [269312, 334889, 351232, 547840, 613400, 695296] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 4 1 even odd=true := by
  exact entry [269312, 334890, 351232, 547840, 613401, 695296] [269312, 334890, 351232, 547840, 613401, 695296] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 4 2 even odd=true := by
  exact entry [269312, 334889, 351232, 547840, 613400, 695296] [269313, 334890, 351233, 547841, 613401, 695297] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_57_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 57 64 4 3 even odd=true := by
  exact entry [269184, 334761, 351104, 547712, 613272, 695168] [269441, 335018, 351361, 547969, 613529, 695425] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_57 : Cert 57 64 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_57_1_0
    · exact cell_57_1_1
    · exact cell_57_1_2
    · exact cell_57_1_3
  · interval_cases i
    · exact cell_57_2_0
    · exact cell_57_2_1
    · exact cell_57_2_2
    · exact cell_57_2_3
  · interval_cases i
    · exact cell_57_4_0
    · exact cell_57_4_1
    · exact cell_57_4_2
    · exact cell_57_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 1 0 even odd=true := by
  exact entry [270224, 352128, 548736, 630656, 696192] [270224, 352129, 548737, 614304, 630657, 696193] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 1 1 even odd=true := by
  exact entry [270224, 352128, 548736, 630656, 696192] [270352, 352257, 548865, 614432, 630785, 696321] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 1 2 even odd=true := by
  exact entry [270224, 352128, 548736, 630656, 696192] [270353, 352257, 548865, 614432, 630785, 696321] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 1 3 even odd=true := by
  exact entry [270095, 352000, 548608, 630528, 696064] [270353, 352257, 548865, 614433, 630785, 696321] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 2 0 even odd=true := by
  exact entry [352128, 548736, 630656, 696192] [335790, 352128, 532407, 548736, 630656, 696192] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 2 1 even odd=true := by
  exact entry [352128, 548736, 630656, 696192] [335791, 352129, 532407, 548737, 630657, 696193] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 2 2 even odd=true := by
  exact entry [335790, 352128, 548736, 696192] [270353, 335919, 352257, 548865, 614432, 630785, 696321] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 2 3 even odd=true := by
  exact entry [270095, 352000, 483072, 548608, 614175, 696064] [188470, 286721, 335919, 352257, 532536, 548865, 598078, 630785, 696321] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 4 0 even odd=true := by
  exact entry [270224, 335790, 352128, 548736, 630656, 696192] [270224, 335790, 352128, 548736, 614303, 696192] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 4 1 even odd=true := by
  exact entry [270224, 335790, 352128, 548736, 630656, 696192] [270224, 335790, 352128, 548736, 630656, 696192] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 4 2 even odd=true := by
  exact entry [270224, 335790, 352128, 548736, 614303, 696192] [270224, 335790, 352129, 548737, 614304, 696193] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_64_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 64 67 4 3 even odd=true := by
  exact entry [270095, 335662, 352000, 483072, 548608, 696064] [188469, 270353, 335919, 352257, 548865, 614432, 696321] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_64 : Cert 64 67 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_64_1_0
    · exact cell_64_1_1
    · exact cell_64_1_2
    · exact cell_64_1_3
  · interval_cases i
    · exact cell_64_2_0
    · exact cell_64_2_1
    · exact cell_64_2_2
    · exact cell_64_2_3
  · interval_cases i
    · exact cell_64_4_0
    · exact cell_64_4_1
    · exact cell_64_4_2
    · exact cell_64_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 1 0 even odd=true := by
  exact entry [352512, 549120, 631040, 696576] [352513, 549121, 614692, 631041, 696577] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 1 1 even odd=true := by
  exact entry [352512, 549120, 631040, 696576] [352641, 549249, 614820, 631169, 696705] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 1 2 even odd=true := by
  exact entry [352512, 549120, 631040, 696576] [352641, 549249, 614820, 631169, 696705] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 1 3 even odd=true := by
  exact entry [352384, 548992, 630912, 696448] [352641, 549249, 614821, 631169, 696705] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 2 0 even odd=true := by
  exact entry [336177, 352512, 483584, 549120, 696576] [188727, 270615, 336177, 352512, 483584, 532794, 549120, 614692, 696576] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 2 1 even odd=true := by
  exact entry [336177, 352512, 549120, 631040, 696576] [336177, 352513, 532794, 549121, 614692, 631041, 696577] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 2 2 even odd=true := by
  exact entry [336177, 352512, 483584, 549120, 696576] [188856, 270744, 336306, 352641, 483713, 532922, 549249, 614820, 696705] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 2 3 even odd=true := by
  exact entry [336048, 352384, 483456, 548992, 696448] [188856, 270744, 336306, 352641, 483713, 532922, 549249, 614821, 696705] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 4 0 even odd=true := by
  exact entry [270615, 336177, 352512, 549120, 614692, 696576] [270615, 336177, 352512, 549120, 614692, 696576] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 4 1 even odd=true := by
  exact entry [270615, 336177, 352512, 549120, 614692, 696576] [270615, 336177, 352512, 549120, 614692, 696576] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 4 2 even odd=true := by
  exact entry [270615, 336177, 352512, 549120, 614691, 696576] [270615, 336177, 352513, 549121, 614692, 696577] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_67_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 67 69 4 3 even odd=true := by
  exact entry [270487, 336048, 352384, 548992, 614563, 696448] [270744, 336306, 352641, 549249, 614820, 696705] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_67 : Cert 67 69 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_67_1_0
    · exact cell_67_1_1
    · exact cell_67_1_2
    · exact cell_67_1_3
  · interval_cases i
    · exact cell_67_2_0
    · exact cell_67_2_1
    · exact cell_67_2_2
    · exact cell_67_2_3
  · interval_cases i
    · exact cell_67_4_0
    · exact cell_67_4_1
    · exact cell_67_4_2
    · exact cell_67_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 1 0 even odd=true := by
  exact entry [352768, 549376, 631296, 696832] [352769, 549377, 614955, 631297, 696833] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 1 1 even odd=true := by
  exact entry [352768, 549376, 631296, 696832] [352897, 549505, 615084, 631425, 696961] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 1 2 even odd=true := by
  exact entry [352768, 549376, 631296, 696832] [352897, 549505, 615084, 631425, 696961] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 1 3 even odd=true := by
  exact entry [352640, 549248, 631168, 696704] [352897, 549505, 615084, 631425, 696961] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 2 0 even odd=true := by
  exact entry [254530, 352768, 549376, 614955, 696832] [254530, 270881, 287232, 336439, 352768, 483840, 549376, 614955, 631296, 696832] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 2 1 even odd=true := by
  exact entry [254530, 352768, 483840, 549376, 614955, 696832] [254530, 270882, 287233, 336439, 352769, 483841, 549377, 614955, 631297, 696833] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 2 2 even odd=true := by
  exact entry [254529, 352768, 549376, 696832] [254658, 271010, 287361, 336567, 352897, 483969, 549505, 615084, 631425, 696961] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 2 3 even odd=true := by
  exact entry [254401, 352640, 549248, 614826, 696704] [254659, 271010, 287361, 336567, 352897, 483969, 549505, 615084, 631425, 696961] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 4 0 even odd=true := by
  exact entry [270881, 352768, 533055, 549376, 696832] [270881, 287232, 352768, 483840, 533054, 549376, 614955, 696832] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 4 1 even odd=true := by
  exact entry [270881, 352768, 533054, 549376, 696832] [270881, 287232, 352768, 483840, 533054, 549376, 614955, 696832] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 4 2 even odd=true := by
  exact entry [270881, 352768, 533054, 549376, 696832] [270882, 287233, 352769, 483841, 533055, 549377, 614955, 696833] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_69_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 69 73 4 3 even odd=true := by
  exact entry [270753, 352640, 532926, 549248, 696704] [271010, 287361, 352897, 483969, 533183, 549505, 615084, 631425] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_69 : Cert 69 73 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_69_1_0
    · exact cell_69_1_1
    · exact cell_69_1_2
    · exact cell_69_1_3
  · interval_cases i
    · exact cell_69_2_0
    · exact cell_69_2_1
    · exact cell_69_2_2
    · exact cell_69_2_3
  · interval_cases i
    · exact cell_69_4_0
    · exact cell_69_4_1
    · exact cell_69_4_2
    · exact cell_69_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 1 0 even odd=true := by
  exact entry [549902, 631808, 697344] [353281, 549902, 615477, 631809, 697345] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 1 1 even odd=true := by
  exact entry [549902, 631808, 697344] [353409, 550031, 615605, 631937, 697473] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 1 2 even odd=true := by
  exact entry [549902, 631808, 697344] [353409, 550031, 615605, 631937, 697473] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 1 3 even odd=true := by
  exact entry [549774, 631680, 697216] [353409, 550031, 615606, 631937, 697473] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 2 0 even odd=true := by
  exact entry [353280, 484352, 549902, 697344] [287744, 336959, 353280, 484352, 549902, 615477, 631808, 697344] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 2 1 even odd=true := by
  exact entry [353280, 484352, 549902, 697344] [287745, 336959, 353281, 484353, 549903, 615477, 631809, 697345] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 2 2 even odd=true := by
  exact entry [353280, 484352, 549902, 697344] [287873, 337087, 353409, 484481, 550031, 615605, 631937, 697473] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 2 3 even odd=true := by
  exact entry [353152, 484224, 549774, 697216] [287873, 337087, 353409, 484481, 550031, 615605, 631937, 697473] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 4 0 even odd=true := by
  exact entry [287744, 336959, 484352, 549902, 615477, 631808, 697344] [271405, 287744, 336958, 353280, 468033, 533573, 549902, 615476, 631808, 697344] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 4 1 even odd=true := by
  exact entry [287744, 336958, 484352, 549902, 615477, 631808, 697344] [271405, 287744, 336958, 353280, 468033, 533573, 549902, 615477, 631808, 697344] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 4 2 even odd=true := by
  exact entry [271405, 287744, 336958, 549902, 615476, 631808, 697344] [271405, 287745, 336959, 353281, 549903, 615477, 631809, 697345] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_73_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 73 79 4 3 even odd=true := by
  exact entry [271276, 287616, 336830, 549774, 615348, 631680, 697216] [271534, 287873, 337087, 353409, 550031, 615605, 631937, 697473] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_73 : Cert 73 79 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_73_1_0
    · exact cell_73_1_1
    · exact cell_73_1_2
    · exact cell_73_1_3
  · interval_cases i
    · exact cell_73_2_0
    · exact cell_73_2_1
    · exact cell_73_2_2
    · exact cell_73_2_3
  · interval_cases i
    · exact cell_73_4_0
    · exact cell_73_4_1
    · exact cell_73_4_2
    · exact cell_73_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 1 0 even odd=true := by
  exact entry [288512, 354048, 485120, 550696, 616256, 632576, 698116] [288513, 354049, 485121, 550696, 616256, 632577, 698116] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 1 1 even odd=true := by
  exact entry [288512, 354048, 485120, 550695, 616256, 632576, 698115] [288641, 354177, 485249, 550824, 616385, 632705, 698244] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 1 2 even odd=true := by
  exact entry [288512, 354048, 485120, 550695, 616256, 632576, 698115] [288641, 354177, 485249, 550824, 616385, 632705, 698244] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 1 3 even odd=true := by
  exact entry [288384, 353920, 484992, 550567, 616128, 632448, 697987] [288641, 354177, 485249, 550824, 616385, 632705, 698244] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 2 0 even odd=true := by
  exact entry [354048, 485120, 616256, 632576, 698116] [288512, 354048, 485120, 616256, 632576, 698115] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 2 1 even odd=true := by
  exact entry [354048, 485120, 616256, 632576, 698115] [288513, 354049, 485121, 616256, 632577, 698116] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 2 2 even odd=true := by
  exact entry [354048, 485120, 616256, 632576, 698115] [288641, 354177, 485249, 616385, 632705, 698244] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 2 3 even odd=true := by
  exact entry [353920, 484992, 616128, 632448, 697987] [288641, 354177, 485249, 616385, 632705, 698244] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 4 0 even odd=true := by
  exact entry [272186, 288512, 354048, 485120, 550696, 616256, 698116] [272186, 288512, 354048, 468811, 485120, 550695, 616256, 632576, 698115] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 4 1 even odd=true := by
  exact entry [272186, 288512, 485120, 616256, 632576, 698115] [272186, 288512, 354048, 485120, 550695, 616256, 632576, 698115] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 4 2 even odd=true := by
  exact entry [272186, 288512, 354048, 485120, 550695, 616256, 698115] [272186, 288513, 354049, 468811, 485121, 550696, 616256, 632577, 698116] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_79_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 79 87 4 3 even odd=true := by
  exact entry [272057, 288384, 353920, 484992, 550567, 616128, 697987] [272315, 288641, 354177, 468939, 485249, 550824, 616385, 632705, 698244] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_79 : Cert 79 87 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_79_1_0
    · exact cell_79_1_1
    · exact cell_79_1_2
    · exact cell_79_1_3
  · interval_cases i
    · exact cell_79_2_0
    · exact cell_79_2_1
    · exact cell_79_2_2
    · exact cell_79_2_3
  · interval_cases i
    · exact cell_79_4_0
    · exact cell_79_4_1
    · exact cell_79_4_2
    · exact cell_79_4_3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_1_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 1 0 even odd=true := by
  exact entry [289536, 355072, 486144, 617282, 699150] [289537, 355073, 486145, 617282, 633601, 699150] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_1_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 1 1 even odd=true := by
  exact entry [289536, 355072, 486144, 617281, 699150] [289665, 355201, 486273, 617410, 633729, 699278] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_1_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 1 2 even odd=true := by
  exact entry [289536, 355072, 486144, 617281, 699150] [289665, 355201, 486273, 617410, 633729, 699279] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_1_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 1 3 even odd=true := by
  exact entry [289408, 354944, 486016, 617153, 699021] [289665, 355201, 486273, 617410, 633729, 699279] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_2_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 2 0 even odd=true := by
  exact entry [355072, 486144, 633600, 699150] [289536, 355072, 486144, 551722, 633600, 699150] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_2_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 2 1 even odd=true := by
  exact entry [355072, 486144, 633600, 699150] [289537, 355073, 486145, 551722, 633601, 699150] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_2_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 2 2 even odd=true := by
  exact entry [355072, 486144, 633600, 699150] [289665, 355201, 486273, 551850, 617410, 633729, 699279] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_2_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 2 3 even odd=true := by
  exact entry [354944, 486016, 633472, 699021] [289665, 355201, 486273, 551850, 633729, 699279] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_4_0 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 4 0 even odd=true := by
  exact entry [289536, 486144, 633600] [273211, 289536, 338761, 355072, 486144, 551721, 617281, 633600, 699150] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_4_1 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 4 1 even odd=true := by
  exact entry [289536, 486144, 633600] [273212, 289536, 338762, 355072, 486144, 551722, 617281, 633600, 699150] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_4_2 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 4 2 even odd=true := by
  exact entry [289536, 486144, 633600] [273212, 289537, 338762, 355073, 486145, 551722, 617282, 633601, 699150] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cell_87_4_3 :
    ∃ even odd : List ℕ, (∀ x ∈ even, validCode x) ∧
      (∀ x ∈ odd, validCode x) ∧ checkPair 87 88 4 3 even odd=true := by
  exact entry [289408, 486016, 633472] [273340, 289665, 338890, 355201, 486273, 551850, 617410, 633729, 699278] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem windows_87 : Cert 87 88 := by
  intro z i hz hi
  rcases hz with rfl|rfl|rfl
  · interval_cases i
    · exact cell_87_1_0
    · exact cell_87_1_1
    · exact cell_87_1_2
    · exact cell_87_1_3
  · interval_cases i
    · exact cell_87_2_0
    · exact cell_87_2_1
    · exact cell_87_2_2
    · exact cell_87_2_3
  · interval_cases i
    · exact cell_87_4_0
    · exact cell_87_4_1
    · exact cell_87_4_2
    · exact cell_87_4_3

private theorem dyadic {n : ℕ} (h : 433664 ≤ n) :
    ∃ a : ℕ, 2 ≤ a ∧ 14*(2^a*44)^2 ≤ n ∧ n ≤ 14*(2^a*88)^2 := by
  have hex : ∃ t : ℕ, n < 14*((2:ℕ)^(t+2)*44)^2 := by
    refine ⟨n, (Nat.lt_two_pow_self (n:=n)).trans_le ?_⟩
    have hp : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < (2:ℕ)^(n+2) := by positivity
    nlinarith only [hp, hpos]
  generalize hf : Nat.find hex = t
  have htop : n < 14*((2:ℕ)^(t+2)*44)^2 := hf ▸ Nat.find_spec hex
  cases t with
  | zero => norm_num at htop; omega
  | succ u =>
    have hp := Nat.find_min hex (show u < Nat.find hex by rw [hf]; omega)
    push Not at hp
    refine ⟨u+2,by omega,hp,?_⟩
    apply htop.le.trans
    rw [show u+1+2=u+2+1 by omega,pow_succ]
    ring_nf
    exact le_rfl

theorem all_large_div3 {n : ℕ} (hn0 : 433664 ≤ n) (hn : n%3=0) :
    IsRepresentable n := by
  obtain ⟨a,ha,hl,hu⟩ := dyadic hn0
  by_cases h0 : n ≤ 14*(2^a*46)^2
  · exact interval_rep ha hn hl h0 windows_44
  by_cases h1 : n ≤ 14*(2^a*48)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h0)) h1 windows_46
  by_cases h2 : n ≤ 14*(2^a*50)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h1)) h2 windows_48
  by_cases h3 : n ≤ 14*(2^a*52)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h2)) h3 windows_50
  by_cases h4 : n ≤ 14*(2^a*53)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h3)) h4 windows_52
  by_cases h5 : n ≤ 14*(2^a*54)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h4)) h5 windows_53
  by_cases h6 : n ≤ 14*(2^a*57)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h5)) h6 windows_54
  by_cases h7 : n ≤ 14*(2^a*64)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h6)) h7 windows_57
  by_cases h8 : n ≤ 14*(2^a*67)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h7)) h8 windows_64
  by_cases h9 : n ≤ 14*(2^a*69)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h8)) h9 windows_67
  by_cases h10 : n ≤ 14*(2^a*73)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h9)) h10 windows_69
  by_cases h11 : n ≤ 14*(2^a*79)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h10)) h11 windows_73
  by_cases h12 : n ≤ 14*(2^a*87)^2
  · exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h11)) h12 windows_79
  exact interval_rep ha hn (Nat.le_of_lt (Nat.lt_of_not_ge h12)) hu windows_87

theorem all_needed_div3 {n : ℕ} (hn0 : 325808 < n) (hn : n%3=0) :
    IsRepresentable n := by
  by_cases h : n < 433664
  · exact finite_closed hn0 h hn
  · exact all_large_div3 (by omega) hn

end A373611H1

theorem OMA.solution : OMA.R_oeis_a373611_R2_H3_R2.H1 := by
  intro n hn _ _ hm
  exact A373611H1.all_needed_div3 hn hm

