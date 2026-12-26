import OMAReductions.R_mo_461569_R2_H1_R1

/-!
# The pronic equation with two decimal powers

The two base-five remainders show n ≤ c. When n+c is even we can
then apply the parent's gap lemma. For odd n+c we use

* a sieve and a Jacobi-symbol descent if n is odd,
* a quadratic norm minimised over integer pairs if n is even and
  one pronic factor is divisible by 10^n,
* a separate obstruction when the prime powers are split.

This builds on the reductions of @MBimrose and the Jacobi sieve
of @Aranduil and the merged sibling mo-461569.R1.H3.R1.H1.R1.
Thanks to @georgevenven for the earlier proof in PR #324595
and public notes 2900900 and 2902093 on this step. This alternative
uses norm minimisation in place of the Padé argument, including
a second norm certificate for n = 2.
-/

namespace UnitsFive

/-- Crude size bounds for the two successive base-five remainders. -/
private lemma split_size {n c a : ℕ} (hc : 0 < c) (ha : 0 < a)
    (h : 5^n * a^2 < 2^n * (10^c + 2)) :
    n < 3*c ∧ (2*c ≤ n → a < 2^c) := by
  have est : 10^c + 2 ≤ 12^c := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rw [hk, pow_succ, pow_succ]
    have h1 := Nat.pow_le_pow_left (by decide : 10 ≤ 12) k
    have h2 := Nat.one_le_pow k 12 (by decide)
    omega
  have upper := h.trans_le (Nat.mul_le_mul_left _ est)
  constructor
  · by_contra! hn
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
    apply upper.not_ge
    calc
      2^n * 12^c = (2^3 * 12)^c * 2^j := by rw [hj, pow_add, pow_mul, mul_pow]; ring
      _ ≤ (5^3)^c * 5^j := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
      _ = 5^n := by rw [hj, pow_add, pow_mul]
      _ ≤ 5^n * a^2 := Nat.le_mul_of_pos_right _ (by positivity)
  · intro hn
    by_contra! bad
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
    apply upper.not_ge
    calc
      2^n * 12^c = (2^2 * 12)^c * 2^j := by rw [hj, pow_add, pow_mul, mul_pow]; ring
      _ ≤ (5^2 * 2^2)^c * 5^j := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
      _ = 5^n * (2^c)^2 := by
        rw [hj, pow_add, pow_mul, mul_pow, ← pow_mul 2, Nat.mul_comm 2 c, pow_mul 2]
        ring
      _ ≤ 5^n * a^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad _)

/-- Let 5^n a be whichever consecutive factor contains 5^n. The original
equation first forces 5^c to divide 2^n plus or minus a. Its positive quotient
d must then satisfy d = ±2^c a modulo 5^c, impossible by size. -/
private lemma split_two_steps {n c a x y : ℕ} (hc : 0 < c) (hn : c < n)
    (ha : 0 < a) (has : a < 2^n)
    (sgn : (x = a ∧ y = 0) ∨ (x = 0 ∧ y = a))
    (eq : 5^n * a^2 + x = 2^n * (10^c + 1) + y) : False := by
  have hx : x ≤ a := by omega
  have hy : y ≤ a := by omega
  have hu : 5^n * a^2 < 2^n * (10^c+2) := by
    rw [mul_add, mul_one] at eq
    rw [mul_add]
    omega
  obtain ⟨upper,small⟩ := split_size hc ha hu
  let e := 2^n + y - x
  have ep : 0 < e := by unfold e; omega
  have el : e < 2^(n+1) := by rw [pow_succ]; unfold e; omega
  have step : 5^n * a^2 = 5^c * (2^n * 2^c) + e := by
    have id : 2^n * (10^c+1) = 5^c * (2^n * 2^c) + 2^n := by
      rw [show 10 = 5 * 2 by decide, mul_pow]; ring
    unfold e
    omega
  have de : 5^c ∣ e := by
    have dl : 5^c ∣ 5^n * a^2 := dvd_mul_of_dvd_left (pow_dvd_pow 5 hn.le) _
    rw [step] at dl
    have h := Nat.dvd_sub dl (dvd_mul_right (5^c) (2^n * 2^c))
    rwa [Nat.add_sub_cancel_left] at h
  obtain ⟨d,ed⟩ := de
  have dp : 0 < d := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ed; omega)
  have lower : 2*c ≤ n := by
    have z : 2^(2*c) < 2^(n+1) := calc
      2^(2*c) = (2^2)^c := pow_mul _ _ _
      _ ≤ 5^c := Nat.pow_le_pow_left (by decide) _
      _ ≤ 5^c*d := Nat.le_mul_of_pos_right _ dp
      _ < 2^(n+1) := by omega
    by_contra! bad
    exact z.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  have al := small lower
  have dl : d < 2^c := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5^c)
    calc
      5^c*d = e := ed.symm
      _ < 2^(n+1) := el
      _ ≤ 2^(3*c) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 5^c * 2^c := by
        rw [pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le lower
  have step2 : 5^c * (5^j * a^2) = 2^n * 2^c + d := by
    apply Nat.mul_left_cancel (pow_pos (by decide : 0 < 5) c)
    calc
      5^c * (5^c * (5^j * a^2)) = 5^n * a^2 := by rw [hj,pow_add,two_mul,pow_add]; ring
      _ = 5^c * (2^n * 2^c) + e := step
      _ = 5^c * (2^n * 2^c + d) := by rw [ed,mul_add]
  have reduce : 5^c * (5^j * a^2) + y * 2^c = 5^c * (d * 2^c) + (x * 2^c + d) := by
    have f : 2^n + y = 5^c*d + x := by unfold e at ed; omega
    rw [step2]
    calc
      2^n * 2^c + d + y * 2^c = (2^n + y)*2^c + d := by ring
      _ = _ := by rw [f]; ring
  have bound : a * 2^c + d < 5^c := calc
    a * 2^c + d < a * 2^c + 2^c := Nat.add_lt_add_left dl _
    _ = (a+1) * 2^c := by ring
    _ ≤ 2^c * 2^c := Nat.mul_le_mul_right _ al
    _ ≤ 5^c := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  have xl := Nat.mul_le_mul_right (2^c) hx
  have yl := Nat.mul_le_mul_right (2^c) hy
  have rem := congrArg (fun k : ℕ => k % (5^c)) reduce
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (show y * 2^c < 5^c by omega),
    Nat.mod_eq_of_lt (show x * 2^c + d < 5^c by omega)] at rem
  rcases sgn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [zero_mul] at rem
    omega
  · rw [zero_mul] at rem
    have := Nat.le_mul_of_pos_left (2^c) ha
    omega

/-- The larger exponent cannot be the one attached to the consecutive
product, regardless of the parity of the total exponent. -/
lemma lower_exponent {n c u : ℕ} (hc : 0 < c)
    (hu : u * (u+1) = 10^n * (10^c+1)) : n ≤ c := by
  by_contra! hn
  have npos : 0 < 10^n := by positivity
  have up : 0 < u := Nat.pos_of_ne_zero (by
    intro h
    rw [h,zero_mul] at hu
    exact (ne_of_gt (show 0 < 10^n * (10^c+1) by positivity)) hu.symm)
  have small : u+1 < 10^n := by
    have tc : 10^c * 10 ≤ 10^n := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hn
    have tc' : 0 < 10^c := by positivity
    by_contra! bad
    have lt : 10^n * (10^c + 1) < 10^n * u :=
      Nat.mul_lt_mul_of_pos_left (by omega) npos
    have le := Nat.mul_le_mul_right u bad
    rw [mul_comm (u+1), hu] at le
    omega
  have scale : 10^n = 5^n * 2^n := by rw [← mul_pow]; rfl
  have hd : 5^n ∣ u*(u+1) := by rw [hu,scale]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hcop : Nat.Coprime u (u+1) := by rw [Nat.coprime_self_add_right]; simp
  have hp : 0 < 5^n := by positivity
  rw [scale] at small hu
  rcases OMA.R_mo_461569_R2.H1W5.five_pow_dvd_mul_coprime hcop hd with h | h
  · obtain ⟨a,ha⟩ := h
    have ap : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ha; omega)
    have al : a < 2^n := Nat.lt_of_mul_lt_mul_left (a := 5^n) (by omega)
    refine split_two_steps (x:=a) (y:=0) hc hn ap al (.inl ⟨rfl,rfl⟩) ?_
    apply Nat.mul_left_cancel hp
    rw [ha] at hu
    calc
      5^n * (5^n * a^2 + a) = 5^n * a * (5^n * a + 1) := by ring
      _ = 5^n * 2^n * (10^c + 1) := hu
      _ = _ := by ring
  · obtain ⟨a,ha⟩ := h
    have ap : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ha; omega)
    have al : a < 2^n := Nat.lt_of_mul_lt_mul_left (a := 5^n) (by omega)
    refine split_two_steps (x:=0) (y:=a) hc hn ap al (.inr ⟨rfl,rfl⟩) ?_
    apply Nat.mul_left_cancel hp
    calc
      5^n * (5^n * a^2 + 0) = (5^n*a) * (5^n*a) := by ring
      _ = (u+1)*(u+1) := by rw [←ha]
      _ = u*(u+1)+(u+1) := by ring
      _ = 5^n * 2^n * (10^c + 1) + 5^n*a := by rw [hu,ha]
      _ = _ := by ring

end UnitsFive

namespace UnitsFive

lemma split {n c u : ℕ} (hu : u*(u+1) = 10^n*(10^c+1)) :
    (10^n ∣ u ∨ 10^n ∣ u+1) ∨
      ∃ d e : ℕ, d*e=10^c+1 ∧ (2^n*d+1=5^n*e ∨ 2^n*d=5^n*e+1) := by
  rcases OMA.R_mo_461569_R2.H1W5.dioph_case2_split hu with
    ⟨d,hd,_⟩ | ⟨e,he,_⟩ | ⟨d,e,hd,he,h⟩ | ⟨e,d,he,hd,h⟩
  · exact .inl (.inl ⟨d,hd⟩)
  · exact .inl (.inr ⟨e,he⟩)
  · exact .inr ⟨d,e,h,.inl (by rw [← hd,← he])⟩
  · exact .inr ⟨d,e,(Nat.mul_comm d e).trans h,.inr (by rw [← hd,← he])⟩

end UnitsFive

namespace PronicSieve
open scoped NumberTheorySymbols

/-- A necessary Euler test for the discriminant, reducing before taking the power. -/
private def possible (n m p : ℕ) : Bool :=
  decide ((((1 + 4*(10^n + 10^m)) % p)^((p-1)/2)) % p ≤ 1)

private lemma ten_cycle {p q : ℕ} (hp : p.Prime) (hcycle : 10^q % p = 1) (n : ℕ) :
    10^n ≡ 10^(n%q) [MOD p] := by
  have h : 10^q ≡ 1 [MOD p] := hcycle.trans (Nat.mod_eq_of_lt hp.one_lt).symm
  have r := (h.pow (n / q)).mul_left (10^(n%q))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at r
  exact r

private lemma euler_sieve {n m x : ℕ} (he : x^2 = 1+4*(10^n+10^m))
    (q : ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ 2 < p ∧ 10^q % p = 1) :
    ps.all (possible (n%q) (m%q)) = true := by
  rw [List.all_eq_true]
  intro p hmem
  obtain ⟨prime,two,per⟩ := hp p hmem
  have eq : x^2 ≡ 1+4*(10^(n%q)+10^(m%q)) [MOD p] := by
    rw [he]
    exact (((ten_cycle prime per n).add (ten_cycle prime per m)).mul_left 4).add_left 1
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  simp only [possible, decide_eq_true_eq]
  rw [← show x^2 % p = _ from eq, ← Nat.pow_mod, ← pow_mul,
    show 2*((p-1)/2) = p-1 by omega]
  by_cases div : p ∣ x
  · have zero : x ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr div
    have a := zero.pow (p-1)
    rw [zero_pow (by omega : p-1 ≠ 0)] at a
    rw [show x^(p-1) % p = 0 % p from a]
    simp
  · have cop : Nat.Coprime x p := (prime.coprime_iff_not_dvd.mpr div).symm
    have a := Nat.ModEq.pow_card_sub_one_eq_one prime cop
    rw [show x^(p-1) % p = 1 % p from a, Nat.mod_eq_of_lt prime.one_lt]

private lemma lift_residue {n b : ℕ} (h : n % b = 1) (d : ℕ) (hb : 0 < b)
    (hd : 0 < d) : ∃ i : Fin d, n % (b*d) = 1+b*i.val := by
  refine ⟨⟨(n/b)%d,Nat.mod_lt _ hd⟩,?_⟩
  have eq := Nat.mod_add_div n b
  rw [h] at eq
  have hl := Nat.mod_lt n hb
  have hh : 1+b*((n/b)%d)< b*d := by
    have aux := Nat.mul_le_mul_left b (show (n/b)%d+1 ≤ d by exact Nat.mod_lt _ hd)
    rw [Nat.mul_add, mul_one] at aux
    omega
  have nn : n = 1+b*((n/b)%d)+(b*d)*((n/b)/d) := by
    rw [add_assoc, mul_assoc b d, ← mul_add, Nat.mod_add_div]
    exact eq.symm
  conv => lhs; arg 1; rw [nn]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]

private lemma refine_pair {n m x : ℕ} (he : x^2 = 1+4*(10^n+10^m))
    (b d : ℕ) (ps : List ℕ) (hb : 0 < b) (hd : 0 < d)
    (hn : n%b = 1) (hm : m%b = 1)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ 2 < p ∧ 10^(b*d) % p = 1)
    (ht : ∀ i j : Fin d, ps.all (possible (1+b*i.val) (1+b*j.val)) = true →
      i.val=0 ∧ j.val=0) : n%(b*d)=1 ∧ m%(b*d)=1 := by
  obtain ⟨i,ei⟩ := lift_residue hn d hb hd
  obtain ⟨j,ej⟩ := lift_residue hm d hb hd
  have e := euler_sieve he (b*d) ps hp
  rw [ei,ej] at e
  obtain ⟨a,b'⟩ := ht i j e
  simp [ei,ej,a,b']

private lemma disc {n c u : ℕ} (h : u*(u+1)=10^n*(10^c+1)) :
    (2*u+1)^2=1+4*(10^n+10^(n+c)) := by
  rw [pow_add]
  nlinarith [h]

set_option maxHeartbeats 8000000 in
theorem four_impossible {n c u : ℕ} (hn : n % 4 = 0) (hodd : (n+c)%2=1)
    (h : u*(u+1)=10^n*(10^c+1)) : False := by
  let ps : List ℕ := [17,73,101,137,353,449,1409]
  have hps : ∀ p ∈ ps, Nat.Prime p ∧ 2 < p ∧ 10^32 % p = 1 := by
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide +kernel⟩
  have ht : ∀ i : Fin 8, ∀ j : Fin 16,
      ps.all (possible (4*i.val) (1+2*j.val)) = false := by decide +kernel
  have e := euler_sieve (disc h) 32 ps hps
  let i : Fin 8 := ⟨(n%32)/4,by omega⟩
  let j : Fin 16 := ⟨((n+c)%32)/2,by omega⟩
  rw [show n%32=4*i.val by unfold i; dsimp; omega,
    show (n+c)%32=1+2*j.val by unfold j; dsimp; omega, ht] at e
  contradiction

set_option maxHeartbeats 8000000 in
theorem anchor {n c u : ℕ} (h1 : n%2=1) (h2 : c%2=0) (h : u*(u+1)=10^n*(10^c+1)) :
    n%504=1 ∧ c%504=0 := by
  have he := disc h
  obtain ⟨a1,a2⟩ := refine_pair he 2 3 [7,13] (by decide) (by decide) h1 (by omega)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨b1,b2⟩ := refine_pair he 6 7 [43,127,239,1933,2689] (by decide) (by decide) a1 a2
    (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro p (rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide +kernel⟩) (by decide +kernel)
  obtain ⟨d1,d2⟩ := refine_pair he 42 3 [19,10837] (by decide) (by decide) b1 b2
    (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro p (rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide +kernel⟩)
    (by decide +kernel)
  have e := euler_sieve he 1008 [17,29,73,113,137] (by decide +kernel)
  obtain ⟨i,ei⟩ := lift_residue d1 8 (by decide) (by decide)
  obtain ⟨j,ej⟩ := lift_residue d2 8 (by decide) (by decide)
  change n%1008 = 1+126*i.val at ei
  change (n+c)%1008 = 1+126*j.val at ej
  rw [ei,ej] at e
  have ht : ∀ i j : Fin 8, [17,29,73,113,137].all
      (possible (1+126*i.val) (1+126*j.val)) = true → i.val%4=0 ∧ j.val%4=0 := by
    decide +kernel
  have := ht i j e
  omega


/-- If m divides a number 10^(2k)+1, then (10^k+1)^2 represents
2*10^k modulo m. If both 2 and 5 have symbol -1, this is impossible. -/
private lemma shape {a m : ℕ} (ha : a%2=0) (hd : m ∣ 10^a+1)
    (m8 : m%8=3 ∨ m%8=5) (m5 : m%5=2 ∨ m%5=3) : False := by
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  have two : J(2 | m) = -1 := by
    rw [jacobiSym.mod_right 2 om]
    change J(2 | m%8) = -1
    rcases m8 with h|h <;> rw [h] <;> norm_num
  have five : J(5 | m) = -1 := by
    change J(((5:ℕ):ℤ) | m) = -1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5%4=1) om,
      jacobiSym.mod_left]
    change J((m:ℤ)%5 | 5) = -1
    rcases show (m:ℤ)%5=2 ∨ (m:ℤ)%5=3 by omega with h|h <;> rw [h] <;> norm_num
  have ten : J(10 | m) = 1 := by
    rw [show (10:ℤ)=2*5 by rfl, jacobiSym.mul_left,two,five]
    rfl
  let k:=a/2
  have lift : (m : ℤ) ∣ (10:ℤ)^(2*k)+1 := by
    rw [show 2*k=a by unfold k; omega]
    exact_mod_cast hd
  have add : J(2 | m) * J((10:ℤ)^k | m) = J((10:ℤ)^k+1 | m)^2 := by
    rw [← jacobiSym.pow_left, ← jacobiSym.mul_left]
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    convert lift using 1
    ring
  rw [two,jacobiSym.pow_left,ten,one_pow,mul_one] at add
  have h := sq_nonneg (J((10:ℤ)^k+1 | m))
  omega

private lemma two_five {j : ℕ} (hj : j%2=1) :
    2^j%5=2 ∨ 2^j%5=3 := by
  have p : 2^j ≡ 2^(j%4) [MOD 5] := by
    have x : (2:ℕ)^4 ≡ 1 [MOD 5] := by decide
    have y := (x.pow (j/4)).mul_left (2^(j%4))
    rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at y
    exact y
  rw [show 2^j%5=2^(j%4)%5 from p]
  rcases show j%4=1 ∨ j%4=3 by omega with h|h <;> rw [h] <;> decide

private lemma five_eight {j : ℕ} (hj : j%2=1) : 5^j%8=5 := by
  have x : (5:ℕ)^2 ≡ 1 [MOD 8] := by decide
  have y := (x.pow (j/2)).mul_left (5^(j%2))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div,hj] at y
  exact y

private lemma high_two {j d : ℕ} (hj : 3 ≤ j) : 2^j*d%8=0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact dvd_mul_of_dvd_left (show (2:ℕ)^3 ∣ 2^j from pow_dvd_pow 2 hj) _

private lemma high_five {j e : ℕ} (hj : 1 ≤ j) : 5^j*e%5=0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega : j ≠ 0)) _

/-- Factoring after a shift by 10^j replaces the odd exponent c by c+j,
which is even. The new factor has impossible residues both modulo 5
and modulo 8. -/
private lemma twice_odd_stage {j c d e : ℕ} (hj : 3 ≤ j)
    (jo : j%2=1) (co : c%2=1)
    (hde : d*e=10^c+1) (h : 2^(2*j)*d+1=5^(2*j)*e ∨ 2^(2*j)*d=5^(2*j)*e+1) :
    False := by
  have ne : 5^(2*j)*e%5=0 := high_five (by omega)
  have a : 2^j*d%8=0 := high_two hj
  have b := five_eight jo
  have c5 : 5^j%5=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (by omega : j ≠ 0))
  have a5 : 2^j*d%5=2 ∨ 2^j*d%5=3 := by
    have all : 2^(2*j)*d%5=1 ∨ 2^(2*j)*d%5=4 := by omega
    rw [show 2*j=j+j by omega, pow_add, mul_assoc, Nat.mul_mod] at all
    clear * - all jo
    rcases two_five jo with k|k <;> rw [k] at all <;> omega
  have bad (r : ℕ) (hr : r ∣ 10^(c+j)+1) (eq : r=2^j*d+5^j ∨ 2^j*d=r+5^j) : False := by
    apply shape (by omega) hr
    · clear * - a b eq
      omega
    · clear * - c5 a5 eq
      omega
  have ten : (10:ℕ)^j=2^j*5^j := by rw [← mul_pow]; rfl
  have hh := congrArg (fun z => 2^j*5^j*z) hde
  rw [show 2*j=j+j by omega,pow_add,pow_add] at h
  rcases h with h|h
  · refine bad (2^j*d+5^j) ?_ (.inl rfl)
    refine ⟨5^j*e-2^j,?_⟩
    rw [pow_add,ten,Nat.mul_sub]
    have key : (2^j*d+5^j)*(5^j*e)= (10^c*(2^j*5^j)+1) + (2^j*d+5^j)*2^j := by
      nlinarith only [h,hh]
    omega
  · have key : (2^j*d)*(5^j*e+2^j)= (10^c*(2^j*5^j)+1) + 5^j*(5^j*e+2^j) := by
      nlinarith only [h,hh]
    have le : 5^j ≤ 2^j*d := by
      by_contra! lt
      have := Nat.mul_le_mul_right (5^j*e+2^j) lt.le
      omega
    refine bad (2^j*d-5^j) ?_ (.inr (by omega))
    refine ⟨5^j*e+2^j,?_⟩
    rw [pow_add,ten,Nat.sub_mul]
    omega

theorem mixed_impossible {n c d e : ℕ} (hn : 3 ≤ n) (hn2 : n%2=0) (_hc : 1 ≤ c)
    (hodd : (n+c)%2=1) (hde : d*e=10^c+1)
    (h : 2^n*d+1=5^n*e ∨ 2^n*d=5^n*e+1) : False := by
  by_cases two : n%4=2
  · exact twice_odd_stage (j:=n/2) (by omega) (by omega) (by omega) hde
      (by rw [show 2*(n/2)=n by omega]; exact h)
  have he : 2^n*d*(5^n*e)=10^n*(10^c+1) := by
    rw [← hde, mul_mul_mul_comm, ← mul_pow]; rfl
  rcases h with h|h
  · exact four_impossible (u:=2^n*d) (by omega) hodd (by rw [← h] at he; exact he)
  · exact four_impossible (u:=5^n*e) (by omega) hodd (by rw [h,mul_comm] at he; exact he)

/-- For n=2 the sieve only needs to force (2+c) ≡ 1 mod 10. -/
theorem two_bound {c u : ℕ} (hodd : (2+c)%2=1) (he : u*(u+1)=10^2*(10^c+1)) :
    (2+c)%10=1 := by
  let ps : List ℕ := [37,41,2161]
  have e := euler_sieve (disc he) 30 ps (by
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide +kernel⟩)
  have ht : ∀ i : Fin 15, ps.all (possible 2 (1+2*i.val)) = true →
      (1+2*i.val)%10 = 1 := by decide +kernel
  let i : Fin 15 := ⟨((2+c)%30)/2,by omega⟩
  have h : (2+c)%30 = 1+2*i.val := by unfold i; dsimp; omega
  rw [h] at e
  have := ht i e
  omega

end PronicSieve

/-!
Here both exponents are 1 modulo 504.  If their offsets are 504·2^a
times x and y, put z = 10^(8·2^a), so the discriminant would be
1 + 40 (z^(63x) + z^(63y)).  Every odd x is excluded by taking
Jacobi symbols at z^(2d)+1 or z^(4d)+1 for small d dividing 63.
The following norm identities reduce these symbols to five fixed
moduli, at which the possible residues of z are closed under squaring.
Symmetry then makes both offsets even, giving infinite descent.
-/

namespace PronicDescent

open jacobiSym

private lemma pmOne {m : ℕ} (h : m % 4 = 1) : jacobiSym (-1) m = 1 := by
  rw [mod_right _ (Nat.odd_iff.mpr (show m % 2 = 1 by omega))]
  change jacobiSym (-1) (m%4) = 1
  rw [h,one_right]

private lemma minus_at_three {m : ℕ} (h : m % 4 = 3) :
    jacobiSym (-1) m = -1 := by
  rw [mod_right _ (Nat.odd_iff.mpr (show m % 2 = 1 by omega))]
  change jacobiSym (-1) (m%4) = -1
  rw [h]
  norm_num

private lemma rabs {m : ℕ} {k : ℤ} (hm : m % 4 = 1) (hk : Odd k.natAbs) :
    jacobiSym k m = jacobiSym m k.natAbs := by
  rw [← quadratic_reciprocity_one_mod_four' hk hm]
  rcases Int.natAbs_eq k with eq | eq
  · exact congrArg (fun x => jacobiSym x m) eq
  · calc
    _ = jacobiSym ((-1)*k.natAbs) m :=
      congrArg (fun x => jacobiSym x m) (by omega : k = (-1:ℤ)*k.natAbs)
    _ = _ := by rw [mul_left,pmOne hm,one_mul]

/-- Reduce a linear argument at a quadratic modulus to its norm. -/
lemma quadraticNorm {z M N : ℕ} {A B : ℤ}
    (hm : M = z^2+1) (hm4 : M%4=1) (hn : (N:ℤ)=A^2+B^2) (hn4 : N%4=1)
    (ha : A%2=1) (hb : B%2=0) (hcop : Int.gcd B A = 1) :
    jacobiSym (A+B*z) M = jacobiSym (A+B*z) N := by
  let k : ℤ := A+B*z
  have odd : Odd k.natAbs := by
    have hv : k%2 = 1 := by
      unfold k
      rw [Int.add_emod,ha,Int.mul_emod,hb]
      simp
    exact Nat.odd_iff.mpr (by omega)
  have unit : Int.gcd B (k.natAbs:ℤ) = 1 := by
    obtain ⟨x,y,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    apply Int.isCoprime_iff_gcd_eq_one.mp
    rcases Int.natAbs_eq k with eq|eq
    · refine ⟨x-y*z,y,?_⟩
      rw [← eq]
      unfold k
      linear_combination h
    · refine ⟨x-y*z,-y,?_⟩
      rw [show (k.natAbs:ℤ) = -k by omega]
      unfold k
      linear_combination h
  have red : ((M:ℤ)*B^2) ≡ (N:ℤ) [ZMOD (k.natAbs:ℤ)] := by
    rw [Int.modEq_iff_dvd,Int.natAbs_dvd,hm,hn]
    refine ⟨A-B*z, ?_⟩
    unfold k
    push_cast
    ring
  change jacobiSym k M = jacobiSym k N
  rw [rabs hm4 odd,rabs hn4 odd]
  calc
    _ = jacobiSym ((M:ℤ)*B^2) k.natAbs := by rw [mul_left,sq_one' unit,mul_one]
    _ = _ := mod_left' red

private lemma signed_swap {q k : ℕ} {e : ℤ} (hk : Odd k)
    (hq : (e = 1 ∧ q%4=3) ∨ (e = -1 ∧ q%4=1)) :
    jacobiSym (-e*q) k = jacobiSym k q := by
  rcases hq with ⟨rfl,h⟩|⟨rfl,h⟩
  · have := Nat.odd_iff.mp hk
    rw [mul_left]
    by_cases h1 : k%4=1
    · rw [pmOne h1,one_mul,quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega : q%2=1)) h1]
    · have h3 : k%4=3 := by omega
      rw [minus_at_three h3,quadratic_reciprocity_three_mod_four h h3]
      ring
  · rw [neg_neg,one_mul,quadratic_reciprocity_one_mod_four h hk]

private lemma small_factor {q : ℕ} {e : ℤ} (he : (e=1 ∧ q%160=159) ∨ (e= -1 ∧ q%160=1)) :
    jacobiSym e q = 1 ∧ jacobiSym 40 q = 1 ∧ jacobiSym 10 q = 1 := by
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have h40 : jacobiSym 40 q = jacobiSym 40 (q%160) := mod_right _ ho
  have h10 : jacobiSym 10 q = jacobiSym 10 (q%40) := mod_right _ ho
  rw [h40,h10]
  rcases he with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [one_left,h,show q%40=39 by omega]
    norm_num
  · rw [pmOne (show q%4=1 by omega),h,show q%40=1 by omega]
    norm_num



private lemma signOne {M : ℕ} {u : ℤ} (hm : M%4=1) (hu : u=1 ∨ u= -1) :
    jacobiSym u M=1 := by
  rcases hu with rfl|rfl
  · exact one_left _
  · exact pmOne hm

private lemma quartic_swap {L Q : ℕ} {e : ℤ} (hL : (L:ℤ)=3200+e)
    (hq : (e=1 ∧ Q%160=159) ∨ (e= -1 ∧ Q%160=1)) :
    jacobiSym L Q = jacobiSym (40*Q) L := by
  have h40 : jacobiSym 40 L = 1 := by
    have ho : Odd L := Nat.odd_iff.mpr (by omega)
    rw [show jacobiSym 40 L = jacobiSym 40 (L%160) from mod_right _ ho]
    rcases hq with ⟨he,_⟩|⟨he,_⟩
    · rw [show L%160=1 by omega]; norm_num
    · rw [show L%160=159 by omega]; norm_num
  rw [mul_left,h40,one_mul]
  rcases hq with ⟨he,h⟩|⟨he,h⟩
  · exact quadratic_reciprocity_one_mod_four (by omega) (Nat.odd_iff.mpr (by omega))
  · exact quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) (by omega)

/-- At z^4+1, reduce first by a cubic and then by a quadratic.
The last reciprocity step leaves one of the two fixed moduli 3200±1. -/
lemma quarticNorm {z L t : ℕ} {d e : ℤ}
    (hz : z=10^t) (ht : 8≤t)
    (hd : d=1 ∨ d= -1) (he : e=1 ∨ e= -1) (hl : (L:ℤ)=3200+e) :
    jacobiSym (1+40*d*((z:ℤ)+e*z^3)) (z^4+1) =
      jacobiSym (40*(z:ℤ)^2+d*z-40*e) L := by
  have hdiv : 6400 ∣ z := by
    rw [hz]
    exact dvd_trans (by decide : 6400 ∣ (10:ℕ)^8) (pow_dvd_pow _ ht)
  obtain ⟨v,hv⟩ := hdiv
  have hval : 2≤z := by
    rw [hz]
    exact le_trans (by decide : 2≤(10:ℕ)^8) (Nat.pow_le_pow_right (by decide) ht)
  have hcast : (z:ℤ) = 40*(160*v) := by omega
  let K : ℕ := (d*e+40*e*z+40*(z:ℤ)^3).toNat
  let Q : ℕ := ((z:ℤ)^2+d*(160*v)-e).toNat
  have z2 : (2:ℤ)≤ z := by omega
  have zsq : (2:ℤ)*z ≤ (z:ℤ)^2 := by nlinarith
  have zcu : (2:ℤ)*z ≤ (z:ℤ)^3 := by nlinarith [mul_le_mul_of_nonneg_right zsq (by omega : (0:ℤ)≤z)]
  have hk : (K:ℤ) = d*e+40*e*z+40*(z:ℤ)^3 := by
    apply Int.toNat_of_nonneg
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> linarith
  have hq : (Q:ℤ) = (z:ℤ)^2+d*(160*v)-e := by
    apply Int.toNat_of_nonneg
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> linarith
  have m4 : (z^4+1)%4=1 := by
    rw [Nat.add_mod,Nat.pow_mod,show z%4=0 by omega]
  have ko : Odd K := by
    apply Nat.odd_iff.mpr
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> ring_nf at hk <;> omega
  have qmod : (e=1 ∧ Q%160=159) ∨ (e= -1 ∧ Q%160=1) := by
    have md : ((z:ℤ)^2) % 160 = 0 := by
      rw [sq,Int.mul_emod,show (z:ℤ)%160=0 by omega]
      decide
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> ring_nf at hq <;> omega
  have relM : ((↑(z^4+1:ℕ)):ℤ) ≡ -e*Q [ZMOD (K:ℤ)] := by
    rw [Int.modEq_iff_dvd,hk,hq]
    refine ⟨-(160*v), ?_⟩
    push_cast
    rw [hcast]
    rcases he with rfl|rfl <;> ring
  have relK : (40*(K:ℤ)) ≡ e*L*z [ZMOD (Q:ℤ)] := by
    rw [Int.modEq_iff_dvd,hk,hq,hl]
    refine ⟨40*d-1600*z, ?_⟩
    rw [hcast]
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> ring
  have change : 1+40*d*((z:ℤ)+e*z^3) = d*e*K := by
    rw [hk]
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> ring
  have last : 40*(z:ℤ)^2+d*z-40*e = 40*Q := by
    rw [hq,hcast]
    ring
  obtain ⟨je,j40,j10⟩ := small_factor qmod
  have jz : jacobiSym z Q = 1 := by rw [hz]; push_cast; rw [pow_left,j10,one_pow]
  rw [change,mul_left,mul_left,signOne m4 hd,signOne m4 he,one_mul,one_mul,
    quadratic_reciprocity_one_mod_four' ko m4,mod_left' relM,
    signed_swap ko (show (e=1 ∧ Q%4=3) ∨ (e= -1 ∧ Q%4=1) by omega),last]
  calc
    _ = jacobiSym (40*K) Q := by rw [mul_left,j40,one_mul]
    _ = jacobiSym (e*L*z) Q := mod_left' relK
    _ = jacobiSym (40*Q) L := by
      rw [mul_left,mul_left,je,jz,one_mul,mul_one,quartic_swap hl qmod]

end PronicDescent

namespace PronicDescent

open jacobiSym

def Sparse (z x y : ℕ) : Prop :=
  ∃ w : ℤ, w^2=1+40*((z:ℤ)^(63*x)+(z:ℤ)^(63*y))

private lemma sparse_symm {z x y : ℕ} (h : Sparse z x y) : Sparse z y x := by
  obtain ⟨w,e⟩ := h
  exact ⟨w,by rw [e,add_comm ((z:ℤ)^(63*x))]⟩

private lemma powCycle {q : ℕ} {z m : ℤ} (hq : z^q ≡ 1 [ZMOD m])
    (a b : ℕ) (hab : a%q=b) : z^a ≡ z^b [ZMOD m] := by
  calc
    _ = z^b*((z^q)^(a/q)) := by
      rw [← pow_mul,← pow_add,← hab,Nat.mod_add_div]
    _ ≡ z^b*((1:ℤ)^(a/q)) [ZMOD m] := (Int.ModEq.refl _).mul (hq.pow _)
    _ = _ := by simp

private lemma test {z x y M : ℕ} (s : Sparse z x y)
    {q d r i j : ℕ} (hd : 63 = d*r)
    (hx : x%q=i) (hy : y%q=j)
    (hq : ((z:ℤ)^d)^q ≡ 1 [ZMOD (M:ℤ)])
    {w : ℤ}
    (hw : 1+40*(((z:ℤ)^d)^((r*i)%q)+((z:ℤ)^d)^((r*j)%q)) ≡ w [ZMOD (M:ℤ)]) :
    jacobiSym w M ≠ -1 := by
  obtain ⟨v,hv⟩ := s
  have red (a b : ℕ) (hab : a%q=b) :
      (z:ℤ)^(63*a) ≡ ((z:ℤ)^d)^((r*b)%q) [ZMOD (M:ℤ)] := by
    rw [hd,mul_assoc,pow_mul]
    apply powCycle hq
    rw [← hab,Nat.mul_mod_mod]
  have hvw : v^2 ≡ w [ZMOD (M:ℤ)] := by
    rw [hv]
    exact ((Int.ModEq.refl _).add ((Int.ModEq.refl _).mul ((red x i hx).add (red y j hy)))).trans hw
  rw [← mod_left' hvw,pow_left]
  exact ne_of_gt (by nlinarith [sq_nonneg (jacobiSym v M)])

private lemma linTest {z x y : ℕ} (s : Sparse z x y) (hz : 4∣z)
    (d r i j : ℕ) (A B : ℤ) (L : ℕ)
    (hd : 63=d*r) (hx : x%4=i) (hy : y%4=j)
    (hpoly : ∀ w : ℤ, 1+40*(w^((r*i)%4)+w^((r*j)%4)) ≡ A+B*w [ZMOD w^2+1])
    (hn : (L:ℤ)=A^2+B^2) (hn4 : L%4=1)
    (ha : A%2=1) (hb : B%2=0) (hcop : Int.gcd B A = 1) :
    jacobiSym (A+B*(z:ℤ)^d) L ≠ -1 := by
  have dpos : d ≠ 0 := by intro e; rw [e,zero_mul] at hd; omega
  have mh : ((z^d)^2+1)%4=1 := by
    have h := Nat.mod_eq_zero_of_dvd (dvd_pow hz dpos)
    rw [Nat.add_mod,Nat.pow_mod,h]
  have red := quadraticNorm (z:=z^d) rfl mh hn hn4 ha hb hcop
  push_cast at red
  rw [← red]
  apply test s hd hx hy
  · push_cast
    rw [Int.modEq_iff_dvd]
    exact ⟨1-((z:ℤ)^d)^2,by ring⟩
  · push_cast
    exact hpoly _

private lemma cubTest {z x y : ℕ} (s : Sparse z x y) {t : ℕ}
    (hz : z=10^t) (ht : 8≤t)
    (d r i j : ℕ) (A B : ℤ) (L : ℕ)
    (hd : 63=d*r) (hx : x%8=i) (hy : y%8=j)
    (hpoly : ∀ w : ℤ, 1+40*(w^((r*i)%8)+w^((r*j)%8)) ≡
      1+40*A*(w+B*w^3) [ZMOD w^4+1])
    (ha : A=1 ∨ A= -1) (hb : B=1 ∨ B= -1) (hl : (L:ℤ)=3200+B) :
    jacobiSym (40*((z:ℤ)^d)^2+A*(z:ℤ)^d-40*B) L ≠ -1 := by
  have dpos : d ≠ 0 := by intro e; rw [e,zero_mul] at hd; omega
  have hz' : z^d = 10^(t*d) := by rw [hz,pow_mul]
  have le : 8≤t*d := ht.trans (Nat.le_mul_of_pos_right t (by omega))
  have red := quarticNorm hz' le ha hb hl
  push_cast at red
  rw [← red]
  apply test s hd hx hy
  · push_cast
    rw [Int.modEq_iff_dvd]
    exact ⟨1-((z:ℤ)^d)^4,by ring⟩
  · push_cast
    exact hpoly _

private lemma orbit {L : ℕ} (ss : List ℕ)
    (initial : (10^8 % L) ∈ ss)
    (step : (ss.all (fun v => decide (v^2%L ∈ ss))) = true)
    (a : ℕ) : 10^(8*2^a) % L ∈ ss := by
  induction a with
  | zero => simpa using initial
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, pow_mul, Nat.pow_mod]
    exact of_decide_eq_true ((List.all_eq_true.mp step) _ ih)



private def hit (B : List ℤ) (L z d : ℕ) (a b c : ℤ) : Bool :=
  decide ((a*((z:ℤ)^d)^2+b*(z:ℤ)^d+c) % L ∈ B)

private lemma nohit {L : ℕ} {B : List ℤ}
    (bad : ∀ r ∈ B, jacobiSym r L = -1)
    (z d : ℕ) (a b c : ℤ)
    (test : jacobiSym (a*((z:ℤ)^d)^2+b*(z:ℤ)^d+c) L ≠ -1) :
    hit B L (z%L) d a b c = false := by
  unfold hit
  apply decide_eq_false
  intro ok
  have hv : (z:ℤ) ≡ ((z%L:ℕ):ℤ) [ZMOD (L:ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_mod z L).symm
  have hc : (a*((z:ℤ)^d)^2+b*(z:ℤ)^d+c) ≡
      (a*(((z%L:ℕ):ℤ)^d)^2+b*((z%L:ℕ):ℤ)^d+c) [ZMOD (L:ℤ)] :=
    (((Int.ModEq.refl a).mul ((hv.pow d).pow 2)).add
      ((Int.ModEq.refl b).mul (hv.pow d))).add (Int.ModEq.refl c)
  apply test
  rw [mod_left' hc,mod_left]
  exact bad _ ok

private lemma nohitLin {L z d : ℕ} {B : List ℤ} {u v : ℤ}
    (bad : ∀ r ∈ B, jacobiSym r L = -1)
    (test : jacobiSym (u+v*(z:ℤ)^d) L ≠ -1) :
    hit B L (z%L) d 0 v u = false := by
  apply nohit bad
  rwa [zero_mul,zero_add,add_comm]

private lemma nohitCub {L z d : ℕ} {B : List ℤ} {u v : ℤ}
    (bad : ∀ r ∈ B, jacobiSym r L = -1)
    (test : jacobiSym (40*((z:ℤ)^d)^2+u*(z:ℤ)^d-40*v) L ≠ -1) :
    hit B L (z%L) d 40 u (-(40*v)) = false := by
  exact nohit bad _ _ _ _ _ test

private def states3121 : List ℕ := [39, 1521, 780, 2926, 573, 624, 2372, 2342, 1367, 2331, 3021, 637]
private def bad3121 : List ℤ := [11, 89, 161, 273, 348, 473, 840, 1424, 1519, 1584, 1808, 2203, 2282, 2570, 2692, 2695, 2766, 2882, 2922, 3032, 3050, 3074, 3090, 3092]
set_option maxHeartbeats 1200000 in
private lemma neg3121 : ∀ r ∈ bad3121, jacobiSym r 3121 = -1 := by
  intro r hr
  simp only [bad3121,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private def states3199 : List ℕ := [2459, 571, 2942, 2069, 499, 2678, 2725, 746, 3089, 2503, 1367, 473, 2998, 2013, 2235, 1586, 982, 1425]
private def bad3199 : List ℤ := [53, 384, 424, 440, 548, 597, 615, 667, 1005, 1054, 1094, 1101, 1124, 1133, 1278, 1635, 2027, 2070, 2518, 2568, 2784, 2840, 2875, 2946, 3082, 3127]
set_option maxHeartbeats 1200000 in
private lemma neg3199 : ∀ r ∈ bad3199, jacobiSym r 3199 = -1 := by
  intro r hr
  simp only [bad3199,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private def states3201 : List ℕ := [760, 1420, 2971, 1684]
private def bad3201 : List ℤ := [329, 1783, 1880, 1979, 2047, 2144, 2905, 3070]
set_option maxHeartbeats 1200000 in
private lemma neg3201 : ∀ r ∈ bad3201, jacobiSym r 3201 = -1 := by
  intro r hr
  simp only [bad3201,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private def states3281 : List ℕ := [1682, 902, 3197, 494, 1242]
private def bad3281 : List ℤ := [115, 120, 438, 506, 1067, 2296, 2857, 2925, 3243, 3248]
set_option maxHeartbeats 1200000 in
private lemma neg3281 : ∀ r ∈ bad3281, jacobiSym r 3281 = -1 := by
  intro r hr
  simp only [bad3281,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private def states6401 : List ℕ := [3578, 84, 655, 158, 5761, 6337, 4096, 195, 6020, 4339, 1580, 10, 100, 3599]
private def bad6401 : List ℤ := [106, 126, 163, 513, 801, 1193, 1230, 1467, 1586, 1806, 2289, 2449, 2799, 3004, 3189, 3604, 4597, 4743, 4782, 4817, 4936, 5138, 5173, 5210, 5730, 6277, 6297, 6394]
set_option maxHeartbeats 1200000 in
private lemma neg6401 : ∀ r ∈ bad6401, jacobiSym r 6401 = -1 := by
  intro r hr
  simp only [bad6401,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private lemma pattern410 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%4=1) (hy : y%4=0) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : 4 ∣ z := by rw [hz]; exact dvd_trans (by decide : 4 ∣ (10:ℕ)^8) (pow_dvd_pow _ ht)
  have test7 := linTest s h4 7 9 1 0 41 40 3281 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨0, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no7 := nohitLin neg3281 test7
  have cover : (states3281.all (fun v => hit bad3281 3281 v 7 0 40 41)) = true := by decide +kernel
  have here : z%3281 ∈ states3281 := by rw [hz]; exact orbit states3281 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no7] at hitOne
  contradiction

private lemma pattern430 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%4=3) (hy : y%4=0) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : 4 ∣ z := by rw [hz]; exact dvd_trans (by decide : 4 ∣ (10:ℕ)^8) (pow_dvd_pow _ ht)
  have test7 := linTest s h4 7 9 3 0 41 (-40) 3281 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no7 := nohitLin neg3281 test7
  have cover : (states3281.all (fun v => hit bad3281 3281 v 7 0 (-40) 41)) = true := by decide +kernel
  have here : z%3281 ∈ states3281 := by rw [hz]; exact orbit states3281 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no7] at hitOne
  contradiction

private lemma pattern411 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%4=1) (hy : y%4=1) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : 4 ∣ z := by rw [hz]; exact dvd_trans (by decide : 4 ∣ (10:ℕ)^8) (pow_dvd_pow _ ht)
  have test1 := linTest s h4 1 63 1 1 1 (-80) 6401 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-80*w, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no1 := nohitLin neg6401 test1
  have test3 := linTest s h4 3 21 1 1 1 80 6401 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨0, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no3 := nohitLin neg6401 test3
  have test9 := linTest s h4 9 7 1 1 1 (-80) 6401 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-80*w, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no9 := nohitLin neg6401 test9
  have cover : (states6401.all (fun v => hit bad6401 6401 v 1 0 (-80) 1 ||
      hit bad6401 6401 v 3 0 80 1 ||
      hit bad6401 6401 v 9 0 (-80) 1)) = true := by decide +kernel
  have here : z%6401 ∈ states6401 := by rw [hz]; exact orbit states6401 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no1,no3,no9] at hitOne
  contradiction

private lemma pattern433 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%4=3) (hy : y%4=3) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : 4 ∣ z := by rw [hz]; exact dvd_trans (by decide : 4 ∣ (10:ℕ)^8) (pow_dvd_pow _ ht)
  have test1 := linTest s h4 1 63 3 3 1 80 6401 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨0, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no1 := nohitLin neg6401 test1
  have test3 := linTest s h4 3 21 3 3 1 (-80) 6401 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-80*w, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no3 := nohitLin neg6401 test3
  have test9 := linTest s h4 9 7 3 3 1 80 6401 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨0, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no9 := nohitLin neg6401 test9
  have cover : (states6401.all (fun v => hit bad6401 6401 v 1 0 80 1 ||
      hit bad6401 6401 v 3 0 (-80) 1 ||
      hit bad6401 6401 v 9 0 80 1)) = true := by decide +kernel
  have here : z%6401 ∈ states6401 := by rw [hz]; exact orbit states6401 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no1,no3,no9] at hitOne
  contradiction

private lemma pattern412 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%4=1) (hy : y%4=2) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : 4 ∣ z := by rw [hz]; exact dvd_trans (by decide : 4 ∣ (10:ℕ)^8) (pow_dvd_pow _ ht)
  have test1 := linTest s h4 1 63 1 2 (-39) (-40) 3121 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w - 40, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no1 := nohitLin neg3121 test1
  have test7 := linTest s h4 7 9 1 2 (-39) 40 3121 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no7 := nohitLin neg3121 test7
  have test21 := linTest s h4 21 3 1 2 (-39) (-40) 3121 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w - 40, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no21 := nohitLin neg3121 test21
  have cover : (states3121.all (fun v => hit bad3121 3121 v 1 0 (-40) (-39) ||
      hit bad3121 3121 v 7 0 40 (-39) ||
      hit bad3121 3121 v 21 0 (-40) (-39))) = true := by decide +kernel
  have here : z%3121 ∈ states3121 := by rw [hz]; exact orbit states3121 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no1,no7,no21] at hitOne
  contradiction

private lemma pattern432 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%4=3) (hy : y%4=2) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : 4 ∣ z := by rw [hz]; exact dvd_trans (by decide : 4 ∣ (10:ℕ)^8) (pow_dvd_pow _ ht)
  have test1 := linTest s h4 1 63 3 2 (-39) 40 3121 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no1 := nohitLin neg3121 test1
  have test7 := linTest s h4 7 9 3 2 (-39) (-40) 3121 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w - 40, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no7 := nohitLin neg3121 test7
  have test63 := linTest s h4 63 1 3 2 (-39) (-40) 3121 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w - 40, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have no63 := nohitLin neg3121 test63
  have cover : (states3121.all (fun v => hit bad3121 3121 v 1 0 40 (-39) ||
      hit bad3121 3121 v 7 0 (-40) (-39) ||
      hit bad3121 3121 v 63 0 (-40) (-39))) = true := by decide +kernel
  have here : z%3121 ∈ states3121 := by rw [hz]; exact orbit states3121 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no1,no7,no63] at hitOne
  contradiction

private lemma pattern813 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%8=1) (hy : y%8=3) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have test1 := cubTest s hz ht 1 63 1 3 (-1) 1 3201 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w^3 - 40*w, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no1 := nohitCub neg3201 test1
  have test3 := cubTest s hz ht 3 21 1 3 (-1) 1 3201 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w^3 - 40*w, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no3 := nohitCub neg3201 test3
  have cover : (states3201.all (fun v => hit bad3201 3201 v 1 40 (-1) (-(40*1)) ||
      hit bad3201 3201 v 3 40 (-1) (-(40*1)))) = true := by decide +kernel
  have here : z%3201 ∈ states3201 := by rw [hz]; exact orbit states3201 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no1,no3] at hitOne
  contradiction

private lemma pattern817 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%8=1) (hy : y%8=7) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have test1 := cubTest s hz ht 1 63 1 7 1 (-1) 3199 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w^3, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no1 := nohitCub neg3199 test1
  have test7 := cubTest s hz ht 7 9 1 7 1 (-1) 3199 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w^3, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no7 := nohitCub neg3199 test7
  have test63 := cubTest s hz ht 63 1 1 7 1 (-1) 3199 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w^3, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no63 := nohitCub neg3199 test63
  have cover : (states3199.all (fun v => hit bad3199 3199 v 1 40 1 (-(40*(-1))) ||
      hit bad3199 3199 v 7 40 1 (-(40*(-1))) ||
      hit bad3199 3199 v 63 40 1 (-(40*(-1))))) = true := by decide +kernel
  have here : z%3199 ∈ states3199 := by rw [hz]; exact orbit states3199 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no1,no7,no63] at hitOne
  contradiction

private lemma pattern853 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%8=5) (hy : y%8=3) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have test3 := cubTest s hz ht 3 21 5 3 1 (-1) 3199 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w^3, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no3 := nohitCub neg3199 test3
  have test7 := cubTest s hz ht 7 9 5 3 (-1) (-1) 3199 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no7 := nohitCub neg3199 test7
  have test63 := cubTest s hz ht 63 1 5 3 (-1) (-1) 3199 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨-40*w, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no63 := nohitCub neg3199 test63
  have cover : (states3199.all (fun v => hit bad3199 3199 v 3 40 1 (-(40*(-1))) ||
      hit bad3199 3199 v 7 40 (-1) (-(40*(-1))) ||
      hit bad3199 3199 v 63 40 (-1) (-(40*(-1))))) = true := by decide +kernel
  have here : z%3199 ∈ states3199 := by rw [hz]; exact orbit states3199 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no3,no7,no63] at hitOne
  contradiction

private lemma pattern857 {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%8=5) (hy : y%8=7) : False := by
  have ht : 8≤8*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have test1 := cubTest s hz ht 1 63 5 7 1 1 3201 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨0, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no1 := nohitCub neg3201 test1
  have test3 := cubTest s hz ht 3 21 5 7 1 1 3201 rfl hx hy
    (by intro w; rw [Int.modEq_iff_dvd]; refine ⟨0, ?_⟩; simp only [Nat.reduceMul,Nat.reduceMod]; ring)
    (by decide) (by decide) (by decide)
  have no3 := nohitCub neg3201 test3
  have cover : (states3201.all (fun v => hit bad3201 3201 v 1 40 1 (-(40*1)) ||
      hit bad3201 3201 v 3 40 1 (-(40*1)))) = true := by decide +kernel
  have here : z%3201 ∈ states3201 := by rw [hz]; exact orbit states3201 (by decide) (by decide) a
  have hitOne := (List.all_eq_true.mp cover) _ here
  rw [no1,no3] at hitOne
  contradiction


private lemma exceptional {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hx : x%4=1) (hy : y%4=3) : False := by
  rcases show x%8=1 ∨ x%8=5 by omega with i|i <;>
    rcases show y%8=3 ∨ y%8=7 by omega with j|j
  · exact pattern813 s hz i j
  · exact pattern817 s hz i j
  · exact pattern853 s hz i j
  · exact pattern857 s hz i j

private lemma evenFirst {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) : x%2=0 := by
  by_contra ne
  rcases show x%4=1 ∨ x%4=3 by omega with i|i <;>
    rcases show y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 by omega with j|j|j|j
  · exact pattern410 s hz i j
  · exact pattern411 s hz i j
  · exact pattern412 s hz i j
  · exact exceptional s hz i j
  · exact pattern430 s hz i j
  · exact exceptional (sparse_symm s) hz j i
  · exact pattern432 s hz i j
  · exact pattern433 s hz i j

private lemma descend {z x y a : ℕ} (s : Sparse z x y)
    (hz : z=10^(8*2^a)) (hxy : x<y) : False := by
  induction y using Nat.strong_induction_on generalizing z x a with
  | h y ih =>
    obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero (evenFirst s hz)
    obtain ⟨l,rfl⟩ := Nat.dvd_of_mod_eq_zero (evenFirst (sparse_symm s) hz)
    have s' : Sparse (z^2) k l := by
      obtain ⟨v,hv⟩ := s
      use v
      push_cast
      rw [← pow_mul,← pow_mul,show 2*(63*k)=63*(2*k) by omega,
        show 2*(63*l)=63*(2*l) by omega]
      exact hv
    have h' : z^2=10^(8*2^(a+1)) := by rw [hz,← pow_mul,pow_succ 2 a,mul_assoc]
    exact ih l (by omega) s' h' (by omega)

/-- At the odd-exponent residue class, repeatedly halve the two offsets
using quadratic and quartic Jacobi reciprocity. -/
lemma odd_impossible {n c u : ℕ}
    (h1 : n%504=1) (h2 : c%504=0) (hc : 1≤c)
    (h : u*(u+1)=10^n*(10^c+1)) : False := by
  obtain ⟨x,hx⟩ : ∃ x, n=1+504*x := ⟨n/504,by omega⟩
  obtain ⟨y,hy⟩ : ∃ y, n+c=1+504*y := ⟨(n+c)/504,by omega⟩
  have hsq : ((2*u+1:ℕ):ℤ)^2 =
      1+4*((10:ℤ)^n+(10:ℤ)^(n+c)) := by
    have h' := congrArg (fun k : ℕ => (k:ℤ)) h
    push_cast at h' ⊢
    rw [pow_add]
    linear_combination 4*h'
  refine descend (z:=10^8) (x:=x) (y:=y) (a:=0) ?_ rfl (by omega)
  refine ⟨((2*u+1:ℕ):ℤ),?_⟩
  rw [hsq,hy,hx]
  change _ = 1+40*(((10:ℤ)^8)^(63*x)+((10:ℤ)^8)^(63*y))
  rw [pow_add,pow_add,← pow_mul,← pow_mul,show 8*(63*x)=504*x by omega,
    show 8*(63*y)=504*y by omega]
  ring

end PronicDescent

/-!
For X = D² and α² + α = X, multiplying by 1 ± 2D + 2α preserves
the absolute norm. Starting from α^h, choose P + Qα with least Q²
among the pairs satisfying the norm and divisibility conditions below.
Comparing both translates gives D Q² ≤ X^h. This permits a direct
integer estimate without approximating the square root.
-/

namespace PronicUnit

private def Frame (D X u T P Q s : ℤ) : Prop :=
  (s = 1 ∨ s = -1) ∧ 2*D ∣ P ∧ 2*D ∣ Q+s ∧
  P^2 - P*Q - X*Q^2 = s*T ∧ T ∣ P+Q*u

private theorem start {D X u : ℤ} {h : ℕ} (dx : 2*D ∣ X) (hu : X ∣ u)
    (hh : 1 ≤ h) (eq : X^h ∣ u*(u+1)-X) :
    ∃ P Q s, Frame D X u (X^h) P Q s := by
  induction h, hh using Nat.le_induction with
  | base =>
    refine ⟨0,1,-1,Or.inr rfl,dvd_zero _,by simp,by ring,?_⟩
    simpa using hu
  | succ k _ ih =>
    have sub : X^k ∣ u*(u+1)-X := (pow_dvd_pow X (Nat.le_succ k)).trans eq
    obtain ⟨P,Q,s,hs,hp,hq,norm,v⟩ := ih sub
    refine ⟨X*Q,P-Q,-s,?_,dvd_mul_of_dvd_left dx Q,?_,?_,?_⟩
    · omega
    · rw [show P-Q + -s = P-(Q+s) by ring]
      exact dvd_sub hp hq
    · rw [pow_succ]
      linear_combination -X * norm
    · rw [show X*Q+(P-Q)*u = (P+Q*u)*u - Q*(u*(u+1)-X) by ring]
      apply dvd_sub
      · rw [pow_succ]
        exact mul_dvd_mul v hu
      · exact dvd_mul_of_dvd_right eq Q

private theorem translate {D X u T P Q s t : ℤ}
    (dx : 2*D ∣ X) (eq : T ∣ u*(u+1)-X)
    (old : Frame D X u T P Q s) (ht : t^2 = 4*X) (dt : 2*D ∣ t) :
    Frame D X u T ((t+1)*P+2*X*Q) (2*P-Q+t*Q) (-s) := by
  obtain ⟨hs,hp,hq,norm,v⟩ := old
  refine ⟨by omega,?_,?_,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dx _) _)
  · rw [show 2*P-Q+t*Q + -s = 2*P+t*Q-(Q+s) by ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_left dt _)) hq
  · linear_combination (P^2-P*Q-X*Q^2) * ht - norm
  · rw [show (t+1)*P+2*X*Q + (2*P-Q+t*Q)*u =
        (t+1+2*u)*(P+Q*u)-2*Q*(u*(u+1)-X) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_right eq _)

private theorem reduced {D K X u T : ℤ} (hd : 10 ≤ D) (hx : X = D^2)
    (dk : 2*K ∣ 2*D) (dx : 2*K ∣ X) (eq : T ∣ u*(u+1)-X) (posT : 0 ≤ T)
    (ex : ∃ P Q s, Frame K X u T P Q s) :
    ∃ P Q s, Frame K X u T P Q s ∧ D*Q^2 ≤ T := by
  classical
  let ok (n : ℕ) := ∃ P Q s, Frame K X u T P Q s ∧ (Q^2).toNat = n
  have someOk : ∃ n, ok n := by
    obtain ⟨P,Q,s,H⟩ := ex
    exact ⟨_,P,Q,s,H,rfl⟩
  obtain ⟨P,Q,s,H,fnd⟩ := Nat.find_spec someOk
  have least (t : ℤ) (ht : t^2 = 4*X) (dt : 2*K ∣ t) :
      Q^2 ≤ (2*P-Q+t*Q)^2 := by
    have lower := Nat.find_min' someOk
      (show ok ((2*P-Q+t*Q)^2).toNat from ⟨_,_,_,translate dx eq H ht dt,rfl⟩)
    have := sq_nonneg Q
    have := sq_nonneg (2*P-Q+t*Q)
    omega
  refine ⟨P,Q,s,H,?_⟩
  have left := sub_nonneg.mpr (least (2*D) (by rw [hx]; ring) dk)
  have right := sub_nonneg.mpr (least (-(2*D)) (by rw [hx]; ring) (dvd_neg.mpr dk))
  have bound := mul_nonneg left right
  obtain ⟨hs,_,_,norm,_⟩ := H
  have identity :
      ((2*P-Q+2*D*Q)^2-Q^2)*((2*P-Q+ -(2*D)*Q)^2-Q^2)
        = 16*(T^2 - (D*Q^2)^2) := by
    rw [hx] at norm
    have sq : s^2=1 := by rcases hs with h|h <;> rw [h] <;> norm_num
    linear_combination 16*(P^2-P*Q-D^2*Q^2+s*T)*norm + 16*T^2*sq
  rw [identity] at bound
  have pos : 0 ≤ D*Q^2 := mul_nonneg (by omega) (sq_nonneg _)
  nlinarith only [bound,pos,posT]

private theorem size {D X R T u ℓ Q s : ℤ} (hd : 10 ≤ D) (hdx : D ≤ X)
    (hr : 10 ≤ R) (ht : X ≤ T) (eq : u*(u+1) = X + R * T)
    (hs : s ≤ 1) (rel : ℓ*(ℓ*T-Q*(2*u+1)) = s-R*Q^2) (red : D*Q^2 ≤ T) :
    D*ℓ^2 ≤ 4*R := by
  have tp : 0 < T := by omega
  have dp : 0 < D := by omega
  have rp : 0 < R := by omega
  have xp : 0 < X := by omega
  have identity : ℓ^2*T^2 + (ℓ*T-Q*(2*u+1))^2 = (1+4*X+2*R*T)*Q^2+2*s*T := by
    linear_combination 2*T*rel + 4*Q^2*eq
  have coef : 1 + 4*X + 2*R*T + 2*D ≤ 4*R*T := by nlinarith only [hd,hdx,ht,hr,tp]
  apply le_of_mul_le_mul_right _ (show 0 < T^2 by positivity)
  have first := mul_le_mul_of_nonneg_left red (show 0 ≤ 1+4*X+2*R*T by positivity)
  have second := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*D*T by positivity)
  have third := mul_le_mul_of_nonneg_right coef tp.le
  have rest := mul_nonneg dp.le (sq_nonneg (ℓ*T-Q*(2*u+1)))
  linear_combination D*identity + first + second + third + rest

private theorem balanceFrame {D K X R u : ℤ} {h : ℕ} (hd : 10 ≤ D)
    (hx : X = D^2) (dk : 2*K ∣ 2*D) (dx : 2*K ∣ X) (hr : 10 ≤ R) (hh : 1 ≤ h)
    (eq : u*(u+1) = X + R * X^h) (ex : ∃ P Q s, Frame K X u (X^h) P Q s) :
    ∃ ℓ Q s : ℤ, (s = 1 ∨ s = -1) ∧ (2*K ∣ Q+s) ∧
      ℓ*(ℓ*X^h - Q*(2*u+1)) = s - R*Q^2 ∧ D*ℓ^2 ≤ 4*R := by
  have hdx : D ≤ X := by nlinarith only [hx,hd]
  have ht : X ≤ X^h := by
    simpa using pow_le_pow_right₀ (show 1 ≤ X by omega) hh
  have tp : 0 < X^h := by omega
  have he : X^h ∣ u*(u+1)-X := by rw [eq, add_sub_cancel_left]; exact dvd_mul_left _ _
  obtain ⟨P,Q,s,⟨sg,_,sq,norm,⟨ℓ,dv⟩⟩,red⟩ :=
    reduced hd hx dk dx he tp.le ex
  have move : (P+Q*u)*(P-Q*(u+1)) = X^h*(s-R*Q^2) := by
    linear_combination norm - Q^2*eq
  have rel : P-Q*(u+1) = ℓ*X^h-Q*(2*u+1) := by linear_combination dv
  rw [dv, rel] at move
  have final : ℓ*(ℓ*X^h-Q*(2*u+1)) = s-R*Q^2 := by
    apply mul_left_cancel₀ tp.ne'
    linear_combination move
  exact ⟨ℓ,Q,s,sg,sq,final,size hd hdx hr ht eq (by omega) final red⟩

/-- A balanced norm representation leads to a small integer quotient. -/
theorem balance {D X R u : ℤ} {h : ℕ} (hd : 10 ≤ D) (hde : 2 ∣ D)
    (hx : X = D^2) (hr : 10 ≤ R) (hh : 1 ≤ h)
    (hu : X ∣ u) (eq : u*(u+1) = X + R * X^h) :
    ∃ ℓ Q s : ℤ, (s = 1 ∨ s = -1) ∧ (2*D ∣ Q+s) ∧
      ℓ*(ℓ*X^h - Q*(2*u+1)) = s - R*Q^2 ∧ D*ℓ^2 ≤ 4*R := by
  have dx : 2*D ∣ X := by rw [hx,pow_two]; exact mul_dvd_mul hde (dvd_refl D)
  have he : X^h ∣ u*(u+1)-X := by rw [eq, add_sub_cancel_left]; exact dvd_mul_left _ _
  exact balanceFrame hd hx (dvd_refl _) dx hr hh eq (start dx hu hh he)

/-- For the mixed split at 100, β = −274596 + 30629α has norm −100^5.
Its conjugate is coprime to 10 at u ≡ 4 mod 10. -/
private theorem beta {u : ℤ} (hu : u%10 = 4) (he : 100^5 ∣ u*(u+1)-100) :
    100^5 ∣ -274596+30629*u := by
  obtain ⟨w,hw⟩ : (10 : ℤ) ∣ (-274596-30629*(u+1))+1 := by omega
  have hc : IsCoprime (10 : ℤ) (-274596-30629*(u+1)) :=
    ⟨w,-1,by linear_combination -hw⟩
  have hc' : IsCoprime ((100:ℤ)^5) (-274596-30629*(u+1)) := by
    rw [show (100:ℤ)^5=10^10 by norm_num]
    exact hc.pow_left
  apply hc'.dvd_of_dvd_mul_left
  rw [show (-274596-30629*(u+1))*(-274596+30629*u)
      = -(100^5)-30629^2*(u*(u+1)-100) by ring]
  exact dvd_sub (dvd_neg.mpr (dvd_refl _)) (dvd_mul_of_dvd_right he _)

private theorem mixedFrame {u : ℤ} {k : ℕ} (hu : u%10 = 4) (hk : 1 ≤ k)
    (eq : 100^(5*k) ∣ u*(u+1)-100) :
    ∃ P Q s, Frame 1 100 u (100^(5*k)) P Q s := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [mul_one] at eq ⊢
    exact ⟨-274596,30629,-1,Or.inr rfl,by decide,by decide,by norm_num,beta hu eq⟩
  | succ k _ ih =>
    have step : 100^5 ∣ u*(u+1)-100 := (pow_dvd_pow _ (by omega : 5 ≤ 5*(k+1))).trans eq
    obtain ⟨P,Q,s,sg,hp,hq,norm,v⟩ :=
      ih ((pow_dvd_pow _ (by omega : 5*k ≤ 5*(k+1))).trans eq)
    refine ⟨-274596*P+3062900*Q,30629*P-305225*Q,-s,by omega,by omega,by omega,?_,?_⟩
    · rw [Nat.mul_succ, pow_add]
      linear_combination -(100^5)*norm
    · rw [show -274596*P+3062900*Q+(30629*P-305225*Q)*u =
        (P+Q*u)*(-274596+30629*u)-30629*Q*(u*(u+1)-100) by ring]
      apply dvd_sub
      · rw [Nat.mul_succ, pow_add]
        exact mul_dvd_mul v (beta hu step)
      · exact dvd_mul_of_dvd_right eq _

private theorem mixedTen {k : ℕ} {u : ℤ} (hk : 1 ≤ k) (hu : u%10=4)
    (he : u*(u+1) = 100 + 10*100^(5*k)) : False := by
  have he' : 100^(5*k) ∣ u*(u+1) - 100 := by
    rw [he,add_sub_cancel_left]
    exact dvd_mul_left _ _
  obtain ⟨ℓ,Q,s,sg,_,rel,bd⟩ :=
    balanceFrame (D:=10) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) he (mixedFrame hu hk he')
  have small : -2 ≤ ℓ ∧ ℓ ≤ 2 := by
    constructor <;> by_contra! h <;> nlinarith only [bd,h]
  have hℓ : ℓ = 1 ∨ ℓ = -1 := by
    by_contra bad
    have : ℓ = 0 ∨ ℓ = 2 ∨ ℓ = -2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  let z := u - 10*(ℓ*Q)
  have hz : z%10 = 4 := by unfold z; omega
  have id : z*(z+1)=100+10*s := by
    unfold z
    rcases hℓ with rfl|rfl <;> linear_combination he + 10*rel
  rcases sg with rfl|rfl
  · have h : (z-10)*(z+11)=0 := by linear_combination id
    rcases mul_eq_zero.mp h with h|h <;> omega
  · have h : (z-9)*(z+10)=0 := by linear_combination id
    rcases mul_eq_zero.mp h with h|h <;> omega

theorem two {c u : ℕ} (hodd : (2+c)%2=1) (he : u*(u+1)=10^2*(10^c+1))
    (hmix : (2^2∣u ∧ 5^2∣u+1) ∨ (2^2∣u+1 ∧ 5^2∣u)) : False := by
  have bound := PronicSieve.two_bound hodd he
  let k := (2+c)/10
  have hk : 1 ≤ k := by unfold k; omega
  have hw : 2+c = 1+2*(5*k) := by unfold k; omega
  have e : (u:ℤ)*(u+1) = 100 + 10*100^(5*k) := by
    have he' : (u:ℤ)*(u+1) = 10^2*(10^c+1) := by exact_mod_cast he
    rw [he',mul_add,← pow_add,hw,pow_add,pow_mul]
    ring
  norm_num at hmix
  rcases hmix with h|h
  · exact mixedTen hk (by omega) e
  · exact mixedTen (u:=-(u:ℤ)-1) hk (by omega) (by linear_combination e)

end PronicUnit

namespace PronicEnd

private lemma small_multiple {d z : ℤ} (h : d ∣ z) (lo : -d < z) (hi : z < d) : z = 0 := by
  obtain ⟨v,rfl⟩ := h
  rcases lt_trichotomy v 0 with h|h|h
  · have hv : v ≤ -1 := by omega
    have hd : 0 ≤ d := by omega
    nlinarith
  · simp [h]
  · have hv : 1 ≤ v := by omega
    have hd : 0 ≤ d := by omega
    nlinarith

private lemma ell_cong {D S u R Q L s : ℤ}
    (hs : s = 1 ∨ s = -1) (hu : 2*D ∣ u) (hS : 2*D ∣ S)
    (hQ : 2*D ∣ Q+s) (eq : L*(L*S - Q*(2*u+1)) = s - R*Q^2) :
    2*D ∣ L-1+s*R := by
  obtain ⟨b,hb⟩ := hu
  obtain ⟨a,ha⟩ := hS
  obtain ⟨c,hc⟩ := hQ
  have h : s^2=1 := by rcases hs with h|h <;> norm_num [h]
  refine ⟨s*(c*L + 2*b*Q*L - a*L^2 - R*c*(Q-s)), ?_⟩
  linear_combination s*eq - s*L^2*ha + 2*s*Q*L*hb + (s*L-s*R*(Q-s))*hc +
    (1-L-s*R)*h

private lemma last_gap {D R t z s : ℤ} (hd : 10 ≤ D)
    (hR : 2*D ≤ R) (ht : 10 ≤ t) (h : t*R=D^2)
    (hs : s=1 ∨ s= -1) (eq : R*z^2+z=t+s) : False := by
  have ht' : 2*t ≤ D := by nlinarith
  have hz : 0 < R*z^2+z ∧ R*z^2+z < R-1 := by omega
  rcases lt_trichotomy z 0 with h|h|h
  · have z1 : 1 ≤ -z := by omega
    have z2 : -z ≤ z^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left z2 (show 0 ≤ R by omega),
      mul_nonneg (show 0 ≤ R-1 by omega) (show 0 ≤ -z-1 by omega)]
  · rw [h] at hz
    norm_num at hz
  · have z1 : 1 ≤ z := by omega
    have z2 : 1 ≤ z^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left z2 (show 0 ≤ R by omega)]

private lemma bounds {D R t L : ℤ} (hd : 10 ≤ D) (ht : 10 ≤ t) (hr : 10 ≤ R)
    (hx : t*R=D^2) (h : D*L^2 ≤ 4*R) : -D < L ∧ L < D := by
  have k : 10*R ≤ D^2 := by nlinarith
  have L2 : L^2 < D^2 := by nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg L)]
  constructor <;> nlinarith

/-- The balanced remainder is tiny and is determined modulo 2D.
On the small side this is already impossible. On the large side it
must equal one, which leads to a second pronic equation in a gap. -/
lemma obstruction {D R t S u L Q s : ℤ}
    (hd : 10 ≤ D) (ht : 10 ≤ t) (hr : 10 ≤ R)
    (hx : t*R=D^2) (sides : R ≤ D ∨ 2*D ∣ R)
    (hu : D^2 ∣ u) (h2 : 2*D ∣ D^2) (hS : D^2 ∣ S)
    (eq : u*(u+1) = D^2 + R*S)
    (hs : s=1 ∨ s= -1) (hQ : 2*D ∣ Q+s)
    (norm : L*(L*S - Q*(2*u+1)) = s - R*Q^2) (hl : D*L^2 ≤ 4*R) : False := by
  have h := ell_cong hs (h2.trans hu) (h2.trans hS) hQ norm
  rcases sides with sm|lg
  · have l2 : L^2 ≤ 4 := by nlinarith
    have ll : -2 ≤ L ∧ L ≤ 2 := by constructor <;> nlinarith
    rcases hs with rfl|rfl <;> simp only [one_mul,neg_mul] at h <;>
      have := small_multiple h (by omega) (by omega) <;> omega
  have br := bounds hd ht hr hx hl
  have le : 2*D ≤ R := Int.le_of_dvd (by omega) lg
  have div : 2*D ∣ L-1 := (dvd_add_left (dvd_mul_of_dvd_right lg s)).mp h
  have h1 : L = 1 := by have := small_multiple div (by omega) (by omega); omega
  subst L
  have ru : R ∣ u := dvd_trans (hx ▸ dvd_mul_left R t : R ∣ D^2) hu
  obtain ⟨y,hy⟩ := ru
  apply last_gap (z:=y-Q) hd le ht hx hs
  apply mul_left_cancel₀ (show R ≠ 0 by omega)
  rw [hy] at eq norm
  linear_combination eq + R*norm - hx


private lemma pow_ten_ge {m : ℕ} (hm : 1 ≤ m) : (10:ℤ) ≤ 10^m := by
  simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 10 by norm_num) hm

/-- Write n + c = nh + r. Balancing the norm at X = 10^n excludes
each nonzero remainder, in either orientation of the two factors. -/
private lemma pronic {m r h : ℕ} {u : ℤ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hr' : r < 2*m) (hh : 1 ≤ h)
    (hu : (10:ℤ)^(2*m) ∣ u)
    (he : u*(u+1) = 10^(2*m) + 10^r * (10^(2*m))^h) : False := by
  let D : ℤ := 10^m
  let R : ℤ := 10^r
  let t : ℤ := 10^(2*m-r)
  have hd : 10 ≤ D := pow_ten_ge hm
  have hde : 2 ∣ D := dvd_pow (by norm_num : (2:ℤ) ∣ 10) (by omega : m ≠ 0)
  have hx : (10:ℤ)^(2*m)=D^2 := by rw [mul_comm, pow_mul]
  have ht : 10 ≤ t := pow_ten_ge (by omega)
  have hR : 10 ≤ R := pow_ten_ge hr
  have htR : t*R = D^2 := by
    unfold t R
    rw [← pow_add, Nat.sub_add_cancel hr'.le, hx]
  have sides : R ≤ D ∨ 2*D ∣ R := by
    rcases le_or_gt r m with l|l
    · exact .inl (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 10) l)
    · right
      refine dvd_trans ?_ (pow_dvd_pow (10:ℤ) (show m+1 ≤ r by omega))
      rw [pow_succ, mul_comm ((10:ℤ)^m)]
      exact mul_dvd_mul (by norm_num : (2:ℤ) ∣ 10) (dvd_refl D)
  obtain ⟨L,Q,s,hs,hq,hn,hl⟩ := PronicUnit.balance hd hde hx hR hh hu he
  have h2 : 2*D ∣ D^2 := by rw [pow_two]; exact mul_dvd_mul hde (dvd_refl D)
  rw [hx] at hu he hn
  exact obstruction hd ht hR htR sides hu h2 (dvd_pow_self _ (by omega : h ≠ 0)) he hs hq hn hl

lemma pure_impossible {n c u : ℕ} (hn : 1 ≤ n) (hn2 : n%2=0)
    (hc : (n+c)%2=1) (h : u*(u+1) = 10^n * (10^c+1))
    (hu : 10^n ∣ u ∨ 10^n ∣ u+1) : False := by
  obtain ⟨v,hv,he⟩ : ∃ v : ℤ, (10:ℤ)^n ∣ v ∧ v*(v+1) = 10^n*(10^c+1) := by
    have hi : (u:ℤ)*(u+1) = 10^n*(10^c+1) := by exact_mod_cast h
    rcases hu with h|h
    · exact ⟨u,by exact_mod_cast h,hi⟩
    · refine ⟨-((u:ℤ)+1), dvd_neg.mpr (by exact_mod_cast h), ?_⟩
      linear_combination hi
  have ha := Nat.mod_add_div (n+c) n
  have hr : 1 ≤ (n+c)%n := by
    by_contra! h0
    have h1 : n*((n+c)/n) = n+c := by omega
    rw [← h1,Nat.mul_mod,hn2] at hc
    simp at hc
  have hr' := Nat.mod_lt (n+c) (show 0 < n by omega)
  have hh : 1 ≤ (n+c)/n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm : n = 2*(n/2) := by omega
  apply pronic (u:=v) (m:=n/2) (by omega) hr (by omega) hh
  · rwa [← hm]
  · rw [← hm, ← pow_mul, ← pow_add, ha, pow_add, he]
    ring

end PronicEnd

private lemma mixed_two {c d e : ℕ} (hodd : (2+c)%2=1) (hde : d*e=10^c+1)
    (h : 2^2*d+1=5^2*e ∨ 2^2*d=5^2*e+1) : False := by
  have he : (2^2*d)*(5^2*e) = 10^2*(10^c+1) := by
    rw [← hde, mul_mul_mul_comm, ← mul_pow]
    rfl
  rcases h with h|h
  · apply PronicUnit.two (u:=2^2*d) hodd (by rwa [h])
    exact .inl ⟨dvd_mul_right _ _, by rw [h]; exact dvd_mul_right _ _⟩
  · apply PronicUnit.two (u:=5^2*e) hodd (by rwa [← h, mul_comm])
    exact .inr ⟨by rw [← h]; exact dvd_mul_right _ _, dvd_mul_right _ _⟩

theorem OMA.solution : OMA.R_mo_461569_R2_H1_R1.H2 := by
  intro n c u hn hc h
  have hnc := UnitsFive.lower_exponent hc h
  by_cases even : (n+c)%2=0
  · exact OMA.R_mo_461569_R2.H1W5Eq.even_gap_le_dioph_eq hn hc even (by omega) h
  exfalso
  have odd : (n+c)%2=1 := by omega
  by_cases ho : n%2=1
  · obtain ⟨h1,h2⟩ := PronicSieve.anchor ho (by omega) h
    exact PronicDescent.odd_impossible h1 h2 hc h
  have hn2 : n%2=0 := by omega
  rcases UnitsFive.split h with hu|⟨d,e,hde,hm⟩
  · exact PronicEnd.pure_impossible hn hn2 odd h hu
  by_cases h2 : n=2
  · subst n
    exact mixed_two odd hde hm
  exact PronicSieve.mixed_impossible (by omega) hn2 hc odd hde hm
