import OMAReductions.R_mse_3202090_R1

-- Credit: @kumagi
/-!
For every factorization m-1 = a*b the larger prime must divide one of
the cyclotomic values Φ_d(q^a) with d dividing b. Using φ(d) ≤ φ(b)
yields an obstruction that depends only on the smaller base and the
exponents. The case b=6 implements the cubic strategy proposed by Nimish at
https://math.stackexchange.com/questions/3202090 . The same argument
with b=210 and a small kernel computation excludes n=4, m=1 mod 210.

For n=3, expand about ±1 modulo q⁴. The multiplier in the lifted
identity is positive and congruent to ±3 mod 8. This gives q⁴ ≤ 4p
for q ≥ 9 and a uniform finite test up through m=11. Coprimality
and b=6 cover 12 and 13. See also @MeteHanYilmaz0, desk note
789224, for the idea of cubic expansions and a larger external search.
Only the ranges established below are used here.
-/

namespace OMA.R_mse_3202090_R1_H2_R3
open Finset Polynomial

/-- Remaining cubic candidates. The exponent classes are 2, 4 and 5
modulo 6. The larger base is determined by the smaller base and m. -/
def H1 : Prop :=
  ∀ q m : ℕ, q.Prime → Odd q → 14 ≤ m → Nat.Coprime 3 m → m%6 ≠ 1 →
    let p := Nat.nthRoot 3 (q^m)+1
    p.Prime → Odd p → q < p →
    (9 ≤ q → q^4 ≤ 4*p) →
    (∃ e k : ℤ, (e = 1 ∨ e = -1) ∧
      8*(p : ℤ)-8*e+4*q+3*e*q^2+4*q^3 = (q : ℤ)^4*k) →
    (∀ a b : ℕ, 0 < a → 0 < b → m = a*b+1 →
      p ≤ (q^a+1)^b.totient ∧ q^a*m < (a*q^a+1)*(3*b.totient)) →
    p^3 < q^m + p*q^(m/2) → p ∣ q^m+(p-q) →
    ¬ p^3 ≡ p-q [MOD q^(m/2)]

/-- Higher exponents after the simultaneous divisor tests. -/
def H2 : Prop :=
  ∀ q n m : ℕ, q.Prime → Odd q → 4 ≤ n → n < m → n.Coprime m →
    (n = 4 → m%210 ≠ 1) →
    let p := Nat.nthRoot n (q^m)+1
    p.Prime → Odd p → q < p →
    (¬ p^2 ∣ q^(p-1)-1) → (¬ q^2 ∣ p^(q-1)-1) →
    (¬ p ∣ m-1) → (¬ q ∣ n-1) →
    (∀ a b : ℕ, 0 < a → 0 < b → m = a*b+1 →
      p ≤ (q^a+1)^b.totient ∧ q^a*m < (a*q^a+1)*(n*b.totient)) →
    p^n < q^m + p^(n/2)*q^(m/2) → p^(n/2) ∣ q^m+(p-q) →
    ¬ p^n ≡ p-q [MOD q^(m/2)]

theorem prime_cap {p x b : ℕ} (hp : p.Prime) (hx : 1 < x) (hb : 0 < b)
    (dvd : (p : ℤ) ∣ (x : ℤ)^b - 1) :
    p ≤ (x+1)^b.totient := by
  have prod : (p : ℤ) ∣ ∏ i ∈ b.divisors, eval (x : ℤ) (cyclotomic i ℤ) := by
    rw [← eval_prod,prod_cyclotomic_eq_X_pow_sub_one hb]
    simpa using dvd
  obtain ⟨d,hd,div⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff _).mp prod
  have mono := Nat.le_of_dvd (Nat.totient_pos.mpr hb)
    (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  have xr : 1 < (x : ℝ) := by exact_mod_cast hx
  have ev : eval (x : ℝ) (cyclotomic d ℝ) =
      ((eval (x : ℤ) (cyclotomic d ℤ) : ℤ) : ℝ) := by
    simpa using cyclotomic.eval_apply (x : ℤ) d (algebraMap ℤ ℝ)
  have v := sub_one_pow_totient_le_cyclotomic_eval xr d
  rw [ev] at v
  have pos := lt_of_lt_of_le (pow_pos (sub_pos.mpr xr) d.totient) v
  have pos' : 0 < eval (x : ℤ) (cyclotomic d ℤ) := by exact_mod_cast pos
  have upper := cyclotomic_eval_le_add_one_pow_totient xr d
  rw [ev] at upper
  have le : eval (x : ℤ) (cyclotomic d ℤ) ≤ ((x : ℤ)+1)^d.totient := by
    exact_mod_cast upper
  have pd : p ≤ (x+1)^d.totient := by exact_mod_cast (Int.le_of_dvd pos' div).trans le
  exact pd.trans (Nat.pow_le_pow_right (by omega) mono)

/-- If q^m < (q^a+1)^L, the excess exponent must fit in the
multiplicative error, uniformly even when L > q^a. -/
theorem excess {q m a L : ℕ} (hq : 3 ≤ q) (hL : 0 < L)
    (lt : q^m < (q^a+1)^L) :
    q^a * m < (a*q^a+1)*L := by
  by_cases small : m ≤ a*L
  · have := Nat.mul_le_mul_left (q^a) small
    nlinarith
  let t := m-a*L
  have ht : 0 < t := by unfold t; omega
  have qt : q^t * (q^a)^L < (q^a+1)^L := by
    rw [← pow_mul,← pow_add,show t+a*L=m by unfold t; omega]
    exact lt
  let x := q^a
  have xp : 0 < x := by unfold x; positivity
  have xr : 0 < (x : ℝ) := by exact_mod_cast xp
  have qr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have ratio : (q : ℝ)^t < (1/(x : ℝ)+1)^L := by
    have e : 1/(x : ℝ)+1 = (x+1 : ℝ)/x := by field_simp; ring
    rw [e,div_pow,lt_div_iff₀ (pow_pos xr L)]
    change q^t*x^L < (x+1)^L at qt
    exact_mod_cast qt
  have low : x*t < L := by
    by_contra! ge
    have r : (L : ℝ) * (1 / (x : ℝ)) ≤ t := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ xr,mul_comm]
      exact_mod_cast ge
    have h := calc
      (1/(x : ℝ)+1)^L ≤ (Real.exp (1/(x : ℝ)))^L :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp ((L : ℝ)*(1/(x : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr r
      _ = (Real.exp 1)^t := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ (q : ℝ)^t := pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith [Real.exp_one_lt_d9]) _
    exact ratio.not_ge h
  have eq : m = t+a*L := by unfold t; omega
  rw [eq]
  change x*(t+a*L) < (a*x+1)*L
  nlinarith

theorem power_gap {x y d : ℕ} (xy : y < x) (hd : 1 < d) :
    y^d+x ≤ x^d := by
  have a : 1 ≤ d-1 := by omega
  have b := Nat.pow_le_pow_left xy.le (d-1)
  have c := Nat.pow_le_pow_right (show 0 < x by omega) a
  rw [pow_one] at c
  have l := Nat.mul_le_mul_right (x^(d-1)) (show y+1 ≤ x from xy)
  have s := Nat.mul_le_mul_left y b
  have e : ∀ z : ℕ, z^d = z*z^(d-1) := by
    intro z
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ d),pow_succ,mul_comm]
  rw [e x,e y]
  rw [add_mul,one_mul] at l
  omega

theorem exp_coprime {p q n m : ℕ} (qp : q < p) (qpos : 0 < q)
    (hn : 1 < n) (_hm : 1 < m) (eq : p^n = q^m+(p-q)) :
    n < m ∧ n.Coprime m := by
  constructor
  · by_contra! ge
    have := power_gap qp hn
    have := Nat.pow_le_pow_right qpos ge
    omega
  · change n.gcd m = 1
    let d := n.gcd m
    have nd : d ∣ n := Nat.gcd_dvd_left _ _
    have md : d ∣ m := Nat.gcd_dvd_right _ _
    have pd : 0 < d := Nat.pos_of_dvd_of_pos nd (by omega)
    by_contra ne
    change d ≠ 1 at ne
    obtain ⟨i,hi⟩ := nd
    obtain ⟨j,hj⟩ := md
    have ip : i ≠ 0 := by intro e; rw [e,mul_zero] at hi; omega
    have e : (p^i)^d = (q^j)^d+(p-q) := by
      rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,← hi,← hj]
      exact eq
    have lt : q^j < p^i := by
      by_contra! ge
      have := Nat.pow_le_pow_left ge d
      omega
    have := power_gap lt (show 1 < d by omega)
    have := Nat.le_self_pow ip p
    omega

theorem all_divisors {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (q3 : 3 ≤ q) (qp : q < p) (hn : 1 < n) (_hm : 1 < m)
    (eq : p^n = q^m+(p-q)) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (fac : m = a*b+1) :
    p ≤ (q^a+1)^b.totient ∧ q^a*m < (a*q^a+1)*(n*b.totient) := by
  have e : (p : ℤ)^n - p = (q : ℤ)^m - q := by
    have e' : p^n+q = q^m+p := by omega
    have : (p : ℤ)^n+q = (q : ℤ)^m+p := by exact_mod_cast e'
    linarith
  have pp := Nat.prime_iff_prime_int.mp hp
  have dv : (p : ℤ) ∣ ((q^a : ℕ) : ℤ)^b-1 := by
    push_cast
    rw [← pow_mul]
    have d : (p : ℤ) ∣ (q : ℤ)*((q : ℤ)^(a*b)-1) := by
      rw [mul_sub,mul_one,mul_comm,← pow_succ,← fac,← e]
      exact dvd_sub (dvd_pow_self _ (by omega)) (dvd_refl _)
    have no : ¬ (p : ℤ) ∣ (q : ℤ) := by
      have : ¬ p ∣ q := fun h => qp.not_ge (Nat.le_of_dvd hq.pos h)
      exact_mod_cast this
    exact (pp.dvd_or_dvd d).resolve_left no
  have lim := prime_cap hp (show 1 < q^a from one_lt_pow₀ (by omega) ha.ne') hb dv
  refine ⟨lim,excess q3 (Nat.mul_pos (by omega) (Nat.totient_pos.mpr hb)) ?_⟩
  rw [mul_comm n,pow_mul]
  exact lt_of_lt_of_le (by omega : q^m < p^n) (Nat.pow_le_pow_left lim n)

theorem necessary {q n m : ℕ}
    (bounds : ∀ a b : ℕ, 0 < a → 0 < b → m = a*b+1 →
      q^a*m < (a*q^a+1)*(n*b.totient))
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (fac : m = a*b+1)
    (le : n*b.totient ≤ b) : q^a < n*b.totient := by
  have h := bounds a b ha hb fac
  rw [fac] at h
  nlinarith only [h,Nat.mul_le_mul_left (a*q^a) le]

theorem no_two {q m : ℕ} (hq : 3 ≤ q) (hm : 2 < m) (cop : Nat.Coprime 2 m)
    (bounds : ∀ a b : ℕ, 0 < a → 0 < b → m = a*b+1 →
      q^a*m < (a*q^a+1)*(2*b.totient)) : False := by
  have no : ¬ 2 ∣ m := (Nat.prime_two.coprime_iff_not_dvd).mp cop
  let a := m/2
  have ha : 0 < a := by unfold a; omega
  have low := necessary bounds a 2 ha (by decide) (by unfold a;omega) (by decide)
  rw [show Nat.totient 2 = 1 by decide] at low
  have := Nat.le_self_pow ha.ne' q
  omega

/-- All cubic instances with m = 1 mod 6, uniformly in both bases. -/
theorem cubic_six {p q m : ℕ} (hq : 3 ≤ q) (oq : Odd q)
    (hm : 3 < m) (six : m%6 = 1) (eq : p^3 = q^m+(p-q))
    (bounds : ∀ a b : ℕ, 0 < a → 0 < b → m = a*b+1 →
      q^a*m < (a*q^a+1)*(3*b.totient)) :
    p = 13 ∧ q = 3 ∧ m = 7 := by
  let a := m/6
  have ha : 0 < a := by unfold a; omega
  have low := necessary bounds a 6 ha (by decide) (by unfold a;omega) (by decide)
  rw [show Nat.totient 6 = 2 by decide] at low
  have a1 : a = 1 := by
    by_contra ne
    have := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 2 ≤ a)
    nlinarith
  have m7 : m = 7 := by unfold a at a1; omega
  subst m
  rw [a1,pow_one] at low
  obtain ⟨t,ht⟩ := oq
  have cases : q = 3 ∨ q = 5 := by omega
  rcases cases with rfl|rfl
  · have : p = 13 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with l|h
      · have := Nat.pow_le_pow_left (by omega : p ≤ 12) 3
        norm_num at this eq
        omega
      · have := power_gap (by omega : 13 < p) (by decide : 1 < 3)
        norm_num at this eq
        omega
    exact ⟨this,rfl,rfl⟩
  · by_cases small : p ≤ 42
    · have := Nat.pow_le_pow_left small 3
      norm_num at this eq
      omega
    · have h : 43 ≤ p := by omega
      have le := Nat.pow_le_pow_left h 2
      have s := Nat.mul_le_mul_left p le
      have e : p*p^2 = p^3 := by ring
      rw [e] at s
      norm_num at s eq
      omega

/-- A cubic solution lifts one of the signs modulo q to a fixed
residue modulo q⁴. This uses expansion at 1 and -1 without division. -/
theorem lift_four {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (qp : q < p)
    (h : (q : ℤ)^4 ∣ (p : ℤ)^3-p+q) :
    ∃ e k : ℤ, (e = 1 ∨ e = -1) ∧
      8*(p : ℤ)-8*e+4*q+3*e*q^2+4*q^3 = (q : ℤ)^4*k := by
  let x := (p : ℤ)
  let y := (q : ℤ)
  let s := x^3-x
  have small : y ∣ s := by
    have h1 : y ∣ s+y := dvd_trans (dvd_pow_self y (by decide : 4 ≠ 0)) h
    exact (dvd_add_left (dvd_refl y)).mp h1
  have pr : Prime y := Nat.prime_iff_prime_int.mp hq
  have no : ¬ y ∣ x := by
    have h' : ¬ q ∣ p := by rw [Nat.prime_dvd_prime_iff_eq hq hp]; exact qp.ne
    unfold y x
    exact_mod_cast h'
  have split : y ∣ (x-1)*(x+1) := by
    apply (pr.dvd_or_dvd (a:=x) (b:=(x-1)*(x+1)) ?_).resolve_left no
    rw [show x*((x-1)*(x+1)) = s by unfold s; ring]
    exact small
  have signs : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ y ∣ x-e := by
    rcases pr.dvd_or_dvd split with d|d
    · exact ⟨1,Or.inl rfl,d⟩
    · exact ⟨-1,Or.inr rfl,by simpa using d⟩
  obtain ⟨e,he,d⟩ := signs
  have factor : 8*x-8*e-4*s+3*e*s^2-4*s^3 =
      (x-e)^4*(-4*x^5-16*e*x^4-28*x^3-29*e*x^2-20*x-8*e) := by
    unfold s
    rcases he with rfl|rfl <;> ring
  have v : y^4 ∣ 8*x-8*e-4*s+3*e*s^2-4*s^3 := by
    rw [factor]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d _) _
  have sy : -y ≡ s [ZMOD y^4] := Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add]; exact h)
  have m := (((Int.ModEq.refl (n:=y^4) (8*x-8*e)).sub (sy.mul_left 4)).add
    ((sy.pow 2).mul_left (3*e))).sub ((sy.pow 3).mul_left 4)
  have u := Int.modEq_zero_iff_dvd.mp (m.trans (Int.modEq_zero_iff_dvd.mpr v))
  have w : y^4 ∣ 8*x-8*e+4*y+3*e*y^2+4*y^3 := by
    convert u using 1
    ring
  obtain ⟨k,hk⟩ := w
  exact ⟨e,k,he,hk⟩

theorem cubic_lower {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (qp : q < p) (oq : Odd q)
    (big : 9 ≤ q) (h : (q : ℤ)^4 ∣ (p : ℤ)^3-p+q) :
    q^4 ≤ 4*p := by
  obtain ⟨e,k,he,eq⟩ := lift_four hp hq qp h
  have y : (9 : ℤ) ≤ q := by exact_mod_cast big
  have ps : (q:ℤ) < p := by exact_mod_cast qp
  have a : (9:ℤ)*q ≤ (q:ℤ)^2 := by nlinarith
  have b : (9:ℤ)*q^2 ≤ (q:ℤ)^3 := by nlinarith
  have d : (9:ℤ)*q^3 ≤ (q:ℤ)^4 := by nlinarith
  have kp : 0 < k := by
    by_contra! le
    have t := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ (q:ℤ)^4 by positivity) le
    rcases he with rfl|rfl <;> linarith
  have sq8 : (q:ℤ)^2 ≡ 1 [ZMOD 8] := by
    obtain ⟨v,hv⟩ := oq
    obtain ⟨w,hw⟩ := Nat.even_mul_succ_self v
    have hv' : (q:ℤ) = 2*v+1 := by exact_mod_cast hv
    have hw' : (v:ℤ)*(v+1) = w+w := by exact_mod_cast hw
    rw [Int.modEq_iff_dvd,hv']
    refine ⟨-(w:ℤ),?_⟩
    linear_combination -4*hw'
  have q4 : (q:ℤ)^4 ≡ 1 [ZMOD 8] := by
    rw [show 4=2*2 by rfl,pow_mul]
    simpa using sq8.pow 2
  have q3 : (q:ℤ)^3 ≡ q [ZMOD 8] := by
    rw [show 3=2+1 by rfl,pow_succ]
    simpa using sq8.mul_right (q:ℤ)
  have c := (q4.mul_right k).dvd
  have f := (sq8.mul_left (3*e)).dvd
  have g := q3.dvd
  have k3 : 3 ≤ k := by
    rcases he with rfl|rfl <;> norm_num at c f g eq <;> omega
  have h3 := mul_le_mul_of_nonneg_left k3 (show (0:ℤ) ≤ (q:ℤ)^4 by positivity)
  have goal : (q:ℤ)^4 ≤ 4*p := by rcases he with rfl|rfl <;> linarith
  exact_mod_cast goal

theorem candidate {p q n m : ℕ} (qp : q < p) (hn : 1 < n)
    (eq : p^n = q^m+(p-q)) : p = Nat.nthRoot n (q^m) + 1 := by
  have hi := (Nat.nthRoot_lt_iff (a:=q^m) (b:=p) (by omega : n ≠ 0)).mpr (by omega)
  have gap := power_gap (show p-1 < p by omega) hn
  have lo := (Nat.le_nthRoot_iff (a:=p-1) (b:=q^m) (by omega : n ≠ 0)).mpr (by omega)
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem table : ∀ q : Fin 66, 3 ≤ q.val → q.val%2 = 1 → ∀ m : Fin 12, 4 ≤ m.val →
    let p := Nat.nthRoot 3 (q.val^m.val) + 1
    p^3 = q.val^m.val+(p-q.val) → p = 13 ∧ q.val = 3 ∧ m.val = 7 := by
  decide +kernel

theorem cubic_small {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (oq : Odd q)
    (q3 : 3 ≤ q) (qp : q < p) (hm : 3 < m) (upper : m ≤ 11)
    (e : p^3 = q^m+(p-q)) :
    p = 13 ∧ q = 3 ∧ m = 7 := by
  have bound : q < 66 := by
    by_contra! big
    have h : (q : ℤ)^4 ∣ (p : ℤ)^3-p+q := by
      have eq : p^3+q = q^m+p := by omega
      have eq' : (p : ℤ)^3+q = (q : ℤ)^m+p := by exact_mod_cast eq
      rw [show (p : ℤ)^3-p+q = (q : ℤ)^m by linarith]
      exact pow_dvd_pow _ hm
    have low := cubic_lower hp hq qp oq (by omega) h
    have hh := Nat.pow_le_pow_left low 3
    rw [← pow_mul,mul_pow] at hh
    have p2 : 65 ≤ p^2 := by nlinarith
    have p3 : 65*p ≤ p^3 := by
      rw [show 3=2+1 by rfl,pow_succ]
      exact Nat.mul_le_mul_right _ p2
    have q11 := Nat.pow_le_pow_right hq.pos upper
    have z : q^11*q ≤ q^11*65 := by
      rw [← pow_succ]
      norm_num at hh ⊢
      omega
    exact (Nat.le_of_mul_le_mul_left z (pow_pos hq.pos 11)).not_gt big
  have odd : q%2 = 1 := by obtain ⟨t,h⟩ := oq; omega
  have root := candidate qp (by decide : 1 < 3) e
  have chk := table ⟨q,bound⟩ q3 odd ⟨m,by omega⟩ hm
  change let v := Nat.nthRoot 3 (q^m)+1
         v^3 = q^m+(v-q) → v = 13 ∧ q = 3 ∧ m = 7 at chk
  rw [root] at e ⊢
  exact chk e

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem small_four : ∀ q : Fin 11, 3 ≤ q.val → q.val%2 = 1 →
    let p := Nat.nthRoot 4 (q.val^211) + 1
    p^4 ≠ q.val^211+(p-q.val) := by
  decide +kernel

/-- The same filter with b=210 and φ(b)=48 excludes a whole
progression in the fourth-power case. -/
theorem no_four {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (qp : q < p)
    (oq : Odd q) (hm : 4 < m) (eq : p^4 = q^m+(p-q)) : m%210 ≠ 1 := by
  intro r
  let a := m/210
  have ha : 0 < a := by unfold a; omega
  have fac : m = a*210+1 := by unfold a; omega
  have odd : q%2 = 1 := by obtain ⟨w,h⟩ := oq; omega
  have q3 : 3 ≤ q := by have := hq.two_le; omega
  have test := (all_divisors hp hq q3 qp (by decide : 1 < 4) (by omega) eq
    a 210 ha (by decide) fac).2
  rw [show Nat.totient 210 = 48 by decide +kernel,fac] at test
  have bound : q^a * (18*a+1) < 192 := by nlinarith
  have one : a = 1 := by
    by_contra ne
    have b : 9 ≤ q^a :=
      (Nat.pow_le_pow_left q3 2).trans (Nat.pow_le_pow_right hq.pos (by omega))
    have := Nat.mul_le_mul b (show 37 ≤ 18*a+1 by omega)
    omega
  rw [one,pow_one] at bound
  have m211 : m = 211 := by omega
  rw [m211] at eq
  have rt := candidate qp (by decide : 1 < 4) eq
  rw [rt] at eq
  exact small_four ⟨q,by omega⟩ q3 odd eq

/-- The simultaneous congruences at half the two exponents suffice
inside the indicated open interval. -/
theorem local_test {p q n m : ℕ} (cp : p.Coprime q) (qp : q < p)
    (hn : 1 < n) (hq : 0 < q) :
    p^n = q^m+(p-q) ↔
    q^m < p^n ∧ p^n < q^m + p^(n/2)*q^(m/2) ∧
    p^(n/2) ∣ q^m+(p-q) ∧ p^n ≡ p-q [MOD q^(m/2)] := by
  have gap : p-q < p^(n/2)*q^(m/2) := by
    have a := Nat.le_self_pow (by omega : n/2 ≠ 0) p
    have b := Nat.le_mul_of_pos_right (p^(n/2)) (pow_pos hq (m/2))
    omega
  have pz : p^n ≡ 0 [MOD p^(n/2)] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  have qz : q^m ≡ 0 [MOD q^(m/2)] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  have add : q^m+(p-q) ≡ p-q [MOD q^(m/2)] := by
    simpa only [zero_add] using qz.add_right (p-q)
  constructor
  · intro e
    exact ⟨by omega,by omega,by rw [← e]; exact pow_dvd_pow _ (by omega),e.symm ▸ add⟩
  · rintro ⟨lo,hi,d,h⟩
    have both := (Nat.modEq_and_modEq_iff_modEq_mul
      ((cp.pow_left (n/2)).pow_right (m/2))).mp
      ⟨pz.trans (Nat.modEq_zero_iff_dvd.mpr d).symm,h.trans add.symm⟩
    rcases lt_trichotomy (p^n) (q^m+(p-q)) with lt|eq|gt
    · have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
        ((Nat.modEq_iff_dvd' lt.le).mp both)
      omega
    · exact eq
    · have le := Nat.le_of_dvd (Nat.sub_pos_of_lt gt)
        ((Nat.modEq_iff_dvd' gt.le).mp both.symm)
      omega

theorem main : H1 → H2 → OMA.R_mse_3202090_R1.H2 := by
  intro cubic higher p q n m hp hq op oq qp hn hm wp wq ep eq' e
  have q3 : 3 ≤ q := by have := hq.two_le; obtain ⟨t,h⟩ := oq; omega
  have eq : p^n = q^m+(p-q) := by
    have := Nat.le_self_pow (by omega : n ≠ 0) p
    have := Nat.le_self_pow (by omega : m ≠ 0) q
    omega
  obtain ⟨nm,cop⟩ := exp_coprime qp hq.pos hn hm eq
  have tests := all_divisors hp hq q3 qp hn hm eq
  have bounds := fun a b ha hb fac => (tests a b ha hb fac).2
  have root := candidate qp hn eq
  obtain ⟨_,size,dv,res⟩ := (local_test ((Nat.coprime_primes hp hq).mpr qp.ne.symm)
    qp hn hq.pos).mp eq
  by_cases two : n = 2
  · subst n
    exact False.elim (no_two q3 nm cop bounds)
  by_cases three : n = 3
  · subst n
    by_cases six : m%6 = 1
    · obtain ⟨a,b,c⟩ := cubic_six q3 oq nm six eq bounds
      exact ⟨a,rfl,b,c⟩
    by_cases small : m ≤ 11
    · obtain ⟨a,b,c⟩ := cubic_small hp hq oq q3 qp nm small eq
      exact ⟨a,rfl,b,c⟩
    have m14 : 14 ≤ m := by
      have no : ¬ 3 ∣ m := Nat.prime_three.coprime_iff_not_dvd.mp cop
      omega
    have lift : (q : ℤ)^4 ∣ (p : ℤ)^3-p+q := by
      have e1 : p^3+q = q^m+p := by omega
      have e2 : (p : ℤ)^3+q = (q : ℤ)^m+p := by exact_mod_cast e1
      rw [show (p : ℤ)^3-p+q = (q : ℤ)^m by linarith]
      exact pow_dvd_pow _ (by omega)
    have ex := cubic q m hq oq m14 cop six
    dsimp only at ex
    rw [← root] at ex
    norm_num at size dv
    exact False.elim (ex hp op qp (fun big => cubic_lower hp hq qp oq big lift)
      (lift_four hp hq qp lift) tests size dv res)
  · have fourth : n = 4 → m%210 ≠ 1 := by
      rintro rfl
      exact no_four hp hq qp oq nm eq
    have ex := higher q n m hq oq (by omega) nm cop fourth
    dsimp only at ex
    rw [← root] at ex
    exact False.elim (ex hp op qp wp wq ep eq' tests size dv res)


end OMA.R_mse_3202090_R1_H2_R3
