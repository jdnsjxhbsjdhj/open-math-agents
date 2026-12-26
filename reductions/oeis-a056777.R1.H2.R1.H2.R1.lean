import OMAReductions.R_oeis_a056777_R1_H2_R1
import Mathlib

/-!
# A056777, one squarefree endpoint and two prime powers

Credit: @para1lel. We use @romius's parent reduction (#154669) and the
product defect of Choudhury and Wei (arXiv:2606.10331, Theorem 3.1).
For the squarefree endpoint an integral second-moment inequality relates
the defect to the number k of prime factors. After transferring it across
the shift, one of the two prime powers with its exponent reduced by one
must be strictly smaller than 2k. A common factor of three is impossible.
-/

namespace OMA.R_oeis_a056777_R1_H2_R1_H2_R1
open ArithmeticFunction Finset OMA.R_oeis_a056777_R1_H2_R1
open scoped ArithmeticFunction.sigma

/-- The linear odd-exponent prime and the even prime power. -/
def H1 : Prop := ∀ x p q b : ℕ, Squarefree x → 3 ≤ x.primeFactors.card → x%8 = 7 →
  p.Prime → q.Prime → p ≠ q → 11 ≤ p → 7 ≤ q → p%8 = 3 → q%4 = 3 →
  q^(2*b+1)*(p+q-1)^2 ≤ 2*x.primeFactors.card*(p^2+q^(2*b+1)*q^2) →
  let y := p*q^(2*b+2)
  ((x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
    (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) → False

/-- Both primes repeated. The odd exponent is at least five and is one modulo four. -/
def H2 : Prop := ∀ x p q a b : ℕ, Squarefree x → 3 ≤ x.primeFactors.card → x%8 = 7 →
  p.Prime → q.Prime → p ≠ q → 11 ≤ p → 7 ≤ q → p%8 = 3 → q%4 = 3 →
  2 ≤ a → a%2 = 0 → (p^(2*a) < 2*x.primeFactors.card ∨ q^(2*b+1) < 2*x.primeFactors.card) →
  p^(2*a)*q^(2*b+1)*(p+q-1)^2 ≤ 2*x.primeFactors.card*(p^(2*a)*p^2+q^(2*b+1)*q^2) →
  let y := p^(2*a+1)*q^(2*b+2)
  ((x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
    (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) → False


private lemma mixed_dyadic_sigma {p a : ℕ} (hp : p.Prime) (op : Odd p)
    (hp4 : p % 4 = 3) (ha : a % 2 ≠ 0) : 8 ∣ sigma 1 (p^(2*a+1)) := by
  have half : 4 ∣ ∑ i ∈ range (a+1), p^i := by
    rw [show a+1 = 2*((a+1)/2) by omega]
    exact (show 4 ∣ p+1 by omega).trans (paired_geometric p _)
  have shift : 2 ∣ 1 + p^(a+1) := by
    have := Nat.odd_iff.mp (show Odd (p^(a+1)) from op.pow)
    omega
  rw [sigma_one_apply_prime_pow hp, show 2*a+1+1 = a+1+(a+1) by omega, sum_range_add]
  simp only [pow_add p (a+1), ← Finset.mul_sum, ← one_add_mul]
  exact Nat.mul_dvd_mul shift half

theorem mixed_dyadic {x y p q a b : ℕ} (ox : Odd x) (hs : Squarefree x)
    (hc : 3 ≤ x.primeFactors.card) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hy : y = p^(2*a+1)*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    p%8 = 3 ∧ q%4 = 3 ∧ a%2 = 0 ∧ x%8 = 7 := by
  have x2 := Nat.odd_iff.mp ox
  obtain ⟨fx, sx⟩ := many_factors hs (by rwa [odd_support_eq x2])
  have oy : Odd y := Nat.odd_iff.mpr (by rcases pair with h|h <;> omega)
  rw [hy, Nat.odd_mul, Nat.odd_pow_iff (by omega : 2*a+1 ≠ 0),
    Nat.odd_pow_iff (by omega : 2*b+2 ≠ 0)] at oy
  have p2 := Nat.odd_iff.mp oy.1
  have q2 := Nat.odd_iff.mp oy.2
  have fy : ¬ 8 ∣ y.totient := by rcases pair with h|h <;> omega
  have sy : ¬ 8 ∣ sigma 1 y := by rcases pair with h|h <;> omega
  have cop : (p^(2*a+1)).Coprime (q^(2*b+2)) :=
    (((Nat.coprime_primes hp hq).mpr hne).pow_left _).pow_right _
  have ht : ¬ 8 ∣ (p-1)*(q-1) := by
    intro h
    apply fy
    rw [hy, Nat.totient_mul cop, Nat.totient_prime_pow hp (by omega : 0 < 2*a+1),
      Nat.totient_prime_pow hq (by omega : 0 < 2*b+2)]
    exact h.trans (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _))
  have p4 : p%4 = 3 := by
    by_contra h
    exact ht (Nat.mul_dvd_mul (show 4 ∣ p-1 by omega) (show 2 ∣ q-1 by omega))
  have q4 : q%4 = 3 := by
    by_contra h
    exact ht (Nat.mul_dvd_mul (show 2 ∣ p-1 by omega) (show 4 ∣ q-1 by omega))
  have hsig : ¬ 8 ∣ sigma 1 (p^(2*a+1)) := by
    intro h
    apply sy
    rw [hy, isMultiplicative_sigma.map_mul_of_coprime cop]
    exact dvd_mul_of_dvd_left h _
  have p8 : p%8 = 3 := by
    by_contra h
    exact hsig ((show 8 ∣ p+1 by omega).trans (sigma_multiple hp ⟨a, rfl⟩))
  refine ⟨p8, q4, ?_, ?_⟩
  · by_contra h
    exact hsig (mixed_dyadic_sigma hp oy.1 p4 h)
  have qsq : q^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases (show q%8 = 3 ∨ q%8 = 7 by omega) with h|h <;> rw [h]
  have qe : q^(2*b+2) % 8 = 1 := by
    rw [show 2*b+2 = 2*(b+1) by omega, pow_mul, Nat.pow_mod, qsq, one_pow]
    decide
  have y8 : y%8 = 3 := by
    rw [hy, Nat.mul_mod, odd_power_mod_eight p2 ⟨a, rfl⟩, p8, qe]
  rcases pair with h|h <;> omega

private theorem cancel_three_defect (z : ℕ) :
    (1 < z → z.totient * sigma 1 z + 1 ≤ z^2) ∧
    (2 ≤ z.primeFactors.card → z.totient * sigma 1 z + 2*z ≤ z^2 + 1) := by
  induction z using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    cases e with
    | zero => simp
    | succ e =>
      constructor
      · intro _
        have := power_product hp e
        have := pow_pos hp.pos e
        omega
      · simp [Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp]
  | coprime a b ha hb cop ia ib =>
    have h : (a*b).totient * sigma 1 (a*b) + 2*(a*b) ≤ (a*b)^2 + 1 := by
      rw [Nat.totient_mul cop, isMultiplicative_sigma.map_mul_of_coprime cop, mul_pow]
      have aa := ia.1 ha
      have bb := ib.1 hb
      have am := two_mul_le_add_sq a b
      obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (by omega : a ≠ 0))
      obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (by omega : b ≠ 0))
      rw [hr] at aa
      rw [hs] at bb
      rw [hr,hs] at am ⊢
      nlinarith only [am, Nat.mul_le_mul (Nat.le_of_succ_le_succ aa) (Nat.le_of_succ_le_succ bb)]
    have pos : 0 < a*b := by positivity
    exact ⟨fun _ => by omega, fun _ => h⟩

theorem cancel_three {x y q b : ℕ} (hs : Squarefree x) (hc : 3 ≤ x.primeFactors.card)
    (hq : q.Prime) (h7 : 7 ≤ q) (hy : y = 3*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) : False := by
  let u := q^(2*b+2)
  let v := q^(2*b+1)
  let S := sigma 1 (q^(2*b))
  change y = 3*u at hy
  obtain ⟨z,hz⟩ : 3 ∣ x := by rcases pair with h|h <;> omega
  have cz : Nat.Coprime 3 z := Nat.coprime_of_squarefree_mul (hz ▸ hs)
  have cu : Nat.Coprime 3 u :=
    ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega)).pow_right _
  have many : 2 ≤ z.primeFactors.card := by
    rw [hz,cz.primeFactors_mul,Nat.prime_three.primeFactors] at hc
    have h := card_union_le ({3} : Finset ℕ) z.primeFactors
    rw [card_singleton] at h
    omega
  have defect := (cancel_three_defect z).2 many
  rw [hz,hy,Nat.totient_mul cz,Nat.totient_mul cu,
    isMultiplicative_sigma.map_mul_of_coprime cz,isMultiplicative_sigma.map_mul_of_coprime cu,
    show (3:ℕ).totient = 2 by decide,show sigma 1 3 = 4 from sig_prime Nat.prime_three] at pair
  have prod : u.totient * sigma 1 u + v = u^2 := power_product hq (2*b+1)
  have tot : u.totient + v = u := cot_power hq (2*b+1)
  have sig : sigma 1 u = S + v + u := by
    dsimp [u,v,S]
    rw [sigma_one_apply_prime_pow hq,sigma_one_apply_prime_pow hq,sum_range_succ,sum_range_succ]
  rcases pair with ⟨size,f,g⟩|⟨size,f,g⟩
  · have a : u = z+4 := by omega
    have c : u.totient = z.totient+6 := by omega
    have d : sigma 1 u = sigma 1 z+3 := by omega
    rw [c,d,show u^2 = (z+4)^2 by rw [a]] at prod
    have eq : z.totient * sigma 1 z + u + 4*v + 6*S = z^2 + 2 := by
      nlinarith only [prod,tot,sig,a,c,d]
    have small : 6*S+1 ≤ v := by
      have geom : S*(q-1)+1 = v := geometric_product hq (2*b)
      nlinarith only [geom, Nat.mul_le_mul_left S (show 6 ≤ q-1 by omega)]
    have uv : 7*v ≤ u := by
      change 7*v ≤ q^((2*b+1)+1)
      rw [pow_succ']
      exact Nat.mul_le_mul_right v h7
    have large : 7 ≤ v := h7.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right hq.pos (show 1 ≤ 2*b+1 by omega))
    omega
  · have a : z = u+4 := by omega
    have c : z.totient = u.totient+6 := by omega
    have d : sigma 1 z = sigma 1 u+3 := by omega
    have eq : z.totient * sigma 1 z = z^2 + u + 2*v + 6*S + 2 := by
      rw [c,d,show z^2 = (u+4)^2 by rw [a]]
      nlinarith only [prod,tot,sig]
    omega

private lemma repeated_three_power {p e c : ℕ} (hp : p.Prime)
    (h : c + 1 ≤ p^(e+1) * p) :
    c * (p^(e+1))^2 ≤ (c+1) * ((p^(e+1)).totient * sigma 1 (p^(e+1))) := by
  have small : (c+1) * p^e ≤ (p^(e+1))^2 := by
    apply (Nat.mul_le_mul_right (p^e) h).trans
    rw [pow_succ]
    exact le_of_eq (by ring)
  nlinarith only [small, congrArg (fun t : ℕ => (c+1)*t) (power_product hp e)]

private lemma repeated_three_bounds {y r i j : ℕ} (hr : r.Prime) (hne : 3 ≠ r)
    (hr7 : 7 ≤ r) (hi : 1 ≤ i) (hy : y = 3^(i+1)*r^(j+1)) :
    16*y^2 ≤ 17*(y.totient * sigma 1 y) ∧ 2*(y.totient + sigma 1 y) ≤ 5*y := by
  have cp : (3^(i+1)).Coprime (r^(j+1)) :=
    (((Nat.coprime_primes Nat.prime_three hr).mpr hne).pow_left _).pow_right _
  have t : 3^2 ≤ 3^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have u : r ≤ r^(j+1) := by simpa using Nat.pow_le_pow_right hr.pos (show 1 ≤ j+1 by omega)
  have tp := repeated_three_power (e := i) (c := 26) Nat.prime_three (by omega)
  have rp := repeated_three_power (e := j) (c := 48) hr
    (Nat.mul_le_mul (hr7.trans u) hr7)
  have ts : 2 * sigma 1 (3^(i+1)) ≤ 3 * 3^(i+1) := by
    have g := geometric_product Nat.prime_three (i+1)
    rw [pow_succ 3 (i+1)] at g
    omega
  have rs : 6 * sigma 1 (r^(j+1)) ≤ 7 * r^(j+1) := by
    have g := geometric_product hr (j+1)
    rw [pow_succ r (j+1)] at g
    by_contra! bad
    have strict := Nat.mul_lt_mul_of_pos_right bad (show 0 < r-1 by omega)
    have cap := Nat.mul_le_mul_left (r^(j+1)) (show 6*r ≤ 7*(r-1) by omega)
    nlinarith only [strict, cap, g]
  have tf : 3 * (3^(i+1)).totient = 2 * 3^(i+1) := by
    rw [Nat.totient_prime_pow_succ Nat.prime_three, pow_succ]
    norm_num
    ring
  rw [hy, Nat.totient_mul cp, isMultiplicative_sigma.map_mul_of_coprime cp, mul_pow]
  constructor
  · nlinarith only [Nat.mul_le_mul tp rp]
  · have f := Nat.mul_le_mul (le_of_eq tf) (Nat.totient_le (r^(j+1)))
    nlinarith only [f, Nat.mul_le_mul ts rs]

private lemma repeated_three_small {x r : ℕ} (hc : 3 ≤ x.primeFactors.card)
    (hr : r.Prime) (hne : 3 ≠ r) (hr7 : 7 ≤ r) (hx : x+12 = 9*r)
    (hf : (9*r).totient = x.totient+12) (hg : sigma 1 (9*r) = sigma 1 x+12)
    (hd : 9*(x.totient * sigma 1 x) ≤ 8*x^2) : False := by
  have hr9 : 9 ≤ r := by
    by_contra! h
    interval_cases r
    · rw [show x = 51 by omega] at hc
      exact (by decide +kernel : ¬ 3 ≤ (51 : ℕ).primeFactors.card) hc
    · exact (by decide : ¬ Nat.Prime 8) hr
  obtain ⟨f,g⟩ := repeated_data Nat.prime_three hr hne
  norm_num at f g
  obtain ⟨t,rfl⟩ : ∃ t, r = t+9 := ⟨r-9,by omega⟩
  rw [show x.totient = 6*t+36 by omega, show sigma 1 x = 13*t+118 by omega,
    show x = 9*t+69 by omega] at hd
  nlinarith only [hd]

theorem repeated_three {x y p q a b : ℕ} (hs : Squarefree x) (hc : 3 ≤ x.primeFactors.card)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hy : y = p^(2*a+1)*q^(2*b+2))
    (h3 : (p=3 ∧ 1 ≤ a ∧ 7 ≤ q) ∨ (q=3 ∧ 7 ≤ p))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) : False := by
  obtain ⟨r,i,j,hr,ne,hr7,hi,size⟩ : ∃ r i j : ℕ, r.Prime ∧ 3 ≠ r ∧ 7 ≤ r ∧
      1 ≤ i ∧ y = 3^(i+1)*r^(j+1) := by
    rcases h3 with ⟨rfl,ha,hq7⟩|⟨rfl,hp7⟩
    · exact ⟨q,2*a,2*b+1,hq,hne,hq7,by omega,hy⟩
    · exact ⟨p,2*b+1,2*a,hp,hne.symm,hp7,by omega,hy.trans (mul_comm _ _)⟩
  have dy : 3 ∣ y := by rw [size, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have dx : 3 ∣ x := by rcases pair with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have hd : 9*(x.totient * sigma 1 x) ≤ 8*x^2 := by
    obtain ⟨v,rfl⟩ := dx
    have cp := Nat.coprime_of_squarefree_mul hs
    rw [Nat.totient_mul cp, isMultiplicative_sigma.map_mul_of_coprime cp,
      sig_prime Nat.prime_three, show (3:ℕ).totient = 2 by decide]
    nlinarith only [product_upper v]
  obtain ⟨lower,upper⟩ := repeated_three_bounds hr ne hr7 hi size
  rcases pair with ⟨hx,hf,hg⟩|⟨hx,hf,hg⟩
  · by_cases large : 189 ≤ y
    · rw [hf,hg,← hx] at lower upper
      have hx177 : 177 ≤ x := by omega
      nlinarith only [hd,lower,upper,hx177,Nat.mul_le_mul_right x hx177]
    have u : r ≤ r^(j+1) := by simpa using Nat.pow_le_pow_right hr.pos (show 1 ≤ j+1 by omega)
    have t : 3^2 ≤ 3^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have i1 : i = 1 := by
      by_contra h
      exact large (size ▸ Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3)
        (show 3 ≤ i+1 by omega)) (hr7.trans u))
    have j0 : j = 0 := by
      by_contra h
      have v : 7^2 ≤ r^(j+1) := (Nat.pow_le_pow_left hr7 2).trans
        (Nat.pow_le_pow_right hr.pos (by omega))
      have := Nat.mul_le_mul t v
      omega
    rw [i1,j0,show r^(0+1) = r by simp,show 3^(1+1) = (9:ℕ) by decide] at size
    rw [size] at hx hf hg
    exact repeated_three_small hc hr ne hr7 hx hf hg hd
  · have pos : y ≠ 0 := by rw [size]; have := hr.pos; positivity
    rw [hf,hg,← hx] at hd
    nlinarith only [hd,lower,sum_lower pos]


/-- An integral second-moment bound for a product of squarefree local factors.
Inserting r sends T to (r-1)T+n and D to (r²-1)D+n², where
T = n-φ(n) and D = n²-φ(n)σ(n). -/
theorem moment_products (s : Finset ℕ) (hs : ∀ r ∈ s, 1 ≤ r) :
    let n := ∏ r ∈ s, (r : ℤ)
    let f := ∏ r ∈ s, ((r : ℤ)-1)
    let g := ∏ r ∈ s, ((r : ℤ)+1)
    0 ≤ n^2 - f*g ∧ (n-f)^2 ≤ (s.card : ℤ)*(n^2 - f*g) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    have h : (1 : ℤ) ≤ r := by exact_mod_cast hs r (mem_insert_self _ _)
    obtain ⟨hD,hT⟩ := ih (fun p hp => hs p (mem_insert_of_mem hp))
    let n := ∏ p ∈ s, (p : ℤ)
    let f := ∏ p ∈ s, ((p : ℤ)-1)
    let g := ∏ p ∈ s, ((p : ℤ)+1)
    let k : ℤ := s.card
    let D := n^2-f*g
    change 0 ≤ D at hD
    change (n-f)^2 ≤ k*D at hT
    simp only [prod_insert hr,card_insert_of_notMem hr,Nat.cast_add,Nat.cast_one]
    change 0 ≤ (r*n)^2 - ((r-1)*f)*((r+1)*g) ∧
      (r*n-(r-1)*f)^2 ≤ (k+1)*((r*n)^2 - ((r-1)*f)*((r+1)*g))
    rw [show (r*n)^2 - ((r-1)*f)*((r+1)*g) = ((r:ℤ)^2-1)*D+n^2 by unfold D; ring]
    have lower : 0 ≤ ((r:ℤ)^2-1)*D+n^2 :=
      add_nonneg (mul_nonneg (by nlinarith) hD) (sq_nonneg _)
    refine ⟨lower, ?_⟩
    by_cases hzero : s = ∅
    · subst s; simp [n,f,g,k,D]
    have hk : 0 < k := by
      unfold k
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hzero)
    apply le_of_mul_le_mul_left _ hk
    have h1 := mul_le_mul_of_nonneg_left hT (show 0 ≤ (k+1)*((r:ℤ)-1)^2 by positivity)
    have h2 : 0 ≤ 2*k*(k+1)*((r:ℤ)-1)*D := by
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) hD
    nlinarith only [h1,h2,sq_nonneg (((r:ℤ)-1)*(n-f)-k*n)]

theorem mixed_moment {x : ℕ} (hs : Squarefree x) :
    ((x:ℤ)-x.totient)^2 ≤ (x.primeFactors.card:ℤ)*((x:ℤ)^2-x.totient*(sigma 1 x:ℤ)) := by
  have h := (moment_products x.primeFactors (fun _ hr => (Nat.prime_of_mem_primeFactors hr).one_le)).2
  obtain ⟨hf,hg⟩ := squarefree_products hs
  have hn := Nat.prod_primeFactors_of_squarefree hs
  have h1 : (x:ℤ) = ∏ p ∈ x.primeFactors, (p:ℤ) := by rw [← Nat.cast_prod, hn]
  have h2 : (x.totient:ℤ) = ∏ p ∈ x.primeFactors, ((p:ℤ)-1) := by
    rw [hf,Nat.cast_prod]
    exact prod_congr rfl (fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one])
  have h3 : (sigma 1 x:ℤ) = ∏ p ∈ x.primeFactors, ((p:ℤ)+1) := by rw [hg]; push_cast; rfl
  rw [h1,h2,h3]
  exact h


/-- The price of shifting either endpoint by twelve is absorbed by the totient.
The invariant excess E = φ+σ−2n satisfies Eφ = (n−φ)²−D. -/
private lemma transfer_aux (t d e f k : ℤ) (hk : 0 ≤ k) (hf : 0 < f)
    (h : 24*k ≤ f) (hm : t^2 ≤ k*(d+12*e)) (he : e*f ≤ t^2) :
    t^2 ≤ 2*k*d := by
  apply le_of_mul_le_mul_right _ hf
  nlinarith only [mul_le_mul_of_nonneg_right hm hf.le,
    mul_le_mul_of_nonneg_left he hk, mul_le_mul_of_nonneg_right h (sq_nonneg t)]

private lemma shifted_moment {x y : ℕ} (ox : Odd x) (hs : Squarefree x)
    (big : 192 ≤ y.totient)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    ((y:ℤ)-y.totient)^2 ≤ 2*(x.primeFactors.card:ℤ)*((y:ℤ)^2-y.totient*(sigma 1 y:ℤ)) := by
  have bound : 24*x.primeFactors.card ≤ y.totient := by
    by_cases h : x.primeFactors.card < 8
    · omega
    have hg (k : ℕ) (hk : 8 ≤ k) : 24*k+12 ≤ 2^k := by
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ]; omega
    have hd := two_power_totient x
    rw [odd_support_eq (Nat.odd_iff.mp ox)] at hd
    have hx := (hg _ (by omega)).trans (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)) hd)
    rcases pair with h|h <;> omega
  have lower := sum_lower (v := y) (by intro h; rw [h, Nat.totient_zero] at big; omega)
  have le : (y.totient:ℤ)*sigma 1 y ≤ (y:ℤ)^2 := by exact_mod_cast product_upper y
  have hl : 2*(y:ℤ) ≤ y.totient + (sigma 1 y:ℤ) := by exact_mod_cast lower
  apply transfer_aux _ _ ((y.totient:ℤ)+sigma 1 y-2*y) y.totient _ (by positivity)
    (by omega) (by exact_mod_cast bound)
  · have ht : (y:ℤ)-y.totient = (x:ℤ)-x.totient := by rcases pair with h|h <;> omega
    rw [ht]
    apply (mixed_moment hs).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases pair with ⟨h,f,g⟩|⟨h,f,g⟩
    · rw [f,g,← h]; push_cast; exact le_of_eq (by ring)
    · rw [f,g,← h]; push_cast; linarith
  · nlinarith only [le]


/-- After cancelling uv, the two prime-power defects are linear in u and v. -/
private lemma exponent_test {x y p q i j : ℕ} (ox : Odd x) (hs : Squarefree x)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp7 : 7 ≤ p) (hq7 : 7 ≤ q)
    (hj : 1 ≤ j) (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    p^i*q^j*(p+q-1)^2 ≤ 2*x.primeFactors.card*(p^i*p^2+q^j*q^2) := by
  let u := p^i
  let v := q^j
  let k := x.primeFactors.card
  have hu : 0 < u := pow_pos hp.pos _
  have hv : 7 ≤ v := hq7.trans (by simpa using Nat.pow_le_pow_right hq.pos hj)
  have cp := ((Nat.coprime_primes hp hq).mpr hne).pow_left (i+1) |>.pow_right (j+1)
  have f : y.totient = u*(p-1)*(v*(q-1)) := by
    rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq]
  have big : 192 ≤ y.totient := by
    rw [f]
    exact (show 192 ≤ 1*6*(7*6) by decide).trans
      (Nat.mul_le_mul (Nat.mul_le_mul hu (by omega)) (Nat.mul_le_mul hv (by omega)))
  have t : y.totient+u*v*(p+q-1) = y := by
    rw [f,hy,pow_succ,pow_succ]
    change u*(p-1)*(v*(q-1))+u*v*(p+q-1) = u*p*(v*q)
    have h : (p-1)*(q-1)+(p+q-1) = p*q := by
      nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.sub_add_cancel (show 1 ≤ q by omega),
        Nat.sub_add_cancel (show 1 ≤ p+q by omega)]
    nlinarith only [congrArg (fun n : ℕ => u*v*n) h]
  have d : y^2 + u*v = y.totient*sigma 1 y + u*v*(u*p^2+v*q^2) := by
    rw [hy,Nat.totient_mul cp,isMultiplicative_sigma.map_mul_of_coprime cp]
    have h1 : (p^(i+1)).totient*sigma 1 (p^(i+1)) + u = (u*p)^2 := by
      rw [power_product hp i, pow_succ]; rfl
    have h2 : (q^(j+1)).totient*sigma 1 (q^(j+1)) + v = (v*q)^2 := by
      rw [power_product hq j, pow_succ]; rfl
    have h3 := congrArg₂ (· * ·) h1 h2
    rw [show (p^(i+1)*q^(j+1))^2 = (u*p)^2*(v*q)^2 by rw [mul_pow, pow_succ p, pow_succ q]]
    nlinarith only [h3,congrArg (fun n : ℕ => v*n) h1,congrArg (fun n : ℕ => u*n) h2]
  have m := shifted_moment ox hs big pair
  have mt : (y:ℤ) - y.totient = (↑(u*v*(p+q-1)) : ℤ) := by omega
  rw [mt] at m
  have md : (y:ℤ)^2 - y.totient*(sigma 1 y:ℤ) ≤ (↑(u*v*(u*p^2+v*q^2)):ℤ) := by
    have hd : (y:ℤ)^2 + ↑(u*v) = y.totient*(sigma 1 y:ℤ) + ↑(u*v*(u*p^2+v*q^2)) := by exact_mod_cast d
    linarith [show (0:ℤ) ≤ ↑(u*v) by positivity]
  have l : (u*v*(p+q-1))^2 ≤ 2*k*(u*v*(u*p^2+v*q^2)) := by
    unfold k
    exact_mod_cast m.trans (mul_le_mul_of_nonneg_left md (by positivity))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u*v by positivity)
  change u*v*(u*v*(p+q-1)^2) ≤ u*v*(2*k*(u*p^2+v*q^2))
  nlinarith only [l]


private lemma one_small {p q u v k : ℕ} (hp : 7 ≤ p) (hq : 7 ≤ q) (hu : 0 < u) (hv : 0 < v)
    (h : u*v*(p+q-1)^2 ≤ 2*k*(u*p^2+v*q^2)) : u < 2*k ∨ v < 2*k := by
  by_contra! big
  have hl : p^2+q^2 < (p+q-1)^2 := by
    have h' : p+q-1+1 = p+q := by omega
    nlinarith [Nat.mul_le_mul (show 2 ≤ p by omega) (show 2 ≤ q by omega),
      Nat.mul_le_mul_left p hq, Nat.mul_le_mul_left q hp]
  nlinarith only [h,Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos hu hv),
    Nat.mul_le_mul_right (u*p^2) big.2, Nat.mul_le_mul_right (v*q^2) big.1]

theorem main : H1 → H2 → OMA.R_oeis_a056777_R1_H2_R1.H2 := by
  rintro lin rep x y ox hs hc ⟨p,q,a,b,hp,hq,hne,hy⟩ pair
  obtain ⟨p8,q4,a2,x8⟩ := mixed_dyadic ox hs hc hp hq hne hy pair
  have hp7 : 7 ≤ p := by
    by_contra! h
    have eq : p = 3 := by omega
    have q7 : 7 ≤ q := by omega
    by_cases ha : a = 0
    · exact cancel_three hs hc hq q7 (by simpa [eq,ha] using hy) pair
    exact repeated_three hs hc hp hq hne hy (.inl ⟨eq,by omega,q7⟩) pair
  have hq7 : 7 ≤ q := by
    by_contra! h
    exact repeated_three hs hc hp hq hne hy (.inr ⟨by omega,hp7⟩) pair
  have test := exponent_test (i := 2*a) (j := 2*b+1) ox hs hp hq hne hp7 hq7 (by omega) hy pair
  have hp11 : 11 ≤ p := by omega
  subst y
  by_cases ha : a = 0
  · subst a
    exact lin x p q b hs hc x8 hp hq hne hp11 hq7 p8 q4 (by simpa using test) (by simpa using pair)
  · have small := one_small hp7 hq7 (pow_pos hp.pos _) (pow_pos hq.pos _) test
    exact rep x p q a b hs hc x8 hp hq hne hp11 hq7 p8 q4 (by omega) a2 small test pair

end OMA.R_oeis_a056777_R1_H2_R1_H2_R1

