import OMAStatements.S_oeis_a161942
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Totient
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A161942: odd divisor sums along an entire orbit

Credit: @kimihiro64. The odd square gap argument is adapted from our
proof of PerfectNumbers.odd_perfect_number_conjecture.R3.H2 (PR 292333).
All arguments are included here. They use no pending reduction.
-/

namespace OMA.R_oeis_a161942_R3
open ArithmeticFunction
open OMA.S_oeis_a161942 (a)

theorem oddGeomParity {r : Nat} (hr : r % 2 = 1) (a : Nat) :
    (Finset.sum (Finset.range a) (fun i => r^i)) % 2 = a % 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow]
    exact (Nat.add_mod a 1 2).symm

lemma square_of_odd_sigma {n : ℕ} (ho : Odd n) (h : Odd (sigma 1 n)) :
    IsSquare n := by
  rw [sigma_one_apply, Nat.sum_divisors ho.pos.ne'] at h
  rw [Nat.prod_primeFactors_pow_factorization ho.pos.ne']
  apply Finset.prod_induction _ IsSquare (fun _ _ ha hb => ha.mul hb) ⟨1, by simp⟩
  intro q hmem
  have hd := (Nat.mem_primeFactors.mp hmem).2.1
  have hu := h.of_dvd_nat (Finset.dvd_prod_of_mem _ hmem)
  have he := Nat.odd_iff.mp hu
  rw [oddGeomParity (Nat.odd_iff.mp (ho.of_dvd_nat hd))] at he
  obtain ⟨j, hj⟩ : Even (n.factorization q) := Nat.even_iff.mpr (by omega)
  exact ⟨q ^ j, by rw [hj, pow_add]⟩

lemma halfSum {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ (a + a + 1)) = (p ^ (a + 1) + 1) * sigma 1 (p ^ a) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    show a + a + 1 + 1 = (a + 1) + (a + 1) by omega, Finset.sum_range_add]
  simp_rw [pow_add p (a + 1)]
  rw [← Finset.mul_sum]
  ring

theorem squareGap (n : ℕ) (hn : Nat.Perfect n) (ho : Odd n) :
    ∃ m p g : ℕ, 0 < m ∧ Odd m ∧ IsSquare m ∧ p.Prime ∧ Odd p ∧
      0 < g ∧ g ∣ m ∧ n = p ^ (m.factorization p + 1) * m ∧
      2 * m = (p ^ (m.factorization p + 1) + 1) * g ∧
      sigma 1 m = p ^ (m.factorization p + 1) * g := by
  have hs : sigma 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have hex : ∃ p : ℕ, p.Prime ∧ Odd (n.factorization p) := by
    by_contra h
    have he : Odd (sigma 1 n) := by
      rw [sigma_one_apply, Nat.sum_divisors ho.pos.ne']
      apply Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by decide)
      intro q hq
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
      rw [Nat.odd_iff, oddGeomParity (Nat.odd_iff.mp (ho.of_dvd_nat hd))]
      have hh : ¬ Odd (n.factorization q) := fun hq' => h ⟨q, hp, hq'⟩
      rw [Nat.odd_iff] at hh
      omega
    have := Nat.odd_iff.mp he
    omega
  obtain ⟨p, hp, hodd⟩ := hex
  have hpn : p ∣ n := by
    by_contra hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at hodd
    exact absurd hodd (by decide)
  have hop := ho.of_dvd_nat hpn
  obtain ⟨a, ha⟩ := hodd
  let t := n / p ^ n.factorization p
  have hnt : p ^ (a + a + 1) * t = n := by
    rw [show a + a + 1 = n.factorization p by omega]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hct : p.Coprime t := Nat.coprime_ordCompl hp hn.2.ne'
  have ht : Odd t := ho.of_dvd_nat (hnt ▸ dvd_mul_left t (p ^ (a + a + 1)))
  let m := p ^ a * t
  let A := p ^ (a + 1)
  have hom : Odd m := (hop.pow).mul ht
  have hA : Odd A := hop.pow
  have hfac : m.factorization p = a := by
    unfold m
    rw [Nat.factorization_mul (pow_pos hp.pos _).ne' ht.pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hct),
      hp.factorization_pow, Finsupp.single_eq_same, add_zero]
  have hnA : n = A * m := by
    unfold A m
    rw [← mul_assoc, ← pow_add, show a + 1 + a = a + a + 1 by omega, hnt]
  have heq : (A + 1) * sigma 1 m = A * (2 * m) := by
    calc
      _ = sigma 1 (p ^ (a + a + 1) * t) := by
        unfold m A
        rw [isMultiplicative_sigma.map_mul_of_coprime (hct.pow_left a),
          isMultiplicative_sigma.map_mul_of_coprime (hct.pow_left (a + a + 1)),
          halfSum hp, mul_assoc]
      _ = _ := by rw [hnt, hs, hnA]; ring
  have hd : A ∣ sigma 1 m := by
    rw [add_mul, one_mul] at heq
    exact (Nat.dvd_add_right (dvd_mul_right A (sigma 1 m))).mp
      (heq.symm ▸ dvd_mul_right A (2 * m))
  obtain ⟨g, hg⟩ := hd
  have hgap : 2 * m = (A + 1) * g := by
    apply Nat.eq_of_mul_eq_mul_left hA.pos
    rw [← heq, hg]
    ring
  obtain ⟨j, hj⟩ : Even (A + 1) := by
    rw [Nat.even_iff]
    have := Nat.odd_iff.mp hA
    omega
  have hmj : m = j * g := by rw [hj, add_mul] at hgap; omega
  have hgm : g ∣ m := ⟨j, hmj.trans (mul_comm j g)⟩
  have hog : Odd g := hom.of_dvd_nat hgm
  have hsq := square_of_odd_sigma hom (hg.symm ▸ hA.mul hog)
  refine ⟨m, p, g, hom.pos, hom, hsq, hp, hop, hog.pos, hgm, ?_⟩
  rw [hfac]
  exact ⟨hnA, hgap, hg⟩

lemma oddNext {m : ℕ} (hm : 0 < m) : Odd (a m) :=
  Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (sigma_pos 1 m hm.ne').ne')

lemma splitSigma (m : ℕ) :
    sigma 1 m = 2^(sigma 1 m).factorization 2 * a m :=
  (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

lemma totientGap {n : ℕ} (hn : 1 < n) : sigma 1 n * n.totient < n*n := by
  have pos : 0 < n := by omega
  let S := n.primeFactors
  let A (p : ℕ) := ∑ j ∈ Finset.range (n.factorization p + 1), p^j
  have pn (p) (hp : p ∈ S) : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have ne : S.Nonempty := ⟨n.minFac,Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd n,pos.ne'⟩⟩
  have fac (p) (hp : p ∈ S) : A p*(p-1)+1=p^n.factorization p*p := by
    have h := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel (pn p hp).one_lt.le, pow_succ] at h
    exact h
  have hcomp : (∏ p ∈ S, (A p*(p-1))) < ∏ p ∈ S, (p^n.factorization p*p) := by
    apply Finset.prod_lt_prod_of_nonempty _ _ ne
    · intro p hp
      have h := fac p hp
      have ho := (pn p hp).one_lt
      have : 1 < p^n.factorization p*p := by
        exact lt_of_lt_of_le ho (Nat.le_mul_of_pos_left _ (pow_pos (pn p hp).pos _))
      omega
    · intro p hp
      have := fac p hp
      omega
  have hs : sigma 1 n = ∏ p ∈ S, A p := by
    rw [sigma_one_apply,Nat.sum_divisors pos.ne']
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hs] at hcomp
  have hfac : (∏ p ∈ S, p ^ n.factorization p) = n := (Nat.prod_primeFactors_pow_factorization pos.ne').symm
  rw [hfac] at hcomp
  apply Nat.lt_of_mul_lt_mul_right (a:=∏ p ∈ S, p)
  calc
    _ = sigma 1 n * (n.totient * ∏ p ∈ S, p) := by ring
    _ = sigma 1 n * (n * ∏ p ∈ S, (p-1)) := by rw [show n.totient * (∏ p ∈ S, p) = _ from Nat.totient_mul_prod_primeFactors n]
    _ = (sigma 1 n * ∏ p ∈ S, (p-1))*n := by ring
    _ < (n * ∏ p ∈ S, p)*n := Nat.mul_lt_mul_of_pos_right hcomp pos
    _ = _ := by ring

theorem orbitIdentity (x : ℕ → ℕ) (step : ∀ i, x (i+1) = a (x i)) (k : ℕ) :
    (∏ i ∈ Finset.range k, sigma 1 (x i)) * x 0 =
      (∏ i ∈ Finset.range k, (2^(sigma 1 (x i)).factorization 2 * x i)) * x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,step k]
    rw [mul_right_comm _ (sigma 1 (x k)),ih]
    conv_lhs => rhs; rw [splitSigma]
    ring

theorem blockGap (x : ℕ → ℕ) (step : ∀ i, x (i+1) = a (x i))
    (big : ∀ i, 1 < x i) {k : ℕ} (hk : 0 < k) :
    x k * (∏ i ∈ Finset.range k, (2^(sigma 1 (x i)).factorization 2 * (x i).totient)) <
      x 0 * (∏ i ∈ Finset.range k, x i) := by
  let S := Finset.range k
  have xp (i) : 0 < x i := Nat.zero_lt_of_lt (big i)
  have pos : 0 < ∏ i ∈ S, x i := Finset.prod_pos fun i _ => xp i
  have less : (∏ i ∈ S, (sigma 1 (x i)*(x i).totient)) < ∏ i ∈ S, (x i*x i) :=
    Finset.prod_lt_prod_of_nonempty
      (fun i _ => Nat.mul_pos (sigma_pos 1 _ (xp i).ne') (Nat.totient_pos.mpr (xp i)))
      (fun i _ => totientGap (big i)) ⟨0,Finset.mem_range.mpr hk⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at less
  have t := Nat.mul_lt_mul_of_pos_right less (xp 0)
  have j := orbitIdentity x step k
  rw [Finset.prod_mul_distrib] at j
  rw [mul_right_comm _ (∏ i ∈ S, (x i).totient),j] at t
  rw [Finset.prod_mul_distrib]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (∏ i ∈ S, x i))
  exact lt_of_eq_of_lt (by unfold S; ring) (lt_of_lt_of_eq t (by unfold S; ring))

theorem tailMinimum (x : ℕ → ℕ) : ∃ t, ∀ i, x t ≤ x (i+t) := by
  classical
  have ex : ∃ m, ∃ i, x i = m := ⟨_,0,rfl⟩
  obtain ⟨t,ht⟩ := Nat.find_spec ex
  exact ⟨t,fun i => ht.le.trans (Nat.find_min' ex (m:=x (i+t)) ⟨_,rfl⟩)⟩

theorem escapes (x : ℕ → ℕ) (inj : Function.Injective x) (B : ℕ) :
    ∃ N, ∀ i ≥ N, B < x i := by
  have f : Set.Finite (x ⁻¹' Set.Iic B) := (Set.finite_Iic B).preimage inj.injOn
  obtain ⟨u,hu⟩ := f.bddAbove
  refine ⟨u+1,?_⟩
  intro i hi
  by_contra! h
  have : i ≤ u := hu (show i ∈ x ⁻¹' Set.Iic B from h)
  omega

theorem repeated (x : ℕ → ℕ) (step : ∀ i, x (i+1)=a (x i))
    (rep : ¬ Function.Injective x) :
    ∃ t r : ℕ, 0 < r ∧ x (r+t)=x t ∧
      (∀ i, x t ≤ x (i+t)) ∧
      ∀ i j, i < j → j < r → x (i+t) ≠ x (j+t) := by
  classical
  have same (i j : ℕ) (h : x i = x j) (k : ℕ) : x (k+i) = x (k+j) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Nat.succ_add,Nat.succ_add,step,step,ih]
  have coll : ∃ i j, i < j ∧ x i = x j := by
    by_contra! no
    apply rep
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (no i j h he).elim
    · exact h
    · exact (no j i h he.symm).elim
  obtain ⟨b,c,hbc,eq⟩ := coll
  obtain ⟨j,minj⟩ := tailMinimum (fun i => x (i+b))
  let t := j+b
  have loop : ∃ r, 0 < r ∧ x (r+t)=x t := by
    refine ⟨c-b,by omega,?_⟩
    rw [show c-b+t=j+c by unfold t;omega]
    exact (same _ _ eq j).symm
  let r := Nat.find loop
  obtain ⟨rp,hr⟩ := Nat.find_spec loop
  change 0 < r at rp
  change x (r+t)=x t at hr
  refine ⟨t,r,rp,hr,?_,?_⟩
  · intro i
    simpa only [t,add_assoc] using minj i
  · intro i k hik hkr he
    have l := same _ _ he (r-k)
    rw [show r-k+(k+t)=r+t by omega,hr,
        show r-k+(i+t)=(r-k+i)+t by omega] at l
    have : r ≤ r-k+i := Nat.find_min' loop ⟨by omega,l⟩
    omega

/-- Odd perfect fixed points reduced to a square with a prescribed deficiency. -/
def H1 : Prop :=
  ∀ m p g : ℕ, 0 < m → Odd m → IsSquare m → p.Prime → Odd p →
    0 < g → g ∣ m →
    let A := p ^ (m.factorization p + 1)
    2*m = (A+1)*g → 2*(A*m).totient < A*m → sigma 1 m ≠ A*g

/-- Higher powers of two, with the strict support restriction. -/
def H2 : Prop :=
  ∀ n b : ℕ, 1 < n → Odd n → 2 ≤ b →
    2^b * (∏ p ∈ n.primeFactors, (p-1)) < (∏ p ∈ n.primeFactors, p) →
    sigma 1 n ≠ 2^b*n

/-- A simple cycle rooted at its least vertex. -/
def H3 : Prop :=
  ∀ (x : ℕ → ℕ) (r : ℕ), 1 < r → x r = x 0 →
    (∀ i j, i < j → j < r → x i ≠ x j) →
    (∀ i < r, Odd (x i) ∧ 1 < x i ∧ x 0 ≤ x i ∧ x (i+1) = a (x i)) →
    (∏ i ∈ Finset.range r, sigma 1 (x i)) =
      (∏ i ∈ Finset.range r, (2^(sigma 1 (x i)).factorization 2 * x i)) →
    (∀ k : ℕ, 0 < k → k ≤ r →
      x k * (∏ i ∈ Finset.range k, (2^(sigma 1 (x i)).factorization 2 * (x i).totient)) <
        x 0 * (∏ i ∈ Finset.range k, x i)) → False

/-- For injective paths starting at a strict tail minimum above some
threshold, it suffices that the product ratio be bounded on a subsequence. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ x : ℕ → ℕ, B < x 0 → Function.Injective x →
    (∀ i, Odd (x i) ∧ 1 < x i ∧ x (i+1) = a (x i)) →
    (∀ i : ℕ, 0 < i → x 0 < x i) →
    (∀ k : ℕ, 0 < k →
      x k * (∏ i ∈ Finset.range k, (2^(sigma 1 (x i)).factorization 2 * (x i).totient)) <
        x 0 * (∏ i ∈ Finset.range k, x i)) →
    ∃ C : ℕ, ∀ N : ℕ, ∃ k ≥ N,
      (∏ i ∈ Finset.range k, x i) ≤
        C * (∏ i ∈ Finset.range k, (2^(sigma 1 (x i)).factorization 2 * (x i).totient))

lemma noFixed (h1 : H1) (h2 : H2) (n : ℕ) (hn : 1 < n) (ho : Odd n) (he : a n = n) :
    False := by
  let b := (sigma 1 n).factorization 2
  have sig : sigma 1 n = 2^b * n := by
    have h := splitSigma n
    rw [he] at h
    exact h
  have phi : 2^b*n.totient < n := by
    have h := totientGap hn
    rw [sig,mul_right_comm] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have pos : 0 < n := ho.pos
  have bp : 0 < b := by
    by_contra! h
    have sub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
      intro j hj
      rw [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd _,pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _,pos.ne'⟩
    have hle : 1+n ≤ sigma 1 n := by
      rw [sigma_one_apply]
      have z := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => x) sub (fun _ _ _ => Nat.zero_le _)
      simpa only [Finset.sum_insert (show (1:ℕ) ∉ ({n} : Finset ℕ) by simp [hn.ne]),
        Finset.sum_singleton] using z
    rw [show b=0 by omega,pow_zero,one_mul] at sig
    omega
  by_cases hb : b=1
  · rw [hb,pow_one] at sig phi
    have per : Nat.Perfect n := (Nat.perfect_iff_sum_divisors_eq_two_mul pos).mpr
      (by rw [← sigma_one_apply];exact sig)
    obtain ⟨m,p,g,mp,mo,ms,pp,po,gp,gd,eq,gap,sm⟩ := squareGap n per ho
    rw [eq] at phi
    exact h1 m p g mp mo ms pp po gp gd gap phi sm
  · apply h2 n b hn ho (by omega) _ sig
    have z : 0 < ∏ p ∈ n.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
    have t := Nat.mul_lt_mul_of_pos_right phi z
    rw [mul_assoc,Nat.totient_mul_prod_primeFactors,← mul_assoc,mul_right_comm,
      mul_comm n (∏ p ∈ n.primeFactors, p)] at t
    exact Nat.lt_of_mul_lt_mul_right t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a161942.main := by
  intro h1 h2 h3 h4 n hn
  by_contra! never
  let z (i : ℕ) := a^[i+1] n
  have pos (i : ℕ) : 0 < a^[i] n := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (oddNext ih).pos
  have odd (i : ℕ) : Odd (z i) := by
    unfold z
    rw [Function.iterate_succ_apply']
    exact oddNext (pos i)
  have big (i : ℕ) : 1 < z i := by
    have h : z i ≠ 1 := never (i+1)
    have := (odd i).pos
    omega
  have step (i : ℕ) : z (i+1) = a (z i) := Function.iterate_succ_apply' a _ n
  by_cases inj : Function.Injective z
  · obtain ⟨B,cap⟩ := h4
    obtain ⟨j,hj⟩ := escapes z inj B
    obtain ⟨u,hu⟩ := tailMinimum (fun i => z (i+j))
    let x (i : ℕ) := z (i+u+j)
    have xi : Function.Injective x := by
      intro i k h
      have := inj h
      omega
    have xb (i) : 1 < x i := big _
    have xs (i) : x (i+1)=a (x i) := by unfold x; rw [show i+1+u+j=i+u+j+1 by omega,step]
    have low (i) (hi : 0 < i) : x 0 < x i := by
      have h : x 0 ≤ x i := by simpa only [x,zero_add] using hu i
      exact lt_of_le_of_ne h (fun e => hi.ne (xi e))
    obtain ⟨C,hC⟩ := cap x (hj _ (by omega)) xi (fun i => ⟨odd _,xb i,xs i⟩)
      low (fun _ h => blockGap x xs xb h)
    obtain ⟨N,hN⟩ := escapes x xi (x 0*C)
    obtain ⟨k,hk,small⟩ := hC (N+1)
    have high := hN k (by omega)
    have t := lt_of_lt_of_le (blockGap x xs xb (show 0 < k by omega)) (Nat.mul_le_mul_left (x 0) small)
    rw [← mul_assoc (x 0) C] at t
    exact (not_lt_of_ge high.le) (Nat.lt_of_mul_lt_mul_right t)
  · obtain ⟨t,r,rp,hr,least,simple⟩ := repeated z step inj
    let x (i : ℕ) := z (i+t)
    have xs (i) : x (i+1)=a (x i) := by unfold x; rw [show i+1+t=i+t+1 by omega,step]
    have xb (i) : 1 < x i := big _
    have eq : x r=x 0 := by simpa only [x,zero_add] using hr
    by_cases h : r=1
    · rw [h,xs 0] at eq
      exact noFixed h1 h2 (x 0) (xb 0) (odd _) eq
    have minx (i) : x 0 ≤ x i := by simpa only [x,zero_add] using least i
    apply h3 x r (by omega) eq simple (fun i _ => ⟨odd _,xb i,minx i,xs i⟩) _
      (fun _ hk _ => blockGap x xs xb hk)
    have prod := orbitIdentity x xs r
    rw [eq] at prod
    exact Nat.eq_of_mul_eq_mul_right (odd (0+t)).pos prod

end OMA.R_oeis_a161942_R3
