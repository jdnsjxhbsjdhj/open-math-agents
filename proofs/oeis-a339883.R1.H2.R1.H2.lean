import OMAReductions.R_oeis_a339883_R1_H2_R1
import Mathlib

/-!
# A sharp two-point gap for A339883

Credit: @William7743 with OpenAI Codex. Source: https://oeis.org/A339883 .
Sudharsan Rajendiran formalized the problem. In the other branch of this
project @PythonProgrammer77 has a four-input proof of the odd-start
divisibility result, including the case here:
https://github.com/lefttosolve2/open-math-agents/pull/191371 .

Here we give a different argument using only two inputs. Suppose n,m are
coprime, both are 3 modulo 4, and have equal totients not divisible by 8.
If p is the least prime of n and is smaller than the least prime of m,
then n >= m+p^2-1, which is more than the distance 12 used below.

The key calculation is in gap. Writing n=pqA, m=rsB with p<r<2p,
one gets s-1=Aa and q-1=Bb. The two quotients are even and b>a. The
identity n-m=pA-rB+AB(b-a) gives a gap immediately. In the progression,
just use the two terms that are 3 modulo 4. Their distance is 12.
-/

namespace PhiPair
open Nat

variable {n m p q r s A B : ℕ}

lemma odd_divisor (odd : Odd n) (dv : p ∣ n) : Odd p := odd.of_dvd_nat dv

/-- Split off the full power of a prime factor. -/
lemma remove_first (pp : p.Prime) (pd : p ∣ n) (n0 : n ≠ 0) :
    ∃ a v : ℕ, ¬p ∣ v ∧ n=p^(a+1)*v ∧ n.totient=p^a*(p-1)*v.totient := by
  obtain ⟨_|a,v,ne,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 _ pp.ne_one
  · simp_all
  exact ⟨a,v,ne,rfl,by rw [Nat.totient_mul ((pp.coprime_iff_not_dvd.mpr ne).pow_left _),Nat.totient_prime_pow_succ pp]⟩

lemma at_least_five (h : n%4=3) (three : ¬3 ∣ n) : 5 ≤ n.minFac := by
  have := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have := Nat.odd_iff.mp (odd_divisor (Nat.odd_iff.mpr (by omega : n%2=1)) (Nat.minFac_dvd n))
  have : n.minFac ≠ 3 := fun e => three (e ▸ Nat.minFac_dvd n)
  omega

lemma twice_minus (op : Odd p) : 2 ∣ p-1 := by
  rw [Nat.odd_iff] at op
  omega

/-- If 4 does not divide the totient, the input is a prime power with
odd exponent. In the other case the extra multiplicity A must be
nontrivial since two primes congruent to 3 mod 4 give product 1 mod 4. -/
theorem classify (mn : n%4=3) (bad : ¬8 ∣ n.totient) :
    let p := n.minFac
    (¬4 ∣ n.totient ∧ ∃ A : ℕ, n=p*A ∧ n.totient=(p-1)*A ∧ (A=1 ∨ p*p ≤ A)) ∨
    (4 ∣ n.totient ∧ ∃ q A : ℕ, p < q ∧ Odd q ∧ p ≤ A ∧
      n=p*q*A ∧ n.totient=(p-1)*(q-1)*A) := by
  intro p
  have no : Odd n := Nat.odd_iff.mpr (by omega)
  have op : Odd p := odd_divisor no (Nat.minFac_dvd n)
  obtain ⟨a,v,ne,eq,phi⟩ := remove_first (p := p) (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n) (by omega)
  have dv := Dvd.intro_left _ eq.symm
  have vo := odd_divisor no dv
  by_cases one : v=1
  · subst one
    rw [mul_one] at eq
    rw [Nat.totient_one,mul_one] at phi
    rw [eq,pow_succ] at mn
    have := Nat.odd_iff.mp op
    have := Nat.odd_iff.mp (op.pow : Odd (p^a))
    have pt : p%4=3 := by
      by_contra
      rw [Nat.mul_mod,Nat.pow_mod,show p%4=1 by omega,one_pow] at mn
      omega
    refine .inl ⟨by rw [phi,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,show (p-1)%4=2 by omega]; omega,
      p^a,eq.trans (pow_succ' _ _),phi.trans (mul_comm _ _),?_⟩
    rcases a with _|_|a
    · simp
    · simp [Nat.mul_mod,pt] at mn
    exact .inr (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by omega))
  let q := v.minFac
  obtain ⟨b,z,_,ez,pz⟩ := remove_first (p := q) (Nat.minFac_prime one) (Nat.minFac_dvd v) vo.pos.ne'
  have oq : Odd q := odd_divisor vo (Nat.minFac_dvd v)
  have unit : z=1 := by
    by_contra
    have := Nat.odd_iff.mp (odd_divisor vo (Dvd.intro_left _ ez.symm))
    apply bad
    rw [phi,pz]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (twice_minus op) _)
      (mul_dvd_mul (dvd_mul_of_dvd_right (twice_minus oq) _) (even_iff_two_dvd.mp (Nat.totient_even (by omega))))
  subst unit
  have en : n=p*q*(p^a*q^b) := by rw [eq,ez]; ring
  have et : n.totient=(p-1)*(q-1)*(p^a*q^b) := by rw [phi,pz,Nat.totient_one]; ring
  have A1 : p^a*q^b ≠ 1 := by
    intro h
    rw [h] at en et
    rw [Nat.odd_iff] at op oq
    have pe : p%4=3 := by
      by_contra
      exact bad (et ▸ dvd_mul_of_dvd_left (mul_dvd_mul (by omega : 4 ∣ p-1) (by omega : 2 ∣ q-1)) _)
    have qe : q%4=3 := by
      by_contra
      exact bad (et ▸ dvd_mul_of_dvd_left (mul_dvd_mul (by omega : 2 ∣ p-1) (by omega : 4 ∣ q-1)) _)
    rw [en,mul_one,Nat.mul_mod,pe,qe] at mn
    omega
  have an := Dvd.intro_left _ en.symm
  exact .inr ⟨et ▸ dvd_mul_of_dvd_left (mul_dvd_mul (twice_minus op) (twice_minus oq)) _,q,_,
    lt_of_le_of_ne (Nat.minFac_le_of_dvd (Nat.minFac_prime one).two_le ((Nat.minFac_dvd v).trans dv))
      fun e => ne (e ▸ Nat.minFac_dvd v),
    oq,Nat.minFac_le_of_dvd (by have := Nat.pos_of_dvd_of_pos an (by omega); omega) an,en,et⟩

lemma below_first (odd : Odd n) (dv : A ∣ n) (op : Odd r)
    (rp : 1 < r) (close : r < 2*n.minFac) :
    A.Coprime (r-1) := Nat.coprime_of_dvd fun k kp ka kr => by
  have := Nat.minFac_le_of_dvd kp.two_le (ka.trans dv)
  have := Nat.le_of_dvd (by omega) ((Nat.coprime_two_left.mpr (odd_divisor odd (ka.trans dv))).mul_dvd_of_dvd_of_dvd
    (twice_minus op) kr)
  omega

lemma prime_power_gap (cp : n.Coprime m) (p3 : 5 ≤ p) (pr : p < r)
    (nx : n=p*A) (my : m=r*B)
    (ea : A=1 ∨ p*p ≤ A) (eb : B=1 ∨ r*r ≤ B)
    (tot : (p-1)*A=(r-1)*B) :
    m+p*p ≤ n+1 := by
  have := Nat.le_of_dvd (by omega) ((cp.of_dvd (Dvd.intro_left _ nx.symm) (Dvd.intro_left _ my.symm)).symm.dvd_of_dvd_mul_right
    (Dvd.intro_left _ tot.symm))
  obtain rfl := eb.resolve_right (by have := Nat.le_mul_self r; omega)
  have := ea.resolve_left (by rintro rfl; omega)
  rw [Nat.sub_one_mul] at tot
  omega

lemma even_quotient {b : ℕ} (op : Odd A) (oq : Odd q) (eq : q-1=A*b) : 2 ∣ b :=
  (Nat.coprime_two_left.mpr op).dvd_of_dvd_mul_left (eq ▸ twice_minus oq)

lemma compare_quotients {a b : ℕ} (p3 : 5 ≤ p) (pr : p < r) (ap : 0 < a)
    (ea : 2 ∣ a) (eb : 2 ∣ b) (eq : (p-1)*b=(r-1)*a) :
    a+2 ≤ b ∧ p*b+a=r*a+b := by
  zify [(by omega : 1 ≤ p),(by omega : 1 ≤ r)] at eq
  have : a < b := by nlinarith
  exact ⟨by omega, by linarith⟩

/-- If the smaller least prime is p and r<2p, all divisors of a
repeated factor on one side avoid the smaller prime minus one on the
other side. The two quotients are even and differ by at least two.
If r ≥ 2p, the totient ratio alone gives the gap. -/
lemma gap (cp : n.Coprime m) (no : Odd n) (mo : Odd m)
    (np : n.minFac=p) (mr : m.minFac=r) (p3 : 5 ≤ p) (pr : p < r)
    (pq : p < q) (rs : r < s) (pa : p ≤ A)
    (qo : Odd q) (so : Odd s)
    (nx : n=p*q*A) (my : m=r*s*B)
    (tot : (p-1)*(q-1)*A=(r-1)*(s-1)*B) :
    m+p*A ≤ n := by
  by_cases near : r < 2*p
  · have an := Dvd.intro_left _ nx.symm
    have bm := Dvd.intro_left _ my.symm
    have cop := cp.of_dvd an bm
    obtain ⟨a,ea⟩ := (below_first no an (odd_divisor mo (mr ▸ m.minFac_dvd : r ∣ m)) (by omega)
      (by omega)).dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right (Dvd.intro_left _ tot))
    obtain ⟨b,eb⟩ := (below_first mo bm (odd_divisor no (np ▸ n.minFac_dvd : p ∣ n)) (by omega)
      (by omega)).dvd_of_dvd_mul_left (cop.symm.dvd_of_dvd_mul_right (Dvd.intro_left _ tot.symm))
    obtain ⟨gap,bal⟩ := compare_quotients p3 pr (by rcases a with _|_ <;> omega)
      (even_quotient (odd_divisor no an) so ea) (even_quotient (odd_divisor mo bm) qo eb)
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega : 0 < A) (Nat.pos_of_dvd_of_pos bm mo.pos))
        (by rw [eb,ea] at tot; linarith))
    rw [nx,my,show q=B*b+1 by omega,show s=A*a+1 by omega]
    linarith [Nat.mul_le_mul_left (A*B) gap, Nat.mul_le_mul_right B (by omega : r ≤ 2*A), congrArg (A*B*·) bal]
  have := congrArg (p*·) tot
  have := Nat.mul_le_mul_right B (Nat.mul_le_mul_right s (by omega : 2*p ≤ r))
  have := Nat.mul_le_mul_right B (Nat.mul_le_mul_left r (by omega : 2*p ≤ s))
  have := Nat.zero_le (p*B)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p-1)
  subst nx my
  zify [(by omega : 1 ≤ p),(by omega : 1 ≤ q),(by omega : 1 ≤ r),(by omega : 1 ≤ s)] at *
  linarith

/-- Only two inputs occur here. Unless eight divides the totient, the
integer with smaller least prime p is larger by at least p²-1 ≥ 24. -/
theorem oriented (cn : n%4=3) (cm : m%4=3) (tn : ¬3 ∣ n)
    (cop : n.Coprime m) (same : n.totient=m.totient)
    (bad : ¬8 ∣ n.totient) (order : n.minFac < m.minFac) :
    m+24 ≤ n := by
  have p5 := at_least_five cn tn
  rcases classify cn bad with ⟨low,A,nx,phiN,ea⟩|⟨high,q,A,pq,qo,pa,nx,phiN⟩ <;>
    rcases classify cm (same ▸ bad) with ⟨low',B,my,phiM,eb⟩|⟨high',s,B,rs,so,_,my,phiM⟩
  · have := prime_power_gap cop p5 order nx my ea eb (phiN ▸ phiM ▸ same)
    have := Nat.mul_le_mul p5 p5
    omega
  · exact (low (same ▸ high')).elim
  · exact (low' (same ▸ high)).elim
  have := gap cop (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) rfl rfl p5 order pq rs pa qo so
    nx my (phiN ▸ phiM ▸ same)
  have := Nat.mul_le_mul p5 (p5.trans pa)
  omega

lemma twelve (cn : n%4=3) (tn : ¬3 ∣ n) (he : (n+12).totient=n.totient) :
    8 ∣ n.totient := by
  have cop : n.Coprime (n+12) := Nat.coprime_of_dvd fun p pp pd pn => by
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right pd).mp pn)
    have := pp.two_le
    interval_cases p <;> omega
  have dis : n.minFac ≠ (n+12).minFac := fun h => (Nat.minFac_prime (by omega : n ≠ 1)).ne_one
    (Nat.eq_one_of_dvd_coprimes cop (Nat.minFac_dvd n) (h ▸ Nat.minFac_dvd _))
  by_contra bad
  rcases lt_or_gt_of_ne dis with lt|gt
  · have := oriented cn (by omega) tn cop he.symm bad lt
    omega
  have := oriented (by omega) cn (by omega) cop.symm he (he ▸ bad) gt
  omega

end PhiPair

theorem OMA.solution : OMA.R_oeis_a339883_R1_H2_R1.H2 := by
  rintro n ⟨_,s1,s2,s3⟩ three odd _
  by_cases z : n%4=3
  · exact PhiPair.twelve z three s2
  rw [Nat.odd_iff] at odd
  rw [← s1]
  exact PhiPair.twelve (by omega) (by omega) (by rw [show n+6+12=n+18 by omega,s1,s3])
