import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @Cylonyx

/-!
For the cubic summand, the small weighted defect gives a finite collection
of integral Mordell curves. The finite prime certificates are proved here.
The completeness input for the 27 pairs comes from Bennett and Ghadermarzi,
*Mordell's equation: a classical approach*, with the corrected tables.
https://doi.org/10.1112/S1461157015000182
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-- The corridor defect maps to a Mordell curve with small coefficient. -/
private theorem corridor_mordell_identity (A B : ℤ) :
    (117 * B ^ 2) ^ 2 = (39 * A) ^ 3 - 4563 * (13 * A ^ 3 - 3 * B ^ 4) := by
  ring

/-- The singular zero-defect case is impossible for coprime bases.
Modulo 3 first forces 3|A; modulo 27 then forces 3|B. -/
private theorem corridor_zero_not_coprime (A B : ℕ)
    (h : 13 * A ^ 3 = 3 * B ^ 4) (hcop : Nat.Coprime A B) : False := by
  have hmod := congrArg (fun n : ℕ => n % 27) h
  have hsmall : ∀ a b : Fin 27,
      (13 * a.val ^ 3) % 27 = (3 * b.val ^ 4) % 27 →
      a.val % 3 = 0 ∧ b.val % 3 = 0 := by decide
  have hh : (13 * (A % 27) ^ 3) % 27 = (3 * (B % 27) ^ 4) % 27 := by
    simpa only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using hmod
  have hab := hsmall ⟨A % 27, Nat.mod_lt _ (by decide)⟩
    ⟨B % 27, Nat.mod_lt _ (by decide)⟩ hh
  simp only [Nat.mod_mod_of_dvd A (by decide : 3 ∣ 27),
    Nat.mod_mod_of_dvd B (by decide : 3 ∣ 27)] at hab
  have hg : 3 ∣ Nat.gcd A B := Nat.dvd_gcd
    (Nat.dvd_of_mod_eq_zero hab.1) (Nat.dvd_of_mod_eq_zero hab.2)
  rw [hcop] at hg
  norm_num at hg

/-- A prime occurring to exponent one or two excludes every power exponent ≥3. -/
private theorem prime_obstruction_no_power (n C z p : ℕ) (hp : Nat.Prime p)
    (hpn : p ∣ n) (hp3 : ¬ p ^ 3 ∣ n) (hz : 3 ≤ z) (heq : n = C ^ z) : False := by
  have hc : p ∣ C := hp.dvd_of_dvd_pow (heq ▸ hpn)
  apply hp3
  rw [heq]
  exact (pow_dvd_pow_of_dvd hc 3).trans (pow_dvd_pow C hz)

set_option maxRecDepth 8192 in
/-- Prime-divisibility certificates; the two large primes use `norm_num`. -/
private theorem corridorPairs_prime_obstruction (A B : ℕ) (hmem : (A,B) ∈ ({(1,1), (1,2), (1,3), (1,4), (1,5), (2,1), (2,3), (2,5),
   (3,1), (3,2), (3,4), (3,5), (4,1), (4,3), (4,5),
   (5,1), (5,2), (5,3), (5,4), (6,5), (7,6), (8,7),
   (13,10), (15,11), (17,12), (29,18), (107,48)} : Finset (ℕ × ℕ))) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ A ^ 3 + B ^ 4 ∧ ¬ p ^ 3 ∣ A ^ 3 + B ^ 4 := by
  have hprimes : Nat.Prime 12197 ∧ Nat.Prime 6533459 := by norm_num
  have hcert : ∀ ab : ℕ × ℕ, ab ∈ ({(1,1), (1,2), (1,3), (1,4), (1,5), (2,1), (2,3), (2,5),
   (3,1), (3,2), (3,4), (3,5), (4,1), (4,3), (4,5),
   (5,1), (5,2), (5,3), (5,4), (6,5), (7,6), (8,7),
   (13,10), (15,11), (17,12), (29,18), (107,48)} : Finset (ℕ × ℕ)) →
      ∃ p ∈ ({2,3,5,11,13,17,29,43,89,257,283,563,12197,6533459} : Finset ℕ),
        (p = 12197 ∨ p = 6533459 ∨ Nat.Prime p) ∧
          p ∣ ab.1 ^ 3 + ab.2 ^ 4 ∧ ¬ p ^ 3 ∣ ab.1 ^ 3 + ab.2 ^ 4 := by decide
  obtain ⟨p, _, hp, hpn, hp3⟩ := hcert (A,B) hmem
  refine ⟨p, ?_, hpn, hp3⟩
  rcases hp with rfl | rfl | hp
  · exact hprimes.1
  · exact hprimes.2
  · exact hp

/-- The finite manual list contains no perfect power of exponent ≥3. -/
private theorem corridorPairs_no_power (A B C z : ℕ) (hmem : (A,B) ∈ ({(1,1), (1,2), (1,3), (1,4), (1,5), (2,1), (2,3), (2,5),
   (3,1), (3,2), (3,4), (3,5), (4,1), (4,3), (4,5),
   (5,1), (5,2), (5,3), (5,4), (6,5), (7,6), (8,7),
   (13,10), (15,11), (17,12), (29,18), (107,48)} : Finset (ℕ × ℕ)))
    (hz : 3 ≤ z) : A ^ 3 + B ^ 4 ≠ C ^ z := by
  obtain ⟨p, hp, hpn, hp3⟩ := corridorPairs_prime_obstruction A B hmem
  exact prime_obstruction_no_power (A ^ 3 + B ^ 4) C z p hp hpn hp3 hz

/- Lebesgue’s square-plus-one proof, using the Gaussian argument adapted
   in PR #221976 from the earlier quartic treatment in PR #33118. -/
namespace SquarePlusOne

open Zsqrtd

private theorem fourth_of_unit (e : GaussianIntˣ) : (e:GaussianInt)^4=1 := by
  have prove (v : GaussianInt) (h : IsUnit v) : v^4=1 := by
    obtain ⟨a,b⟩ := v
    have n := (norm_eq_one_iff' (by decide) (⟨a,b⟩:GaussianInt)).mpr h
    change a*a-(-1)*b*b=1 at n
    have al : -1≤a := by nlinarith [sq_nonneg b]
    have ar : a≤1 := by nlinarith [sq_nonneg b]
    have bl : -1≤b := by nlinarith [sq_nonneg a]
    have br : b≤1 := by nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> norm_num at n <;> decide
  exact prove e e.isUnit

private theorem gaussian_square_plus_one_root {x y k : ℕ} (hy : Odd y) (hk : Odd k)
    (he : x ^ 2 + 1 = y ^ k) :
    ∃ w : GaussianInt, w ^ k = ⟨1, (x : ℤ)⟩ := by
  let _ := IsBezout.toGCDDomain GaussianInt
  let z : GaussianInt := ⟨1, (x : ℤ)⟩
  have hcop : IsCoprime ((y : GaussianInt) ^ k) 2 := by
    have hc := (Nat.coprime_two_right.mpr hy).isCoprime
    simpa using (hc.pow_left (m := k)).map (Int.castRingHom GaussianInt)
  have hnorm : z.norm = (y : ℤ) ^ k := by
    have h : (x : ℤ) ^ 2 + 1 = (y : ℤ) ^ k := by exact_mod_cast he
    simp only [norm_def, z]
    linear_combination h
  have hfac : z * star z = (y : GaussianInt) ^ k := by
    rw [← norm_eq_mul_conj, hnorm, Int.cast_pow]
    rfl
  have hsum : z + star z = 2 := by
    apply Zsqrtd.ext <;> simp [z]
  have hrel : IsRelPrime z (star z) := by
    intro d hd hs
    apply hcop.isRelPrime
    · rw [← hfac]
      exact hd.trans (dvd_mul_right _ _)
    · exact hsum ▸ dvd_add hd hs
  obtain ⟨d, e, heq⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hrel) hfac
  refine ⟨d * (e : GaussianInt) ^ k, ?_⟩
  have heroot : ((e : GaussianInt) ^ k) ^ k = e := by
    obtain ⟨j, rfl⟩ := hk
    rw [← pow_mul, show (2*j+1)*(2*j+1) = 4*(j*j+j)+1 by ring,
      pow_succ, pow_mul, fourth_of_unit, one_pow, one_mul]
  simpa only [mul_pow, heroot, z] using heq

private theorem re_dvd_odd_pow_re (z : GaussianInt) (k : ℕ) :
    z.re ∣ (z ^ (2 * k + 1)).re := by
  have hi : z.re ∣ (z ^ (2 * k)).im := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, im_mul, pow_two, im_mul]
      exact dvd_add (dvd_mul_of_dvd_right
        (dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)) _) (dvd_mul_of_dvd_left ih _)
  rw [pow_succ, re_mul]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _)

private theorem mul_coords (a b c d : ℤ) :
    Zsqrtd.mk (d := -1) a b * Zsqrtd.mk (d := -1) c d =
      Zsqrtd.mk (d := -1) (a*c-b*d) (a*d+b*c) := by
  apply Zsqrtd.ext <;> dsimp
  ring

/-- Squaring doubles the scale of the first nonzero real correction. Its
coefficient stays odd, which prevents cancellation in the last multiplication. -/
private theorem even_power_shape (h : ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ s a b : ℤ, 0 < s ∧ (Zsqrtd.mk (d := -1) 1 (2*h))^(2*k) =
      Zsqrtd.mk (d := -1) (1+4*s*h^2*(2*a+1)) (4*s*h*b) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases one : k=1
    · subst k
      refine ⟨1,-1,1,by decide,?_⟩
      rw [show 2*1=2 by decide,sq (Zsqrtd.mk (d := -1) 1 (2*h)),mul_coords]
      apply Zsqrtd.ext <;> dsimp <;> ring
    · let m := k/2
      have hm : 0 < m := by dsimp [m]; omega
      obtain ⟨s,a,b,hs,old⟩ := ih m (by dsimp [m]; omega) hm
      let A := a+s*(h^2*(2*a+1)^2-b^2)
      let B := b*(1+4*s*h^2*(2*a+1))
      have dbl : (Zsqrtd.mk (d := -1) 1 (2*h))^(2*(2*m)) =
          Zsqrtd.mk (d := -1) (1+4*(2*s)*h^2*(2*A+1)) (4*(2*s)*h*B) := by
        rw [show 2*(2*m)=(2*m)*2 by omega,pow_mul,old,sq,mul_coords]
        dsimp [A,B]
        congr 1 <;> ring
      have halves : k=2*m ∨ k=2*m+1 := by dsimp [m]; omega
      rcases halves with eq | eq
      · exact ⟨2*s,A,B,by omega,eq ▸ dbl⟩
      · refine ⟨1,s*(2*A+1)*(1-4*h^2)-1-4*s*B,
            1+8*s*h^2*(2*A+1)+2*s*B*(1-4*h^2),by decide,?_⟩
        rw [show 2*k=2*(2*m)+2 by omega, pow_add, dbl,
          sq (Zsqrtd.mk (d := -1) 1 (2*h)), mul_coords, mul_coords]
        congr 1 <;> ring

private theorem odd_power_real {h : ℤ} (hh : h ≠ 0) {k : ℕ} (hk : 0 < k) :
    let w := (Zsqrtd.mk (d := -1) 1 (2*h))^(2*k+1)
    w.re ≠ 1 ∧ w.re ≠ -1 := by
  obtain ⟨s,a,b,hs,shape⟩ := even_power_shape h k hk
  rw [pow_succ,shape,mul_coords]
  dsimp
  have hn : 2*a+1-2*b ≠ 0 := by omega
  have realpart : (1+4*s*h^2*(2*a+1))*1-4*s*h*b*(2*h) =
      1+4*(s*h^2*(2*a+1-2*b)) := by ring
  rw [realpart]
  have : s*h^2*(2*a+1-2*b) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (pow_ne_zero _ hh)) hn
  omega

/-- A nonzero even square plus one cannot equal an odd power of an odd base. -/
theorem square_plus_one_ne_odd_pow {x y n : ℕ} (hx : 0 < x) (ex : Even x)
    (hy : Odd y) (hn : 2 < n) (odd : Odd n) : x ^ 2 + 1 ≠ y ^ n := by
  intro he
  obtain ⟨z, power⟩ := gaussian_square_plus_one_root hy odd he
  obtain ⟨k,pk⟩ := odd
  have hk : 0<k := by omega
  have hz : z ^ (2*k+1) = Zsqrtd.mk (d := -1) 1 (x : ℤ) := by
    simpa only [pk] using power
  have div : z.re ∣ 1 := by simpa only [hz] using re_dvd_odd_pow_re z k
  have signs := Int.isUnit_iff.mp (isUnit_of_dvd_one div)
  have norm : z.norm^(2*k+1) = 1+(x:ℤ)^2 := by
    change (Zsqrtd.normMonoidHom z)^(2*k+1) = _
    rw [←map_pow,hz]
    change 1*1-(-1:ℤ)*(x:ℤ)*(x:ℤ) = _
    ring
  have normOdd : Odd z.norm := (Int.odd_pow' (by omega : 2*k+1 ≠ 0)).mp (by
    obtain ⟨j,hj⟩ := ex
    rw [norm,hj]
    exact ⟨2*(j:ℤ)^2,by push_cast; ring⟩)
  have eb : Even z.im := by
    obtain ⟨j,even | odd⟩ := Int.even_or_odd' z.im
    · exact ⟨j,by omega⟩
    · obtain ⟨t,ht⟩ := normOdd
      change z.re*z.re-(-1)*z.im*z.im=2*t+1 at ht
      rcases signs with unit | unit <;> rw [unit,odd] at ht <;> ring_nf at ht <;> omega
  obtain ⟨h,hh⟩ := eb
  have him : z.im=2*h := by omega
  have hne : h ≠ 0 := by
    rintro rfl
    have zeq : z=(z.re:GaussianInt) := Zsqrtd.ext (by simp) (by simp [him])
    have bad := congrArg Zsqrtd.im hz
    rw [zeq,←Int.cast_pow,Zsqrtd.im_intCast] at bad
    change 0=(x:ℤ) at bad
    omega
  rcases signs with pos | neg
  · have zeq : z=Zsqrtd.mk (d := -1) 1 (2*h) := Zsqrtd.ext pos him
    exact (odd_power_real hne hk).1 (by rw [←zeq,hz])
  · have zeq : -z=Zsqrtd.mk (d := -1) 1 (2*(-h)) :=
      Zsqrtd.ext (by change -z.re=1; omega) (by change -z.im=2*(-h); omega)
    apply (odd_power_real (neg_ne_zero.mpr hne) hk).2
    rw [←zeq,(show Odd (2*k+1) from ⟨k,rfl⟩).neg_pow,hz]
    rfl

end SquarePlusOne

/-- Completeness of the positive primitive pairs from the small-defect Mordell curves. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (d : ℤ), 0 < a → 0 < b → a.Coprime b →
    d = 13 * (a : ℤ) ^ 3 - 3 * (b : ℤ) ^ 4 →
    d ≠ 0 → d.natAbs ≤ 2191 →
    (117 * (b : ℤ) ^ 2) ^ 2 = (39 * (a : ℤ)) ^ 3 - 4563 * d →
    (a, b) ∈ ({(1,1), (1,2), (1,3), (1,4), (1,5), (2,1), (2,3), (2,5),
   (3,1), (3,2), (3,4), (3,5), (4,1), (4,3), (4,5),
   (5,1), (5,2), (5,3), (5,4), (6,5), (7,6), (8,7),
   (13,10), (15,11), (17,12), (29,18), (107,48)} : Finset (ℕ × ℕ))

/-- Cubic summand outside the classified defect window. -/
def H2 : Prop :=
  ∀ A B C q : ℕ, A ≠ 0 → 1 < B → C ≠ 0 → 5 ≤ q → q.Prime →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ≤ C → 2 ≤ max A B →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) → (Even B → C % 8 = 1) →
    (Even C → B % 8 = 7 ∧ B % 16 = 15) →
    2191 < (13 * (B : ℤ) ^ 3 - 3 * (A : ℤ) ^ 4).natAbs →
    A ^ 4 + B ^ 3 ≠ C ^ q

/-- Cubic output with another odd prime as the other summand exponent. -/
def H3 : Prop :=
  ∀ A B C p : ℕ, A ≠ 0 → 1 < B → C ≠ 0 → 5 ≤ p → p.Prime →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ≤ C → 2 ≤ max A B →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) → (Even B → C % 8 = 1 ∧ C % 16 = 1) →
    (Even C → B % 8 = 7) →
    A ^ 4 + B ^ p ≠ C ^ 3

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 A B C p q hA hB hC hp hpp hq hqp hpq hcubic hab hacbc hsize
    hpar hEvenA hEvenB hEvenC he
  have hBgt : 1 < B := by
    by_contra! hsmallB
    have hunit : B = 1 := by omega
    have hpair : Even A ∧ Odd C := by
      rcases hpar with ⟨hae, _, hco⟩ | ⟨_, hbe, _⟩ | ⟨_, _, hce⟩
      · exact ⟨hae, hco⟩
      · exact ((by decide : ¬ Even (1 : ℕ)) (hunit ▸ hbe)).elim
      · have hres := hEvenC hce
        simp [hunit] at hres
    have hunitEq : A ^ 4 + 1 = C ^ q := by simpa only [hunit, one_pow] using he
    apply SquarePlusOne.square_plus_one_ne_odd_pow (x := A ^ 2)
      (pow_pos (Nat.pos_of_ne_zero hA) 2) (hpair.1.pow_of_ne_zero (by decide))
      hpair.2 (show 2 < q by omega) (hqp.odd_of_ne_two (by omega))
    rwa [← pow_mul]
  obtain ⟨hac, hbc⟩ := hacbc
  obtain ⟨hC2, hmax⟩ := hsize
  have prime_ge_five {n : ℕ} (hn : n.Prime) (hn2 : 2 < n) (hn3 : n ≠ 3) : 5 ≤ n := by
    have hOdd := Nat.odd_iff.mp (hn.odd_of_ne_two (by omega))
    omega
  rcases hcubic with rfl | rfl
  · have hq5 := prime_ge_five hqp hq hpq.symm
    let d := 13 * (B : ℤ) ^ 3 - 3 * (A : ℤ) ^ 4
    by_cases hd : d.natAbs ≤ 2191
    · have hd0 : d ≠ 0 := by
        intro h
        have hNat : 13 * B ^ 3 = 3 * A ^ 4 := by
          have hInt : 13 * (B : ℤ) ^ 3 = 3 * (A : ℤ) ^ 4 := sub_eq_zero.mp h
          exact_mod_cast hInt
        exact corridor_zero_not_coprime B A hNat (Nat.Coprime.symm hab)
      have hmem := h1 B A d (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hA)
        (Nat.Coprime.symm hab) rfl hd0 hd (corridor_mordell_identity B A)
      exact corridorPairs_no_power B A C q hmem (by omega) (by simpa only [add_comm] using he)
    · exact h2 A B C q hA hBgt hC hq5 hqp hab hac hbc hC2 hmax hpar hEvenA
        (fun h => (hEvenB h).1) (fun h => ⟨(hEvenC h).1, (hEvenC h).2 hq5⟩)
        (Nat.lt_of_not_ge hd) he
  · have hp5 := prime_ge_five hpp hp hpq
    exact h3 A B C p hA hBgt hC hp5 hpp hab hac hbc hC2 hmax hpar hEvenA
      (fun h => ⟨(hEvenB h).1, (hEvenB h).2 hp5⟩) (fun h => (hEvenC h).1) he

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1
