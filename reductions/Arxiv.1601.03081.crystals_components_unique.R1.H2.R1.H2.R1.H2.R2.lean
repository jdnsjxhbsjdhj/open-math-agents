import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Normalize two integral crystal pairs with common product using their half-sums.
The gcd of the half-sums and the common odd factor of the cofactors give a
linear system for the two coprime half-sums. Its positive determinant
determines both half-sums from the gcd, the odd factor and the two quotients.
The discriminants recover the smaller components.

The conic descent adapts the cofactor proof in the root R2.H1 proof.
The nonsquare test adapts the consecutive-square argument in R2.H2.R1.H1.R1.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2

private theorem conic_parameter_dvd (u v k : ℕ) (hu : 0 < u) (hv : 0 < v)
    (heq : (u + v - 1)^2 = k * u * v) : k ∣ u + v - 1 := by
  generalize hn : u + v = n
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    have ordered (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v)
        (heq : (u + v - 1)^2 = k * u * v) (hn : u + v = n) :
        k ∣ u + v - 1 := by
      by_cases hu1 : u = 1
      · subst u
        simp only [Nat.add_sub_cancel_left] at heq ⊢
        have hvk : v = k := by nlinarith
        exact hvk ▸ dvd_rfl
      have hu2 : 2 ≤ u := by omega
      have hs : u + v - 1 = (u - 1) + v := by omega
      have heq' : ((u - 1) + v)^2 = k * u * v := by rwa [hs] at heq
      have hd : v ∣ (u - 1)^2 := by
        have hsum : v ∣ (u - 1)^2 + v * (2 * (u - 1) + v) := by
          have hid : (u - 1)^2 + v * (2 * (u - 1) + v) = ((u - 1) + v)^2 := by ring
          rw [hid, heq']
          exact dvd_mul_left _ _
        exact (Nat.dvd_add_iff_left (dvd_mul_right v (2 * (u - 1) + v))).mpr hsum
      let w := (u - 1)^2 / v
      have hwv : w * v = (u - 1)^2 := Nat.div_mul_cancel hd
      have hw : 0 < w := by
        have hpos : 0 < (u - 1)^2 := pow_pos (by omega) 2
        nlinarith
      have hwlt : w < u := by
        have hu0 : u - 1 + 1 = u := by omega
        nlinarith
      have hroot : w + v + 2 * (u - 1) = k * u := by
        apply Nat.eq_of_mul_eq_mul_right hv
        nlinarith [heq', hwv]
      have hnew : (u + w - 1)^2 = k * u * w := by
        have hs' : u + w - 1 = (u - 1) + w := by omega
        rw [hs', ← hroot]
        nlinarith [hwv]
      have hdiv : k ∣ u + w - 1 := ih (u + w) (by omega) u w hu hw hnew rfl
      have hsum : (u + w - 1) + (u + v - 1) = k * u := by omega
      apply (Nat.dvd_add_iff_right hdiv).mpr
      rw [hsum]
      exact dvd_mul_right _ _
    rcases le_total u v with huv | hvu
    · simpa only [hn] using ordered u v hu hv huv heq hn
    · have heq' : (v + u - 1)^2 = k * v * u := by simpa [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm] using heq
      simpa only [Nat.add_comm v u, hn] using ordered v u hv hu hvu heq' (by omega)

private theorem crystal_cofactor (a b : ℕ) (ha : 1 < a) (hb : 1 < b)
    (hao : Odd a) (hbo : Odd b)
    (hd : (a+1)*(b+1) ∣ (a+b)^2) :
    ∃ r : ℕ, 1 < r ∧ Odd r ∧ a*b+1 = r*(a+b) ∧ r+1 ∣ a+b := by
  obtain ⟨α, rfl⟩ := hao
  obtain ⟨β, rfl⟩ := hbo
  obtain ⟨k, hk⟩ := hd
  have hα : 1 ≤ α := by omega
  have hβ : 1 ≤ β := by omega
  have hc : (α+β+1)^2 = k*(α+1)*(β+1) := by nlinarith [hk]
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hdk : k ∣ α+β+1 := by
    have h := conic_parameter_dvd (α+1) (β+1) k (by omega) (by omega)
      (by convert hc using 1 <;> congr 1 <;> omega)
    convert h using 1 <;> omega
  obtain ⟨e, he⟩ := hdk
  have huv : (α+1)*(β+1) = k*e^2 := by
    apply Nat.eq_of_mul_eq_mul_left hkpos
    calc
      k*((α+1)*(β+1)) = (α+β+1)^2 := by nlinarith [hc]
      _ = (k*e)^2 := by rw [he]
      _ = k*(k*e^2) := by ring
  have he2 : 2 ≤ e := by
    by_contra h
    have he1 : e ≤ 1 := by omega
    interval_cases e
    · norm_num at he
    · norm_num at he huv
      nlinarith
  let r := 2*e-1
  have hr : r+1 = 2*e := by dsimp [r]; omega
  have hs : (2*α+1)+(2*β+1) = 2*k*e := by nlinarith [he]
  refine ⟨r, by dsimp [r]; omega, ⟨e-1, by dsimp [r]; omega⟩, ?_, ?_⟩
  · apply Nat.add_right_cancel (m := (2*α+1)+(2*β+1))
    calc
      (2*α+1)*(2*β+1)+1+((2*α+1)+(2*β+1)) = 4*((α+1)*(β+1)) := by ring
      _ = 4*(k*e^2) := by rw [huv]
      _ = (r+1)*(2*k*e) := by rw [hr]; ring
      _ = r*((2*α+1)+(2*β+1))+((2*α+1)+(2*β+1)) := by rw [hs]; ring
  · refine ⟨k, ?_⟩
    rw [hs, hr]
    ring


private theorem sqrt_recovers {a b s n : ℕ}
    (h : a ≤ b) (ho : Odd a) (hb : Odd b)
    (hs : a+b = 2*s) (hn : a*b = n) :
    let R := (s^2-n).sqrt
    R^2+n = s^2 ∧ s-R = a := by
  obtain ⟨i, hi⟩ := ho
  obtain ⟨j, hj⟩ := hb
  have hij : i ≤ j := by omega
  let u := j-i
  have h1 : s = a+u := by dsimp [u]; omega
  have h2 : b = a+2*u := by dsimp [u]; omega
  have he : s^2 = u^2+n := by rw [h1, ← hn, h2]; ring
  have hd : s^2-n = u^2 := by omega
  have hr : (s^2-n).sqrt = u := by rw [hd, Nat.sqrt_eq']
  dsimp
  rw [hr]
  exact ⟨he.symm, by omega⟩

private theorem cofactor_params {D X Y r t N : ℕ}
    (hD : 0 < D) (hY : 0 < Y) (hcop : X.Coprime Y)
    (hr : Odd r)
    (hrN : N = r * (2 * (D * X))) (htN : N = t * (2 * (D * Y)))
    (hrdiv : r+1 ∣ 2 * (D * X)) (htdiv : t+1 ∣ 2 * (D * Y)) :
    ∃ k p q : ℕ, Odd k ∧ N = 2*D*k*X*Y ∧
      (2*D)*X = p*(k*Y+1) ∧ (2*D)*Y = q*(k*X+1) := by
  have hrt : X*r = Y*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*D by omega)
    rw [show (2*D)*(X*r) = r*(2*(D*X)) by ring, ← hrN, htN]
    ring
  have hdvd : Y ∣ r := hcop.symm.dvd_mul_left.mp
    (by rw [hrt]; exact dvd_mul_right Y t)
  obtain ⟨k, hk⟩ := hdvd
  have htk : t = k*X := by
    apply Nat.eq_of_mul_eq_mul_left hY
    rw [hk] at hrt
    calc
      Y*t = X*(Y*k) := hrt.symm
      _ = Y*(k*X) := by ring
  have hko : Odd k := Nat.Odd.of_mul_right (hk ▸ hr)
  obtain ⟨p,hp⟩ := hrdiv
  obtain ⟨q,hq⟩ := htdiv
  refine ⟨k,p,q,hko,?_,?_,?_⟩
  · rw [hrN,hk]
    ring
  · rw [hk, Nat.mul_comm Y k, Nat.mul_comm (k*Y+1) p] at hp
    simpa only [Nat.mul_assoc] using hp
  · rw [htk] at hq
    simpa only [Nat.mul_assoc, Nat.mul_comm (k*X+1) q] using hq

private theorem solve_params {D X Y k p q : ℕ} (hD : 0 < D)
    (hY : 0 < Y) (hYX : Y < X)
    (hp : (2*D)*X = p*(k*Y+1)) (hq : (2*D)*Y = q*(k*X+1)) :
    let A := 2*D
    let c := A^2 - p*q*k^2
    q < p ∧ 0 < c ∧ k*q < A ∧
      p*(A+k*q) = c*X ∧ q*(A+k*p) = c*Y := by
  dsimp
  let A := 2*D
  change A*X = p*(k*Y+1) at hp
  change A*Y = q*(k*X+1) at hq
  change q < p ∧ 0 < A^2-p*q*k^2 ∧ k*q < A ∧ _ ∧ _
  have hA : 0 < A := by dsimp [A]; omega
  have hqpos : 0 < q := by
    by_contra! hn
    have hz : q = 0 := by omega
    simp only [hz, zero_mul] at hq
    exact (Nat.mul_ne_zero hA.ne' hY.ne') hq
  have hqA : k*q < A := by
    apply Nat.lt_of_mul_lt_mul_right (a := X)
    calc
      k*q*X < q*(k*X+1) := by nlinarith only [hqpos]
      _ = A*Y := hq.symm
      _ < A*X := Nat.mul_lt_mul_of_pos_left hYX hA
  have hpq : q < p := by
    by_contra! hle
    have hm := Nat.mul_le_mul hle (show k*Y+1 ≤ k*X+1 by gcongr)
    rw [← hp, ← hq] at hm
    have hh := Nat.mul_lt_mul_of_pos_left hYX hA
    omega
  have hx : A^2*X = (p*q*k^2)*X + p*(A+k*q) := by
    linear_combination A*hp + (p*k)*hq
  have hy : A^2*Y = (p*q*k^2)*Y + q*(A+k*p) := by
    linear_combination A*hq + (q*k)*hp
  have hc : p*q*k^2 < A^2 := by
    by_contra! hh
    have hm := Nat.mul_le_mul_right X hh
    have hn : 0 < p*(A+k*q) := Nat.mul_pos (by omega) (by omega)
    omega
  have hsub : A^2-p*q*k^2+p*q*k^2 = A^2 := Nat.sub_add_cancel hc.le
  have hx' : p*(A+k*q) = (A^2-p*q*k^2)*X := by
    have he := congrArg (fun n : ℕ => n * X) hsub
    rw [add_mul] at he
    omega
  have hy' : q*(A+k*p) = (A^2-p*q*k^2)*Y := by
    have he := congrArg (fun n : ℕ => n * Y) hsub
    rw [add_mul] at he
    omega
  exact ⟨hpq, by omega, hqA, hx', hy'⟩

/-- A sorted odd pair has quotient at most its smaller shifted half. -/
private theorem quotient_le_half {a b r p : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (hoa : Odd a) (hob : Odd b) (hr : a*b+1 = r*(a+b))
    (hp : a+b = p*(r+1)) : p ≤ r+1 := by
  obtain ⟨i,hi⟩ := hoa
  obtain ⟨j,hj⟩ := hob
  have hi1 : 1 ≤ i := by omega
  have hj1 : 1 ≤ j := by omega
  have hfac : (a+1)*(b+1) = (r+1)*(a+b) := by nlinarith only [hr]
  have heq : (a+b)^2 = p*((a+1)*(b+1)) := by
    rw [hfac]
    calc
      (a+b)^2 = (p*(r+1))*(a+b) := by rw [← hp]; ring
      _ = _ := by ring
  have hscaled : (i+j+1)^2 = p*(i+1)*(j+1) := by
    rw [hi,hj] at heq
    nlinarith only [heq]
  have hd : j+1 ∣ (i+j+1)^2 := ⟨p*(i+1), by rw [hscaled]; ring⟩
  have he : (i+j+1)^2 = i^2+(j+1)*(2*i+(j+1)) := by ring
  rw [he] at hd
  obtain ⟨w,hw⟩ :=
    (Nat.dvd_add_iff_left (dvd_mul_right (j+1) (2*i+(j+1)))).mpr hd
  have hsum : p*(i+1) = w+2*i+(j+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < j+1 by omega)
    linear_combination -hscaled + hw + he
  have hw1 : 1 ≤ w := by
    by_contra! hl
    have hz : w = 0 := by omega
    rw [hz, mul_zero] at hw
    nlinarith only [hw,hi1]
  have hbound : w+(j+1) ≤ i^2+1 := by
    have hmul := Nat.mul_le_mul_left j hw1
    nlinarith only [hmul,hw]
  have hpu : p ≤ i+1 := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < i+1 by omega)
    nlinarith only [hsum,hbound]
  have hsmall : a+1 ≤ 2*(r+1) := by
    have h := Nat.mul_le_mul_left (r+1) (show a+b ≤ 2*(b+1) by omega)
    rw [← hfac] at h
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < b+1 by omega)
    simpa only [Nat.mul_assoc, Nat.mul_comm 2 (r+1)] using h
  exact hpu.trans (by omega)

-- The separation between the two squares exceeds the difference of the coefficients.
private theorem nonsquare_quotients {p q r t : ℕ} (hpos : 0 < q)
    (hqp : q < p) (hpr : p ≤ r+1)
    (h : p*r*(r+1) = q*t*(t+1)) : ¬ IsSquare (p*q) := by
  rintro ⟨s,hs⟩
  let A := p*(2*r+1)
  let B := s*(2*t+1)
  have he : A^2+p*q = B^2+p*p := by
    dsimp [A,B]
    nlinarith only [congrArg (fun x : ℕ => 4*p*x) h,
      congrArg (fun x : ℕ => x*(2*t+1)^2) hs]
  have hlt : B < A := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_left hn 2
    have hmul := Nat.mul_lt_mul_of_pos_left hqp (show 0 < p by omega)
    omega
  have hgap : B^2+A ≤ A^2 := by
    have h₁ := Nat.mul_le_mul_left A (show B+1 ≤ A by omega)
    have h₂ := Nat.mul_le_mul_right B hlt.le
    nlinarith only [h₁,h₂]
  have hsmall : p*p ≤ A := Nat.mul_le_mul_left _ (by omega)
  have hpositive : 0 < p*q := Nat.mul_pos (by omega) hpos
  omega

/-- The common divisor of the sums divides the difference between the
squares of the smaller components after removing their common factor. -/
private theorem normalized_divisor {M a b c d : ℕ}
    (ha : 1 < a) (hac : a < c) (hn : a*b = c*d)
    (h₁ : M ∣ a+b) (h₂ : M ∣ c+d) (hN : M ∣ a*b+1) :
    M ∣ (c/(a.gcd c))^2-(a/(a.gcd c))^2 := by
  have hdv {u v : ℕ} (hs : M ∣ u+v) (hp : M ∣ u*v+1) :
      M ∣ u^2-1 := by
    have hd := Nat.dvd_sub (dvd_mul_of_dvd_right hs u) hp
    rw [show u*(u+v) = u^2+u*v by ring] at hd
    convert hd using 1 <;> omega
  have haD := hdv h₁ hN
  have hcD := hdv h₂ (by rwa [← hn])
  have hs := Nat.dvd_sub hcD haD
  have ha1 : 1 ≤ a^2 := Nat.pow_pos (by omega)
  have hle : a^2 ≤ c^2 := Nat.pow_le_pow_left hac.le 2
  have hdiff : M ∣ c^2-a^2 := by convert hs using 1 <;> omega
  let g := a.gcd c
  have hga : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have hgc : g*(c/g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have hcop : (a*b+1).Coprime (a*b) := by simp [Nat.Coprime]
  have hgd : g ∣ a*b := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a c) b
  have hMg : M.Coprime g := (hcop.of_dvd_left hN).of_dvd_right hgd
  apply (hMg.pow_right 2).dvd_mul_left.mp
  rw [Nat.mul_sub_left_distrib, ← mul_pow, ← mul_pow, hgc, hga]
  exact hdiff

private theorem build_candidate {a b c d : ℕ}
    (ha : 1 < a) (hc : 7 ≤ c) (hab : a ≤ b) (hcd : c ≤ d)
    (hoa : Odd a) (hob : Odd b) (hoc : Odd c) (hod : Odd d)
    (hprod : a*b = c*d) (hsum : c+d < a+b)
    (hf : (a+1)*(b+1) ∣ (a+b)^2) (hh : (c+1)*(d+1) ∣ (c+d)^2)
    (hg : 1 < a.gcd c) (hx : 3*(a.gcd c) ≤ a) (hac : a < c) :
    ∃ D k p q : ℕ, 0 < D ∧ k % 2 = 1 ∧ 4 ≤ q ∧ q < p ∧
      k*q < 2*D ∧ p*q*k^2 < (2*D)^2 ∧ ¬ IsSquare (p*q) ∧ (
      let A := 2*D
      let c := A^2-p*q*k^2
      let u := p*(A+k*q)
      let v := q*(A+k*p)
      let X := u/c
      let Y := v/c
      let s := D*X
      let t := D*Y
      let n := 2*D*k*X*Y-1
      let R := (s^2-n).sqrt
      let T := (t^2-n).sqrt
      let a := s-R
      let b := t-T
      let g := a.gcd b
      0 < c ∧ u % c = 0 ∧ v % c = 0 ∧ X.gcd Y = 1 ∧
        R^2+n = s^2 ∧ T^2+n = t^2 ∧ 1 < g ∧ 3*g ≤ a ∧ a < b ∧ 2*D ∣ (b/g)^2-(a/g)^2) := by
  obtain ⟨r,_,hr,hrN,hrdiv⟩ := crystal_cofactor a b ha (by omega) hoa hob hf
  obtain ⟨t,_,_,htN,htdiv⟩ := crystal_cofactor c d (by omega) (by omega) hoc hod hh
  obtain ⟨s,hs⟩ : ∃ s : ℕ, a+b = 2*s := by
    obtain ⟨i,hi⟩ := hoa
    obtain ⟨j,hj⟩ := hob
    exact ⟨i+j+1, by omega⟩
  obtain ⟨v,hv⟩ : ∃ v : ℕ, c+d = 2*v := by
    obtain ⟨i,hi⟩ := hoc
    obtain ⟨j,hj⟩ := hod
    exact ⟨i+j+1, by omega⟩
  let D := s.gcd v
  let X := s/D
  let Y := v/D
  have hD : 0 < D := Nat.gcd_pos_of_pos_left _ (by omega)
  have hsX : s = D*X := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s v)).symm
  have hvY : v = D*Y := (Nat.mul_div_cancel' (Nat.gcd_dvd_right s v)).symm
  have hY : 0 < Y := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hvY
    omega
  have hYX : Y < X := by
    have he : D*Y < D*X := by rw [← hsX, ← hvY]; omega
    exact Nat.lt_of_mul_lt_mul_left he
  have hX : 0 < X := by omega
  have hcop : X.Coprime Y := Nat.coprime_div_gcd_div_gcd hD
  rw [hs,hsX] at hrN hrdiv
  rw [hv,hvY,← hprod] at htN
  rw [hv,hvY] at htdiv
  obtain ⟨k,p,q,hk,hN,hp,hq⟩ :=
    cofactor_params hD hY hcop hr hrN htN hrdiv htdiv
  obtain ⟨hqp,hdet,hkq,hU,hV⟩ := solve_params hD hY hYX hp hq
  have hrk : r = k*Y := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2*(D*X) by positivity)
    rw [← hrN,hN]
    ring
  have htk : t = k*X := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2*(D*Y) by positivity)
    rw [← htN,hN]
    ring
  have hpa : a+b = p*(r+1) := by rw [hs,hsX,hrk,← hp]; ring
  have hqc : c+d = q*(t+1) := by rw [hv,hvY,htk,← hq]; ring
  have hrN' : a*b+1 = r*(a+b) := by rw [hs,hsX]; exact hrN
  have htN' : c*d+1 = t*(c+d) := by rw [← hprod,hv,hvY]; exact htN
  have hq4 : 4 ≤ q := by
    have hfac : (c+1)*(d+1) = (t+1)*(c+d) := by nlinarith only [htN']
    have heq : (c+d)^2 = q*((c+1)*(d+1)) := by
      rw [hfac]
      calc
        (c+d)^2 = (q*(t+1))*(c+d) := by rw [← hqc]; ring
        _ = _ := by ring
    have hcZ : (7 : ℤ) ≤ c := by exact_mod_cast hc
    have hdZ : (7 : ℤ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
    have hlt : 3*((c+1)*(d+1)) < (c+d)^2 := by
      exact_mod_cast (show 3*(((c : ℤ)+1)*((d : ℤ)+1)) < ((c : ℤ)+d)^2 by
        nlinarith only [mul_nonneg (show 0 ≤ (c : ℤ)-7 by omega)
          (show 0 ≤ (d : ℤ)-7 by omega), sq_nonneg ((c : ℤ)-d),hcZ,hdZ])
    by_contra! hn
    have hle := Nat.mul_le_mul_right ((c+1)*(d+1)) (show q ≤ 3 by omega)
    rw [← heq] at hle
    omega
  have hnonsq : ¬ IsSquare (p*q) := by
    apply nonsquare_quotients (by omega) hqp (quotient_le_half ha hab hoa hob hrN' hpa)
    calc
      p*r*(r+1) = r*(a+b) := by rw [hpa]; ring
      _ = a*b+1 := hrN'.symm
      _ = c*d+1 := by rw [hprod]
      _ = t*(c+d) := htN'
      _ = q*t*(t+1) := by rw [hqc]; ring
  refine ⟨D,k,p,q,hD,by obtain ⟨i,hi⟩ := hk; omega,hq4,hqp,hkq,by omega,hnonsq,?_⟩
  dsimp
  set e := (2*D)^2-p*q*k^2 with he
  change 0 < e at hdet
  change p*(2*D+k*q) = e*X at hU
  change q*(2*D+k*p) = e*Y at hV
  rw [hU,hV,Nat.mul_div_cancel_left _ hdet,Nat.mul_div_cancel_left _ hdet]
  have hn : 2*D*k*X*Y-1 = a*b := by omega
  rw [hn,← hsX,← hvY]
  obtain ⟨hR,haR⟩ := sqrt_recovers hab hoa hob hs (rfl : a*b = a*b)
  obtain ⟨hT,hcT⟩ := sqrt_recovers hcd hoc hod hv hprod.symm
  rw [haR,hcT]
  refine ⟨hdet, by simp, by simp, hcop.gcd_eq_one,hR,hT,hg,hx,hac,?_⟩
  apply normalized_divisor ha hac hprod
  · exact ⟨X, by rw [hs,hsX]; ring⟩
  · exact ⟨Y, by rw [hv,hvY]; ring⟩
  · exact ⟨k*X*Y, by rw [hN]; ring⟩

def H1 : Prop :=
  ∀ D k p q : ℕ, 0 < D → D ≤ 32 → k % 2 = 1 → 2 ≤ q → q < p →
    k*q < 2*D → p*q*k^2 < (2*D)^2 → ¬ (
      let A := 2*D
      let c := A^2-p*q*k^2
      let u := p*(A+k*q)
      let v := q*(A+k*p)
      let X := u/c
      let Y := v/c
      let s := D*X
      let t := D*Y
      let n := 2*D*k*X*Y-1
      let R := (s^2-n).sqrt
      let T := (t^2-n).sqrt
      let a := s-R
      let b := t-T
      let g := a.gcd b
      0 < c ∧ u % c = 0 ∧ v % c = 0 ∧ X.gcd Y = 1 ∧
        R^2+n = s^2 ∧ T^2+n = t^2 ∧ 1 < g ∧ 3*g ≤ a ∧ a < b ∧ 2*D ∣ (b/g)^2-(a/g)^2)

def H2 : Prop :=
  ∀ D k p q : ℕ, 32 < D → k % 2 = 1 → 4 ≤ q → q < p →
    k*q < 2*D → p*q*k^2 < (2*D)^2 → ¬ IsSquare (p*q) → ¬ (
      let A := 2*D
      let c := A^2-p*q*k^2
      let u := p*(A+k*q)
      let v := q*(A+k*p)
      let X := u/c
      let Y := v/c
      let s := D*X
      let t := D*Y
      let n := 2*D*k*X*Y-1
      let R := (s^2-n).sqrt
      let T := (t^2-n).sqrt
      let a := s-R
      let b := t-T
      let g := a.gcd b
      0 < c ∧ u % c = 0 ∧ v % c = 0 ∧ X.gcd Y = 1 ∧
        R^2+n = s^2 ∧ T^2+n = t^2 ∧ 1 < g ∧ 3*g ≤ a ∧ a < b ∧ 2*D ∣ (b/g)^2-(a/g)^2)


theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1.H2 := by
  intro hsmall hlarge g x y z hg hx hxy hgo hxo hyo hzo ho hcop hf hh
  have hg0 : 0 < g := by omega
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hgz : g < z := by
    have hgxy := Nat.mul_lt_mul_of_pos_left hxy hg0
    exact Nat.lt_of_mul_lt_mul_right
      (show g*x < z*x from by rw [Nat.mul_comm z x]; exact hgxy.trans_le ho)
  have hab : g*x ≤ y*z := by
    calc
      g*x ≤ z*x := Nat.mul_le_mul_right _ hgz.le
      _ ≤ z*y := Nat.mul_le_mul_left _ hxy.le
      _ = y*z := Nat.mul_comm _ _
  have hsum : g*y+x*z < g*x+y*z := by
    have hgz' : (g : ℤ) < z := by exact_mod_cast hgz
    have hxy' : (x : ℤ) < y := by exact_mod_cast hxy
    exact_mod_cast (show (g : ℤ)*y+x*z < g*x+y*z from by
      nlinarith only [mul_pos (sub_pos.mpr hgz') (sub_pos.mpr hxy')])
  have hgc : (g*x).gcd (g*y) = g := by rw [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one]
  have ha : 1 < g*x := (show 1 < g from hg).trans_le
    (by simpa using Nat.mul_le_mul_left g (show 1 ≤ x by omega))
  have hg3 : 3 ≤ g := by obtain ⟨i,hi⟩ := hgo; omega
  have hc : 7 ≤ g*y := (show 7 ≤ 3*3 by decide).trans
    (Nat.mul_le_mul hg3 (show 3 ≤ y by omega))
  obtain ⟨D,k,p,q,hD,hk,hq,hqp,hkq,hdet,hnonsq,hcase⟩ :=
    build_candidate ha hc hab ho (hgo.mul hxo) (hyo.mul hzo) (hgo.mul hyo)
      (hxo.mul hzo) (by ring) hsum hf hh (by simpa [hgc] using hg)
      (by rw [hgc,mul_comm 3 g]; exact Nat.mul_le_mul_left _ hx)
      (Nat.mul_lt_mul_of_pos_left hxy hg0)
  exfalso
  by_cases h : D ≤ 32
  · exact hsmall D k p q hD h hk (by omega) hqp hkq hdet hcase
  · exact hlarge D k p q (by omega) hk hq hqp hkq hdet hnonsq hcase

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2
