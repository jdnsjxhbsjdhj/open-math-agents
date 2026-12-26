import OMAReductions.R_oeis_a373443_R2

-- Reduction oeis-a373443.R2.H2.R1 of step oeis-a373443.R2.H2
-- Credit: @MonMothma1ABY

/-!
# Extra prime quotients on the lower-shift branch

Source: https://oeis.org/A373443
Somu and Tran's practical plus hexagonal problem, stated by darealpandaboi.
This extends the two binary scales of our #362135. See also the earlier
cofactor and residue work by ddanila and the divisor argument by Ali Romman.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons

Write h = 16G. At each test index j, divide n−j(2j−1) by the
corresponding binary scale. The two old quotients p,q are prime.
At k+8G and k+12G the quotients r,w must be prime too. At k−8G
and k−24G, the only extra possibilities for s,t are three and five
times a prime respectively. This uses the full interval of sums of
divisors at bases 3D and 5D, for D a power of two.

There is always another prime, at k+14G or at k−28G. Also test
k+15G whenever the remainder is positive. If s is composite and
k ≥ 26G, one more prime occurs at k−12G. A factor 7 there would
combine with the factor 3 at k−8G to give a practical multiple at
k−26G. Thus in either branch at least six of the tested quotients
are prime, counted by index.

The small binary scale h=512 is discharged by a kernel-checked
finite certificate. Larger scales are restricted further modulo 9
and 25. The two residual prime patterns remain open.
-/

namespace OMA.R_oeis_a373443_R2_H2_R1
open OMA.S_oeis_a373443

namespace Shift
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- Combine two disjoint groups of divisors, scaling the second group. -/
lemma join_disjoint {D t : ℕ} (hD : 0 < D) (ht : 0 < t)
    {r s : Finset ℕ} (hr : r ⊆ D.divisors) (hs : s ⊆ D.divisors)
    (dis : Disjoint r (s.image (fun x => t*x))) :
    ∃ u ⊆ (D*t).divisors, ∑ d ∈ u, d = (∑ d ∈ r, d) + t * ∑ d ∈ s, d := by
  refine ⟨r ∪ s.image (fun x => t*x), ?_, ?_⟩
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, (Nat.mul_pos hD ht).ne'⟩
    rcases mem_union.mp hx with h|h
    · exact (Nat.dvd_of_mem_divisors (hr h)).trans (Nat.dvd_mul_right _ _)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rw [mul_comm D]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hs hy))
  · rw [sum_union dis, sum_image, ← mul_sum]
    exact fun _ _ _ _ e => Nat.mul_left_cancel ht e

/-- For an odd prime factor the groups of binary divisors and scaled
binary divisors are disjoint even when the first sum reaches the prime. -/
lemma prime_cover {D t : ℕ} (hd : ∃ e : ℕ, D = 2^e) (ht : t.Prime)
    (odd : 2 < t) (hle : t ≤ 2*D) (m : ℕ) (hm : m ≤ (2*D-1)*(t+1)) :
    ∃ u ⊆ (D*t).divisors, ∑ d ∈ u, d = m := by
  have hD : 0 < D := by omega
  have hc : ∀ j : ℕ, j < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = j := by
    obtain ⟨e,rfl⟩ := hd
    exact binary_cover e
  by_cases hsmall : m < 2*(D*t)
  · exact extend_cover ht.pos hle hc m hsmall
  have lo : t*(2*D-1) ≤ m := by
    calc
      t*(2*D-1) ≤ t*(2*D) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(D*t) := by ring
      _ ≤ m := le_of_not_gt hsmall
  have hi : m - t*(2*D-1) < 2*D := by
    rw [mul_add, mul_one, mul_comm _ t] at hm
    omega
  obtain ⟨r,hr,er⟩ := hc _ hi
  obtain ⟨s,hs,es⟩ := hc (2*D-1) (by omega)
  have dis : Disjoint r (s.image (fun x => t*x)) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have div : t ∣ D := (Nat.dvd_mul_right t y).trans (Nat.dvd_of_mem_divisors (hr hx))
    obtain ⟨e,rfl⟩ := hd
    exact odd.not_ge (Nat.le_of_dvd (by decide) (ht.dvd_of_dvd_pow div))
  obtain ⟨u,hu,eu⟩ := join_disjoint hD ht.pos hr hs dis
  exact ⟨u,hu,eu.trans (by rw [er,es,Nat.sub_add_cancel lo])⟩

/-- The full divisor-sum range for D*t is available for the remainder.
Its terms are below b, so the scaled quotient adds no repeated divisor. -/
theorem extra {D t b : ℕ} (hd : ∃ e : ℕ, D = 2^e) (ht : t.Prime) (odd : 2 < t)
    (hle : t ≤ 2*D) (hb : 0 < b) (hi : b ≤ (2*D-1)*(t+1)+1) :
    IsPractical (D*(t*b)) := by
  have hD : 0 < D := by omega
  have hdt : 0 < D*t := Nat.mul_pos hD ht.pos
  rw [← mul_assoc]
  refine ⟨Nat.mul_pos hdt hb, ?_⟩
  intro m hm
  have lt := Nat.mod_lt m hb
  obtain ⟨r,hr,er⟩ := prime_cover hd ht odd hle (m%b) (by omega)
  have hc : ∀ j : ℕ, j < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = j := by
    obtain ⟨e,rfl⟩ := hd
    exact binary_cover e
  have qlt : m / b < D*t := (Nat.div_lt_iff_lt_mul hb).mpr hm
  obtain ⟨s,hs,es⟩ := extend_cover ht.pos hle hc (m/b) (by omega)
  have dis : Disjoint r (s.image (fun x => b*x)) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have le := single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    rw [er] at le
    exact lt.not_ge ((Nat.le_mul_of_pos_right b (Nat.pos_of_mem_divisors (hs hy))).trans le)
  obtain ⟨u,hu,eu⟩ := join_disjoint hdt hb hr hs dis
  exact ⟨u,hu,eu.trans (by rw [er,es]; exact Nat.mod_add_div m b)⟩

end Shift

namespace Shift
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- The divisors of 3F and their multiples by 7 form disjoint groups.
Each group before scaling covers the full interval through 8F − 4. -/
lemma cover21 {F : ℕ} (hf : ∃ e : ℕ, F = 2^e) (hF : 64 ≤ F)
    (m : ℕ) (hm : m ≤ 64*F-32) :
    ∃ u ⊆ (F*21).divisors, ∑ d ∈ u, d = m := by
  have cover (j : ℕ) (hj : j ≤ 8*F-4) :
      ∃ u ⊆ (F*3).divisors, ∑ d ∈ u, d = j :=
    prime_cover hf Nat.prime_three (by decide) (by omega) j (by omega)
  let a := min (m/7) (8*F-4)
  have ha : a ≤ 8*F-4 := min_le_right _ _
  have lo : 7*a ≤ m := by unfold a; omega
  have hi : m-7*a ≤ 8*F-4 := by unfold a; omega
  obtain ⟨r,hr,er⟩ := cover _ hi
  obtain ⟨s,hs,es⟩ := cover _ ha
  have dis : Disjoint r (s.image (fun x => 7*x)) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    have dh : 7 ∣ F*3 :=
      (Nat.dvd_mul_right 7 y).trans (Nat.dvd_of_mem_divisors (hr hx))
    have hp : Nat.Prime 7 := by decide
    have df : 7 ∣ F := (hp.dvd_mul.mp dh).resolve_right (by decide)
    obtain ⟨e,rfl⟩ := hf
    exact (show ¬7 ∣ 2 by decide) (hp.dvd_of_dvd_pow df)
  obtain ⟨u,hu,eu⟩ := join_disjoint (by omega : 0 < F*3) (by decide) hr hs dis
  rw [mul_assoc] at hu
  exact ⟨u,hu,eu.trans (by rw [er,es,Nat.sub_add_cancel lo])⟩

theorem mult21 {F b : ℕ} (hf : ∃ e : ℕ, F = 2^e) (hF : 64 ≤ F)
    (hb : 0 < b) (hi : b ≤ 64*F-31) : IsPractical (F*(21*b)) := by
  have h : 0 < F*21 := by omega
  rw [← mul_assoc]
  refine ⟨Nat.mul_pos h hb, ?_⟩
  intro m hm
  have lt := Nat.mod_lt m hb
  have qlt : m / b < F*21 := (Nat.div_lt_iff_lt_mul hb).mpr hm
  obtain ⟨r,hr,er⟩ := cover21 hf hF (m%b) (by omega)
  obtain ⟨s,hs,es⟩ := cover21 hf hF (m/b) (by omega)
  have dis : Disjoint r (s.image (fun x => b*x)) := by
    rw [disjoint_left]
    intro x hx hmem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hmem
    have le := single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    rw [er] at le
    exact lt.not_ge ((Nat.le_mul_of_pos_right b (Nat.pos_of_mem_divisors (hs hy))).trans le)
  obtain ⟨u,hu,eu⟩ := join_disjoint h hb hr hs dis
  exact ⟨u,hu,eu.trans (by rw [er,es]; exact Nat.mod_add_div m b)⟩

end Shift

namespace Shift
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- A quotient without small prime divisors within the quadratic
coverage bound must itself be prime if the product is not practical. -/
theorem rough {D u B : ℕ} (hd : ∃ e : ℕ, D = 2^e)
    (hu : 0 < u) (sq : u ≤ (2*D)^2)
    (hi : u ≤ 2*D*B^2)
    (hr : ∀ a : ℕ, a.Prime → a ∣ u → B ≤ a)
    (fail : ¬IsPractical (D*u)) : 2*D < u ∧ u.Prime := by
  obtain ⟨e,hD⟩ := hd
  have cov := binary_cover e
  rw [← hD] at cov
  have h : 2*D < u := by
    by_contra! ht
    have pos : 0 < D := by rw [hD]; positivity
    exact fail ⟨by positivity, fun m hm => extend_cover hu ht cov m (by omega)⟩
  refine ⟨h,?_⟩
  by_contra np
  let a := u.minFac
  have hd' : 0 < D := by rw [hD]; positivity
  have pa : a.Prime := Nat.minFac_prime (by omega)
  have ha : B ≤ a := hr a pa (Nat.minFac_dvd _)
  have la := pa.pos
  have sa : a^2 ≤ u := Nat.minFac_sq_le_self hu np
  have ua : a ≤ 2*D := by nlinarith
  obtain ⟨b,hb⟩ := Nat.minFac_dvd u
  change u = a*b at hb
  have pos : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hu : 0 < a*b)
  have bound : b ≤ 2*(D*a) := by
    apply Nat.le_of_mul_le_mul_left _ la
    rw [← hb, show a*(2*(D*a)) = 2*D*a^2 by ring]
    exact hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
  rw [hb,← mul_assoc] at fail
  exact fail ⟨by positivity,fun m hm =>
    extend_cover pos bound (extend_cover la ua cov) m (by omega)⟩

lemma not_multiple {a b : ℕ} (pa : a.Prime) (pb : b.Prime) (h : a < b) : ¬a ∣ b :=
  fun d => h.ne ((Nat.prime_dvd_prime_iff_eq pa pb).mp d)

end Shift

namespace Shift
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- At the third scale a composite obstruction has just two prime
factors. Keeping the full divisor sum for the small factor gives the
cutoffs 24D−9 and 60D−25. -/
theorem trial {D u : ℕ} (hd : ∃ e : ℕ, D = 2^e) (hD : 50 ≤ D)
    (odd : u % 2 = 1) (hi : u ≤ 70*D) (fail : ¬IsPractical (D*u)) :
    u.Prime ∨ (∃ b : ℕ, b.Prime ∧ u=3*b ∧ 8*D-3 < b) ∨
      (∃ b : ℕ, b.Prime ∧ u=5*b ∧ 12*D-5 < b) := by
  have cov : ∀ m : ℕ, m < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m := by
    obtain ⟨e,rfl⟩ := hd
    exact binary_cover e
  have hu : 2*D < u := by
    by_contra! h
    exact fail ⟨Nat.mul_pos (by omega) (by omega),
      fun m hm => extend_cover (by omega) h cov m (by omega)⟩
  by_cases hp : u.Prime
  · exact Or.inl hp
  let a := u.minFac
  have pa : a.Prime := Nat.minFac_prime (by omega)
  have sq : a^2 ≤ u := Nat.minFac_sq_le_self (by omega) hp
  have small : a ≤ 2*D := by nlinarith
  obtain ⟨b,hb⟩ := Nat.minFac_dvd u
  change u = a*b at hb
  have ha : 3 ≤ a := by
    have := pa.two_le
    by_contra! h
    rw [show a = 2 by omega] at hb
    omega
  have hbpos : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ (show 0 < u by omega) : 0 < a*b)
  have bf : ¬IsPractical (D*a*b) := by rwa [mul_assoc,← hb]
  have blo : b ≤ 8*(D*a) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
    rw [← hb,show a*(8*(D*a)) = 8*D*a^2 by ring]
    exact hi.trans (by nlinarith [Nat.mul_le_mul_left (8*D) (show 9 ≤ a^2 by nlinarith)])
  obtain ⟨big,pb⟩ := prime_test (by nlinarith) hbpos
    (extend_cover (by omega : 0 < a) small cov) (.inl blo) bf
  have cutoff : b > (2*D-1)*(a+1)+1 := by
    by_contra! h
    exact bf (by rw [mul_assoc]; exact extra hd pa (by omega) small hbpos h)
  have tiny : a < 7 := by
    by_contra! h
    have hprod := Nat.mul_lt_mul_of_pos_left big (show 0 < a by omega)
    rw [← hb,show a*(2*(D*a)) = 2*D*a^2 by ring] at hprod
    nlinarith [Nat.mul_le_mul_left (2*D) (show 49 ≤ a^2 by nlinarith)]
  have e : a=3 ∨ a=5 := by
    have := pa.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := this
    omega
  right
  rcases e with e|e
  · rw [e] at hb cutoff
    exact .inl ⟨b,pb,hb,by omega⟩
  · rw [e] at hb cutoff
    exact .inr ⟨b,pb,hb,by omega⟩

/-- Look at k+2E, k−2E, k−6E and k+3E, with h=4E.
Thus the last shift is strictly between the first and the unusable k+h. -/
theorem shifts (E k p : ℕ) (hE : 50 ≤ E) (hk : 6*E < k) (uk : k < 8*E)
    (lp : 16*E < p) (_up : p ≤ 20*E-3) (cut : 2*p < 4*k+8*E-1)
    (hp : p.Prime) (he : ∃ e : ℕ, E = 2^e)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1) + 8*E*p = a+b*(2*b-1)) :
    ∃ r s t w : ℕ,
      r+4*k+4*E = 4*p+1 ∧ s+4*E+1 = 4*p+4*k ∧
      t+36*E+3 = 4*p+12*k ∧ w+12*k+18*E = 8*p+3 ∧
      r.Prime ∧ w.Prime ∧
      (s.Prime ∨ ∃ b : ℕ, b.Prime ∧ s=3*b ∧ 16*E-3 < b) ∧
      (t.Prime ∨ ∃ b : ℕ, b.Prime ∧ t=5*b ∧ 24*E-5 < b) := by

  have ev : E%2 = 0 := by
    obtain ⟨e,ee⟩ := he
    cases e with
    | zero => simp at ee; omega
    | succ i => rw [ee,pow_succ];omega
  let r := 4*p+1-(4*k+4*E)
  let s := 4*p+4*k-(4*E+1)
  let t := 4*p+12*k-(36*E+3)
  let w := 8*p+3-(12*k+18*E)
  have er : r+4*k+4*E = 4*p+1 := by unfold r;omega
  have es : s+4*E+1 = 4*p+4*k := by unfold s;omega
  have et : t+36*E+3 = 4*p+12*k := by unfold t;omega
  have ew : w+12*k+18*E = 8*p+3 := by unfold w;omega
  have ed : ∃ e : ℕ, 2*E = 2^e := by
    obtain ⟨e,ee⟩ := he
    exact ⟨e+1,by rw [ee,pow_succ,mul_comm]⟩
  have fr : ¬IsPractical (2*E*r) := by
    intro good
    apply fail
    refine ⟨_,k+2*E,good,?_⟩
    rw [hex_add k (2*E) (by omega)]
    have aux : 2*p*2 = r + (4*k+2*(2*E)-1) := by omega
    linear_combination 2*E*aux
  have fs : ¬IsPractical (2*E*s) := by
    intro good
    apply fail
    refine ⟨_,k-2*E,good,?_⟩
    have eq := hex_add (k-2*E) (2*E) (by omega)
    rw [show k-2*E+2*E=k by omega] at eq
    rw [eq]
    have aux : 4*p+(4*(k-2*E)+2*(2*E)-1)=s := by omega
    linear_combination 2*E*aux

  have ft : ¬IsPractical (2*E*t) := by
    intro good
    apply fail
    refine ⟨_,k-6*E,good,?_⟩
    have eq := hex_add (k-6*E) (6*E) (by omega)
    rw [show k-6*E+6*E=k by omega] at eq
    rw [eq]
    have aux : 4*p+3*(4*(k-6*E)+2*(6*E)-1)=t := by omega
    linear_combination 2*E*aux
  have fw : ¬IsPractical (E*w) := by
    intro good
    apply fail
    refine ⟨_,k+3*E,good,?_⟩
    rw [hex_add k (3*E) (by omega)]
    have aux : 8*p=w+3*(4*k+2*(3*E)-1) := by omega
    linear_combination E*aux
  have p3 : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h
    omega
  refine ⟨r,s,t,w,er,es,et,ew,?_,?_,?_,?_⟩
  · rcases trial ed (by omega) (by omega) (by omega) fr with h|⟨b,_,e,l⟩|⟨b,_,e,l⟩
    · exact h
    · omega
    · omega
  · rcases trial he hE (by omega) (by omega) fw with h|⟨b,_,e,l⟩|⟨b,_,e,l⟩
    · exact h
    · omega
    · omega
  · rcases trial ed (by omega) (by omega) (by omega) fs with h|⟨b,hb,e,l⟩|⟨b,_,e,l⟩
    · exact .inl h
    · exact .inr ⟨b,hb,e,by omega⟩
    · omega
  · rcases trial ed (by omega) (by omega) (by omega) ft with h|⟨b,_,e,l⟩|⟨b,hb,e,l⟩
    · exact .inl h
    · omega
    · exact .inr ⟨b,hb,e,by omega⟩

end Shift

namespace Shift
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

theorem seventh (F k p q r v : ℕ) (hF : 25 ≤ F) (hk : k < 16*F)
    (pf : ∃ e : ℕ, F = 2^e) (lp : 32*F < p)
    (cq : 2*p < 4*k+16*F-1)
    (eq : q+16*F+1=2*p+4*k) (er : r+4*k+8*F=4*p+1)
    (qp : q.Prime) (rp : r.Prime)
    (ev : v+28*k+98*F=16*p+7) (pos : 0 < v)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1) + 16*F*p = a+b*(2*b-1)) :
    2*F < v ∧ v.Prime := by
  have n3 := not_multiple (by decide : Nat.Prime 3) rp (by omega)
  have n5 := not_multiple (by decide : Nat.Prime 5) qp (by omega)
  have hv : v ≤ 94*F := by omega
  apply rough (B := 7) pf pos (by nlinarith) (by norm_num;omega)
  · intro a pa da
    by_contra! h
    have : a=2 ∨ a=3 ∨ a=5 := by
      exact (show ∀ x : ℕ, x < 7 → x.Prime → x=2 ∨ x=3 ∨ x=5 by decide) a h pa
    rcases this with e|e|e <;> subst a <;> omega
  intro good
  apply fail
  refine ⟨_,k+7*F,good,?_⟩
  rw [hex_add k (7*F) (by omega)]
  have aux : 16*p=v+7*(4*k+2*(7*F)-1) := by omega
  linear_combination F*aux

theorem eighth (G k p r z : ℕ) (hG : 16 ≤ G) (hk : k < 32*G)
    (pf : ∃ e : ℕ, G = 2^e) (lp : 64*G < p)
    (cq : 2*p < 4*k+32*G-1)
    (er : r+4*k+16*G=4*p+1)
    (pp : p.Prime) (rp : r.Prime)
    (ez : z+60*k+450*G=32*p+15) (pos : 0 < z)
    (sq : z ≤ (2*G)^2)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1) + 32*G*p = a+b*(2*b-1)) :
    2*G < z ∧ z.Prime := by
  have n3 := not_multiple (by decide : Nat.Prime 3) pp (by omega)
  have n5 := not_multiple (by decide : Nat.Prime 5) pp (by omega)
  have n7 := not_multiple (by decide : Nat.Prime 7) rp (by omega)
  have hv : z ≤ 190*G := by omega
  apply rough (B := 11) pf pos sq (by norm_num;omega)
  · intro a pa da
    by_contra! h
    have : a=2 ∨ a=3 ∨ a=5 ∨ a=7 := by
      exact (show ∀ x : ℕ, x < 11 → x.Prime → x=2 ∨ x=3 ∨ x=5 ∨ x=7 by decide) a h pa
    rcases this with e|e|e|e <;> subst a <;> omega
  intro good
  apply fail
  refine ⟨_,k+15*G,good,?_⟩
  rw [hex_add k (15*G) (by omega)]
  have aux : 32*p=z+15*(4*k+2*(15*G)-1) := by omega
  linear_combination G*aux

end Shift

namespace Shift
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

/-- If the upper shift by 7E/2 reaches or exceeds n, the lower shift
by 7E is available. Its quotient fits the full divisor range at 11E. -/
theorem back (E k p r s : ℕ) (hE : 128 ≤ E) (he : ∃ e : ℕ, E = 2^e)
    (hk : 6*E < k) (uk : k < 8*E) (lp : 16*E < p) (hp : p.Prime)
    (er : r+4*k+4*E=4*p+1) (es : s+4*E+1=4*p+4*k) (hr : r.Prime)
    (hs : s.Prime ∨ ∃ b : ℕ, b.Prime ∧ s=3*b ∧ 16*E-3 < b)
    (neg : 16*p+7 ≤ 28*k+49*E)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*E*p=a+b*(2*b-1)) :
    7*E ≤ k ∧ ∃ y : ℕ, y+98*E+7=8*p+28*k ∧ y.Prime := by
  have lower : 7*E ≤ k := by omega
  let y := 8*p+28*k-(98*E+7)
  have ey : y+98*E+7=8*p+28*k := by unfold y; omega
  have pos : 0 < y := by omega
  have cap : y ≤ 11*((2*E-1)*(11+1)+1) := by omega
  have bad : ¬IsPractical (E*y) := by
    intro good
    apply fail
    refine ⟨_,k-7*E,good,?_⟩
    have eq := hex_add (k-7*E) (7*E) (by omega)
    rw [show k-7*E+7*E=k by omega] at eq
    rw [eq]
    have aux : 8*p+7*(4*(k-7*E)+2*(7*E)-1)=y := by omega
    linear_combination E*aux
  have p7 : ¬7 ∣ p := not_multiple (by decide) hp (by omega)
  have r3 : ¬3 ∣ r := not_multiple (by decide) hr (by omega)
  have s5 : ¬5 ∣ s := by
    rcases hs with prime | ⟨b,pb,eb,lb⟩
    · exact not_multiple (by decide) prime (by omega)
    have nb : ¬5 ∣ b := not_multiple (by decide) pb (by omega)
    omega
  have y11 : ¬11 ∣ y := by
    rintro ⟨b,hb⟩
    apply bad
    rw [hb]
    exact extra he (by decide) (by decide) (by omega) (by omega) (by omega)
  have large (a : ℕ) (pa : a.Prime) (ay : a ∣ y) : 13 ≤ a := by
    by_contra! small
    have primes : ∀ i : Fin 13, i.val.Prime →
        i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 := by decide
    rcases primes ⟨a,small⟩ pa with h|h|h|h|h <;> change a = _ at h <;> subst a <;> omega
  refine ⟨lower,y,ey,?_⟩
  have sq : y ≤ (2*E)^2 := by nlinarith [show y ≤ 264*E by omega]
  exact (rough he pos sq (by norm_num; omega : y ≤ 2*E*13^2) large bad).2

end Shift

namespace Shift
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

/-- The quotient at k−6F avoids 3 and 5 by the two known primes.
A factor 7 would make the quotient at k−13F a multiple of 21,
giving a practical remainder at that index. -/
theorem low (F k p r s : ℕ) (hf : ∃ e : ℕ, F = 2^e) (hF : 128 ≤ F)
    (hk : 13*F ≤ k) (uk : k < 16*F) (lp : 32*F < p) (up : p ≤ 40*F-3)
    (pp : p.Prime) (er : r+4*k+8*F=4*p+1) (es : s+8*F+1=4*p+4*k)
    (hr : r.Prime) (hs : 3 ∣ s)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+16*F*p=a+b*(2*b-1)) :
    ∃ y : ℕ, y+36*F+3=8*p+12*k ∧ y.Prime := by
  let y := 8*p+12*k-(36*F+3)
  have ey : y+36*F+3=8*p+12*k := by unfold y; omega
  have fy : ¬IsPractical (2*F*y) := by
    intro h
    apply fail
    refine ⟨_,k-6*F,h,?_⟩
    have e := hex_add (k-6*F) (6*F) (by omega)
    rw [show k-6*F+6*F=k by omega] at e
    rw [e]
    have aux : 8*p+3*(4*(k-6*F)+2*(6*F)-1)=y := by omega
    linear_combination 2*F*aux
  have y7 : ¬7 ∣ y := by
    intro h
    let w := 16*p+52*k-(338*F+13)
    have ew : w+338*F+13=16*p+52*k := by unfold w; omega
    have w3 : 3 ∣ w := by omega
    have w7 : 7 ∣ w := by omega
    obtain ⟨b,hb⟩ : 21 ∣ w := by omega
    have hw : IsPractical (F*w) := by
      rw [hb]
      exact mult21 hf (by omega) (by omega) (by omega)
    apply fail
    refine ⟨_,k-13*F,hw,?_⟩
    have e := hex_add (k-13*F) (13*F) (by omega)
    rw [show k-13*F+13*F=k by omega] at e
    rw [e]
    have aux : 16*p+13*(4*(k-13*F)+2*(13*F)-1)=w := by omega
    linear_combination F*aux
  have hrough : ∀ a : ℕ, a.Prime → a ∣ y → 11 ≤ a := by
    have p3 : ¬3 ∣ p := not_multiple (by decide) pp (by omega)
    have r5 : ¬5 ∣ r := not_multiple (by decide) hr (by omega)
    intro a ha h
    by_contra! al
    have amin := ha.two_le
    interval_cases a <;> omega
  have hd : ∃ e : ℕ, 2*F=2^e := by
    obtain ⟨e,rfl⟩ := hf
    exact ⟨e+1,by rw [pow_succ,mul_comm]⟩
  have lim : y ≤ 2*(2*F)*11^2 := by omega
  have sq : y ≤ (2*(2*F))^2 := by
    exact lim.trans (by rw [pow_two (2*(2*F))]; exact Nat.mul_le_mul_left _ (by omega))
  exact ⟨y,ey,(rough hd (by omega) sq lim hrough fy).2⟩

end Shift

namespace Shift

/-- A shifted square rules out its own residue when the multiplier and
the quotient are both prime to the modulus. -/
lemma exclude_square {M x A u l : ℕ} (e : M = x^2 + A*u)
    (ha : Nat.Coprime l A) (hu : ¬l ∣ u) : (M : ZMod l) ≠ (x : ZMod l)^2 := by
  intro h
  rw [e] at h
  rw [Nat.cast_add, Nat.cast_pow] at h
  have hz : ((A*u : ℕ) : ZMod l) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  exact hu (ha.dvd_of_dvd_mul_left ((ZMod.natCast_eq_zero_iff _ _).mp hz))

lemma exclude_square_lift {M x A u l : ℕ} (e : M = x^2 + A*u)
    (ha : Nat.Coprime l A) (hu : ¬l^2 ∣ u) (hx : (x : ZMod l) = 0) :
    ¬l^2 ∣ M := by
  intro h
  have hxx : l^2 ∣ x^2 := pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hx) 2
  rw [e, Nat.dvd_add_right hxx] at h
  exact hu ((ha.pow_left 2).dvd_of_dvd_mul_left h)

/-- The shifts exhaust the nonzero offsets modulo three and five
around the two possible exceptional roots. The corresponding quotients
allow one factor of the small prime but never its square. -/
theorem residue (E k p q r s t : ℕ)
    (he : ∃ e : ℕ, E = 2^e) (hE : 50 ≤ E) (hk : 6*E < k) (uk : k < 8*E)
    (lp : 16*E < p) (hp : p.Prime) (hq : q.Prime) (eq : q+8*E+1=2*p+4*k)
    (er : r+4*k+4*E=4*p+1) (es : s+4*E+1=4*p+4*k)
    (et : t+36*E+3=4*p+12*k) (hr : r.Prime)
    (hs : s.Prime ∨ ∃ b : ℕ, b.Prime ∧ s=3*b ∧ 16*E-3 < b)
    (ht : t.Prime ∨ ∃ b : ℕ, b.Prime ∧ t=5*b ∧ 24*E-5 < b) :
    let n := k*(2*k-1)+8*E*p
    (n%3=2 ∨ (n%3=1 ∧ n%9 ≠ 1)) ∧
    ((8*n+1)%5=2 ∨ (8*n+1)%5=3 ∨ ((8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0)) := by
  intro n
  let M := 8*n+1
  let x := 4*k-(24*E+1)
  have pp : M = (x+24*E)^2 + 64*E*p := by
    have hh : 8*(k*(2*k-1))+1 = (4*k-1)^2 := by
      cases k with
      | zero => omega
      | succ k =>
        rw [show 2*(k+1)-1=2*k+1 by omega, show 4*(k+1)-1=4*k+3 by omega]
        ring
    rw [show x+24*E=4*k-1 by unfold x; omega, ← hh]
    unfold M n
    ring
  have qq : M = (x+8*E)^2 + 32*E*q := by
    rw [pp, show q=2*p+x+16*E by unfold x; omega]
    ring
  have rr : M = (x+32*E)^2 + 16*E*r := by
    have h : 4*p = r+x+28*E := by unfold x; omega
    rw [pp]
    linear_combination 16*E*h
  have ss : M = (x+16*E)^2 + 16*E*s := by
    rw [pp, show s=4*p+x+20*E by unfold x; omega]
    ring
  have tt : M = x^2 + 16*E*t := by
    rw [pp, show t=4*p+3*x+36*E by unfold x; omega]
    ring
  have large {l u : ℕ} (hu : u.Prime) (hl : 2 ≤ l) (lt : l < u) : ¬l ∣ u := by
    rw [Nat.dvd_prime hu]
    omega
  have ce (l : ℕ) (h : Nat.Coprime l 2) : Nat.Coprime l E := by
    obtain ⟨e,rfl⟩ := he
    exact h.pow_right e
  have c3 : Nat.Coprime 3 E := ce 3 (by decide)
  have c5 : Nat.Coprime 5 E := ce 5 (by decide)
  have sprop : (¬5 ∣ s) ∧ ¬3^2 ∣ s := by
    rcases hs with h|⟨b,h,hb,bl⟩
    · exact ⟨large h (by decide) (by omega), large h (by decide) (by omega)⟩
    have h₁ : ¬3 ∣ b := large h (by decide) (by omega)
    have h₂ : ¬5 ∣ b := large h (by decide) (by omega)
    omega
  have tprop : ¬5^2 ∣ t := by
    rcases ht with h|⟨b,h,hb,bl⟩
    · exact large h (by decide) (by omega)
    have h₁ : ¬5 ∣ b := large h (by decide) (by omega)
    omega
  constructor
  · have tab : ∀ z y e : ZMod 3, e ≠ 0 → z ≠ (y+24*e)^2 →
        z ≠ (y+8*e)^2 → z=2 ∨ (z=0 ∧ y+16*e=0) := by decide +kernel
    have hn : (E : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.prime_three.coprime_iff_not_dvd.mp c3
    have a := exclude_square pp
      ((show Nat.Coprime 3 64 by decide).mul_right c3)
      (large hp (by decide) (by omega))
    have b := exclude_square qq
      ((show Nat.Coprime 3 32 by decide).mul_right c3)
      (large hq (by decide) (by omega))
    push_cast at a b
    rcases tab M x E hn a b with hz|⟨hz,hy⟩
    · have hm : M%3=2 := by
        rw [← ZMod.val_natCast, hz]
        decide
      unfold M at hm
      omega
    · have hx : ((x+16*E : ℕ) : ZMod 3) = 0 := by push_cast; exact hy
      have h9 := exclude_square_lift ss
        ((show Nat.Coprime 3 16 by decide).mul_right c3) sprop.2 hx
      rw [ZMod.natCast_eq_zero_iff] at hz
      unfold M at hz h9
      omega
  · have tab : ∀ z y e : ZMod 5, e ≠ 0 → z ≠ (y+24*e)^2 →
        z ≠ (y+8*e)^2 → z ≠ (y+32*e)^2 → z ≠ (y+16*e)^2 →
        z=2 ∨ z=3 ∨ (z=0 ∧ y=0) := by decide +kernel
    have hn : (E : ZMod 5) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mp c5
    have a := exclude_square pp
      ((show Nat.Coprime 5 64 by decide).mul_right c5)
      (large hp (by decide) (by omega))
    have b := exclude_square qq
      ((show Nat.Coprime 5 32 by decide).mul_right c5)
      (large hq (by decide) (by omega))
    have c := exclude_square rr
      ((show Nat.Coprime 5 16 by decide).mul_right c5)
      (large hr (by decide) (by omega))
    have d := exclude_square ss
      ((show Nat.Coprime 5 16 by decide).mul_right c5) sprop.1
    push_cast at a b c d
    change M%5=2 ∨ M%5=3 ∨ (M%5=0 ∧ M%25 ≠ 0)
    rcases tab M x E hn a b c d with hz|hz|⟨hz,hy⟩
    · left
      rw [← ZMod.val_natCast, hz]
      decide
    · right; left
      rw [← ZMod.val_natCast, hz]
      decide
    · right; right
      have h25 := exclude_square_lift tt
        ((show Nat.Coprime 5 16 by decide).mul_right c5) tprop hy
      rw [ZMod.natCast_eq_zero_iff] at hz
      omega

end Shift

namespace Shift
open OMA.R_oeis_a373443_R2 OMA.S_oeis_a373443

/- Every candidate prime exceeds 127, so it survives this inexpensive sieve. -/
private lemma pass512 {x : ℕ} (h : x.Prime) (l : 127 < x) :
    x.Coprime (Nat.factorial 127) := by
  exact h.coprime_iff_not_dvd.mpr (by
    intro hd
    have := (h.dvd_factorial).mp hd
    omega)

/-- A witness (b,e,u,t) represents the remainder as 2^e*u*t.
Checking the two multiplier bounds suffices by two applications of extend_cover. -/
private lemma sweep512 (w : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ)
    (checked : ∀ i : Fin 509, let p := 2049 + i.val
      Nat.gcd p (Nat.factorial 127) = 1 →
      ∀ j : Fin ((2559-p)/2), let k := 1023 - j.val
      Nat.gcd ((2*p+4*k-1025) * (4*p+1-(4*k+512)) * (8*p+3-(12*k+2304)))
        (Nat.factorial 127) = 1 →
      let (b,e,u,t) := w p k
      0 < u ∧ u ≤ 2*2^e ∧ 0 < t ∧ t ≤ 2*(2^e*u) ∧
        k*(2*k-1)+1024*p = 2^e*u*t + b*(2*b-1))
    (k p : ℕ) (hk : 768 < k) (uk : k < 1024) (hp : p.Prime)
    (lp : 2048 < p) (up : p ≤ 2557) (cut : 2*p < 4*k+1024-1)
    (qp : (2*p+4*k-1025).Prime) (rp : (4*p+1-(4*k+512)).Prime)
    (wp : (8*p+3-(12*k+2304)).Prime) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1) + 1024*p = a+b*(2*b-1) := by
  have hh := checked ⟨p-2049, by omega⟩
  dsimp only at hh
  rw [show 2049+(p-2049)=p by omega] at hh
  have hh' := hh (pass512 hp (by omega)) ⟨1023-k, by omega⟩
  dsimp only at hh'
  rw [show 1023-(1023-k)=k by omega] at hh'
  have ok := hh' (((pass512 qp (by omega)).mul_left
    (pass512 rp (by omega))).mul_left (pass512 wp (by omega)))
  obtain ⟨b,e,u,t,h⟩ : ∃ b e u t, w p k = (b,e,u,t) := by
    obtain ⟨b,e,u,t⟩ := w p k
    exact ⟨b,e,u,t,rfl⟩
  rw [h] at ok
  dsimp only at ok
  obtain ⟨hu,hU,ht,hT,he⟩ := ok
  refine ⟨2^e*u*t, b, ⟨by positivity, ?_⟩, he⟩
  intro m hm
  exact extend_cover ht hT (extend_cover hu hU (binary_cover e)) m (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tiny (k p : ℕ) (hk : 768 < k) (uk : k < 1024) (hp : p.Prime)
    (lp : 2048 < p) (up : p ≤ 2557) (cut : 2*p < 4*k+1024-1)
    (qp : (2*p+4*k-1025).Prime) (rp : (4*p+1-(4*k+512)).Prime)
    (wp : (8*p+3-(12*k+2304)).Prime) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1) + 1024*p = a+b*(2*b-1) := by
  -- Entries are (p,k,b,e,u,t). The fallback is rejected because u = 0.
  refine sweep512 (fun p k =>
    let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
     [(2053, 785, 17, 8, 29, 449), (2053, 805, 421, 7, 13, 1829), (2053, 820, 116, 6, 23, 2323),
      (2053, 860, 796, 6, 17, 2127), (2053, 862, 830, 5, 37, 1867), (2053, 875, 1067, 6, 17, 1247),
      (2053, 893, 637, 8, 13, 867), (2053, 902, 1254, 5, 17, 1075), (2053, 913, 465, 6, 37, 1409),
      (2053, 920, 152, 8, 11, 1331), (2053, 925, 29, 7, 19, 1567), (2053, 1007, 751, 8, 9, 1303),
      (2063, 807, 423, 7, 11, 2171), (2063, 815, 559, 8, 17, 647), (2063, 830, 62, 8, 7, 1943),
      (2063, 842, 202, 7, 11, 2449), (2063, 863, 607, 8, 19, 589), (2063, 932, 548, 7, 17, 1493),
      (2063, 1002, 1434, 4, 5, 103), (2069, 779, 11, 8, 7, 1859), (2069, 801, 33, 8, 11, 1207),
      (2069, 804, 196, 5, 43, 2423), (2069, 812, 556, 8, 7, 1573), (2069, 827, 1147, 6, 29, 461),
      (2069, 852, 84, 8, 17, 817), (2069, 854, 598, 8, 7, 1597), (2069, 867, 99, 8, 11, 1279),
      (2069, 887, 1015, 7, 11, 1159), (2069, 936, 40, 7, 17, 1777), (2069, 962, 578, 7, 17, 1517),
      (2081, 813, 557, 8, 13, 851), (2081, 854, 662, 6, 19, 2231), (2081, 860, 220, 7, 13, 2111),
      (2081, 888, 632, 8, 11, 1033), (2081, 893, 957, 6, 17, 1741), (2081, 899, 643, 8, 11, 1037),
      (2081, 930, 674, 8, 13, 887), (2081, 983, 215, 8, 13, 1193), (2081, 998, 742, 8, 11, 1073),
      (2083, 853, 597, 8, 11, 1021), (2083, 883, 691, 6, 19, 2251), (2083, 887, 631, 8, 9, 1263),
      (2083, 892, 764, 7, 17, 1175), (2083, 922, 282, 7, 11, 2609), (2083, 952, 696, 8, 7, 1661),
      (2083, 955, 315, 7, 11, 2669), (2083, 992, 1432, 3, 3, 13), (2083, 997, 357, 7, 13, 2323),
      (2083, 1013, 757, 8, 9, 1319), (2083, 1022, 766, 8, 7, 1701), (2087, 797, 157, 7, 17, 1543),
      (2087, 831, 959, 7, 13, 1009), (2087, 857, 89, 8, 7, 2003), (2087, 872, 104, 8, 11, 1291),
      (2087, 896, 1024, 7, 13, 989), (2087, 921, 537, 7, 13, 1957), (2087, 927, 159, 8, 7, 2123),
      (2087, 962, 194, 8, 7, 2183), (2087, 977, 81, 7, 17, 1853), (2089, 802, 34, 8, 29, 461),
      (2089, 824, 440, 7, 17, 1429), (2089, 856, 600, 8, 19, 593), (2089, 887, 1015, 7, 13, 993),
      (2089, 896, 128, 8, 7, 2071), (2089, 907, 11, 7, 11, 2687), (2089, 922, 666, 8, 13, 887),
      (2089, 949, 821, 7, 11, 1841), (2089, 956, 316, 7, 17, 1731), (2089, 961, 705, 8, 13, 899),
      (2089, 979, 339, 7, 11, 2717), (2089, 989, 733, 8, 9, 1311), (2089, 1006, 622, 7, 11, 2407),
      (2099, 866, 610, 8, 7, 1621), (2099, 872, 936, 6, 23, 1303), (2099, 882, 498, 7, 11, 2279),
      (2099, 897, 257, 7, 13, 2179), (2099, 974, 1422, 6, 1, 47), (2111, 800, 32, 8, 7, 1919),
      (2111, 819, 563, 8, 7, 1601), (2111, 869, 229, 7, 11, 2533), (2111, 873, 1001, 7, 17, 773),
      (2111, 878, 238, 7, 29, 967), (2111, 915, 19, 7, 29, 1033), (2111, 918, 22, 7, 11, 2731),
      (2111, 950, 1014, 6, 19, 1571), (2111, 978, 1426, 6, 1, 127), (2111, 983, 599, 7, 13, 2029),
      (2111, 1004, 876, 7, 11, 1877), (2113, 805, 933, 7, 13, 1033), (2113, 817, 561, 8, 7, 1601),
      (2113, 830, 574, 8, 9, 1251), (2113, 845, 589, 8, 7, 1617), (2113, 883, 1011, 7, 13, 1009),
      (2113, 953, 1081, 7, 11, 1167), (2113, 967, 839, 7, 11, 1865), (2113, 980, 1428, 6, 1, 103),
      (2113, 982, 1430, 6, 1, 47), (2113, 1013, 757, 8, 7, 1713), (2129, 864, 96, 8, 7, 2039),
      (2129, 899, 131, 8, 7, 2099), (2129, 902, 134, 8, 11, 1339), (2129, 929, 481, 6, 23, 2339),
      (2129, 936, 680, 8, 17, 691), (2129, 1001, 233, 8, 11, 1447), (2129, 1019, 251, 8, 13, 1241),
      (2129, 1022, 254, 8, 19, 851), (2131, 823, 695, 7, 19, 1057), (2131, 863, 95, 8, 19, 751),
      (2131, 874, 938, 6, 31, 983), (2131, 889, 121, 8, 7, 2083), (2131, 935, 551, 7, 13, 1997),
      (2131, 940, 1004, 6, 17, 1777), (2131, 985, 729, 8, 17, 703), (2131, 989, 605, 7, 11, 2419),
      (2137, 952, 568, 7, 11, 2383), (2137, 986, 730, 8, 9, 1331), (2137, 991, 223, 8, 11, 1439),
      (2141, 849, 209, 7, 13, 2131), (2141, 884, 1108, 5, 41, 991), (2141, 893, 1341, 6, 29, 103),
      (2141, 939, 1067, 7, 13, 1009), (2141, 953, 185, 8, 11, 1399), (2141, 963, 195, 8, 13, 1193),
      (2141, 980, 852, 7, 17, 1223), (2141, 995, 227, 8, 23, 691), (2141, 1010, 882, 7, 11, 1901),
      (2141, 1013, 757, 8, 7, 1729), (2143, 817, 177, 7, 13, 2083), (2143, 860, 476, 7, 11, 2287),
      (2143, 892, 124, 8, 7, 2095), (2143, 922, 666, 8, 17, 691), (2143, 992, 608, 7, 11, 2431),
      (2143, 1012, 116, 7, 13, 2533), (2143, 1015, 1079, 6, 31, 971), (2153, 822, 374, 6, 29, 1765),
      (2153, 825, 441, 7, 13, 1909), (2153, 845, 589, 8, 13, 883), (2153, 857, 473, 7, 11, 2291),
      (2153, 863, 95, 8, 7, 2051), (2153, 870, 102, 8, 7, 2063), (2153, 897, 641, 8, 13, 899),
      (2153, 987, 731, 8, 7, 1721), (2153, 1013, 757, 8, 29, 419), (2153, 1022, 766, 8, 7, 1741),
      (2161, 835, 67, 8, 13, 1081), (2161, 853, 597, 8, 7, 1649), (2161, 893, 125, 8, 7, 2107),
      (2161, 905, 1033, 7, 17, 789), (2161, 970, 202, 8, 7, 2239), (2161, 983, 215, 8, 11, 1439),
      (2161, 989, 733, 8, 9, 1343), (2179, 851, 467, 7, 13, 1949), (2179, 994, 610, 7, 13, 2081),
      (2179, 997, 1125, 7, 11, 1199), (2203, 853, 597, 8, 7, 1673), (2203, 895, 639, 8, 7, 1697),
      (2203, 982, 214, 8, 23, 695), (2203, 988, 348, 7, 13, 2383), (2207, 897, 961, 6, 19, 1663),
      (2207, 951, 55, 7, 13, 2441), (2207, 977, 849, 7, 11, 1937), (2207, 1007, 1455, 6, 23, 37),
      (2213, 858, 154, 6, 23, 2507), (2213, 887, 119, 8, 13, 1145), (2213, 903, 7, 7, 11, 2767),
      (2213, 930, 98, 6, 23, 2701), (2213, 948, 180, 8, 7, 2231), (2213, 957, 189, 8, 17, 925),
      (2213, 980, 340, 7, 11, 2809), (2213, 983, 215, 8, 7, 2291), (2213, 992, 96, 7, 13, 2533),
      (2213, 1020, 764, 8, 11, 1129), (2221, 860, 1180, 6, 21, 721), (2221, 890, 122, 8, 19, 787),
      (2221, 910, 782, 7, 13, 1627), (2221, 944, 1424, 5, 1, 47), (2221, 979, 339, 7, 11, 2813),
      (2221, 983, 727, 8, 9, 1367), (2221, 994, 226, 8, 17, 953), (2221, 1000, 552, 6, 31, 1847),
      (2237, 882, 626, 8, 7, 1709), (2237, 887, 1015, 7, 17, 829), (2237, 947, 179, 8, 7, 2243),
      (2237, 1007, 751, 8, 11, 1133), (2237, 1022, 766, 8, 7, 1789), (2239, 877, 493, 7, 17, 1537),
      (2239, 914, 18, 7, 13, 2381), (2239, 974, 718, 8, 9, 1371), (2239, 991, 1459, 2, 1, 1),
      (2239, 1006, 750, 8, 7, 1781), (2239, 1022, 254, 8, 17, 977), (2243, 872, 744, 7, 11, 1925),
      (2243, 888, 824, 6, 19, 2069), (2243, 915, 147, 8, 23, 667), (2243, 917, 149, 8, 7, 2195),
      (2243, 933, 293, 7, 13, 2323), (2243, 1005, 365, 7, 29, 1091), (2251, 880, 112, 8, 19, 787),
      (2251, 884, 116, 8, 7, 2143), (2251, 964, 196, 8, 11, 1451), (2251, 968, 200, 8, 7, 2287),
      (2251, 995, 1059, 6, 17, 1877), (2251, 1003, 235, 8, 7, 2347), (2251, 1018, 250, 8, 17, 977),
      (2267, 917, 661, 8, 17, 719), (2267, 936, 680, 8, 7, 1757), (2267, 956, 828, 7, 11, 1973),
      (2267, 977, 209, 8, 11, 1471), (2267, 1016, 184, 6, 23, 2933), (2269, 986, 730, 8, 11, 1137),
      (2269, 992, 1056, 6, 31, 1039), (2269, 1004, 236, 8, 7, 2359), (2273, 897, 769, 7, 13, 1655),
      (2273, 902, 646, 8, 7, 1741), (2273, 947, 51, 7, 13, 2473), (2273, 962, 834, 7, 13, 1675),
      (2273, 990, 1054, 6, 19, 1699), (2273, 1005, 237, 8, 7, 2363), (2281, 898, 450, 6, 23, 2407),
      (2281, 919, 663, 8, 11, 1117), (2281, 985, 729, 8, 7, 1793), (2287, 916, 660, 8, 7, 1757),
      (2287, 937, 681, 8, 7, 1769), (2287, 961, 577, 7, 13, 2117), (2287, 977, 209, 8, 7, 2323),
      (2293, 913, 273, 7, 13, 2323), (2293, 917, 661, 8, 7, 1761), (2293, 923, 27, 7, 17, 1861),
      (2293, 982, 214, 8, 7, 2335), (2293, 997, 101, 7, 13, 2593), (2293, 1003, 235, 8, 7, 2371),
      (2297, 921, 665, 8, 17, 727), (2297, 966, 326, 7, 13, 2407), (2297, 987, 731, 8, 13, 971),
      (2309, 926, 670, 8, 17, 731), (2309, 929, 673, 8, 7, 1777), (2309, 939, 171, 8, 23, 691),
      (2309, 984, 600, 7, 11, 2543), (2309, 1019, 251, 8, 19, 887), (2309, 1022, 766, 8, 23, 557),
      (2311, 928, 160, 8, 13, 1213), (2311, 949, 53, 7, 19, 1711), (2311, 983, 215, 8, 7, 2347),
      (2333, 983, 1047, 6, 17, 1957), (2333, 1002, 234, 8, 17, 985), (2339, 914, 146, 8, 19, 827),
      (2339, 941, 173, 8, 7, 2291), (2339, 959, 319, 7, 23, 1369), (2339, 969, 201, 8, 7, 2339),
      (2339, 984, 728, 8, 13, 983), (2339, 992, 352, 7, 17, 1891), (2339, 1007, 1487, 5, 1, 43),
      (2341, 944, 688, 8, 9, 1403), (2341, 958, 702, 8, 11, 1153), (2341, 970, 586, 7, 11, 2551),
      (2341, 979, 595, 7, 17, 1657), (2341, 998, 742, 8, 9, 1427), (2347, 931, 803, 7, 13, 1711),
      (2347, 967, 327, 7, 19, 1669), (2347, 977, 593, 7, 11, 2563), (2347, 1022, 894, 7, 13, 1739),
      (2351, 945, 561, 7, 11, 2531), (2357, 996, 612, 7, 11, 2591), (2371, 965, 709, 8, 7, 1833),
      (2371, 968, 712, 8, 9, 1427), (2371, 1010, 114, 7, 13, 2669), (2377, 947, 179, 8, 7, 2323),
      (2377, 997, 1125, 7, 11, 1343), (2377, 1006, 622, 7, 17, 1693), (2377, 1016, 760, 8, 9, 1451),
      (2377, 1022, 766, 8, 7, 1869), (2381, 935, 167, 8, 13, 1241), (2381, 945, 241, 6, 29, 2213),
      (2381, 978, 82, 7, 17, 1993), (2381, 983, 215, 8, 7, 2387), (2381, 1020, 764, 8, 13, 1007),
      (2383, 937, 809, 7, 13, 1735), (2383, 947, 691, 8, 9, 1423), (2383, 977, 849, 7, 11, 2065),
      (2383, 985, 601, 7, 17, 1681), (2389, 941, 685, 8, 9, 1423), (2389, 952, 1016, 6, 17, 2017),
      (2389, 959, 703, 8, 9, 1431), (2389, 991, 863, 7, 19, 1201), (2389, 1009, 753, 8, 11, 1189),
      (2389, 1019, 251, 8, 13, 1321), (2389, 1022, 766, 8, 9, 1459), (2393, 945, 1425, 5, 17, 323),
      (2393, 947, 179, 8, 25, 653), (2393, 950, 694, 8, 7, 1837), (2393, 977, 337, 7, 13, 2483),
      (2393, 995, 739, 8, 13, 1003), (2393, 1017, 377, 7, 19, 1741), (2393, 1023, 255, 8, 11, 1567),
      (2399, 944, 688, 8, 7, 1837), (2399, 947, 563, 7, 13, 2173), (2399, 951, 695, 8, 7, 1841),
      (2399, 962, 1026, 6, 19, 1811), (2411, 963, 1091, 7, 17, 893), (2417, 1011, 627, 7, 11, 2651),
      (2423, 980, 212, 8, 11, 1531), (2423, 993, 97, 7, 19, 1823), (2437, 976, 208, 8, 7, 2407),
      (2437, 1021, 765, 8, 19, 701), (2441, 965, 709, 8, 7, 1873), (2441, 1004, 876, 7, 11, 2117),
      (2441, 1005, 237, 8, 7, 2459), (2447, 971, 331, 7, 13, 2507), (2477, 1001, 233, 8, 19, 911),
      (2477, 1016, 952, 6, 19, 2293), (2521, 1013, 629, 7, 13, 2309), (2521, 1018, 250, 8, 7, 2527),
      (2531, 1014, 1430, 5, 19, 919)]
    ((rows.find? (fun row => row.1 == p && row.2.1 == k)).getD (0,0,0,0,0,0)).2.2)
    ?_ k p hk uk hp lp up cut qp rp wp
  decide +kernel

end Shift

/-- Prime quotient s at k−4G. -/
def H1 : Prop :=
  ∀ (G k p q r s t w : ℕ), (∃ e : ℕ, G = 2^e) → 64 ≤ G →
    24*G < k → k < 32*G → p.Prime → 64*G < p → 2*p < 4*k+32*G-1 →
    q.Prime → q+32*G+1=2*p+4*k →
    r.Prime → r+4*k+16*G=4*p+1 →
    w.Prime → w+12*k+72*G=8*p+3 →
    s+16*G+1=4*p+4*k → t+144*G+3=4*p+12*k →
    (t.Prime ∨ ∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c) →
    ((∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime)) →
    (60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime) →
    (let n := k*(2*k-1)+32*G*p
     (n%3=2 ∨ (n%3=1 ∧ n%9 ≠ 1)) ∧
       ((8*n+1)%5=2 ∨ (8*n+1)%5=3 ∨ ((8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0))) →
    s.Prime →
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)

/-- Quotient s equal to three times a prime. A further prime can be
forced at k−6G when k is large enough, using the multiplier 21. -/
def H2 : Prop :=
  ∀ (G k p q r s t w : ℕ), (∃ e : ℕ, G = 2^e) → 64 ≤ G →
    24*G < k → k < 32*G → p.Prime → 64*G < p → 2*p < 4*k+32*G-1 →
    q.Prime → q+32*G+1=2*p+4*k →
    r.Prime → r+4*k+16*G=4*p+1 →
    w.Prime → w+12*k+72*G=8*p+3 →
    s+16*G+1=4*p+4*k → t+144*G+3=4*p+12*k →
    (t.Prime ∨ ∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c) →
    ((∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime)) →
    (60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime) →
    (let n := k*(2*k-1)+32*G*p
     (n%3=2 ∨ (n%3=1 ∧ n%9 ≠ 1)) ∧
       ((8*n+1)%5=2 ∨ (8*n+1)%5=3 ∨ ((8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0))) →
    (∃ b : ℕ, b.Prime ∧ s=3*b ∧ 64*G-3 < b) →
    (26*G ≤ k → ∃ y : ℕ, y+72*G+3=8*p+12*k ∧ y.Prime) →
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)

lemma big_scale (h k p : ℕ) (hh : ∃ e : ℕ, h = 2^e)
    (uk : k < 2*h) (up : p ≤ 5*h-3)
    (ln : 1332329 < k*(2*k-1)+2*h*p) :
    ∃ G : ℕ, h=16*G ∧ (∃ e : ℕ, G=2^e) ∧ (G=32 ∨ 64 ≤ G) := by
  have bh : 256 < h := by
    by_contra! h'
    have u := Nat.mul_le_mul (show k ≤ 511 by omega) (show 2*k-1 ≤ 1021 by omega)
    have v := Nat.mul_le_mul (show 2*h ≤ 512 by omega) (show p ≤ 1277 by omega)
    omega
  obtain ⟨e,eq⟩ := hh
  have he : 9 ≤ e := by
    by_contra! l
    have u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show e ≤ 8 by omega)
    omega
  let d := e-4
  have hd : e = 4+d := by dsimp [d]; omega
  refine ⟨2^d,by rw [eq,hd,pow_add];rfl,⟨d,rfl⟩,?_⟩
  rcases (show 5 ≤ d by omega).eq_or_lt with h|h
  · left; rw [← h]; rfl
  · right; exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 6 ≤ d by omega)

theorem main : H1 → H2 → OMA.R_oeis_a373443_R2.H2 := by
  intro c₁ c₂ h k p q hh _ lk uk hp lp up hq _ _ _ eq cut ln
  obtain ⟨G,rfl,hg,scale⟩ := big_scale h k p hh uk up ln
  have he : ∃ e : ℕ, 4*G = 2^e := by
    obtain ⟨a,e⟩ := hg
    exact ⟨2+a,by rw [e,pow_add];rfl⟩
  have hf : ∃ e : ℕ, 2*G = 2^e := by
    obtain ⟨a,e⟩ := hg
    exact ⟨a+1,by rw [e,pow_succ,mul_comm]⟩
  rw [show 2*(16*G)=32*G by omega]
  by_contra fail
  have failE : ¬ ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*(4*G)*p=a+b*(2*b-1) := by
    rwa [show 8*(4*G)=32*G by omega]
  have failF : ¬ ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+16*(2*G)*p=a+b*(2*b-1) := by
    rwa [show 16*(2*G)=32*G by omega]
  obtain ⟨r,s,t,w,er,es,et,ew,hr,hw,hs,ht⟩ := Shift.shifts (4*G) k p
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp he failE
  have hG : 64 ≤ G := by
    rcases scale with e|e
    · exfalso
      apply fail
      rw [show 32*G=1024 by omega]
      apply Shift.tiny k p (by omega) (by omega) hp (by omega) (by omega) (by omega)
      · rwa [show 2*p+4*k-1025=q by omega]
      · rwa [show 4*p+1-(4*k+512)=r by omega]
      · rwa [show 8*p+3-(12*k+2304)=w by omega]
    exact e
  have near : (∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime) := by
    by_cases hh : 28*k+196*G < 16*p+7
    · let v := 16*p+7-(28*k+196*G)
      have ev : v+28*k+196*G=16*p+7 := by unfold v; omega
      have h := Shift.seventh (2*G) k p q r v (by omega) (by omega) hf
        (by omega) (by omega) (by omega) (by omega) hq hr (by omega) (by omega) failF
      exact .inl ⟨v,ev,by omega,h.2⟩
    obtain ⟨hy,y,ey,py⟩ := Shift.back (4*G) k p r s (by omega) he
      (by omega) (by omega) (by omega) hp er es hr hs (by omega) failE
    exact .inr ⟨by omega,by omega,y,by omega,py⟩
  have last : 60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime := by
    intro l
    let z := 32*p+15-(60*k+450*G)
    have ez : z+60*k+450*G=32*p+15 := by unfold z;omega
    have sq : z ≤ (2*G)^2 := by
      have zbound : z ≤ 190*G := by omega
      nlinarith
    exact ⟨z,ez,Shift.eighth G k p r z (by omega) (by omega) hg (by omega) (by omega)
      (by omega) hp hr ez (by omega) sq fail⟩
  have res := Shift.residue (4*G) k p q r s t he (by omega) (by omega) (by omega)
    (by omega) hp hq (by omega) er es et hr hs ht
  rw [show 8*(4*G)=32*G by omega] at res
  have ht' : t.Prime ∨ ∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c := by
    rwa [show 96*G=24*(4*G) by omega]
  apply fail
  rcases hs with sh | ⟨b,pb,eb,lb⟩
  · refine c₁ G k p q r s t w hg hG ?_ ?_ hp ?_ ?_
      hq ?_ hr ?_ hw ?_ ?_ ?_ ht' near last res sh
    all_goals clear res near last; omega
  refine c₂ G k p q r s t w hg hG ?_ ?_ hp ?_ ?_
    hq ?_ hr ?_ hw ?_ ?_ ?_ ht' near last res ⟨b,pb,eb,?_⟩ ?_
  all_goals clear res near last
  all_goals try omega
  intro high
  obtain ⟨y,ey,py⟩ := Shift.low (2*G) k p r s hf (by omega) (by omega) (by omega)
    (by omega) (by omega) hp (by omega) (by omega) hr ⟨b,eb⟩ failF
  exact ⟨y,by omega,py⟩

end OMA.R_oeis_a373443_R2_H2_R1
