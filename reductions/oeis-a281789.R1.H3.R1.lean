import OMAReductions.R_oeis_a281789_R1

-- Credit: @AvPrince26
-- Reduction of oeis-a281789.R1.H3 from @dzako's R1.
-- Source: https://oeis.org/A281789
-- The consecutive-cube comparison in ratio_sum_side follows R1.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a281789.R1.H1.lean

/-!
For n = t², write a = n-h for the larger summand and n+j for the
larger base in the nontrivial difference. If either displacement r
satisfies r² = 3t, we can reconstruct both witnesses. The proof
does not identify the observed h with j in advance (at n=9 the
ordered sum gives h=1 while j=3).

* Either equation alone forces equality in the band (r²-3t)² ≤ 2r.
  The proof brackets a corrected cube with denominator nine and uses a congruence modulo 54.
* If 3tr = w³, the spacing gcd(r,w²) between the possible roots
  proves the same rigidity throughout r⁵ ≤ 64t⁶.
* In the symmetric case, eliminating the mean of b and c gives an
  integral remainder and lower bounds on any exceptional h.
* For two strictly short displacements we bound the nonzero
  difference jX³-hY³, where X=b+1-h and Y=c-1-j, and exclude
  small rational cube ratios by a congruence modulo six.

The remaining three exclusions are hypotheses. Each retains the
original count condition on t².
-/

namespace OMA.R_oeis_a281789_R1_H3_R1

open OMA.S_oeis_a281789

/-- Exceptional common displacement beyond the symmetric bounds. -/
def H1 : Prop := ∀ t h a b c : ℕ, 2 ≤ t → IsTerm (t^2) →
    0 < b → b ≤ a → 0 < h → a+h=t^2 →
    a^3+b^3+1=(t^2)^3 → (t^2+h)^3+1=(t^2)^3+c^3 →
    24*t < h^2 → 3*t^4 < h^5 → t^24 < 23*h^28 →
    (∀ w : ℕ, w^3=3*t*h → 64*t^6 < h^5) → False

/-- Distinct short displacements with no small rational cube ratio
and with restricted common divisors of the centered signed sums. -/
def H2 : Prop := ∀ t h j a b c : ℕ, 2 ≤ t → IsTerm (t^2) →
    0 < b → b ≤ a → 0 < h → a+h=t^2 →
    a^3+b^3+1=(t^2)^3 → 0 < j → (t^2+j)^3+1=(t^2)^3+c^3 →
    h ≠ j → h^2 < 3*t → j^2 < 3*t →
    2*(h:ℤ) < ((h:ℤ)^2-3*t)^2 → 2*(j:ℤ) < ((j:ℤ)^2-3*t)^2 →
    (∀ w : ℕ, w^3 ≠ 3*t*h) → (∀ w : ℕ, w^3 ≠ 3*t*j) →
    (∀ α β : ℕ, 0 < α → 0 < β → α^3*j=β^3*h → 6 < α+β) →
    j*(b+1-h)^3 ≠ h*(c-1-j)^3 →
    (Nat.gcd (b+1-h) (c-1-j))^3 < 27*t^4 → False

/-- Unequal displacements with at least one beyond the short range.
Neither lies in the band, and any cubic leading term must be far out. -/
def H3 : Prop := ∀ t h j a b c : ℕ, 2 ≤ t → IsTerm (t^2) →
    0 < b → b ≤ a → 0 < h → a+h=t^2 →
    a^3+b^3+1=(t^2)^3 → 0 < j → (t^2+j)^3+1=(t^2)^3+c^3 →
    h ≠ j → (3*t < h^2 ∨ 3*t < j^2) →
    2*(h:ℤ) < ((h:ℤ)^2-3*t)^2 → 2*(j:ℤ) < ((j:ℤ)^2-3*t)^2 →
    (∀ w : ℕ, w^3=3*t*h → 64*t^6 < h^5) →
    (∀ w : ℕ, w^3=3*t*j → 64*t^6 < j^5) → False

/-- Take the larger summand on the left of the square and a difference
    distinct from the representation with smaller base one. -/
theorem two_sides (t : ℕ) (term : IsTerm (t^2)) :
    2 ≤ t ∧ ∃ a b h j c : ℕ, 0 < b ∧ b ≤ a ∧ 0 < h ∧ a+h=t^2 ∧
      a^3+b^3+1=(t^2)^3 ∧ 0 < j ∧ (t^2+j)^3+1=(t^2)^3+c^3 := by
  obtain ⟨hn,hs,hd⟩ := term
  have pos : 1 ≤ (t^2)^3 := by simpa using Nat.pow_le_pow_left hn 3
  obtain ⟨⟨b,a⟩,one⟩ := Set.ncard_eq_one.mp hs
  have sum : 1 ≤ b ∧ b ≤ a ∧ b^3+a^3=(t^2)^3-1 := by
    have h := Set.mem_singleton (b,a)
    rw [← one] at h
    exact h
  obtain ⟨hb,ba,s⟩ := sum
  have below : a < t^2 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have ht : 2 ≤ t := by
    by_contra! h
    have small := Nat.pow_le_pow_left (show t ≤ 1 by omega) 2
    rw [one_pow] at small
    omega
  obtain ⟨⟨q,c⟩,mem,ne⟩ := Set.exists_ne_of_one_lt_ncard
    (lt_of_lt_of_eq (show (1:ℕ) < 2 by decide) hd.symm) (t^2,1)
  change 1 ≤ c ∧ c < q ∧ q^3=c^3+((t^2)^3-1) at mem
  obtain ⟨hc,_,d⟩ := mem
  have above : t^2 < q := by
    by_contra! h
    have cap := Nat.pow_le_pow_left h 3
    have c1 : c = 1 := by
      by_contra neq
      have big := Nat.pow_le_pow_left (show 2 ≤ c by omega) 3
      norm_num at big
      omega
    have same : q^3 = (t^2)^3 := by rw [c1,one_pow] at d; omega
    have qq : q = t^2 := by
      by_contra neq
      have big := Nat.pow_le_pow_left (show q+1 ≤ t^2 by omega) 3
      nlinarith only [big,same,Nat.zero_le q,Nat.zero_le (q^2)]
    exact ne (Prod.ext qq c1)
  refine ⟨ht,a,b,t^2-a,q-t^2,c,hb,ba,by omega,by omega,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le above.le]
  omega

/-- The boundary h² = 3t produces the two Mahler identities. -/
theorem mahler_pair (t h : ℕ) (ht : 2 ≤ t) (hh : h^2=3*t) :
    ∃ a b c : ℕ, 0 < a ∧ a+h = t^2 ∧ a^3+b^3+1=(t^2)^3 ∧
      (t^2+h)^3+1=(t^2)^3+c^3 := by
  have hp : 0 < h := by
    by_contra! bad
    rw [show h=0 by omega] at hh
    norm_num at hh
    omega
  have step : 2*t ≤ t^2 := by nlinarith
  have sq : h < t^2 := by
    by_contra! far
    have big := Nat.pow_le_pow_left (step.trans far) 2
    nlinarith only [ht,step,hh,big]
  have mult : 1 ≤ t*h := by
    have := Nat.mul_le_mul (show 1 ≤ t by omega) hp
    omega
  have hz : (h : ℤ)^2=3*(t : ℤ) := by exact_mod_cast hh
  refine ⟨t^2-h,t*h-1,t*h+1,by omega,by omega,?_,?_⟩
  · zify [sq.le,mult]
    linear_combination (((t:ℤ)^3-1)*h) * hz
  · zify
    linear_combination ((1-(t:ℤ)^3)*h) * hz

private theorem band_identity (t h b e d A : ℤ)
    (hs : e^2 = 1) (hb : b^3 = 3*t^4*h - 3*e*t^2*h^2 + h^3 - e)
    (hd : d = h^2 - 3*t) (ha : A = 3*h^3 - 4*d*h - 9*e) :
    (9*b)^3 - A^3 =
      d*h*(27*d^3 - 44*d^2*h^2 + 18*d*h^4 + 189*e*d*h - 162*e*h^3 + 972) := by
  subst A
  subst d
  linear_combination 729*hb + (729*e - 243*(3*h^3 - 4*(h^2-3*t)*h))*hs

private theorem band_four (h d : ℤ) (hh : 32 ≤ h) (dd : 16*d^2 ≤ h^2) : 4*|d| ≤ h := by
  have hp : 0 < h := by omega
  by_contra! hgt
  have sq := mul_pos (sub_pos.mpr hgt) (show 0 < 4*|d|+h by positivity)
  nlinarith only [sq,dd,sq_abs d]

private theorem band_remainder (h d e : ℤ) (hh : 32 ≤ h)
    (dd : 16*d^2 ≤ h^2) (ad : |d| ≤ d^2) (ae : |e| ≤ 1) :
    |27*d^4*h - 44*d^3*h^3 + 189*e*d^2*h^2 - 162*e*d*h^4 + 972*d*h| ≤
      6*d^2*h^5 := by
  have hp : 0 < h := by omega
  have h12 : h ≤ h^2 := by nlinarith only [hh, mul_le_mul_of_nonneg_right hh hp.le]
  let B := d^2*h^4
  let C := d^2*h^2
  have t1 : 16*d^4*h ≤ B := by
    unfold B
    nlinarith only [mul_le_mul_of_nonneg_right dd (show 0 ≤ d^2*h by positivity),
      mul_le_mul_of_nonneg_right (show 1 ≤ h by omega) (show 0 ≤ d^2*h^3 by positivity)]
  have t2 : 4*|d^3*h^3| ≤ B := by
    rw [show d^3*h^3 = d*(d^2*h^3) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ d^2*h^3 by positivity)]
    unfold B
    nlinarith only [mul_le_mul_of_nonneg_right (band_four h d hh dd)
      (show 0 ≤ d^2*h^3 by positivity)]
  have t3 : |e*d^2*h^2| ≤ C := by
    rw [mul_assoc,abs_mul,abs_of_nonneg (show 0 ≤ d^2*h^2 by positivity)]
    exact mul_le_of_le_one_left (by positivity) ae
  have t4 : |e*d*h^4| ≤ B := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ h^4 by positivity)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg d) ae).trans ad) (by positivity)
  have t5 : |d*h| ≤ C := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul ad h12 hp.le (sq_nonneg d)
  have limit : 1161*C + 175*B ≤ 6*d^2*h^5 := by
    unfold B C
    have hu : 1024 ≤ h^2 := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 32) hh 2
    nlinarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ d^2*h^2 by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ d^2*h^4 by positivity),
      show 0 ≤ d^2*h^2 by positivity, show 0 ≤ d^2*h^4 by positivity]
  have t1p : 0 ≤ d^4*h := by positivity
  have a2a := le_abs_self (d^3*h^3)
  have a2b := neg_le_abs (d^3*h^3)
  have a3 := abs_le.mp t3
  have a4 := abs_le.mp t4
  have a5 := abs_le.mp t5
  apply abs_le.mpr
  constructor <;> nlinarith only [t1p,t1,t2,a2a,a2b,a3.1,a3.2,a4.1,a4.2,a5.1,a5.2,limit]

private theorem band_cube_six (x : ℤ) : x^3 % 6 = x % 6 := by
  rw [show x^3=x*x*x by ring,Int.mul_emod,Int.mul_emod x x]
  have low : 0 ≤ x % 6 := by omega
  have high : x % 6 < 6 := by omega
  generalize x % 6 = z at *
  interval_cases z <;> decide

private theorem band_residue (t h b e r : ℤ) (hs : e^2 = 1)
    (hb : b^3 = 3*t^4*h - 3*e*t^2*h^2 + h^3 - e)
    (hm : 54 ∣ 9*h-12*t*h+h^3-r) :
    (9*b-(3*h^3-4*(h^2-3*t)*h-9*e)-r)%54=0 := by
  have cubes : b^3=(h-e*t^2)^3+(e*t^2)^3-e := by
    linear_combination hb - (3*h*t^4)*hs
  have hb6 := band_cube_six b
  have he6 := band_cube_six (e*t^2)
  have hh6 := band_cube_six (h-e*t^2)
  have h6 : (b-h+e)%6=0 := by omega
  obtain ⟨q,hq⟩ := hm
  rw [show 9*b-(3*h^3-4*(h^2-3*t)*h-9*e)-r =
      9*(b-h+e)+(9*h-12*t*h+h^3-r) by ring, hq]
  omega

/-- The gap to the next admissible cube is governed by the least
positive residue of the correction modulo fifty-four. -/
theorem band_mod (t h b e r : ℤ) (hs : e^2 = 1)
    (hb : b^3 = 3*t^4*h - 3*e*t^2*h^2 + h^3 - e)
    (h1 : 32 ≤ h) (h2 : 16*(h^2-3*t)^2 ≤ h^2) (hr : 0<r ∧ r≤54)
    (hm : 54 ∣ 9*h-12*t*h+h^3-r) (h3 : (h^2-3*t)^2 ≤ r*h) : h^2 = 3*t := by
  let d := h^2 - 3*t
  let A := 3*h^3 - 4*d*h - 9*e
  let Y := 9*b
  have hp : 0 < h := by omega
  have ae : |e| ≤ 1 := by
    rw [← sq_abs] at hs
    nlinarith
  have ad : |d| ≤ d^2 := by
    by_cases zero : |d| ≤ 0
    · exact zero.trans (sq_nonneg d)
    have le := mul_le_mul_of_nonneg_right (show 1 ≤ |d| by omega) (abs_nonneg d)
    rwa [one_mul,← pow_two,sq_abs] at le
  change 16*d^2 ≤ h^2 at h2
  change d^2 ≤ r*h at h3
  have main : |Y^3 - A^3 - 18*d^2*h^5| ≤ 6*d^2*h^5 := by
    have ident := band_identity t h b e d A hs hb rfl rfl
    change (9*b)^3 - A^3 = _ at ident
    unfold Y
    rw [ident]
    convert band_remainder h d e h1 h2 ad ae using 2
    ring
  have size : 29*h^3 ≤ 10*A := by
    have d4 : 4*d ≤ h := by
      have := band_four h d h1 h2
      have := le_abs_self d
      omega
    have dh := mul_le_mul_of_nonneg_right d4 hp.le
    have hsq := mul_le_mul_of_nonneg_right h1 hp.le
    have hc := mul_le_mul_of_nonneg_right h1 (sq_nonneg h)
    unfold A
    nlinarith only [dh,hsq,hc,h1,(abs_le.mp ae).2]
  have ap : 0 ≤ A := by linarith only [size,show 0 ≤ h^3 by positivity]
  by_contra ne
  have dn : d ≠ 0 := sub_ne_zero.mpr ne
  have changeCube : 0 < Y^3 - A^3 := by
    linarith only [(abs_le.mp main).1,show 0 < d^2*h^5 by positivity]
  have cap : Y^3 - A^3 ≤ 24*r*h^6 := by
    nlinarith only [(abs_le.mp main).2,
      mul_le_mul_of_nonneg_right h3 (show 0 ≤ h^5 by positivity)]
  have larger : A+1 ≤ Y := by
    by_contra! less
    have neg : Y-A ≤ 0 := by omega
    have pos : 0 ≤ Y^2+Y*A+A^2 := by nlinarith [sq_nonneg (Y+A)]
    nlinarith only [changeCube,mul_nonpos_of_nonpos_of_nonneg neg pos]
  have res : (Y-A-r)%54=0 := band_residue t h b e r hs hb hm
  have next : A+r ≤ Y := by omega
  have rp : 0 < r := hr.1
  have gap := pow_le_pow_left₀ (show 0 ≤ A+r by omega) next 3
  have big := mul_self_le_mul_self (show 0 ≤ 29*h^3 by positivity) size
  nlinarith only [gap,mul_le_mul_of_nonneg_right big rp.le,cap,
    show 0 ≤ A*r^2 by positivity, show 0 < r^3 by positivity,
    show 0 ≤ r*h^6 by positivity]

private theorem no_between (x y : ℕ) (lo : x^3 < y^3) (hi : y^3 < (x+1)^3) : False := by
  by_cases e : y ≤ x
  · exact lo.not_ge (Nat.pow_le_pow_left e 3)
  exact hi.not_ge (Nat.pow_le_pow_left (by omega) 3)

-- Enumerate k = h² - 3t + 7. The approximation h(12t-h²)/9
-- gives a bracket for each sign, allowing both neighboring intervals.
set_option maxHeartbeats 3000000 in
private theorem small_table : ∀ i : Fin 32, ∀ j : Fin 15,
    let h := i.val
    let k := j.val
    let t := (h^2+7-k)/3
    0 < h → 2 ≤ t → h^2+7=3*t+k → k ≠ 7 → (k^2+49 ≤ 2*h+14*k) →
    let a := h*(12*t-h^2)/9
    let v := 3*t^4*h + h^3
    let u := 3*t^2*h^2 + 1
    (((a-1)^3 < v-u ∧ v-u < a^3) ∨ (a^3 < v-u ∧ v-u < (a+1)^3)) ∧
    (((a+1)^3 < v+u ∧ v+u < (a+1+1)^3) ∨
      ((a+1+1)^3 < v+u ∧ v+u < (a+1+1+1)^3)) := by
  decide +kernel

private theorem small_curve (t h b : ℕ) (ht : 2 ≤ t) (hp : 0 < h) (hh : h < 32)
    (hb : b^3+(3*t^2*h^2+1)=3*t^4*h+h^3 ∨ b^3=3*t^4*h+h^3+(3*t^2*h^2+1))
    (h2 : ((h:ℤ)^2-3*t)^2 ≤ 2*h) : h^2=3*t := by
  by_contra ne
  have limits : -7 ≤ (h:ℤ)^2-3*t ∧ (h:ℤ)^2-3*t ≤ 7 := by
    have hc : (h:ℤ) < 32 := by exact_mod_cast hh
    constructor <;> by_contra! e <;> nlinarith
  let k := h^2+7-3*t
  have hk : h^2+7=3*t+k := by
    unfold k
    rw [← Nat.cast_pow] at limits
    omega
  have ks : k < 15 := by
    rw [← Nat.cast_pow] at limits
    omega
  have bound : k^2+49 ≤ 2*h+14*k := by
    zify at hk ⊢
    rw [show (h:ℤ)^2-3*t=(k:ℤ)-7 by omega] at h2
    nlinarith only [h2]
  have tab := small_table ⟨h,hh⟩ ⟨k,ks⟩
  dsimp only at tab
  rw [show (h^2+7-k)/3=t by omega] at tab
  obtain ⟨s,d⟩ := tab hp ht hk (by omega) bound
  let a := h*(12*t-h^2)/9
  rcases hb with e|e
  · have eq : 3*t^4*h+h^3-(3*t^2*h^2+1)=b^3 := by omega
    rw [eq] at s
    rcases s with ⟨lo,hi⟩|⟨lo,hi⟩
    · by_cases p : a = 0
      · change b^3 < a^3 at hi
        rw [p] at hi
        omega
      have step : b^3 < (a-1+1)^3 := by rw [show a-1+1=a by omega]; exact hi
      exact no_between (a-1) b lo step
    · exact no_between a b lo hi
  · rw [← e] at d
    rcases d with d|d
    · exact no_between (a+1) b d.1 d.2
    · exact no_between (a+1+1) b d.1 d.2

private theorem double_large (t h b e : ℤ) (hs : e^2=1)
    (hb : b^3=3*t^4*h-3*e*t^2*h^2+h^3-e) (h1 : 32 ≤ h)
    (h2 : (h^2-3*t)^2 ≤ 2*h) : h^2=3*t := by
  let r := 54 - (-(9*h-12*t*h+h^3))%54
  have hr : 2 ≤ r ∧ r ≤ 54 := by
    unfold r
    rw [mul_assoc 12 t h]
    have := band_cube_six h
    omega
  refine band_mod t h b e r hs hb h1 ?_ (by omega) ?_ ?_
  · nlinarith only [h2,h1]
  · unfold r
    omega
  · exact h2.trans (mul_le_mul_of_nonneg_right hr.1 (by omega))

/-- A single cube on either side suffices throughout the band
(h² - 3t)² ≤ 2h. There is no lower cutoff on h. -/
theorem double_band (t h b : ℕ) (ht : 2 ≤ t) (hp : 0 < h)
    (hb : b^3+(3*t^2*h^2+1)=3*t^4*h+h^3 ∨ b^3=3*t^4*h+h^3+(3*t^2*h^2+1))
    (h2 : ((h:ℤ)^2-3*t)^2 ≤ 2*h) : h^2=3*t := by
  by_cases hh : h < 32
  · exact small_curve t h b ht hp hh hb h2
  have large : 32 ≤ (h:ℤ) := by omega
  rcases hb with e|e
  · zify at e
    have r := double_large t h b 1 (by decide) (by linarith only [e]) large h2
    exact_mod_cast r
  · zify at e
    have r := double_large t h b (-1) (by decide) (by linarith only [e]) large h2
    exact_mod_cast r

private theorem grid_step (t h w : ℕ) (hp : 0 < h) (hw : w^3=3*t*h)
    (hu : h^5 ≤ 64*t^6) :
    0 < Nat.gcd h (w^2) ∧ h^4 ≤ 16*Nat.gcd h (w^2)*t^4 := by
  let g := Nat.gcd h (w^2)
  have div : h^2 ∣ g^3 := by
    unfold g
    rw [← Nat.pow_gcd_pow]
    apply Nat.dvd_gcd
    · exact ⟨h,by ring⟩
    · rw [show (w^2)^3=(w^3)^2 by ring,hw]
      exact ⟨(3*t)^2,by ring⟩
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have g3 := Nat.le_of_dvd (show 0 < g^3 by positivity) div
  refine ⟨gp,?_⟩
  change h^4 ≤ 16*g*t^4
  by_contra! e
  have m := Nat.mul_le_mul_right (h^2) (Nat.pow_le_pow_left hu 2)
  nlinarith only [m,Nat.mul_le_mul_right (4096*t^12) g3,
    Nat.pow_lt_pow_left e (by decide : 3 ≠ 0)]

private theorem grid_gap (L X Y g : ℕ) (gx : g ∣ X) (gy : g ∣ Y)
    (lx : 5*L ≤ 2*X) (ly : 5*L ≤ 2*Y) (lt : X < Y) :
    X^3 + 18*g*L^2 ≤ Y^3 := by
  have diff := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub gy gx)
  have far : X+g ≤ Y := by omega
  have lo : 75*L^2 ≤ 4*(X^2+X*Y+Y^2) := by
    nlinarith only [Nat.pow_le_pow_left lx 2,Nat.pow_le_pow_left ly 2,Nat.mul_le_mul lx ly]
  nlinarith only [Nat.mul_le_mul_left g lo,Nat.mul_le_mul_right (X^2+X*Y+Y^2) far,
    Nat.zero_le (g*L^2)]

/-- Rigidity on the lattice with step gcd(h,w²) when 3th is a cube.
Both signs give the same absolute error after cubing. -/
theorem grid_rigidity (t h L X Y w : ℕ) (ht : 2 ≤ t) (hp : 0 < h)
    (hw : w^3=3*t*h) (hu : h^5 ≤ 64*t^6) (hl : L=t^2*h)
    (gx : h ∣ X) (gy : w^2 ∣ Y) (lx : 5*L ≤ 2*X) (ly : 5*L ≤ 2*Y)
    (eq : X^3+h^6=Y^3+9*t^2*h^2 ∨ Y^3+h^6=X^3+9*t^2*h^2) : h^2=3*t := by
  let g := Nat.gcd h (w^2)
  obtain ⟨gp,m⟩ := grid_step t h w hp hw hu
  change 0 < g at gp
  change h^4 ≤ 16*g*t^4 at m
  have dx : g ∣ X := dvd_trans (Nat.gcd_dvd_left _ _) gx
  have dy : g ∣ Y := dvd_trans (Nat.gcd_dvd_right _ _) gy
  have pq : 0 < g*(t^2*h)^2 := by positivity
  have small : h^6 < 18*g*L^2 := by
    rw [hl]
    nlinarith only [Nat.mul_le_mul_right (h^2) m,pq]
  have other : 9*t^2*h^2 < 18*g*L^2 := by
    rw [hl]
    have big : 1 ≤ g*t^2 := show 0 < g*t^2 by positivity
    nlinarith only [Nat.mul_le_mul_right (9*t^2*h^2) big,pq]
  have same : X=Y := by
    rcases lt_trichotomy X Y with a|a|a
    · have step := grid_gap L X Y g dx dy lx ly a
      rcases eq with e|e <;> omega
    · exact a
    · have step := grid_gap L Y X g dy dx ly lx a
      rcases eq with e|e <;> omega
  have sq : (h^2)^2*h^2=(3*t)^2*h^2 := by
    rw [same] at eq
    rcases eq with e|e <;> nlinarith only [e]
  have sq' := Nat.eq_of_mul_eq_mul_right (show 0<h^2 by positivity) sq
  rcases lt_trichotomy (h^2) (3*t) with a|a|a
  · exact (ne_of_lt (Nat.pow_lt_pow_left a (by decide : 2 ≠ 0)) sq').elim
  · exact a
  · exact (ne_of_lt (Nat.pow_lt_pow_left a (by decide : 2 ≠ 0)) sq'.symm).elim

private theorem grid_height (t h b w : ℕ) (hw : w^3=3*t*h)
    (hbig : 2*t^4*h ≤ b^3) : 5*(t^2*h) ≤ 2*(b*w^2) := by
  by_contra! e
  have cmp := Nat.pow_lt_pow_left e (by decide : 3 ≠ 0)
  rw [show (2*(b*w^2))^3 = 8*b^3*(w^3)^2 by ring,hw] at cmp
  nlinarith only [cmp,Nat.mul_le_mul_right (t^2*h^2) hbig,Nat.zero_le (t^6*h^3)]

/-- One-sided test on the sum representation. -/
theorem sum_grid (t h a b w : ℕ) (ht : 2 ≤ t) (hp : 0 < h) (ba : b ≤ a)
    (ha : a+h=t^2) (sm : a^3+b^3+1=(t^2)^3)
    (hw : w^3=3*t*h) (hu : h^5 ≤ 64*t^6) : h^2=3*t := by
  have near : 3*t^2 ≤ 4*a := by
    by_contra! e
    nlinarith only [Nat.pow_lt_pow_left e (by decide : 3 ≠ 0),sm,
      Nat.pow_le_pow_left ba 3,Nat.pow_le_pow_left ht 6]
  have low : 2*t^4*h ≤ b^3 := by
    have id : h*((t^2)^2+t^2*a+a^2)=b^3+1 := by
      rw [← ha] at sm ⊢
      nlinarith only [sm]
    have big : 0 < t^4*h := by positivity
    have aux : 32*t^4+t^4 ≤ 16*((t^2)^2+t^2*a+a^2) := by
      nlinarith only [Nat.pow_le_pow_left near 2,Nat.mul_le_mul_left (t^2) near,
        Nat.zero_le (t^4)]
    nlinarith only [Nat.mul_le_mul_right h aux,big,id]
  refine grid_rigidity t h (t^2*h) (h*(2*t^2+a)) (b*w^2) w ht hp hw hu rfl
    (dvd_mul_right _ _) (dvd_mul_left _ _) ?_ (grid_height t h b w hw low) (Or.inl ?_)
  · nlinarith only [Nat.mul_le_mul_left h near,Nat.zero_le (t^2*h)]
  · rw [show (b*w^2)^3=b^3*(w^3)^2 by ring,hw,
      show 9*t^2*h^2=(3*t*h)^2 by ring,← add_one_mul]
    rw [show (3*t*h)^2=9*t^2*h^2 by ring,←ha]
    rw [←ha] at sm
    nlinarith only [congrArg (fun x : ℕ => x*(9*(a+h)*h^2)) sm]

/-- One-sided test on the difference representation. -/
theorem diff_grid (t j c w : ℕ) (ht : 2 ≤ t) (jp : 0 < j)
    (df : (t^2+j)^3+1=(t^2)^3+c^3)
    (hw : w^3=3*t*j) (hu : j^5 ≤ 64*t^6) : j^2=3*t := by
  have low : 2*t^4*j ≤ c^3 := by
    nlinarith only [df,Nat.zero_le (t^4*j),Nat.zero_le (t^2*j^2),Nat.zero_le (j^3)]
  refine grid_rigidity t j (t^2*j) (j*(3*t^2+j)) (c*w^2) w ht jp hw hu rfl
    (dvd_mul_right _ _) (dvd_mul_left _ _) ?_ (grid_height t j c w hw low) (Or.inr ?_)
  · nlinarith only [Nat.zero_le (t^2*j),Nat.zero_le (j^2)]
  · rw [show (c*w^2)^3=c^3*(w^3)^2 by ring,hw]
    nlinarith only [congrArg (fun x : ℕ => x*(9*t^2*j^2)) df]

/-- Restrictions imposed by each of the two one-sided equations. -/
theorem separated (t h j a b c : ℕ) (ht : 2 ≤ t) (hp : 0 < h) (jp : 0 < j)
    (ba : b ≤ a) (ha : a+h=t^2) (sm : a^3+b^3+1=(t^2)^3)
    (df : (t^2+j)^3+1=(t^2)^3+c^3) (nh : h^2 ≠ 3*t) (nj : j^2 ≠ 3*t) :
    2*(h:ℤ) < ((h:ℤ)^2-3*t)^2 ∧ 2*(j:ℤ) < ((j:ℤ)^2-3*t)^2 ∧
    (∀ w : ℕ, w^3=3*t*h → 64*t^6 < h^5) ∧
    (∀ w : ℕ, w^3=3*t*j → 64*t^6 < j^5) := by
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! e
    apply nh
    refine double_band t h b ht hp ?_ e
    left
    rw [show t^4=(t^2)^2 by ring, ←ha]
    rw [←ha] at sm
    nlinarith only [sm]
  · by_contra! e
    apply nj
    refine double_band t j c ht jp ?_ e
    right
    nlinarith only [df]
  · intro w hw
    by_contra! e
    exact nh (sum_grid t h a b w ht hp ba ha sm hw e)
  · intro w hw
    by_contra! e
    exact nj (diff_grid t j c w ht jp df hw e)

/- Eliminate m, the average of b and c, while keeping d, their half-gap. -/
set_option maxHeartbeats 1500000 in
private theorem sym_eliminate (n h m d : ℤ)
    (p : d*(3*m^2+d^2) = 3*n*h^2+1)
    (q : m*(m^2+3*d^2) = h*(3*n^2+h^2)) :
    27*(n^3-d^3)*h^2*(h^4-9*d^3*n) =
      (d^3-1)*(27*(n*h^2)^2+9*(11*d^3+1)*(n*h^2)+(8*d^3+1)^2) := by
  let A := 3*n*h^2+8*d^3+1
  let Z := 3*d*h*(3*n^2+h^2)
  have e : m*A = Z := by
    unfold A Z
    linear_combination 3*d*q - m*p
  have r : 3*n*h^2-d^3+1 = 3*d*m^2 := by linear_combination -p
  have poly : (3*n*h^2-d^3+1)*A^2 = 3*d*Z^2 := by
    rw [r, ←e]
    ring
  unfold A Z at poly
  linear_combination poly

set_option maxHeartbeats 1500000 in
private theorem sym_divisor (n h D W : ℤ)
    (hw : W = h^2*(h^4-9*D*n)-9*D*(D-1))
    (eq : 27*(n^3-D)*h^2*(h^4-9*D*n) =
      (D-1)*(27*(n*h^2)^2+9*(11*D+1)*(n*h^2)+(8*D+1)^2)) :
    h^2 ∣ W*(64*W+81)^2 := by
  let K := 27*(n^3-D)*(h^4-9*D*n)-(D-1)*(27*n^2*h^2+9*(11*D+1)*n)
  have k : (D-1)*(8*D+1)^2 = h^2*K := by
    unfold K
    linear_combination -eq
  let Z := -9*D*(D-1)
  have z : Z*(64*Z+81)^2 = h^2*(-729*D*(9-8*D)^2*K) := by
    unfold Z
    linear_combination (-729*D*(9-8*D)^2)*k
  let P := 4096*(W^2+W*Z+Z^2)+10368*(W+Z)+6561
  have diff : W*(64*W+81)^2-Z*(64*Z+81)^2 = (W-Z)*P := by
    unfold P
    ring
  have w : W-Z = h^2*(h^4-9*D*n) := by unfold Z; linear_combination hw
  refine ⟨(h^4-9*D*n)*P-729*D*(9-8*D)^2*K, ?_⟩
  rw [w,z] at diff
  linear_combination diff

set_option maxHeartbeats 1500000 in
private theorem sym_cubic (n h W : ℤ) (np : 0 < n) (hp : 0 < h) (wp : 1 ≤ W)
    (dvd : h^2 ∣ W*(64*W+81)^2) (upper : 1944*n^4*W ≤ 198*h^10) :
    n^12 < 23*h^28 := by
  have wpos : 0 < W := by omega
  have lower : h^2 ≤ W*(64*W+81)^2 := Int.le_of_dvd (by positivity) dvd
  have sq := pow_le_pow_left₀ (show 0 ≤ 64*W+81 by positivity)
    (show 64*W+81 ≤ 145*W by omega) 2
  have bound : h^2 ≤ 21025*W^3 := by
    nlinarith only [lower, mul_le_mul_of_nonneg_left sq wpos.le]
  have big := mul_le_mul_of_nonneg_left bound (show 0 ≤ n^12 by positivity)
  have cube := pow_le_pow_left₀ (show 0 ≤ 1944*n^4*W by positivity) upper 3
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ h^2 by positivity)
  nlinarith only [big, cube, show 0 < h^30 by positivity]

set_option maxHeartbeats 1800000 in
private theorem sym_estimate (n h D : ℤ) (hn : 1 < n) (hp : 0 < h) (hh : h < n)
    (hd : D = 1 ∨ 64 ≤ D) (hdn : D < n^3)
    (eq : 27*(n^3-D)*h^2*(h^4-9*D*n) =
      (D-1)*(27*(n*h^2)^2+9*(11*D+1)*(n*h^2)+(8*D+1)^2)) :
    h^4 = 9*n ∨ (576*n < h^4 ∧ 3*n^2 < h^5 ∧ n^12 < 23*h^28) := by
  have np : 0 < n := by omega
  have dn : 0 < n^3 - D := by omega
  have coef : 0 < 27*(n^3-D)*h^2 := by positivity
  rcases hd with hd | hd
  · left
    have z : 27*(n^3-D)*h^2*(h^4-9*D*n) = 0 := by
      rw [eq, hd]
      ring
    have zz := (mul_eq_zero.mp z).resolve_left coef.ne'
    rw [hd] at zz
    omega
  right
  have dp : 0 < D := by omega
  let B := 27*(n*h^2)^2+9*(11*D+1)*(n*h^2)+(8*D+1)^2
  have bp : 0 < B := by unfold B; positivity
  have rhs : 0 < (D-1)*B := mul_pos (by omega) bp
  have L : 0 < h^4-9*D*n := by
    by_contra! neg
    have he := mul_nonpos_of_nonneg_of_nonpos coef.le neg
    rw [eq] at he
    exact rhs.not_ge he
  refine ⟨?_, ?_⟩
  · nlinarith only [L, mul_le_mul_of_nonneg_right hd np.le]
  have h2 : 0 < h^2 := by positivity
  have sq := pow_le_pow_left₀ hp.le hh.le 2
  have X : 9*D < n*h^2 := by
    apply lt_of_mul_lt_mul_left _ np.le
    nlinarith only [L, mul_le_mul_of_nonneg_right sq h2.le]
  have small : 9*D < n^3 := by
    nlinarith only [X, mul_le_mul_of_nonneg_right sq np.le]
  have ub : B ≤ 40*(n*h^2)^2 := by
    unfold B
    have aux := pow_le_pow_left₀ (show 0 ≤ 8*D+1 by omega)
      (show 8*D+1 ≤ n*h^2 by omega) 2
    have aux' := mul_le_mul_of_nonneg_right (show 9*(11*D+1) ≤ 12*(n*h^2) by omega)
      (show 0 ≤ n*h^2 by positivity)
    nlinarith only [aux, aux']
  have Lupper : n*(h^4-9*D*n) ≤ 2*D*h^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < n^2*h^2 by positivity)
    have low : 24*n^3*h^2 ≤ 27*(n^3-D)*h^2 :=
      mul_le_mul_of_nonneg_right (by omega) h2.le
    have low' := mul_le_mul_of_nonneg_right low L.le
    rw [eq] at low'
    have high : (D-1)*B ≤ D*(40*(n*h^2)^2) := mul_le_mul (by omega) ub bp.le dp.le
    have bound := low'.trans high
    nlinarith only [bound, show 0 < D*n^2*h^4 by positivity]
  -- A second integral remainder gives a larger separation.
  let W := h^2*(h^4-9*D*n)-9*D*(D-1)
  let C := 27*n^2*(h^4-9*D*n)+9*(11*D+1)*(n*h^2)+(8*D+1)^2+243*D^2
  have residual : 27*(n^3-D)*W = (D-1)*C := by
    unfold W C
    linear_combination eq
  have cp : 0 < C := by unfold C; positivity
  have wp : 1 ≤ W := by
    by_contra! le
    have he := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 27*(n^3-D) by positivity)
      (show W ≤ 0 by omega)
    rw [residual] at he
    exact (mul_pos (show 0 < D-1 by omega) cp).not_ge he
  have Cup : C ≤ 198*D*(n*h^2) := by
    unfold C
    have left := mul_le_mul_of_nonneg_right Lupper np.le
    have mid := mul_le_mul_of_nonneg_right (show 9*(11*D+1) ≤ 108*D by omega)
      (show 0 ≤ n*h^2 by positivity)
    have cross := mul_le_mul (show 8*D+1 ≤ 9*D by omega) (show 8*D+1 ≤ n*h^2 by omega)
      (show 0 ≤ 8*D+1 by omega) (show 0 ≤ 9*D by omega)
    have tail := mul_le_mul_of_nonneg_right X.le dp.le
    nlinarith only [left, mid, cross, tail]
  have top : 24*n^3*W ≤ D*(198*D*(n*h^2)) := calc
    _ ≤ 27*(n^3-D)*W := mul_le_mul_of_nonneg_right (by omega) (by omega)
    _ = (D-1)*C := residual
    _ ≤ _ := mul_le_mul (by omega) Cup cp.le dp.le
  have top' : 24*n^2*W ≤ 198*D^2*h^2 := by
    apply le_of_mul_le_mul_left _ np
    nlinarith only [top]
  have dsq := pow_le_pow_left₀ (show 0 ≤ 9*D*n by positivity)
    (show 9*D*n ≤ h^4 by omega) 2
  have cost := mul_le_mul_of_nonneg_right dsq h2.le
  have t2 := mul_le_mul_of_nonneg_right top' (show 0 ≤ n^2 by positivity)
  have upper : 1944*n^4*W ≤ 198*h^10 := by nlinarith only [cost, t2]
  refine ⟨?_, sym_cubic n h W np hp wp (sym_divisor n h D W rfl eq) upper⟩
  by_contra! le
  have fivesq := pow_le_pow_left₀ (show 0 ≤ h^5 by positivity) le 2
  have base := mul_le_mul_of_nonneg_left wp (show 0 ≤ n^4 by positivity)
  nlinarith only [upper, base, fivesq, show 0 < n^4 by positivity]

set_option maxHeartbeats 1500000 in
private theorem sym_natural (n h a b c : ℕ) (hn : 1 < n) (hp : 0 < h) (hap : 0 < a)
    (ha : a+h = n) (sm : a^3+b^3+1 = n^3) (df : (n+h)^3+1 = n^3+c^3) :
    h^4 = 9*n ∨ (576*n < h^4 ∧ 3*n^2 < h^5 ∧ n^12 < 23*h^28) := by
  have hh : h < n := by omega
  have hsum : c^3 = b^3+6*(n*h^2)+2 := by
    rw [← ha] at sm df ⊢
    nlinarith only [sm, df]
  have hpair : b^3+c^3 = 2*h*(3*n^2+h^2) := by
    rw [← ha] at sm df ⊢
    nlinarith only [sm, df]
  have lt : b < c := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 3
    omega
  have par (x : ℕ) : x^3%2 = x%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with he | he <;> rw [he]
  have pb := par b
  have pc := par c
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, c = b+2*d := ⟨(c-b)/2, by omega⟩
  let m := b+d
  have hd : 1 ≤ d := by omega
  have hm : d ≤ m := by unfold m; omega
  have p : d*(3*m^2+d^2) = 3*n*h^2+1 := by
    unfold m
    nlinarith only [hsum]
  have q : m*(m^2+3*d^2) = h*(3*n^2+h^2) := by
    unfold m
    nlinarith only [hpair]
  have hdn : d^3 < n^3 := by
    have sq := Nat.pow_le_pow_left hm 2
    have sq' := Nat.pow_le_pow_left hh.le 2
    have nn : 8 ≤ n^3 := Nat.pow_le_pow_left (show 2 ≤ n by omega) 3
    nlinarith only [p, nn, Nat.mul_le_mul_left d sq, Nat.mul_le_mul_left n sq']
  have hdcase : d^3 = 1 ∨ 64 ≤ d^3 := by
    have eq : d^3+3*(d*m^2) = 3*(n*h^2)+1 := by nlinarith only [p]
    by_cases large : 4 ≤ d
    · exact Or.inr (Nat.pow_le_pow_left large 3)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · left; rw [h1]; decide
    · rw [h2] at eq
      norm_num at eq
      omega
    · rw [h3] at eq
      norm_num at eq
      omega
  have e := sym_eliminate n h m d (by exact_mod_cast p) (by exact_mod_cast q)
  have he := sym_estimate n h ((d : ℤ)^3) (by exact_mod_cast hn) (by exact_mod_cast hp)
    (by exact_mod_cast hh) (by exact_mod_cast hdcase) (by exact_mod_cast hdn) e
  exact_mod_cast he

/-- Symmetric cube gaps force either the usual parameter or three strict lower bounds. -/
theorem symmetric_gap (t h a b c : ℕ) (ht : 2 ≤ t) (hp : 0 < h) (hap : 0 < a)
    (ha : a+h=t^2) (sm : a^3+b^3+1=(t^2)^3) (df : (t^2+h)^3+1=(t^2)^3+c^3) :
    h^2 = 3*t ∨ (24*t < h^2 ∧ 3*t^4 < h^5 ∧ t^24 < 23*h^28) := by
  have ht2 : 1 < t^2 := by
    have : 4 ≤ t^2 := Nat.pow_le_pow_left ht 2
    omega
  rcases sym_natural (t^2) h a b c ht2 hp hap ha sm df with e | ⟨e, f, g⟩
  · left
    have he : (h^2)^2 = (3*t)^2 := by nlinarith only [e]
    rcases lt_trichotomy (h^2) (3*t) with lo | eq | hi
    · have hlt := Nat.pow_lt_pow_left lo (by decide : 2 ≠ 0)
      omega
    · exact eq
    · have hlt := Nat.pow_lt_pow_left hi (by decide : 2 ≠ 0)
      omega
  right
  refine ⟨?_, by nlinarith only [f], by nlinarith only [g]⟩
  by_contra! le
  nlinarith only [e, Nat.pow_le_pow_left le 2]

private theorem residue_cube (x : ℕ) : x^3 % 6 = x % 6 := by
  rw [Nat.pow_mod]
  have lt : x % 6 < 6 := by omega
  generalize x % 6 = r at *
  interval_cases r <;> decide

private theorem residue_mul (x y : ℕ) : (x^3*y)%6 = (x*y)%6 := by
  rw [Nat.mul_mod, residue_cube, ← Nat.mul_mod]

private theorem ratio_residue (t h j a b c α β : ℕ) (ha : a+h=t^2)
    (sm : a^3+b^3+1=(t^2)^3) (df : (t^2+j)^3+1=(t^2)^3+c^3)
    (eq : α^3*j=β^3*h) : (α*c)%6 = (β*b+α+β)%6 := by
  have hs : (β*a)^3+(β*b)^3+β^3=(β*t^2)^3 := by
    nlinarith only [congrArg (fun x : ℕ => β^3*x) sm]
  have hd : (α*(t^2+j))^3+α^3=(α*t^2)^3+(α*c)^3 := by
    nlinarith only [congrArg (fun x : ℕ => α^3*x) df]
  have hh : (α*j)%6=(β*h)%6 := by rw [← residue_mul,eq,residue_mul]
  have e : α*(t^2+j)=α*t^2+α*j := by ring
  have f : β*t^2=β*a+β*h := by rw [← ha, mul_add]
  have u := residue_cube (β*a)
  have w := residue_cube (β*b)
  have v := residue_cube β
  have g := residue_cube (β*t^2)
  have q := residue_cube (α*(t^2+j))
  have p := residue_cube α
  have r := residue_cube (α*t^2)
  have s := residue_cube (α*c)
  omega

private theorem ratio_sum_side (t h a b : ℕ) (ht : 2 ≤ t) (hp : 0 < h)
    (ap : 0 < a) (ha : a+h=t^2) (sm : a^3+b^3+1=(t^2)^3)
    (hs : h^2 < 3*t) :
    b^3 < 3*t^4*h ∧ 3*t^4*h < (b+1)^3 := by
  have id : a^3 + 3*t^4*h + h^3 = (t^2)^3 + 3*t^2*h^2 := by
    rw [show t^4=(t^2)^2 by ring, ← ha]
    ring
  have first : h^3 ≤ t^2*h^2 := by
    nlinarith only [Nat.mul_le_mul_right (h^2) (show h ≤ t^2 by omega)]
  have strict : (t*h)^3 + 3*t*h < 3*t^4*h + h^3 := by
    have th : 1 < t^3 := by nlinarith [Nat.pow_le_pow_left ht 3]
    have gt : h^2 * t^3 + 3*t < 3*t*t^3 + h^2 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t^3 ≠ 0 by omega)
      rw [hk]
      nlinarith only [Nat.mul_lt_mul_of_pos_right hs (show 0<k by omega)]
    nlinarith only [Nat.mul_lt_mul_of_pos_right gt hp]
  have hb : t*h ≤ b := by
    by_contra! e
    obtain ⟨s,hz⟩ := Nat.exists_eq_succ_of_ne_zero (show t*h ≠ 0 by positivity)
    have sh : b^3 + 3*(t*h)^2 + 1 ≤ (t*h)^3 + 3*(t*h) := by
      rw [hz]
      nlinarith only [Nat.pow_le_pow_left (show b ≤ s by omega) 3]
    nlinarith only [id,sm,sh,strict]
  constructor
  · nlinarith only [first,id,sm,Nat.zero_le (t^2*h^2)]
  · nlinarith only [id,sm,Nat.pow_le_pow_left hb 2,show 0 < h^3 by positivity,
      Nat.zero_le b]

private theorem ratio_diff_side (t j c : ℕ) (ht : 2 ≤ t) (_jp : 0 < j)
    (df : (t^2+j)^3+1=(t^2)^3+c^3) (js : j^2 ≤ 3*t) :
    ∃ z, c=z+1 ∧ z^3 ≤ 3*t^4*j ∧ 3*t^4*j < c^3 := by
  have te : 1 ≤ t^3 := by nlinarith [Nat.pow_le_pow_left ht 3]
  have gt : j^2*t^3 + 3*t ≤ 3*t*t^3 + j^2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t^3 ≠ 0 by omega)
    rw [hk]
    nlinarith only [Nat.mul_le_mul_right k js]
  have hb : (t*j+1)^3 ≤ c^3 := by
    nlinarith only [df,Nat.mul_le_mul_right j gt]
  have hc : t*j+1 ≤ c := by
    by_contra! h
    exact (not_lt_of_ge hb) (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0))
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  refine ⟨z,hz,?_,?_⟩
  · nlinarith only [df,Nat.mul_le_mul_right j js,Nat.pow_le_pow_left
      (show t*j ≤ z by omega) 2,show t*j ≤ z by omega,congrArg (fun x : ℕ => x^3) hz]
  · nlinarith only [df,Nat.zero_le (t^2*j^2),Nat.zero_le (j^3)]

/-- If h/j = (α/β)³ with α+β at most six, the short sum displacement
satisfies h² = 3t. In the strict case the two consecutive-cube bounds
would give 0 < αc − βb < α+β, contrary to its residue modulo six. -/
theorem ratio_bound (t h j a b c α β : ℕ) (ht : 2 ≤ t) (hp : 0 < h) (jp : 0 < j)
    (ap : 0 < a) (ha : a+h=t^2) (sm : a^3+b^3+1=(t^2)^3)
    (df : (t^2+j)^3+1=(t^2)^3+c^3) (hs : h^2 ≤ 3*t) (js : j^2 ≤ 3*t)
    (pa : 0 < α) (pb : 0 < β) (eq : α^3*j=β^3*h) (lim : α+β ≤ 6) : h^2=3*t := by
  by_contra! ne
  obtain ⟨x,y⟩ := ratio_sum_side t h a b ht hp ap ha sm (by omega)
  obtain ⟨z,hz,p,q⟩ := ratio_diff_side t j c ht jp df js
  have scaled := congrArg (fun u : ℕ => (3*t^4)*u) eq
  have low : β*b < α*c := by
    by_contra! he
    nlinarith only [Nat.pow_le_pow_left he 3,scaled,
      Nat.mul_lt_mul_of_pos_left x (show 0 < β^3 by positivity),
      Nat.mul_lt_mul_of_pos_left q (show 0 < α^3 by positivity)]
  have high : α*z < β*(b+1) := by
    by_contra! he
    nlinarith only [Nat.pow_le_pow_left he 3,scaled,Nat.mul_le_mul_left (α^3) p,
      Nat.mul_lt_mul_of_pos_left y (show 0 < β^3 by positivity)]
  have res := ratio_residue t h j a b c α β ha sm df eq
  rw [Nat.mul_add β b, Nat.mul_one] at high
  have split : α*c = α*z+α := by rw [hz,mul_add,mul_one]
  omega

-- The determinant of the two centered signed sums.
private theorem ratio_div_sum (α β h j : ℕ) (co : Nat.Coprime α β)
    (eq : α^3*j=β^3*h) : α+β ∣ h+j := by
  have cop : Nat.Coprime (α+β) β := Nat.coprime_add_self_left.mpr co
  apply (cop.pow_right 3).dvd_of_dvd_mul_left
  have le : α*β ≤ α^2+β^2 := by
    rcases le_total α β with p|p
    · nlinarith only [Nat.mul_le_mul_right β p, Nat.zero_le (α^2)]
    · nlinarith only [Nat.mul_le_mul_left α p, Nat.zero_le (β^2)]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  have he : α^3+β^3=(α+β)*m := by
    nlinarith only [congrArg (fun x : ℕ => (α+β)*x) hm]
  exact ⟨m*j, by rw [mul_add, ← eq, ← add_mul, he, mul_assoc]⟩

/-- Within both strict short ranges, the ratio of the two deviations
of the signed sums from t²−1 cannot be the cube root of h/j. -/
theorem cross_ne (t h j a b c : ℕ) (ht : 2 ≤ t) (hp : 0 < h) (jp : 0 < j)
    (ap : 0 < a) (ha : a+h=t^2) (sm : a^3+b^3+1=(t^2)^3)
    (df : (t^2+j)^3+1=(t^2)^3+c^3) (hs : h^2 < 3*t) (js : j^2 < 3*t) :
    j*(b+1-h)^3 ≠ h*(c-1-j)^3 := by
  intro cancel
  obtain ⟨x,y⟩ := ratio_sum_side t h a b ht hp ap ha sm hs
  obtain ⟨z,hz,p,q⟩ := ratio_diff_side t j c ht jp df js.le
  let X := b+1-h
  let Y := c-1-j
  have px : 0 < X := by
    by_contra! h0
    have le : b+1 ≤ h := by unfold X at h0; omega
    have he : h^2 ≤ 3*t^4 := by
      have he := Nat.pow_le_pow_right (show 0<t by omega) (show 1 ≤ 4 by decide)
      rw [pow_one] at he
      omega
    nlinarith only [Nat.pow_le_pow_left le 3, y, Nat.mul_le_mul_right h he]
  change j*X^3 = h*Y^3 at cancel
  have py : 0 < Y := by
    have hy : 0 < h*Y^3 := by rw [← cancel]; positivity
    by_contra! h0
    rw [show Y=0 by omega] at hy
    simp at hy
  obtain ⟨α,β,co,hx,hy⟩ := Nat.exists_coprime X Y
  let g := Nat.gcd X Y
  change X=α*g at hx
  change Y=β*g at hy
  have pg : 0 < g := Nat.gcd_pos_of_pos_left Y px
  have pa : 0 < α := by
    by_contra! h0
    rw [show α=0 by omega, zero_mul] at hx
    omega
  have pb : 0 < β := by
    by_contra! h0
    rw [show β=0 by omega, zero_mul] at hy
    omega
  have eq : α^3*j=β^3*h := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^3 by positivity)
    have he : j*(α*g)^3=h*(β*g)^3 := by rw [← hx, ← hy, cancel]
    nlinarith only [he]
  have scaled := congrArg (fun u : ℕ => (3*t^4)*u) eq
  have low : β*b < α*c := by
    by_contra! he
    nlinarith only [Nat.pow_le_pow_left he 3,scaled,
      Nat.mul_lt_mul_of_pos_left x (show 0 < β^3 by positivity),
      Nat.mul_lt_mul_of_pos_left q (show 0 < α^3 by positivity)]
  have high : α*z < β*(b+1) := by
    by_contra! he
    nlinarith only [Nat.pow_le_pow_left he 3,scaled,Nat.mul_le_mul_left (α^3) p,
      Nat.mul_lt_mul_of_pos_left y (show 0 < β^3 by positivity)]
  rw [Nat.mul_add β b, Nat.mul_one] at high
  have split : α*c = α*z+α := by rw [hz,mul_add,mul_one]
  obtain ⟨w,hw⟩ := ratio_div_sum α β h j co eq
  have ex : X+h=b+1 := by unfold X at *; omega
  have ey : Y+j+1=c := by unfold Y at *; omega
  have balance : β*X=α*Y := by
    rw [hx,hy]
    ring
  have e : α*c+(α+β)*h = β*b+(α+β)*(1+α*w) := by
    nlinarith only [balance, congrArg (fun s : ℕ => α*s) hw,
      congrArg (fun s : ℕ => β*s) ex, congrArg (fun s : ℕ => α*s) ey]
  have lt : (α+β)*h < (α+β)*(1+α*w) := by omega
  have gt : (α+β)*(1+α*w) < (α+β)*(h+1) := by rw [Nat.mul_succ]; omega
  have u := Nat.lt_of_mul_lt_mul_left lt
  have v := Nat.lt_of_mul_lt_mul_left gt
  omega

-- Quantitative version. Bound the errors in each scaled cube separately.
private theorem ratio_cut (t d x : ℕ) (ht : 2 ≤ t) (hd : d^2 < 3*t)
    (hx : x^3 < 3*t^4*d) : x^2 < 3*t^3 := by
  by_contra! h
  nlinarith only [Nat.pow_le_pow_left h 3,
    Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0),
    Nat.mul_lt_mul_of_pos_left hd (show 0 < 9*t^8 by positivity)]

private theorem ratio_cap (x d : ℕ) : x^3 ≤ (x-d)^3 + 3*d*x^2 := by
  rcases le_total d x with h|h
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    nlinarith only [Nat.zero_le (d^3), Nat.zero_le (d^2*y)]
  · nlinarith only [Nat.mul_le_mul_right (x^2) h, Nat.zero_le (x^3),
      Nat.zero_le ((x-d)^3)]

theorem cross_bound (t h j a b c : ℕ) (ht : 2 ≤ t) (hp : 0 < h) (jp : 0 < j)
    (ap : 0 < a) (ha : a+h=t^2) (sm : a^3+b^3+1=(t^2)^3)
    (df : (t^2+j)^3+1=(t^2)^3+c^3) (hs : h^2 < 3*t) (js : j^2 < 3*t) :
    j*(b+1-h)^3 < h*(c-1-j)^3 + 27*t^4 ∧
    h*(c-1-j)^3 < j*(b+1-h)^3 + 27*t^4 := by
  obtain ⟨x,y⟩ := ratio_sum_side t h a b ht hp ap ha sm hs
  obtain ⟨z,hz,p,q⟩ := ratio_diff_side t j c ht jp df js.le
  let X := b+1-h
  let Y := c-1-j
  have ne : h ≠ j := by
    intro he
    have := ratio_bound t h j a b c 1 1 ht hp jp ap ha sm df hs.le js.le
      (by decide) (by decide) (by rw [he]) (by decide)
    omega
  have hj : h*(j+1) < 3*t := by
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · nlinarith only [js,Nat.mul_le_mul_right (j+1) (show h+1≤j by omega)]
    · nlinarith only [hs,Nat.mul_le_mul_left h (show j+1≤h by omega)]
  have he : X^3 < 3*t^4*h :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (show X ≤ b by unfold X; omega) 3) x
  have hf : Y^3 ≤ 3*t^4*j :=
    le_trans (Nat.pow_le_pow_left (show Y ≤ z by unfold Y; omega) 3) p
  have eh : 3*t^4*h < X^3 + 9*h*t^3 := by
    have id : a^3 + 3*t^4*h + h^3 = (t^2)^3 + 3*t^2*h^2 := by
      rw [show t^4=(t^2)^2 by ring, ← ha]
      ring
    have hb := ratio_cut t h b ht hs x
    have cap : b^3 ≤ X^3+3*(h-1)*b^2 := by
      rw [show X = b-(h-1) by unfold X; omega]
      exact ratio_cap b (h-1)
    have hm := Nat.mul_le_mul_left (3*(h-1)) hb.le
    have tt := Nat.mul_lt_mul_of_pos_left hs (show 0<3*t^2 by positivity)
    have d := congrArg (fun i : ℕ => i*t^3) (show h-1+1=h by omega)
    nlinarith only [id,sm,cap,hm,tt,d,show 0<h^3 by positivity]
  have fj : 3*t^4*j < Y^3 + 9*(j+1)*t^3 := by
    have hz2 : z^2 < 3*t^3 := by
      by_contra! h
      nlinarith only [Nat.pow_le_pow_left h 3,Nat.pow_le_pow_left p 2,
        Nat.mul_lt_mul_of_pos_left js (show 0 < 9*t^8 by positivity)]
    have ll : z ≤ t^2 := by
      by_contra! bad
      have hb := Nat.pow_le_pow_left (show t^2+1 ≤ z by omega) 2
      rcases eq_or_lt_of_le ht with rfl | g
      · norm_num at hb hz2
        omega
      · nlinarith only [hz2,hb,Nat.mul_le_mul_right (t^3) (show 3≤t by omega),
          Nat.zero_le (t^2)]
    have cap : z^3 ≤ Y^3+3*j*z^2 := by
      rw [show Y = z-j by unfold Y; omega]
      exact ratio_cap z j
    have hm := Nat.mul_le_mul_left (3*j) hz2.le
    have ll' : z ≤ t^2*j^2 := ll.trans (by
      nlinarith only [Nat.mul_le_mul_left (t^2) (show 1≤j^2 by exact (show 0<j^2 by positivity))])
    nlinarith only [df,congrArg (fun i : ℕ => i^3) hz,hz2,cap,hm,ll',Nat.zero_le (j^3)]
  have bound := Nat.mul_lt_mul_of_pos_right hj (show 0<9*t^3 by positivity)
  change j*X^3 < h*Y^3 + 27*t^4 ∧ h*Y^3 < j*X^3 + 27*t^4
  constructor
  · nlinarith only [Nat.mul_lt_mul_of_pos_left he jp,
      Nat.mul_lt_mul_of_pos_left fj hp,bound]
  · nlinarith only [Nat.mul_le_mul_left h hf,Nat.mul_lt_mul_of_pos_left eh jp,
      bound,Nat.zero_le (h*t^3)]

/-- Every common divisor of the two deviations has small cube. -/
theorem cross_divisor (t h j a b c g : ℕ) (ht : 2 ≤ t) (hp : 0 < h) (jp : 0 < j)
    (ap : 0 < a) (ha : a+h=t^2) (sm : a^3+b^3+1=(t^2)^3)
    (df : (t^2+j)^3+1=(t^2)^3+c^3) (hs : h^2 < 3*t) (js : j^2 < 3*t)
    (gx : g ∣ b+1-h) (gy : g ∣ c-1-j) : g^3 < 27*t^4 := by
  have ne := cross_ne t h j a b c ht hp jp ap ha sm df hs js
  obtain ⟨le,ge⟩ := cross_bound t h j a b c ht hp jp ap ha sm df hs js
  have dx : g^3 ∣ j*(b+1-h)^3 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd gx 3) j
  have dy : g^3 ∣ h*(c-1-j)^3 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd gy 3) h
  rcases lt_or_gt_of_ne ne with hlt | hgt
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub dy dx)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (Nat.dvd_sub dx dy)
    omega

private theorem not_cube_short (t h : ℕ) (ht : 2 ≤ t) (hp : 0 < h) (hs : h^2 < 3*t)
    (test : ∀ w : ℕ, w^3=3*t*h → 64*t^6 < h^5) : ∀ w : ℕ, w^3 ≠ 3*t*h := by
  intro w e
  have up : h^5 ≤ h^6 := Nat.pow_le_pow_right hp (by decide)
  have tt : t^3 ≤ t^6 := Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith only [test w e,up,tt,Nat.pow_le_pow_left hs.le 3,Nat.zero_le (t^6)]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a281789_R1.H3 := by
  intro sym short far t term
  obtain ⟨ht,a,b,h,j,c,bp,ba,hp,ha,sm,jp,df⟩ := two_sides t term
  have ap : 0 < a := bp.trans_le ba
  suffices ∃ r : ℕ, r^2=3*t by
    obtain ⟨r,rr⟩ := this
    obtain ⟨x,y,z,xp,ax,s,d⟩ := mahler_pair t r ht rr
    have rp : 0 < r := by
      by_contra! e
      rw [show r=0 by omega] at rr
      norm_num at rr
      omega
    exact ⟨r,x,y,z,rp,xp,ax,rr.le,s,d⟩
  by_cases nh : h^2=3*t
  · exact ⟨h,nh⟩
  by_cases nj : j^2=3*t
  · exact ⟨j,nj⟩
  exfalso
  obtain ⟨eh,ej,sh,sj⟩ := separated t h j a b c ht hp jp ba ha sm df nh nj
  by_cases eq : h=j
  · subst j
    obtain ⟨lo,p,q⟩ := (symmetric_gap t h a b c ht hp ap ha sm df).resolve_left nh
    exact sym t h a b c ht term bp ba hp ha sm df lo p q sh
  by_cases high : 3*t < h^2 ∨ 3*t < j^2
  · exact far t h j a b c ht term bp ba hp ha sm jp df eq high eh ej sh sj
  have hs : h^2 < 3*t := by omega
  have js : j^2 < 3*t := by omega
  refine short t h j a b c ht term bp ba hp ha sm jp df eq hs js eh ej
    (not_cube_short t h ht hp hs sh) (not_cube_short t j ht jp js sj) ?_
    (cross_ne t h j a b c ht hp jp ap ha sm df hs js)
    (cross_divisor t h j a b c _ ht hp jp ap ha sm df hs js
      (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  intro α β pa pb ratio
  by_contra! lim
  exact nh (ratio_bound t h j a b c α β ht hp jp ap ha sm df hs.le js.le pa pb ratio lim)

end OMA.R_oeis_a281789_R1_H3_R1
