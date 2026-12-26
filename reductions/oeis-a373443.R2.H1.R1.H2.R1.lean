import OMAReductions.R_oeis_a373443_R2_H1_R1

-- Reduction oeis-a373443.R2.H1.R1.H2.R1 of step oeis-a373443.R2.H1.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Practical plus hexagonal representations with a root modulo three

Source: https://oeis.org/A373443
Somu and Tran's conjecture, stated by darealpandaboi. This continues
our #362135 and #364408. See also the earlier work on the discriminant
by ddanila and the practical divisor argument by Ali Romman.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons

The divisor interval and congruence helpers are adapted from my
lower-branch work in #364121 and #366634. The extension to layers of
divisors, the representation criterion and part of the finite search
build on my upper factor-five submission #367024.
Source: https://github.com/lefttosolve2/open-math-agents/blob/8e874f0b15ba521ca3c805c8e67e5a5f40b18d03/reductions/oeis-a373443.R2.H2.R1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/09d8956b6aa5bc64d8e8099e09bc51485993f8fa/reductions/oeis-a373443.R2.H2.R1.H2.R1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/34613ddc202ab3aef8dfe2ffe9b128b538414472/reductions/oeis-a373443.R2.H1.R1.H3.R1.lean

This branch begins with the quotient at k+h/2 equal to three times
a prime. Write h=4G. In the range k≥h, the shifted index k−h forces
another such prime and k≥3h/2. Three further shifts give additional
prime tests. The finite search covers G = 64, 128 and 256. At larger
scales, the two remaining cases have k<h or k≥3h/2.

The congruence criteria below apply beyond this particular branch.
If a root at an odd modulus M is simple at a prime divisor, reflecting
it produces two distinct residues. Combining both with the same root
modulo a coprime A gives an index below A(M−1). We compare this bound
with the entire interval covered by sums of divisors of AM.

The theorem seven_classes classifies every positive input congruent to
0, 1, 3, 6, 9, 10 or 12 modulo 15. The only exception there is 15.
This combines two arguments, one for all multiples of three and one
for simultaneous roots modulo three and five. For simultaneous roots
modulo three and seven, three_seven gives a bound of 2^31 when the
root at seven is simple. Compare ddanila's overlapping intervals above.
-/

namespace OMA.R_oeis_a373443_R2_H1_R1_H2_R1
open Finset OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

lemma hex_mono {x y : ℕ} (h : x ≤ y) : x*(2*x-1) ≤ y*(2*y-1) :=
  Nat.mul_le_mul h (by omega)

-- Indices below h.

def H1 : Prop :=
  ∀ G k p q r D L : ℕ, (∃ e : ℕ, G=2^e) → 512 ≤ G →
    k<4*G →
    p.Prime → 16*G<p → k+13*G-2≤p → p≤4*k+16*G-1 →
    q.Prime → 8*G<q → q≤56*G-5 → q%4=3 → q+4*k+8*G=2*p+1 →
    r.Prime → 16*G-3<r → 3*r+4*k+4*G=4*p+1 → k%3=(4*G+1)%3 →
    (12*k+36*G < 4*p+3 → ∃ w : ℕ, w.Prime ∧ 4*G<w ∧ w+12*k+36*G=4*p+3) →
    (4*G ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ 4*G*d<s ∧ d*s+4*G+1=4*p+4*k ∧ (d=1 ∨ d=5 ∨ d=7)) →
    (∃ e : ℕ, D=2^e) → (∃ e : ℕ, L=2^e) → 4*G=D*L → 2≤L → 8*L^2≤D → D≤32*L^2 →
    let n := k*(2*k-1)+8*G*p
    128*G^2<n → n<288*G^2 →
    (∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 12*G<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) →
    n%3=1 → (8*n+1)%9 ≠ 0 → (n%5=2 ∨ n%5=3 ∨ n%5=4) →
    (2147483648 ≤ n → IsSquare (8*(n : ZMod 7)+1) → 8*(n : ZMod 7)+1=0) →
    (G ≤ k → ∃ a : ℕ, 3*a+2*G+1=8*p+4*k ∧ a.Prime ∧ 8*G-3<a) →
    (20*k+50*G<8*p+5 → ∃ a : ℕ, 3*a+20*k+50*G=8*p+5 ∧ a.Prime ∧ 8*G-3<a) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)

-- Indices above the gap.

def H2 : Prop :=
  ∀ G k p q r D L : ℕ, (∃ e : ℕ, G=2^e) → 512 ≤ G →
    6*G≤k → k<8*G →
    p.Prime → 16*G<p → k+13*G-2≤p → p≤4*k+16*G-1 →
    q.Prime → 8*G<q → q≤56*G-5 → q%4=3 → q+4*k+8*G=2*p+1 →
    r.Prime → 16*G-3<r → 3*r+4*k+4*G=4*p+1 → k%3=(4*G+1)%3 →
    (12*k+36*G < 4*p+3 → ∃ w : ℕ, w.Prime ∧ 4*G<w ∧ w+12*k+36*G=4*p+3) →
    (4*G ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ 4*G*d<s ∧ d*s+4*G+1=4*p+4*k ∧ (d=1 ∨ d=5 ∨ d=7)) →
    (∃ e : ℕ, D=2^e) → (∃ e : ℕ, L=2^e) → 4*G=D*L → 2≤L → 8*L^2≤D → D≤32*L^2 →
    let n := k*(2*k-1)+8*G*p
    390*G^2≤n → n≤512*G^2 →
    (∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 12*G<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) →
    n%3=1 → (8*n+1)%9 ≠ 0 → (n%5=2 ∨ n%5=3 ∨ n%5=4) →
    (2147483648 ≤ n → IsSquare (8*(n : ZMod 7)+1) → 8*(n : ZMod 7)+1=0) →
    (∃ s : ℕ, s.Prime ∧ 3*s+8*G+1=2*p+4*k ∧ 32*G-3<s) →
    (∃ a : ℕ, 3*a+2*G+1=8*p+4*k ∧ a.Prime ∧ 8*G-3<a) →
    (∃ a : ℕ, 3*a+20*k+50*G=8*p+5 ∧ a.Prime ∧ 8*G-3<a) →
    (7*G≤k → ∃ a : ℕ, 3*a+98*G+7=8*p+28*k ∧ a.Prime ∧ 8*G-3<a) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)


lemma hex_poly (x : ℕ) : x*(2*x-1)+x=2*x^2 := by
  rcases x with _|x
  · rfl
  · have h : 2*x.succ-1=2*x+1 := by omega
    rw [h]
    ring


namespace UFive
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 OMA.R_oeis_a373443_R2_H1_R1 Finset

-- The following three lemmas are from @MonMothma1ABY's lower branch
-- oeis-a373443.R2.H2.R1, PR #364121, lines 41–113.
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

end UFive

lemma hex_congr {x y m : ℕ} (h : x ≡ y [MOD m]) :
    x*(2*x-1) ≡ y*(2*y-1) [MOD m] := by
  apply Nat.ModEq.add_right_cancel h
  rw [hex_poly,hex_poly]
  exact (h.pow 2).mul_left 2

open OMA.R_oeis_a373443_R2

/-- A square discriminant gives a hexagonal residue at any odd modulus. -/
lemma odd_root (n M : ℕ) (mo : Odd M) (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ x : ℕ, x*(2*x-1) ≡ n [MOD M] := by
  let _ : NeZero M := ⟨mo.pos.ne'⟩
  obtain ⟨y,hy⟩ := sq
  have co := Nat.coprime_two_left.mpr mo
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using (ZMod.unitOfCoprime 2 co).isUnit
  have h4 : IsUnit (4 : ZMod M) := by
    rw [show (4 : ZMod M)=2^2 by norm_num]
    exact h2.pow 2
  have h8 : IsUnit (8 : ZMod M) := by
    rw [show (8 : ZMod M)=2^3 by norm_num]
    exact h2.pow 3
  obtain ⟨u,hu⟩ := h4
  let x := ((↑u⁻¹ : ZMod M)*(y+1)).val
  have hx : 4*(x : ZMod M)-1=y := by
    unfold x
    rw [ZMod.natCast_zmod_val,←hu,←mul_assoc,Units.mul_inv,one_mul,add_sub_cancel_right]
  have ex := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly x)
  push_cast at ex
  refine ⟨x,(ZMod.natCast_eq_natCast_iff _ _ M).mp (h8.mul_right_inj.mp ?_)⟩
  push_cast
  rw [←hx] at hy
  linear_combination 8*ex - hy

lemma combine {a b n : ℕ} (co : a.Coprime b)
    (ra : ∃ x : ℕ, x*(2*x-1) ≡ n [MOD a])
    (rb : ∃ y : ℕ, y*(2*y-1) ≡ n [MOD b]) :
    ∃ j : ℕ, j*(2*j-1) ≡ n [MOD a*b] := by
  obtain ⟨x,hx⟩ := ra
  obtain ⟨y,hy⟩ := rb
  obtain ⟨j,hj,hj'⟩ := Nat.chineseRemainder co x y
  exact ⟨j,(Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨(hex_congr hj).trans hx,(hex_congr hj').trans hy⟩⟩

/-- Quotient and remainder lift an arbitrary initial interval of divisor
sums, provided that it contains every possible remainder. -/
lemma lift_cover {D A t : ℕ} (pos : 0 < D) (ht : 0 < t) (le : t ≤ A)
    (cov : ∀ m : ℕ, m < A → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m)
    (j : ℕ) (hj : j < A*t) :
    ∃ s ⊆ (D*t).divisors, ∑ d ∈ s, d = j := by
  have lt := Nat.mod_lt j ht
  obtain ⟨r,hr,er⟩ := cov (j%t) (lt.trans_le le)
  obtain ⟨s,hs,es⟩ := cov (j/t) ((Nat.div_lt_iff_lt_mul ht).mpr hj)
  have dis : Disjoint r (s.image (fun x => t*x)) := by
    rw [disjoint_left]
    intro x hx hmem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hmem
    have h := single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    rw [er] at h
    exact lt.not_ge ((Nat.le_mul_of_pos_right t (Nat.pos_of_mem_divisors (hs hy))).trans h)
  obtain ⟨u,hu,eu⟩ := UFive.join_disjoint pos ht hr hs dis
  exact ⟨u,hu,eu.trans (by rw [er,es]; exact Nat.mod_add_div j t)⟩

lemma via_cover {n j B A : ℕ} (pos : 0<B) (big : B≤A)
    (cover : ∀ i : ℕ, i<A → ∃ s ⊆ B.divisors, ∑ d ∈ s, d=i)
    (he : j*(2*j-1) ≡ n [MOD B]) (lt : j*(2*j-1)<n)
    (up : n≤j*(2*j-1)+B*A) : ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp he
  have pt : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have bound : t ≤ A := Nat.le_of_mul_le_mul_left (by rw [← et]; omega) pos
  refine ⟨B*t,j,⟨Nat.mul_pos pos pt,?_⟩,by omega⟩
  exact fun i hi => lift_cover pos pt bound cover i (hi.trans_le (Nat.mul_le_mul_right t big))

/-- Lift a nonzero square modulo an odd prime one digit at a time. -/
theorem hensel_square (n ℓ : ℕ) (pl : ℓ.Prime) (odd : 2 < ℓ)
    (nz : 8*(n : ZMod ℓ)+1 ≠ 0) (sq : IsSquare (8*(n : ZMod ℓ)+1)) (a : ℕ) :
    IsSquare (8*(n : ZMod (ℓ^a))+1) := by
  let _ : Fact ℓ.Prime := ⟨pl⟩
  have two : (2 : ZMod ℓ) ≠ 0 := by
    have ne := mt (ZMod.natCast_eq_zero_iff 2 ℓ).mp (Nat.not_dvd_of_pos_of_lt (by decide) odd)
    simpa using ne
  have lift (i : ℕ) : ∃ x : ℤ, (ℓ : ℤ)^(i+1) ∣ 8*(n : ℤ)+1-x^2 := by
    induction i with
    | zero =>
      obtain ⟨y,hy⟩ := sq
      refine ⟨y.val, ?_⟩
      rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hy, pow_two, sub_self]
    | succ i ih =>
      obtain ⟨x,r,hr⟩ := ih
      have hx : (x : ZMod ℓ) ≠ 0 := by
        intro h
        have e := congrArg (Int.cast : ℤ → ZMod ℓ) hr
        push_cast at e
        apply nz
        simpa [h, pow_succ] using e
      let t : ℤ := ((r : ZMod ℓ) / (2*x)).val
      have div : (ℓ : ℤ) ∣ r - 2*x*t := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        unfold t
        push_cast
        rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ (mul_ne_zero two hx), sub_self]
      obtain ⟨b,hb⟩ := div
      refine ⟨x+ℓ^(i+1)*t, b-ℓ^i*t^2, ?_⟩
      linear_combination hr + (ℓ : ℤ)^(i+1) * hb
  cases a with
  | zero =>
    rw [pow_zero]
    exact ⟨0,Subsingleton.elim _ _⟩
  | succ i =>
    obtain ⟨x,hx⟩ := lift i
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    push_cast at hx
    exact ⟨x, by rw [← pow_two]; exact sub_eq_zero.mp hx⟩

namespace UFive
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 OMA.R_oeis_a373443_R2_H1_R1

/-- Write h=4G. The full divisor sums with a factor three sharpen the
bound on r. If k≥h they also apply at k−h, producing a prime s and
forcing k≥3h/2. -/
theorem region {G k p r : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 64 ≤ G)
    (kh : k<8*G) (up : p≤4*k+16*G-1) (rp : r.Prime) (mid : 3*r+4*k+4*G=4*p+1)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1)) :
    16*G-3<r ∧ k+13*G-2≤p ∧
    (4*G≤k → (∃ s : ℕ, s.Prime ∧ 3*s+8*G+1=2*p+4*k ∧ 32*G-3<s) ∧ 12*G≤2*k) := by
  have hd : ∃ e : ℕ, 2*G=2^e := by
    obtain ⟨e,rfl⟩ := hg
    exact ⟨e+1,by rw [pow_succ,mul_comm]⟩
  have high : 16*G-3 < r := by
    by_contra! h
    refine fail ⟨_,k+2*G,extra hd Nat.prime_three (by decide)
      (by omega) rp.pos (by omega),?_⟩
    rw [hex_add k (2*G) (by omega)]
    have e : 4*p=3*r+(4*k+2*(2*G)-1) := by omega
    linear_combination 2*G*e
  refine ⟨high,by omega,?_⟩
  intro lk
  have hh : ∃ e : ℕ, 4*G=2^e := by
    obtain ⟨e,rfl⟩ := hg
    exact ⟨e+2,by rw [pow_add]; ring⟩
  let s := (2*p+4*k-(8*G+1))/3
  have es : 3*s+8*G+1=2*p+4*k := by unfold s; omega
  have bad : ¬IsPractical (4*G*(3*s)) := by
    intro good
    refine fail ⟨_,k-4*G,good,?_⟩
    have e := hex_add (k-4*G) (4*G) (by omega)
    rw [show k-4*G+4*G=k by omega] at e
    rw [e]
    have aux : 2*p+(4*(k-4*G)+2*(4*G)-1)=3*s := by omega
    linear_combination 4*G*aux
  have hs : 32*G-3<s := by
    by_contra! h
    exact bad (extra hh Nat.prime_three (by decide) (by omega) (by omega) (by omega))
  refine ⟨⟨s,?_,es,hs⟩,by omega⟩
  have cap : 3*s ≤ 120*G := by omega
  obtain ⟨c,P,er,pp,cp,_,big⟩ :=
    Upper.bigPrime hh (by omega) (by omega) (cap.trans (by nlinarith)) bad
  have lt : c < 4 := by
    by_contra! hc
    have h₁ := Nat.mul_lt_mul_of_pos_left big cp
    have h₂ := Nat.mul_le_mul_left (8*G) (Nat.pow_le_pow_left hc 2)
    nlinarith only [h₁,h₂,er,cap,lo]
  have nd : ¬3 ∣ P := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dv
    nlinarith
  have dc : 3 ∣ c := by
    have dv : 3 ∣ c*P := by rw [←er]; exact dvd_mul_right _ _
    exact (Nat.prime_three.dvd_mul.mp dv).resolve_right nd
  rw [show c=3 by omega] at er
  rwa [show s=P by omega]

end UFive

namespace VShift
open Finset OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

/-- At base 3G the initial divisor-sum interval has length 8G−3.
The least prime divisor of a composite quotient would be at least 5,
enough to lift this interval twice. -/
lemma forced {G a : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 64 ≤ G)
    (odd : a%2=1) (nd : ¬3 ∣ a) (hi : a ≤ 170*G)
    (bad : ¬IsPractical (G*(3*a))) : a.Prime ∧ 8*G-3<a := by
  have big : 8*G-3<a := by
    by_contra! h
    exact bad (UFive.extra hg Nat.prime_three (by decide) (by omega) (by omega) (by omega))
  refine ⟨?_,big⟩
  by_contra np
  let b := a.minFac
  have pb : b.Prime := Nat.minFac_prime (by omega)
  have sq : b^2 ≤ a := Nat.minFac_sq_le_self (by omega) np
  have small : b ≤ 2*G := by nlinarith
  obtain ⟨c,hc⟩ := Nat.minFac_dvd a
  change a=b*c at hc
  have large : 5 ≤ b := by
    have lb := pb.two_le
    by_contra! tiny
    interval_cases b <;> omega
  have cp : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ (show 0 < a by omega) : 0 < b*c)
  have cu : c ≤ 34*G := by nlinarith [Nat.mul_le_mul_right c large]
  have bound : c ≤ (8*G-3)*b :=
    cu.trans ((show 34*G ≤ (8*G-3)*5 by omega).trans (Nat.mul_le_mul_left _ large))
  have cov (m : ℕ) (hm : m < 8*G-3) :
      ∃ s ⊆ (G*3).divisors, ∑ d ∈ s, d = m :=
    UFive.prime_cover hg Nat.prime_three (by decide) (by omega) m (by omega)
  have gp : 0 < G*3 := by omega
  have gb := Nat.mul_pos gp pb.pos
  have lim : G*3*b*c ≤ (8*G-3)*b*c :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  rw [hc,← mul_assoc,← mul_assoc] at bad
  exact bad ⟨Nat.mul_pos gb cp,fun m hm =>
    lift_cover gb cp bound (lift_cover gp pb.pos (by omega) cov) m (hm.trans_le lim)⟩

theorem shifts (G k p r : ℕ) (hg : ∃ e : ℕ, G=2^e) (lo : 64 ≤ G)
    (kh : k<8*G) (up : p≤4*k+16*G-1) (lp : 16*G<p)
    (er : 3*r+4*k+4*G=4*p+1) (pr : r.Prime) (lr : 12*G<r)
    (res : k%3=(4*G+1)%3)
    (fail : ¬∃ x y : ℕ, IsPractical x ∧ k*(2*k-1)+8*G*p=x+y*(2*y-1)) :
    (G ≤ k → ∃ a : ℕ, 3*a+2*G+1=8*p+4*k ∧ a.Prime ∧ 8*G-3<a) ∧
    (20*k+50*G<8*p+5 → ∃ a : ℕ, 3*a+20*k+50*G=8*p+5 ∧ a.Prime ∧ 8*G-3<a) ∧
    (7*G≤k → ∃ a : ℕ, 3*a+98*G+7=8*p+28*k ∧ a.Prime ∧ 8*G-3<a) ∧
    (44*k+242*G<8*p+11 → ∃ a : ℕ, 3*a+44*k+242*G=8*p+11 ∧ a.Prime ∧ 8*G-3<a) := by
  have nr : ¬3 ∣ r := fun h =>
    (show 3 ≠ r by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h)
  refine ⟨?_,?_,?_,?_⟩
  · intro hk
    let a := (8*p+4*k-(2*G+1))/3
    have ea : 3*a+2*G+1=8*p+4*k := by unfold a; omega
    refine ⟨a,ea,forced hg lo (by omega) (by omega) (by omega) ?_⟩
    intro h
    apply fail
    refine ⟨_,k-G,h,?_⟩
    have e := hex_add (k-G) G (by omega)
    rw [show k-G+G=k by omega] at e
    rw [e]
    have aux : 8*p+(4*(k-G)+2*G-1)=3*a := by omega
    linear_combination G*aux
  · intro hk
    let a := (8*p+5-(20*k+50*G))/3
    have ea : 3*a+20*k+50*G=8*p+5 := by unfold a; omega
    refine ⟨a,ea,forced hg lo (by omega) (by omega) (by omega) ?_⟩
    intro h
    apply fail
    refine ⟨_,k+5*G,h,?_⟩
    rw [hex_add k (5*G) (by omega)]
    have aux : 8*p=3*a+5*(4*k+2*(5*G)-1) := by omega
    linear_combination G*aux
  · intro hk
    let a := (8*p+28*k-(98*G+7))/3
    have ea : 3*a+98*G+7=8*p+28*k := by unfold a; omega
    refine ⟨a,ea,forced hg lo (by omega) (by omega) (by omega) ?_⟩
    intro h
    apply fail
    refine ⟨_,k-7*G,h,?_⟩
    have e := hex_add (k-7*G) (7*G) (by omega)
    rw [show k-7*G+7*G=k by omega] at e
    rw [e]
    have aux : 8*p+7*(4*(k-7*G)+2*(7*G)-1)=3*a := by omega
    linear_combination G*aux
  · intro hk
    omega

end VShift

namespace VCover
open Finset OMA.R_oeis_a373443_R2

lemma add_layer {D A L V p : ℕ} (pp : 0 < p) (hd : 0 < D) (nd : ¬p ∣ D)
    (base : ∀ i : ℕ, i ≤ V → ∃ r ⊆ D.divisors, ∑ d ∈ r, d = i)
    (pa : 0 < A) (gap : p*A ≤ V*L+1)
    (cov : ∀ i : ℕ, i ≤ V*L → ∃ r ⊆ (D*A).divisors, ∑ d ∈ r, d = i)
    (m : ℕ) (hm : m ≤ V*(L+p*A)) :
    ∃ u ⊆ (D*(p*A)).divisors, ∑ d ∈ u, d = m := by
  have ta : 0 < p*A := Nat.mul_pos pp pa
  let j := min (m/(p*A)) V
  have small : j ≤ V := by unfold j; omega
  have le : p*A*j ≤ m :=
    (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  have rem : m-p*A*j ≤ V*L := by
    unfold j
    rcases le_total (m/(p*A)) V with h | h
    · rw [min_eq_left h]
      have := Nat.mod_add_div m (p*A)
      have := Nat.mod_lt m ta
      omega
    · rw [min_eq_right h, mul_comm (p*A)]
      rw [mul_add] at hm
      omega
  obtain ⟨r,hr,er⟩ := cov _ rem
  obtain ⟨s,hs,es⟩ := base j small
  have dis : Disjoint r (s.image (fun x => p*A*x)) := by
    rw [disjoint_left]
    intro x hx hmem
    obtain ⟨y,_,rfl⟩ := mem_image.mp hmem
    have div : p*A ∣ D*A :=
      (Nat.dvd_mul_right _ y).trans (Nat.dvd_of_mem_divisors (hr hx))
    have d5 : p ∣ D := Nat.dvd_of_mul_dvd_mul_right pa div
    exact nd d5
  refine ⟨r ∪ s.image (fun x => p*A*x), ?_, ?_⟩
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, (Nat.mul_pos hd ta).ne'⟩
    rcases mem_union.mp hx with h|h
    · exact (Nat.dvd_of_mem_divisors (hr h)).trans (Nat.mul_dvd_mul_left D (Nat.dvd_mul_left A p))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rw [mul_comm D]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hs hy))
  · rw [sum_union dis, sum_image, ← mul_sum, er, es, Nat.sub_add_cancel le]
    exact fun _ _ _ _ eq => Nat.mul_left_cancel ta eq


theorem full {D M L : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 2 ≤ D)
    (cases : (M=5 ∧ L=6) ∨ (M=25 ∧ L=31) ∨ (M=125 ∧ L=156))
    (i : ℕ) (hi : i < (2*D-1)*4*L+1) :
    ∃ s ⊆ (3*D*M).divisors, ∑ d ∈ s, d = i := by
  have nd : ¬5 ∣ 3*D := by
    obtain ⟨e,rfl⟩ := hd
    have pf : Nat.Prime 5 := by decide
    intro dv
    rcases pf.dvd_mul.mp dv with h|h
    · exact (show ¬5 ∣ 3 by decide) h
    · exact (show ¬5 ∣ 2 by decide) (pf.dvd_of_dvd_pow h)
  have base (j : ℕ) (hj : j ≤ (2*D-1)*4) :
      ∃ s ⊆ (3*D).divisors, ∑ d ∈ s, d = j := by
    rw [mul_comm 3 D]
    exact UFive.prime_cover hd Nat.prime_three (by decide) (by omega) _ hj
  have init (j : ℕ) (hj : j ≤ (2*D-1)*4*1) :
      ∃ s ⊆ (3*D*1).divisors, ∑ d ∈ s, d = j := by
    rw [mul_one]
    exact base j (by omega)
  have c5 := add_layer (by decide : 0 < 5) (by omega : 0<3*D) nd base (by decide : 0<1)
    (by omega : 5*1≤(2*D-1)*4*1+1) init
  have c25 := add_layer (by decide : 0 < 5) (by omega : 0<3*D) nd base (by decide : 0<5)
    (by omega : 5*5≤(2*D-1)*4*6+1) c5
  have c125 := add_layer (by decide : 0 < 5) (by omega : 0<3*D) nd base (by decide : 0<25)
    (by omega : 5*25≤(2*D-1)*4*31+1) c25
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact c5 i (by omega)
  · exact c25 i (by omega)
  · exact c125 i (by omega)

theorem full7 {D M L : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 2 ≤ D)
    (cases : (M=7 ∧ L=8) ∨ (M=343 ∧ L=400) ∨ (M=2401 ∧ L=2801))
    (i : ℕ) (hi : i < (2*D-1)*4*L+1) :
    ∃ s ⊆ (3*D*M).divisors, ∑ d ∈ s, d = i := by
  have nd : ¬7 ∣ 3*D := by
    obtain ⟨e,rfl⟩ := hd
    have pf : Nat.Prime 7 := by decide
    intro dv
    rcases pf.dvd_mul.mp dv with h|h
    · exact (show ¬7 ∣ 3 by decide) h
    · exact (show ¬7 ∣ 2 by decide) (pf.dvd_of_dvd_pow h)
  have base (j : ℕ) (hj : j ≤ (2*D-1)*4) :
      ∃ s ⊆ (3*D).divisors, ∑ d ∈ s, d = j := by
    rw [mul_comm 3 D]
    exact UFive.prime_cover hd Nat.prime_three (by decide) (by omega) _ hj
  have init (j : ℕ) (hj : j ≤ (2*D-1)*4*1) :
      ∃ s ⊆ (3*D*1).divisors, ∑ d ∈ s, d = j := by
    rw [mul_one]
    exact base j (by omega)

  have c7 := add_layer (by decide : 0<7) (by omega : 0<3*D) nd base (by decide : 0<1)
    (by omega : 7*1≤(2*D-1)*4*1+1) init
  have c49 := add_layer (by decide : 0<7) (by omega : 0<3*D) nd base (by decide : 0<7)
    (by omega : 7*7≤(2*D-1)*4*8+1) c7
  have c343 := add_layer (by decide : 0<7) (by omega : 0<3*D) nd base (by decide : 0<49)
    (by omega : 7*49≤(2*D-1)*4*57+1) c49
  have c2401 := add_layer (by decide : 0<7) (by omega : 0<3*D) nd base (by decide : 0<343)
    (by omega : 7*343≤(2*D-1)*4*400+1) c343
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact c7 i (by omega)
  · exact c343 i (by omega)
  · exact c2401 i (by omega)

end VCover

namespace VRoot
open OMA.R_oeis_a373443_R2

/-- Reflect a root x modulo an odd M to 1/2−x. Coincidence would
make the discriminant zero modulo M, hence modulo the factor p. -/
lemma pair {n M p : ℕ} (om : Odd M) (div : p ∣ M)
    (sq : IsSquare (8*(n : ZMod M)+1)) (nz : 8*(n : ZMod p)+1 ≠ 0) :
    ∃ x y : ℕ, x*(2*x-1) ≡ n [MOD M] ∧ y*(2*y-1) ≡ n [MOD M] ∧ ¬ x ≡ y [MOD M] := by
  let _ : NeZero M := ⟨om.pos.ne'⟩
  obtain ⟨x,hx⟩ := odd_root n M om sq
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr om)).isUnit
  obtain ⟨u,hu⟩ := h2
  let y := ((↑u⁻¹ : ZMod M)-x).val
  have sum : 2*((x : ZMod M)+y)=1 := by
    unfold y
    rw [ZMod.natCast_zmod_val,add_sub_cancel,←hu,Units.mul_inv]
  have ex := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly x)
  push_cast at ex
  rw [←Nat.cast_mul,(ZMod.natCast_eq_natCast_iff _ _ M).mpr hx] at ex
  refine ⟨x,y,hx,?_,?_⟩
  · have ey := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly y)
    push_cast at ey
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    push_cast
    linear_combination ey - ex + ((y : ZMod M)-x)*sum
  · intro he
    have eq := (ZMod.natCast_eq_natCast_iff _ _ M).mpr he
    rw [←eq] at sum
    have dz : 8*(n : ZMod M)+1=0 := by
      linear_combination 8*ex+(4*(x : ZMod M)-1)*sum
    have dm : M ∣ 8*n+1 := (ZMod.natCast_eq_zero_iff _ M).mp (by push_cast; exact dz)
    exact nz (by simpa using (ZMod.natCast_eq_zero_iff _ p).mpr (div.trans dm))

/-- Combine two distinct roots modulo M with the same root modulo A.
Their representatives differ by at least A. -/
lemma spaced {n A M : ℕ} (co : A.Coprime M) (ap : 0<A) (mp : 0<M)
    (ra : ∃ a : ℕ, a*(2*a-1) ≡ n [MOD A])
    (rm : ∃ x y : ℕ, x*(2*x-1) ≡ n [MOD M] ∧ y*(2*y-1) ≡ n [MOD M] ∧ ¬ x ≡ y [MOD M]) :
    ∃ j : ℕ, j < A*(M-1) ∧ j*(2*j-1) ≡ n [MOD A*M] := by
  obtain ⟨a,ha⟩ := ra
  obtain ⟨x,y,hx,hy,ne⟩ := rm
  have lift (z : ℕ) (hz : z*(2*z-1) ≡ n [MOD M]) :
      ∃ j : ℕ, j<A*M ∧ j ≡ a [MOD A] ∧ j ≡ z [MOD M] ∧ j*(2*j-1) ≡ n [MOD A*M] := by
    obtain ⟨i,ia,iz⟩ := Nat.chineseRemainder co a z
    have hi := Nat.mod_modEq i (A*M)
    have ja := (hi.of_dvd (dvd_mul_right A M)).trans ia
    have jz := (hi.of_dvd (dvd_mul_left M A)).trans iz
    exact ⟨_,Nat.mod_lt _ (Nat.mul_pos ap mp),ja,jz,(Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(hex_congr ja).trans ha,(hex_congr jz).trans hz⟩⟩
  obtain ⟨j,jl,ja,jx,rj⟩ := lift x hx
  obtain ⟨k,kl,ka,ky,rk⟩ := lift y hy
  have neq : j ≠ k := by
    rintro rfl
    exact ne (jx.symm.trans ky)
  have cut {s t : ℕ} (lt : s<t) (ht : t<A*M) (eq : s ≡ t [MOD A]) : s < A*(M-1) := by
    have := Nat.le_of_dvd (by omega : 0<t-s) ((Nat.modEq_iff_dvd' lt.le).mp eq)
    rw [Nat.mul_sub,mul_one]
    omega
  rcases lt_or_gt_of_ne neq with h|h
  · exact ⟨j,cut h kl (ja.trans ka.symm),rj⟩
  · exact ⟨k,cut h jl (ka.trans ja.symm),rk⟩

theorem short {n D M p : ℕ} (hd : ∃ e : ℕ, D=2^e) (om : Odd M) (div : p ∣ M)
    (cop : Nat.Coprime 3 M) (sq3 : IsSquare (8*(n : ZMod 3)+1))
    (sq : IsSquare (8*(n : ZMod M)+1)) (nz : 8*(n : ZMod p)+1 ≠ 0) :
    ∃ j : ℕ, j < 3*D*(M-1) ∧ j*(2*j-1) ≡ n [MOD 3*D*M] := by
  obtain ⟨e,rfl⟩ := hd
  obtain ⟨k,_,hk⟩ := hex_root n e
  have rc := combine ((show Nat.Coprime 3 2 by decide).pow_right e)
    (odd_root n 3 (by decide) sq3) ⟨k,hk⟩
  have cp := cop.mul_left ((Nat.coprime_two_left.mpr om).pow_left e)
  exact spaced cp (by positivity) om.pos rc (pair om div sq nz)

end VRoot

lemma represent_band {n h D M L a b R p W : ℕ} (wp : 0 < W)
    (hd : ∃ e : ℕ, D=2^e) (d : ℕ) (minD : 2 ≤ d) (lo : d ≤ D)
    (hs : h=R*D)
    (cov : ∀ i : ℕ, i < (2*D-1)*4*L+1 → ∃ s ⊆ (3*D*M).divisors, ∑ d ∈ s, d = i)
    (om : Odd M) (div : p ∣ M) (co : Nat.Coprime 3 M)
    (sq3 : IsSquare (8*(n : ZMod 3)+1)) (sq : IsSquare (8*(n : ZMod M)+1))
    (nz : 8*(n : ZMod p)+1 ≠ 0)
    (low : a*h^2 ≤ W*n) (up : W*n ≤ b*h^2)
    (c1 : W*2*(3*(M-1))^2 ≤ a*R^2)
    (c2 : b*R^2*d + W*3*M*(4*L) ≤ W*24*M*L*d)
    (c3 : 3*M ≤ 4*L) :
    ∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1) := by
  obtain ⟨j,hj,he⟩ := VRoot.short hd om div co sq3 sq nz
  have ml : 0<M := om.pos
  have dl := minD.trans lo
  have pos : 0 < 3*D*M := by positivity
  have cap : 3*D*M ≤ (2*D-1)*4*L+1 := by
    have h := Nat.mul_le_mul_right D c3
    have h' := Nat.mul_le_mul_right (4*L) (show D ≤ 2*D-1 by omega)
    linarith only [h,h']
  apply via_cover pos cap cov he
  · rw [hs] at low
    have hj2 := Nat.pow_lt_pow_left hj (by decide : (2:ℕ) ≠ 0)
    suffices W*(j*(2*j-1)) < W*n from Nat.lt_of_mul_lt_mul_left this
    linarith only [low,Nat.mul_lt_mul_of_pos_left hj2 wp,congrArg (fun x => W*x) (hex_poly j),Nat.zero_le (W*j),Nat.mul_le_mul_right (D^2) c1]
  · rw [hs] at up
    have coeff : b*R^2 ≤ W*24*M*L := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
      exact (Nat.le_add_right _ _).trans c2
    have u : b*R^2*D + W*3*M*(4*L) ≤ W*24*M*L*D := by
      have c := Nat.mul_le_mul_right (D-d) coeff
      have e : D-d+d=D := by omega
      calc
        _ = b*R^2*(D-d)+(b*R^2*d+W*3*M*(4*L)) := by rw [←add_assoc,←mul_add,e]
        _ ≤ W*24*M*L*(D-d)+W*24*M*L*d := Nat.add_le_add c c2
        _ = _ := by rw [←mul_add,e]
    have aux : (2*D-1)+1=2*D := by omega
    apply Nat.le_of_mul_le_mul_left _ wp
    linarith only [up,Nat.mul_le_mul_right D u,Nat.zero_le (W*(j*(2*j-1))),
      congrArg (fun x : ℕ => W*3*D*M*x*4*L) aux,Nat.zero_le (W*3*D*M)]

lemma divide_binary {h : ℕ} (hh : ∃ e : ℕ, h=2^e) (a : ℕ) (ha : 2^a ≤ h) :
    ∃ D : ℕ, (∃ e : ℕ, D=2^e) ∧ h=2^a*D := by
  obtain ⟨i,rfl⟩ := hh
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp ha
  exact ⟨2^(i-a),⟨_,rfl⟩,by rw [←pow_add,Nat.add_sub_of_le le]⟩

theorem three_five_band {h n : ℕ} (hh : ∃ e : ℕ, h=2^e) (lo : 256 ≤ h)
    (low : 8*h^2 ≤ n) (hi : n ≤ 32*h^2)
    (sq3 : IsSquare (8*(n : ZMod 3)+1))
    (sq5 : IsSquare (8*(n : ZMod 5)+1)) (nz : 8*(n : ZMod 5)+1 ≠ 0) :
    ∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1) := by
  have sq := hensel_square n 5 (by decide) (by decide) nz sq5
  rcases le_total n (11*h^2) with a|a
  · obtain ⟨D,hd,eq⟩ := divide_binary hh 3 (by omega)
    exact represent_band (M:=5) (L:=6) (p:=5) (a:=8) (b:=11) (by decide : 0 < 1)
      hd 32 (by decide) (by omega) eq (VCover.full hd (by omega) (by decide))
      ⟨2,rfl⟩ (by decide) (by decide) sq3 (sq 1) nz
      (by linarith only [low]) (by linarith only [a]) (by decide) (by decide) (by decide)
  rcases le_total n (17*h^2) with b|b
  · obtain ⟨D,hd,eq⟩ := divide_binary hh 5 (by omega)
    exact represent_band (M:=25) (L:=31) (p:=5) (a:=11) (b:=17) (by decide : 0 < 1)
      hd 8 (by decide) (by omega) eq (VCover.full hd (by omega) (by decide))
      ⟨12,rfl⟩ (by decide) (by decide) sq3 (sq 2) nz
      (by linarith only [a]) (by linarith only [b]) (by decide) (by decide) (by decide)
  rcases le_total n (18*h^2) with c|c
  · obtain ⟨D,hd,eq⟩ := divide_binary hh 7 (by omega)
    exact represent_band (M:=125) (L:=156) (p:=5) (a:=17) (b:=18) (by decide : 0 < 1)
      hd 2 (by decide) (by omega) eq (VCover.full hd (by omega) (by decide))
      ⟨62,rfl⟩ (by decide) (by decide) sq3 (sq 3) nz
      (by linarith only [b]) (by linarith only [c]) (by decide) (by decide) (by decide)
  · obtain ⟨D,hd,eq⟩ := divide_binary hh 2 (by omega)
    exact represent_band (M:=5) (L:=6) (p:=5) (a:=18) (b:=32) (by decide : 0 < 1)
      hd 64 (by decide) (by omega) eq (VCover.full hd (by omega) (by decide))
      ⟨2,rfl⟩ (by decide) (by decide) sq3 (sq 1) nz
      (by linarith only [c]) (by linarith only [hi]) (by decide) (by decide) (by decide)

/-- An unconditional criterion for all n above a fixed threshold. -/
theorem three_five {n : ℕ} (hn : 524288 ≤ n)
    (sq3 : IsSquare (8*(n : ZMod 3)+1))
    (sq5 : IsSquare (8*(n : ZMod 5)+1)) (nz : 8*(n : ZMod 5)+1 ≠ 0) :
    ∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1) := by
  obtain ⟨i,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ n/8 by omega) (by decide : 1 < (4:ℕ))
  rw [pow_succ] at hi
  have ge : 8 ≤ i := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<4) (show i≤7 by omega)
    omega
  have hs : (2^i : ℕ)^2 = 4^i := by rw [←pow_mul,mul_comm,pow_mul];rfl
  exact three_five_band (h:=2^i) ⟨i,rfl⟩
    (Nat.pow_le_pow_right (by decide : 0<2) ge) (by rw [hs];omega) (by rw [hs];omega)
    sq3 sq5 nz

lemma seven_alone {h n : ℕ} (hh : ∃ e : ℕ, h=2^e) (lo : 16384 ≤ h)
    (low : 19*h^2 ≤ n) (up : n ≤ 25*h^2)
    (sq7 : IsSquare (8*(n : ZMod 7)+1)) (nz : 8*(n : ZMod 7)+1 ≠ 0) :
    ∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1) := by
  obtain ⟨D,hd,eq⟩ := divide_binary hh 1 (by omega)
  have ld : 8192 ≤ D := by omega
  have co : Nat.Coprime D 7 := by
    obtain ⟨e,rfl⟩ := hd
    exact (show Nat.Coprime 2 7 by decide).pow_left e
  have rd : ∃ x : ℕ, x*(2*x-1) ≡ n [MOD D] := by
    obtain ⟨e,rfl⟩ := hd
    obtain ⟨x,_,hx⟩ := hex_root n e
    exact ⟨x,hx⟩
  obtain ⟨j,hj,he⟩ := VRoot.spaced co (by omega) (by decide) rd
    (VRoot.pair ⟨3,rfl⟩ (by decide) sq7 nz)
  have cov (i : ℕ) (hi : i < (2*D-1)*8+1) :
      ∃ s ⊆ (D*7).divisors, ∑ d ∈ s, d = i :=
    UFive.prime_cover hd (by decide) (by decide) (by omega) _ (by omega)
  apply via_cover (by omega : 0 < D*7) (by omega) cov he
  · rw [eq] at low
    norm_num at hj low
    nlinarith [Nat.pow_le_pow_left hj.le 2,hex_poly j]
  · rw [eq] at up
    have aux : (2*D-1)+1=2*D := by omega
    linarith only [up,Nat.mul_le_mul_right D ld,congrArg (fun x => D*x) aux,
      Nat.zero_le (j*(2*j-1)),ld]

theorem three_seven_band {h n : ℕ} (hh : ∃ e : ℕ, h=2^e) (lo : 16384 ≤ h)
    (low : 8*h^2 ≤ n) (hi : n ≤ 32*h^2)
    (sq3 : IsSquare (8*(n : ZMod 3)+1))
    (sq7 : IsSquare (8*(n : ZMod 7)+1)) (nz : 8*(n : ZMod 7)+1 ≠ 0) :
    ∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1) := by
  have sq := hensel_square n 7 (by decide) (by decide) nz sq7
  rcases le_total (4*n) (33*h^2) with a|a
  · obtain ⟨D,hd,eq⟩ := divide_binary hh 12 (by omega)
    exact represent_band (M:=2401) (L:=2801) (p:=7) (a:=32) (b:=33) (by decide : 0 < 4)
      hd 4 (by decide) (by omega) eq (VCover.full7 hd (by omega) (by decide))
      ⟨1200,rfl⟩ (by decide) (by decide) sq3 (sq 4) nz
      (by linarith only [low]) (by linarith only [a]) (by decide) (by decide) (by decide)
  rcases le_total n (11*h^2) with b|b
  · obtain ⟨D,hd,eq⟩ := divide_binary hh 9 (by omega)
    exact represent_band (M:=343) (L:=400) (p:=7) (a:=33) (b:=44) (by decide : 0 < 4)
      hd 32 (by decide) (by omega) eq (VCover.full7 hd (by omega) (by decide))
      ⟨171,rfl⟩ (by decide) (by decide) sq3 (sq 3) nz
      (by linarith only [a]) (by linarith only [b]) (by decide) (by decide) (by decide)
  rcases le_total n (19*h^2) with c|c
  · obtain ⟨D,hd,eq⟩ := divide_binary hh 3 (by omega)
    exact represent_band (M:=7) (L:=8) (p:=7) (a:=11) (b:=19) (by decide : 0 < 1)
      hd 2048 (by decide) (by omega) eq (VCover.full7 hd (by omega) (by decide))
      ⟨3,rfl⟩ (by decide) (by decide) sq3 (sq 1) nz
      (by linarith only [b]) (by linarith only [c]) (by decide) (by decide) (by decide)
  rcases le_total n (25*h^2) with e|e
  · exact seven_alone hh lo c e sq7 nz
  · obtain ⟨D,hd,eq⟩ := divide_binary hh 11 (by omega)
    exact represent_band (M:=2401) (L:=2801) (p:=7) (a:=25) (b:=32) (by decide : 0 < 1)
      hd 8 (by decide) (by omega) eq (VCover.full7 hd (by omega) (by decide))
      ⟨1200,rfl⟩ (by decide) (by decide) sq3 (sq 4) nz
      (by linarith only [e]) (by linarith only [hi]) (by decide) (by decide) (by decide)

/-- An unconditional criterion for all n above a fixed threshold. -/
theorem three_seven {n : ℕ} (hn : 2147483648 ≤ n)
    (sq3 : IsSquare (8*(n : ZMod 3)+1))
    (sq7 : IsSquare (8*(n : ZMod 7)+1)) (nz : 8*(n : ZMod 7)+1 ≠ 0) :
    ∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1) := by
  obtain ⟨i,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ n/8 by omega) (by decide : 1 < (4:ℕ))
  rw [pow_succ] at hi
  have ge : 14 ≤ i := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<4) (show i≤13 by omega)
    omega
  have hs : (2^i : ℕ)^2 = 4^i := by rw [←pow_mul,mul_comm,pow_mul];rfl
  exact three_seven_band (h:=2^i) ⟨i,rfl⟩
    (Nat.pow_le_pow_right (by decide : 0<2) ge) (by rw [hs];omega) (by rw [hs];omega)
    sq3 sq7 nz

lemma triple {G k p r n : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 64 ≤ G)
    (pr : r.Prime) (lr : 12*G < r) (er : 3*r+4*k+4*G=4*p+1)
    (res : k%3=(4*G+1)%3) (en : n=k*(2*k-1)+8*G*p) :
    n%3=1 ∧ (8*n+1)%9 ≠ 0 ∧ IsSquare (8*(n : ZMod 3)+1) := by
  have ng : ¬3 ∣ G := by
    obtain ⟨e,rfl⟩ := hg
    exact fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have nr : ¬3 ∣ r := fun d =>
    (show 3 ≠ r by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d)
  have nd := mt Nat.prime_three.dvd_mul.mp (show ¬(3 ∣ G ∨ 3 ∣ r) by tauto)
  obtain ⟨j,ej⟩ : ∃ j : ℕ, 4*k+8*G=3*j+1 :=
    ⟨(4*k+8*G-1)/3,by omega⟩
  have e : 8*n+1=9*j^2+48*(G*r) := by
    have e' : (4*k+8*G)^2=(3*j+1)^2 := by rw [ej]
    linear_combination 8*en+8*hex_poly k-16*G*er+e'-2*ej
  have ne : (8*n+1)%9 ≠ 0 := by omega
  refine ⟨by omega,ne,0,?_⟩
  have z := (ZMod.natCast_eq_zero_iff (8*n+1) 3).mpr (by omega)
  simpa using z

lemma twenty {D n : ℕ} (hd : ∃ e : ℕ, D=2^e) (ld : 1 ≤ D)
    (lo : 512*D^2 ≤ n) (hi : n+100*D ≤ 960*D^2)
    (sq : IsSquare (8*(n : ZMod 5)+1)) (nz : 8*(n : ZMod 5)+1 ≠ 0) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  have hf : ∃ e : ℕ, 4*D=2^e := by
    obtain ⟨e,rfl⟩ := hd
    exact ⟨2+e,by rw [pow_add];rfl⟩
  have co : Nat.Coprime (4*D) 5 := by
    obtain ⟨i,eq⟩ := hf
    rw [eq]
    exact (show Nat.Coprime 2 5 by decide).pow_left i
  have rd : ∃ x : ℕ, x*(2*x-1) ≡ n [MOD 4*D] := by
    obtain ⟨i,eq⟩ := hf
    rw [eq]
    obtain ⟨x,_,hx⟩ := hex_root n i
    exact ⟨x,hx⟩
  obtain ⟨j,hj,he⟩ := VRoot.spaced co (by omega) (by decide) rd
    (VRoot.pair ⟨2,rfl⟩ (by decide) sq nz)
  have cov (i : ℕ) (hi : i < (8*D-1)*6+1) :
      ∃ s ⊆ (4*D*5).divisors, ∑ d ∈ s, d = i :=
    UFive.prime_cover hf (by decide) (by decide) (by omega) _ (by omega)
  apply via_cover (by omega : 0 < 4*D*5) (by omega) cov he
  · have hj2 := Nat.pow_lt_pow_left (show j<16*D by omega) (by decide : (2:ℕ) ≠ 0)
    linarith only [hj2,lo,hex_poly j,Nat.zero_le j]
  · have aux : (8*D-1)+1=8*D := by omega
    linarith only [hi,congrArg (fun x => D*x) aux,Nat.zero_le (j*(2*j-1))]

/-- The least binary scale on which the 20D cover reaches n. -/
lemma first_cover (n : ℕ) :
    ∃ D : ℕ, (∃ e : ℕ, D=2^e) ∧ 1 ≤ D ∧ n+100*D ≤ 960*D^2 ∧
      (D=1 ∨ 240*D^2<n+50*D) := by
  let P := fun e : ℕ => n+100*2^e ≤ 960*(2^e)^2
  have ex : ∃ e, P e := by
    refine ⟨n,?_⟩
    dsimp [P]
    have h := Nat.lt_two_pow_self (n:=n)
    nlinarith
  let i := Nat.find ex
  refine ⟨2^i,⟨i,rfl⟩,by exact Nat.one_le_pow _ _ (by decide),Nat.find_spec ex,?_⟩
  by_cases iz : i=0
  · left;rw [iz,pow_zero]
  right
  have bad : ¬ P (i-1) := Nat.find_min ex (show i-1 < i by omega)
  dsimp [P] at bad
  have eq : 2^i = 2^(i-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [eq]
  linarith only [bad]

lemma fifteen_bad : ¬ ∃ a b : ℕ, IsPractical a ∧ 15=a+b*(2*b-1) := by
  have miss {n k : ℕ} (lt : k<n)
      (bad : ∀ s ∈ n.divisors.powerset, (∑ d ∈ s, d) ≠ k) :
      ¬IsPractical n := by
    intro h
    obtain ⟨s,hs,es⟩ := h.2 k lt
    exact bad s (mem_powerset.mpr hs) es
  rintro ⟨a,b,ha,eq⟩
  have small : b≤2 := by
    have h := ha.1
    nlinarith [hex_poly b]
  interval_cases b <;> norm_num at eq
  · have : a=15 := by omega
    subst a
    exact miss (by decide : 2<15) (by decide +kernel) ha
  · have : a=14 := by omega
    subst a
    exact miss (by decide : 4<14) (by decide +kernel) ha
  · have : a=9 := by omega
    subst a
    exact miss (by decide : 2<9) (by decide +kernel) ha

namespace VSmall
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- At each quotient by 15 the four columns correspond to residues
0, 1, 6, 10. Entries (j,e,t,u) were found by trying increasing j and
factoring n−H(j) as (2^e)tuv with each new factor at most twice the
preceding product. Zero entries mark the two omitted arguments. -/
theorem tiny {n : ℕ} (pos : 0<n) (hn : n≤512) (ne : n≠15)
    (res : n%15=0 ∨ n%15=1 ∨ n%15=6 ∨ n%15=10) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  let table : List (ℕ × ℕ × ℕ × ℕ) :=
    [(0,0,0,0), (0,0,1,1), (0,1,1,1), (2,2,1,1), (0,0,0,0), (0,4,1,1), (1,2,1,1), (1,3,1,1),
     (0,1,1,3), (1,1,1,3), (0,2,1,3), (0,3,1,1), (3,1,1,3), (2,3,1,1), (3,2,1,3), (1,1,1,3),
     (0,2,1,3), (1,2,1,3), (0,1,1,3), (2,4,1,1), (3,2,1,3), (4,4,1,1), (1,4,1,1), (1,2,1,3),
     (0,1,3,3), (1,1,3,3), (0,4,1,1), (0,2,1,5), (1,3,1,1), (2,2,1,5), (3,4,1,1), (3,2,1,5),
     (0,3,1,1), (1,3,1,1), (0,1,3,3), (6,4,1,1), (3,3,1,1), (4,2,1,3), (1,2,1,5), (1,4,1,1),
     (0,1,3,5), (1,1,3,5), (0,2,1,3), (0,4,1,1), (3,1,3,5), (2,4,1,1), (3,2,1,3), (3,4,1,1),
     (0,2,1,3), (1,2,1,3), (2,2,1,3), (4,1,3,3), (3,2,1,3), (0,2,1,7), (1,3,1,5), (1,2,1,3),
     (0,1,3,5), (1,1,3,5), (0,3,1,3), (0,2,1,5), (1,4,1,1), (2,2,1,5), (3,3,1,3), (1,1,3,3),
     (0,4,1,1), (1,4,1,1), (2,4,1,1), (10,2,1,3), (3,4,1,1), (0,4,1,1), (1,2,1,5), (1,3,1,3),
     (0,1,3,3), (1,1,3,3), (0,2,1,3), (0,3,1,5), (3,1,3,3), (2,3,1,5), (3,2,1,3), (1,1,3,7),
     (0,2,1,5), (1,2,1,5), (0,1,3,3), (2,4,1,1), (3,2,1,5), (4,4,1,1), (1,4,1,1), (1,2,3,3),
     (0,1,3,5), (1,1,3,5), (0,4,1,1), (0,2,1,5), (3,1,3,5), (2,2,1,5), (3,4,1,1), (3,2,1,5),
     (0,3,1,3), (1,3,1,3), (2,3,1,3), (2,2,1,7), (3,3,1,3), (8,4,1,1), (1,2,1,5), (1,4,1,1),
     (0,1,3,5), (1,1,3,5), (0,2,3,3), (0,4,1,1), (3,1,3,5), (2,4,1,1), (3,2,3,3), (1,1,3,3),
     (0,2,1,5), (1,2,1,5), (2,2,1,5), (6,2,1,7), (3,2,1,5), (4,3,1,3), (1,3,1,5), (5,4,1,1),
     (0,1,3,3), (1,1,3,3), (0,3,1,3), (0,2,1,5), (1,4,1,1), (2,2,1,5), (3,3,1,3), (3,2,1,5),
     (0,4,1,1), (1,4,1,1), (0,1,3,3), (4,1,3,7), (3,4,1,1), (0,4,1,1), (1,2,1,5), (1,3,1,3),
     (0,1,3,5), (1,1,3,5), (2,1,3,5), (0,3,1,5)]
  let row := fun i : ℕ => table.getD (4*(i/15) +
    (if i%15=0 then 0 else if i%15=1 then 1 else if i%15=6 then 2 else 3)) (0,0,0,0)
  have ok : ∀ i : Fin 513, let m := i.val
      0 < m → m≠15 → (m%15=0 ∨ m%15=1 ∨ m%15=6 ∨ m%15=10) →
      let w := row m
      let j := w.1
      let D := 2^w.2.1
      let t := w.2.2.1
      let u := w.2.2.2
      let B := D*t*u
      let a := m-j*(2*j-1)
      0<t ∧ t≤2*D ∧ 0<u ∧ u≤2*(D*t) ∧ 0<a ∧ a%B=0 ∧ a/B≤2*B := by
    unfold row table
    decide +kernel
  obtain ⟨ht,bt,hu,bu,ha,da,ba⟩ := ok ⟨n,by omega⟩ pos ne res
  let j := (row n).1
  let e := (row n).2.1
  let t := (row n).2.2.1
  let u := (row n).2.2.2
  let B := 2^e*t*u
  let a := n-j*(2*j-1)
  change 0<a at ha
  change a%B=0 at da
  change a/B≤2*B at ba
  have eq := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero da)
  have pv : 0 < a/B := Nat.pos_of_mul_pos_left (by rw [eq];exact ha : 0 < B*(a/B))
  have cov : ∀ i : ℕ, i<2*B → ∃ s ⊆ B.divisors, ∑ d ∈ s, d=i :=
    extend_cover hu bu (extend_cover ht bt (binary_cover e))
  refine ⟨B*(a/B),j,⟨by rw [eq];exact ha,fun i hi =>
    extend_cover pv ba cov i (by omega)⟩,?_⟩
  rw [eq]
  unfold a at ha ⊢
  omega


/-- The two roots modulo five give distinct representatives modulo 15D
with the same residue modulo 3D. Retain both for the change of scale. -/
lemma both {n D : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 2≤D)
    (sq3 : IsSquare (8*(n : ZMod 3)+1)) (sq5 : IsSquare (8*(n : ZMod 5)+1))
    (nz : 8*(n : ZMod 5)+1≠0) :
    ∃ j k : ℕ, j<k ∧ k<15*D ∧ j ≡ k [MOD 3*D] ∧
      j*(2*j-1) ≡ n [MOD 15*D] ∧ k*(2*k-1) ≡ n [MOD 15*D] := by
  have co : (3*D).Coprime 5 := by
    obtain ⟨e,rfl⟩ := hd
    exact (show Nat.Coprime 3 5 by decide).mul_left ((show Nat.Coprime 2 5 by decide).pow_left e)
  have ra : ∃ a : ℕ, a*(2*a-1) ≡ n [MOD 3*D] := by
    obtain ⟨e,rfl⟩ := hd
    obtain ⟨a,_,ha⟩ := hex_root n e
    exact combine ((show Nat.Coprime 3 2 by decide).pow_right e)
      (odd_root n 3 (by decide) sq3) ⟨a,ha⟩
  obtain ⟨a,ha⟩ := ra
  obtain ⟨x,y,hx,hy,ne⟩ := VRoot.pair (by decide) (by decide) sq5 nz
  have lift (z : ℕ) (hz : z*(2*z-1) ≡ n [MOD 5]) :
      ∃ j : ℕ, j<15*D ∧ j ≡ a [MOD 3*D] ∧ j ≡ z [MOD 5] ∧
        j*(2*j-1) ≡ n [MOD 15*D] := by
    obtain ⟨i,ia,iz⟩ := Nat.chineseRemainder co a z
    have hi := Nat.mod_modEq i (3*D*5)
    have ja := (hi.of_dvd (dvd_mul_right (3*D) 5)).trans ia
    have jz := (hi.of_dvd (dvd_mul_left 5 (3*D))).trans iz
    rw [show 15*D=3*D*5 by ring]
    exact ⟨_,Nat.mod_lt _ (by omega),ja,jz,(Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(hex_congr ja).trans ha,(hex_congr jz).trans hz⟩⟩
  obtain ⟨j,jl,ja,jx,rj⟩ := lift x hx
  obtain ⟨k,kl,ka,ky,rk⟩ := lift y hy
  have neq : j ≠ k := by
    rintro rfl
    exact ne (jx.symm.trans ky)
  rcases lt_or_gt_of_ne neq with h|h
  · exact ⟨j,k,h,kl,ja.trans ka.symm,rj,rk⟩
  · exact ⟨k,j,h,jl,ka.trans ja.symm,rk,rj⟩

/-- Subtract 5D from two roots spaced by 3D. Their hexagonal numbers
still give the required residue modulo 5D, and the difference divided
by D is odd. Exactly one residue therefore works modulo 10D. -/
lemma halve {n D j k : ℕ} (lo : 2≤D) (lj : 10*D<j) (uk : k<15*D) (e : k=j+3*D)
    (rj : j*(2*j-1) ≡ n [MOD 15*D]) (rk : k*(2*k-1) ≡ n [MOD 15*D])
    (low : ∀ b : ℕ, b≤10*D → b*(2*b-1)<n) :
    ∃ b : ℕ, j≤b+5*D ∧ b≤10*D ∧ b*(2*b-1) ≡ n [MOD 10*D] := by
  have get (z : ℕ) (lz : 5*D≤z) (uz : z<15*D) (rz : z*(2*z-1) ≡ n [MOD 15*D]) :
      ∃ a : ℕ, n=(z-5*D)*(2*(z-5*D)-1)+5*D*a := by
    have he : z-5*D ≡ z [MOD 5*D] :=
      (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr (by rw [show z-(z-5*D)=5*D by omega])
    have r := (hex_congr he).trans (rz.of_dvd (show 5*D ∣ 15*D from ⟨3,by ring⟩))
    obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' (low _ (by omega)).le).mp r
    have := low (z-5*D) (by omega)
    exact ⟨a,by omega⟩
  obtain ⟨a,ha⟩ := get j (by omega) (by omega) rj
  obtain ⟨b,hb⟩ := get k (by omega) uk rk
  have diff := hex_add (j-5*D) (3*D) (by omega)
  rw [show j-5*D+3*D=k-5*D by omega] at diff
  have balance : 5*a = 3*(4*(j-5*D)+2*(3*D)-1)+5*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<D by omega)
    linear_combination -ha+hb+diff
  have ev : (∃ t : ℕ, a=2*t) ∨ (∃ t : ℕ, b=2*t) := by
    by_cases h : 2 ∣ a
    · exact Or.inl h
    · exact Or.inr (show 2 ∣ b by omega)
  rcases ev with ⟨t,ht⟩|⟨t,ht⟩
  · refine ⟨j-5*D,by omega,by omega,(Nat.modEq_iff_dvd' (low _ (by omega)).le).mpr ?_⟩
    exact ⟨t,by rw [ha,Nat.add_sub_cancel_left,ht]; ring⟩
  · refine ⟨k-5*D,by omega,by omega,(Nat.modEq_iff_dvd' (low _ (by omega)).le).mpr ?_⟩
    exact ⟨t,by rw [hb,Nat.add_sub_cancel_left,ht]; ring⟩

/-- Change from modulus 15D to 10D when both canonical roots are too
large. Both then exceed 10D, so they must be exactly 3D apart. Lowering
them by 5D yields an admissible root at a cost covered by the divisors
of 10D. -/
theorem overlap {n D : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 2≤D)
    (low : 240*D^2<n+50*D) (high : n+345*D≤720*D^2)
    (sq3 : IsSquare (8*(n : ZMod 3)+1)) (sq5 : IsSquare (8*(n : ZMod 5)+1))
    (nz : 8*(n : ZMod 5)+1≠0) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  obtain ⟨j,k,jk,uk,eq,rj,rk⟩ := both hd lo sq3 sq5 nz
  by_cases hj : j*(2*j-1)<n
  · have cov := VCover.full (M:=5) (L:=6) hd lo (Or.inl ⟨rfl,rfl⟩)
    rw [show 3*D*5=15*D by ring] at cov
    refine via_cover (by omega) (by omega) cov rj hj ?_
    have h := congrArg (fun x : ℕ => 15*D*x) (show (2*D-1)*4*6+1+23=48*D by omega)
    linarith only [h,high,Nat.zero_le (j*(2*j-1))]
  have small (b : ℕ) (le : b≤10*D) : b*(2*b-1)<n := by
    have h := hex_mono le
    have e := hex_poly (10*D)
    nlinarith only [low,h,e,lo,Nat.mul_le_mul_left D lo]
  have lj : 10*D<j := by_contra fun h => hj (small _ (by omega))
  have ek : k=j+3*D := by
    obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' jk.le).mp eq
    have cp : 0<c := Nat.pos_of_mul_pos_left (hc ▸ Nat.sub_pos_of_lt jk : 0<3*D*c)
    have c1 : c=1 := by
      by_contra! h
      have := Nat.mul_le_mul_left (3*D) (show 2≤c by omega)
      omega
    rw [c1,mul_one] at hc
    omega
  obtain ⟨b,lb,ub,rb⟩ := halve lo lj uk ek rj rk small
  have hd' : ∃ e : ℕ, 2*D=2^e := by
    obtain ⟨e,rfl⟩ := hd
    exact ⟨e+1,by rw [pow_succ,mul_comm]⟩
  have cov (m : ℕ) (hm : m<24*D-5) : ∃ s ⊆ (10*D).divisors, ∑ d ∈ s, d=m := by
    rw [show 10*D=2*D*5 by ring]
    exact UFive.prime_cover hd' (by decide) (by decide) (by omega) m (by omega)
  refine via_cover (by omega) (by omega) cov rb (small b ub) ?_
  have hm := hex_mono (show j-5*D≤b by omega)
  have he := hex_add (j-5*D) (5*D) (by omega)
  rw [show j-5*D+5*D=j by omega] at he
  have hΔ := Nat.mul_le_mul_left (5*D) (show 4*(j-5*D)+2*(5*D)-1 ≤ 38*D by omega)
  have hu := Nat.mul_le_mul_left (10*D) (show 19*D≤24*D-5 by omega)
  linarith only [hm,he,hΔ,hu,le_of_not_gt hj]

end VSmall

namespace VThree
open Finset OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

lemma via_three {n j D : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 2 ≤ D)
    (eq : j*(2*j-1) ≡ n [MOD D*3]) (lt : j*(2*j-1) < n)
    (up : n+9*D ≤ j*(2*j-1)+24*D^2) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  refine via_cover (A := 8*D-3) (by omega) (by omega) ?_ eq lt ?_
  · exact fun m hm => UFive.prime_cover hd (by decide) (by decide) (by omega) m (by omega)
  · have hl : 8*D-3+3 = 8*D := by omega
    nlinarith [congrArg (fun t : ℕ => D*t) hl]

lemma small_three {n : ℕ} (pos : 0<n) (h : 3 ∣ n) (ne : n≠15) (up : n≤78) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  by_cases ev : n%6=0
  · exact via_three (D := 2) (j := 0) ⟨1,rfl⟩ (by decide)
      (by change 0 = n%6;omega) pos (by norm_num;omega)
  by_cases big : 15 < n
  · exact via_three (D := 2) (j := 3) ⟨1,rfl⟩ (by decide)
      (by change 3 = n%6;omega) big (by norm_num;omega)
  have hx : ∃ e : ℕ, n=2^e+1 := by
    rcases show n=3 ∨ n=9 by omega with h3|h9
    · exact ⟨1,h3⟩
    · exact ⟨3,h9⟩
  obtain ⟨e,he⟩ := hx
  exact ⟨2^e,1,⟨by positivity, fun m hm => binary_cover e m (by omega)⟩,he⟩

lemma root_three {k n D : ℕ} (hd : ∃ e : ℕ, D=2^e) (h : 3 ∣ n)
    (eq : k*(2*k-1) ≡ n [MOD D]) (r : k%3≠1) :
    k*(2*k-1) ≡ n [MOD D*3] := by
  obtain ⟨e,rfl⟩ := hd
  refine (Nat.modEq_and_modEq_iff_modEq_mul ((show Nat.Coprime 2 3 by decide).pow_left e)).mp
    ⟨eq, (hex_congr (Nat.mod_modEq k 3)).symm.trans ?_⟩
  rw [Nat.ModEq,Nat.mod_eq_zero_of_dvd h]
  rcases show k%3=0 ∨ k%3=2 by omega with he|he <;> rw [he]

/-- For the least binary residue k, either k itself works or both k+D and k+2D
have hexagonal values divisible by three. In the latter case use k+2D when
possible, otherwise k+D, whose smaller modulus still covers the gap. -/
lemma shell_three {n D : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 2 ≤ D)
    (h : 3 ∣ n) (lb : 24*D^2 < n+9*D) (up : n+18*D ≤ 96*D^2) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  obtain ⟨e,he⟩ := hd
  have h2 : 2*D=2^(e+1) := by rw [he,pow_succ']
  obtain ⟨k,hk,ek⟩ := hex_root n (e+1)
  rw [←h2] at hk ek
  have short {j : ℕ} (hj : j ≤ 3*D) : j*(2*j-1)<n := by
    nlinarith [hex_poly j, Nat.pow_le_pow_left hj 2]
  have hd2 : ∃ m : ℕ, 2*D=2^m := ⟨_,h2⟩
  by_cases ne : k%3≠1
  · exact via_three hd2 (by omega) (root_three hd2 h ek ne) (short (by omega)) (by nlinarith)
  have cop : D.Coprime 3 := he ▸ (show Nat.Coprime 2 3 by decide).pow_left e
  have nr : D%3≠0 := by
    intro hz
    exact (show ¬3 ∣ 1 by decide) (cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz) (dvd_refl 3))
  have lift (d : ℕ) : k+d ≡ k [MOD d] := by simp [Nat.ModEq]
  have e2 := (hex_congr (lift (2*D))).trans ek
  by_cases fit : (k+2*D)*(2*(k+2*D)-1)<n
  · exact via_three hd2 (by omega) (root_three hd2 h e2 (by omega)) fit (by nlinarith)
  have e1 := (hex_congr (lift D)).trans (ek.of_dvd (dvd_mul_left D 2))
  refine via_three ⟨e,he⟩ lo (root_three ⟨e,he⟩ h e1 (by omega)) (short (by omega)) ?_
  nlinarith [hex_poly (k+D), hex_poly (k+2*D)]

theorem mult_three {n : ℕ} (pos : 0<n) (h : 3 ∣ n) (ne : n≠15) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  have go (m : ℕ) (hm : n+9*2^(m+1) ≤ 24*(2^(m+1))^2) :
      ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
    induction m with
    | zero => exact small_three pos h ne (by norm_num at hm;omega)
    | succ m ih =>
      by_cases sm : n+9*2^(m+1) ≤ 24*(2^(m+1))^2
      · exact ih sm
      have lo : 2≤2^(m+1) := by
        rw [pow_succ']
        have : 0<2^m := by positivity
        omega
      rw [pow_succ' 2 (m+1)] at hm
      exact shell_three ⟨m+1,rfl⟩ lo h (by omega) (by nlinarith)
  apply go n
  have hn : n<2^n := Nat.lt_two_pow_self
  rw [pow_succ']
  nlinarith

end VThree

namespace VFinite
open OMA.R_oeis_a373443_R2 OMA.S_oeis_a373443

private lemma pass {x : ℕ} (h : x.Prime) (l : 251 < x) :
    x.Coprime (Nat.factorial 251) := by
  exact h.coprime_iff_not_dvd.mpr (by
    intro hd
    have := (h.dvd_factorial).mp hd
    omega)

-- Set a bit for each candidate that survives division by the small primes.
private lemma maskbit {f : ℕ → ℕ} {n i : ℕ} (hi : i < n)
    (h : Nat.gcd (f i) (Nat.factorial 251) = 1) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun a mask =>
      if Nat.gcd (f a) (Nat.factorial 251) = 1 then mask ||| 2^a else mask) n).testBit i
      = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only
    rcases eq_or_lt_of_le (show i ≤ n by omega) with rfl | lt
    · simp [h]
    · split
      · simp [ih lt]
      · exact ih lt

-- Remove the highest set bit at each step. Any nonempty remainder after
-- the specified number of steps causes the finite check to fail.
private lemma every_bit {check : ℕ → Bool} {n mask j : ℕ}
    (ok : Nat.rec (motive := fun _ => ℕ → Bool) (fun m => m == 0)
      (fun _ tail m => if m = 0 then true else check m.log2 && tail (m % 2^m.log2))
      n mask = true) (bit : mask.testBit j = true) : check j = true := by
  induction n generalizing mask with
  | zero =>
    have z : mask = 0 := by simpa using ok
    simp [z] at bit
  | succ n ih =>
    have nz : mask ≠ 0 := by intro h; simp [h] at bit
    simp only [if_neg nz, Bool.and_eq_true] at ok
    rcases lt_trichotomy j mask.log2 with lt | eq | gt
    · exact ih ok.2 (by simp [Nat.testBit_mod_two_pow, lt, bit])
    · exact eq.symm ▸ ok.1
    · rw [Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp gt)] at bit
      contradiction


-- Verify a bounded universal statement with primitive recursion, so each
-- candidate index is a numeral during kernel reduction.
private lemma all_i {P : ℕ → Prop} [DecidablePred P] {n : ℕ}
    (h : Nat.rec (motive := fun _ => Bool) true
      (fun a ok => ok && decide (P a)) n = true) : ∀ i, i < n → P i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    rcases eq_or_lt_of_le (show i ≤ n by omega) with rfl|lt
    · exact h.2
    · exact ih h.1 i lt

/- Put k = 3i+c and r = 16G−1+4u, which gives p = 13G−1+3u+k.
For each residue class u=6v+g, masks for the primality tests at p, q,
k+6G, k−G and k+5G are shifted and intersected. The remaining prime
conditions, the small cofactors and the representation are checked
only at the surviving indices. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma sweep {G k p q r D L : ℕ}
    (small : G=64 ∨ G=128 ∨ G=256)
    (kh : k < 8*G) (hp : p.Prime) (lp : 16*G < p) (up : p ≤ 4*k+16*G-1)
    (hq : q.Prime) (lq : 8*G < q) (eq : q+4*k+8*G=2*p+1)
    (hr : r.Prime) (er : 3*r+4*k+4*G=4*p+1)
    (res : k%3=(4*G+1)%3)
    (hw : 12*k+36*G < 4*p+3 → ∃ w : ℕ, w.Prime ∧ 4*G<w ∧ w+12*k+36*G=4*p+3)
    (hs : 4*G ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ 4*G*d<s ∧ d*s+4*G+1=4*p+4*k ∧
      (d=1 ∨ d=5 ∨ d=7))
    (hd : ∃ e : ℕ, D=2^e)
    (fam : let n := k*(2*k-1)+8*G*p
      ∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
        ∀ i, let b := k%D+D*i.val
             n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
               2*D*c i<P i ∧ 12*G<P i ∧
               (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1))
    (bottom : 1332329 < k*(2*k-1)+8*G*p)
    (lr : 16*G-3<r)
    (reg : 4*G≤k → (∃ s : ℕ, s.Prime ∧ 3*s+8*G+1=2*p+4*k ∧ 32*G-3<s) ∧ 12*G≤2*k)
    (h₁ : G ≤ k → ∃ a : ℕ, 3*a+2*G+1=8*p+4*k ∧ a.Prime ∧ 8*G-3<a)
    (h₂ : 20*k+50*G<8*p+5 → ∃ a : ℕ, 3*a+20*k+50*G=8*p+5 ∧ a.Prime ∧ 8*G-3<a)
    (h₃ : 7*G≤k → ∃ a : ℕ, 3*a+98*G+7=8*p+28*k ∧ a.Prime ∧ 8*G-3<a)
    (cert : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ)
    (c I : ℕ) (ec : c=(4*G+1)%3) (eI : I=(8*G+2-c)/3)
    (checked :
    let sieve := fun (m : ℕ) (f : ℕ → ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun a mask =>
        if Nat.gcd (f a) (Nat.factorial 251) = 1 then mask ||| 2^a else mask) m
    ∀ g : Fin 6,
    let P := sieve (9*G+I) (fun a => 13*G-1+3*g.val+c+3*a)
    let Q := sieve (9*G+I) (fun a => 72*G-1-2*c+6*g.val-6*a)
    let W := sieve (5*G+I) (fun a => max 1 (136*G-1-8*c+12*g.val-24*a))
    let U := sieve (6*G+I) (fun a => 34*G-3+4*c+8*g.val+12*a)
    let V := sieve (6*G+I) (fun a => max 1 (90*G-1-4*c+8*g.val-12*a))
    ∀ v : ℕ, v < 3*G/2 →
    let u := 6*v+g.val
    Nat.gcd (16*G-1+4*u) (Nat.factorial 251) = 1 →
    let lo := max ((3*G+4-3*u-c)/3) ((u+2-G-c)/3)
    let mask := (((P >>> (6*v)) &&& (Q >>> (9*G-6*v)) &&& (W >>> (5*G-3*v)) &&&
      ((U >>> (4*v)) ||| (2^((G+2-c)/3)-1)) &&& (V >>> (6*G-4*v))) % 2^I) >>> lo
    let check := fun j : ℕ =>
      let k := 3*(j+lo)+c
      let p := 13*G-1+3*u+k
      let S := 4*p+4*k-(4*G+1)
      let n := k*(2*k-1)+8*G*p
      decide (1332329 < n →
        (4*G ≤ k → 12*G ≤ 2*k ∧
          Nat.gcd ((2*p+4*k-(8*G+1))/3) (Nat.factorial 251) = 1) →
        (7*G ≤ k → Nat.gcd ((8*p+28*k-(98*G+7))/3) (Nat.factorial 251) = 1) →
        (4*G ≤ 2*k → Nat.gcd S (Nat.factorial 251) = 1 ∨
          (S%5=0 ∧ Nat.gcd (S/5) (Nat.factorial 251) = 1) ∨
          (S%7=0 ∧ Nat.gcd (S/7) (Nat.factorial 251) = 1)) →
        (∀ i : Fin (3*L/4), let z := k%D+D*i.val
          Nat.gcd ((n-z*(2*z-1))/D) (Nat.factorial 251) < 4*L) →
        let (b,e,a,t) := cert p k
        0 < a ∧ a ≤ 2*2^e ∧ 0 < t ∧ t ≤ 2*(2^e*a) ∧
          n = 2^e*a*t + b*(2*b-1))
    Nat.rec (motive := fun _ => ℕ → Bool) (fun m => m == 0)
      (fun _ tail m => if m = 0 then true else check m.log2 && tail (m % 2^m.log2))
      32 mask = true) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1) := by
  have hh : 64 ≤ G ∧ G%2=0 := by clear * - small; rcases small with h|h|h <;> omega
  clear small
  let u := (r+1-16*G)/4
  let i := k/3
  have ru : 16*G-1+4*u = r := by clear * - hh er lr u; dsimp [u]; omega
  have ki : 3*i+c = k := by clear * - i res ec; dsimp [i]; omega
  clear_value i u
  have cc : c<3 := by clear * - ec; omega
  have ep : 13*G-1+3*u+k = p := by clear * - hh ru er; omega
  have ub : u < 9*G := by clear * - hh ep up kh; omega
  have iI : i < I := by clear * - eI ki kh; omega
  let g := u%6
  let v := u/6
  have gl : g<6 := by dsimp [g]; omega
  have vl : v<3*G/2 := by clear * - hh v ub; dsimp [v]; omega
  have ug : 6*v+g = u := by dsimp [v,g]; omega
  clear_value v g
  let lo := max ((3*G+4-3*u-c)/3) ((u+2-G-c)/3)
  have il : lo ≤ i := by clear * - lo up lp ep hh ki; dsimp [lo]; omega
  have eP : 13*G-1+3*g+c+3*(6*v+i) = p := by clear * - ep ki ug; omega
  have eQ : 72*G-1-2*c+6*g-6*(9*G-6*v+i) = q := by
    clear * - hh cc ki ug ep eq vl; omega
  have eW : 136*G-1-8*c+12*g-24*(5*G-3*v+i) = 4*p+3-(12*k+36*G) := by
    clear * - hh cc ki ug ep vl; omega
  have eU : 34*G-3+4*c+8*g+12*(4*v+i) = (8*p+4*k-(2*G+1))/3 := by
    clear * - hh ki ug ep; omega
  have eV : 90*G-1-4*c+8*g-12*(6*G-4*v+i) = (8*p+5-(20*k+50*G))/3 := by
    clear * - hh cc ki ug ep vl; omega
  have P := maskbit (f := fun a => 13*G-1+3*g+c+3*a)
    (show 6*v+i < 9*G+I by clear * - vl iI; omega)
    (by rw [eP]; exact pass hp (by clear * - hh lp; omega))
  have Q := maskbit (f := fun a => 72*G-1-2*c+6*g-6*a)
    (show 9*G-6*v+i < 9*G+I by clear * - vl iI; omega)
    (by rw [eQ]; exact pass hq (by clear * - hh lq; omega))
  have W := maskbit (f := fun a => max 1 (136*G-1-8*c+12*g-24*a))
    (show 5*G-3*v+i < 5*G+I by clear * - vl iI; omega)
    (by
      rw [eW]
      by_cases e : 12*k+36*G < 4*p+3
      · obtain ⟨w,pw,lw,ew⟩ := hw e
        rw [show max 1 (4*p+3-(12*k+36*G)) = w by clear * - ew lw; omega]
        exact pass pw (by clear * - hh lw; omega)
      · rw [show max 1 (4*p+3-(12*k+36*G)) = 1 by clear * - e; omega]
        exact Nat.gcd_one_left (Nat.factorial 251))
  have U := fun (hl : G≤k) => maskbit (f := fun a => 34*G-3+4*c+8*g+12*a)
    (show 4*v+i < 6*G+I by clear * - vl iI; omega)
    (by
      rw [eU]
      obtain ⟨a,ea,pa,la⟩ := h₁ hl
      rw [show (8*p+4*k-(2*G+1))/3 = a by clear * - ea; omega]
      exact pass pa (by clear * - hh la; omega))
  have V := maskbit (f := fun a => max 1 (90*G-1-4*c+8*g-12*a))
    (show 6*G-4*v+i < 6*G+I by clear * - vl iI; omega)
    (by
      rw [eV]
      by_cases e : 20*k+50*G < 8*p+5
      · obtain ⟨a,ea,pa,la⟩ := h₂ e
        rw [show max 1 ((8*p+5-(20*k+50*G))/3) = a by clear * - ea la hh; omega]
        exact pass pa (by clear * - hh la; omega)
      · rw [show max 1 ((8*p+5-(20*k+50*G))/3) = 1 by clear * - e; omega]
        exact Nat.gcd_one_left (Nat.factorial 251))
  have row := checked ⟨g,gl⟩ v vl
  dsimp only at row
  rw [ug,ru] at row
  have ok := every_bit (n := 32) (j := i-lo) (check := fun j : ℕ =>
      let k := 3*(j+lo)+c
      let p := 13*G-1+3*u+k
      let S := 4*p+4*k-(4*G+1)
      let n := k*(2*k-1)+8*G*p
      decide (1332329 < n →
        (4*G ≤ k → 12*G ≤ 2*k ∧
          Nat.gcd ((2*p+4*k-(8*G+1))/3) (Nat.factorial 251) = 1) →
        (7*G ≤ k → Nat.gcd ((8*p+28*k-(98*G+7))/3) (Nat.factorial 251) = 1) →
        (4*G ≤ 2*k → Nat.gcd S (Nat.factorial 251) = 1 ∨
          (S%5=0 ∧ Nat.gcd (S/5) (Nat.factorial 251) = 1) ∨
          (S%7=0 ∧ Nat.gcd (S/7) (Nat.factorial 251) = 1)) →
        (∀ i : Fin (3*L/4), let z := k%D+D*i.val
          Nat.gcd ((n-z*(2*z-1))/D) (Nat.factorial 251) < 4*L) →
        let (b,e,a,t) := cert p k
        0 < a ∧ a ≤ 2*2^e ∧ 0 < t ∧ t ≤ 2*(2^e*a) ∧
          n = 2^e*a*t + b*(2*b-1)))
      (row (pass hr (by clear * - lr hh; omega))) (by
    rw [Nat.testBit_shiftRight, Nat.add_sub_of_le il]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, P, Q, W, V, decide_eq_true iI, Bool.true_and, Bool.and_true]
    by_cases hl : G ≤ k
    · simp [U hl]
    · simp [show i < (G+2-c)/3 by clear * - hl ki; omega])
  dsimp only at ok
  rw [Nat.sub_add_cancel il,ki,ep] at ok
  have check := of_decide_eq_true ok
  have red : ∀ j : Fin (3*L/4), let z := k%D+D*j.val
      Nat.gcd ((k*(2*k-1)+8*G*p-z*(2*z-1))/D) (Nat.factorial 251) < 4*L := by
    obtain ⟨d,dd⟩ := hd
    have dp : 0 < D := by rw [dd]; positivity
    obtain ⟨c,T,_,f⟩ := fam
    intro j
    obtain ⟨rel,pt,cp,bc,_,large,_⟩ := f j
    dsimp only at rel ⊢
    have ht := pass pt (by clear * - large hh; omega)
    rw [rel, Nat.add_sub_cancel_left, Nat.mul_assoc D, Nat.mul_div_cancel_left _ dp,
      ht.gcd_mul_right_cancel]
    exact lt_of_le_of_lt (Nat.gcd_le_left _ cp) bc

  have hcert := check bottom (by
    intro l
    obtain ⟨⟨s,ps,es,ls⟩,hs⟩ := reg l
    rw [show (2*p+4*k-(8*G+1))/3 = s by clear * - es; omega]
    exact ⟨hs, pass ps (by clear * - ls hh; omega)⟩) (by
    intro l
    obtain ⟨a,ea,pa,la⟩ := h₃ l
    rw [show (8*p+28*k-(98*G+7))/3 = a by clear * - ea; omega]
    exact pass pa (by clear * - la hh; omega)) (by
    intro l
    obtain ⟨d,s,ps,ls,es,hd⟩ := hs l
    rcases hd with rfl|rfl|rfl
    · left
      rw [show 4*p+4*k-(4*G+1) = s by clear * - es; omega]
      exact pass ps (by clear * - ls hh; omega)
    · right; left
      rw [show 4*p+4*k-(4*G+1) = 5*s by clear * - es; omega]
      refine ⟨by clear * - s; omega, ?_⟩
      rw [show 5*s/5=s by clear * - s; omega]
      exact pass ps (by clear * - ls hh; omega)
    · right; right
      rw [show 4*p+4*k-(4*G+1) = 7*s by clear * - es; omega]
      refine ⟨by clear * - s; omega, ?_⟩
      rw [show 7*s/7=s by clear * - s; omega]
      exact pass ps (by clear * - ls hh; omega)) red
  obtain ⟨z,e,a,t,hz⟩ : ∃ z e a t, cert p k = (z,e,a,t) := by
    obtain ⟨z,e,a,t⟩ := cert p k
    exact ⟨z,e,a,t,rfl⟩
  rw [hz] at hcert
  try dsimp only at hcert
  obtain ⟨ha,hA,ht,hT,he⟩ := hcert
  refine ⟨2^e*a*t, z, ⟨by positivity, ?_⟩, he⟩
  intro m hm
  exact extend_cover ht hT (extend_cover ha hA (binary_cover e)) m (by clear * - hm; omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem small {G k p q r D L : ℕ}
    (small : G=64 ∨ G=128 ∨ G=256)
    (kh : k < 8*G) (hp : p.Prime) (lp : 16*G < p) (up : p ≤ 4*k+16*G-1)
    (hq : q.Prime) (lq : 8*G < q) (eq : q+4*k+8*G=2*p+1)
    (hr : r.Prime) (er : 3*r+4*k+4*G=4*p+1)
    (res : k%3=(4*G+1)%3)
    (hw : 12*k+36*G < 4*p+3 → ∃ w : ℕ, w.Prime ∧ 4*G<w ∧ w+12*k+36*G=4*p+3)
    (hs : 4*G ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ 4*G*d<s ∧ d*s+4*G+1=4*p+4*k ∧
      (d=1 ∨ d=5 ∨ d=7))
    (hd : ∃ e : ℕ, D=2^e) (hl : ∃ e : ℕ, L=2^e)
    (size : 4*G=D*L) (dl : 8*L^2 ≤ D) (du : D ≤ 32*L^2)
    (fam : let n := k*(2*k-1)+8*G*p
      ∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
        ∀ i, let b := k%D+D*i.val
             n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
               2*D*c i<P i ∧ 12*G<P i ∧
               (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1))
    (bottom : 1332329 < k*(2*k-1)+8*G*p)
    (lr : 16*G-3<r)
    (reg : 4*G≤k → (∃ s : ℕ, s.Prime ∧ 3*s+8*G+1=2*p+4*k ∧ 32*G-3<s) ∧ 12*G≤2*k)
    (h₁ : G ≤ k → ∃ a : ℕ, 3*a+2*G+1=8*p+4*k ∧ a.Prime ∧ 8*G-3<a)
    (h₂ : 20*k+50*G<8*p+5 → ∃ a : ℕ, 3*a+20*k+50*G=8*p+5 ∧ a.Prime ∧ 8*G-3<a)
    (h₃ : 7*G≤k → ∃ a : ℕ, 3*a+98*G+7=8*p+28*k ∧ a.Prime ∧ 8*G-3<a) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1) := by
  -- Each row (p,k,b,e,a,t) gives a practical number 2^e*a*t. The rows
  -- are grouped by k modulo 16. Missing entries fail the positivity test.
  refine sweep small kh hp lp up hq lq eq hr er res hw hs hd fam bottom lr reg h₁ h₂ h₃
    (fun p k =>
      let rows : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :=
      [[(2377,432,16,5,41,2139), (4561,864,416,6,97,937), (4253,704,64,7,129,587),
      (4337,656,16,7,69,1103), (4259,560,176,7,53,1369), (4787,656,16,7,21,3967),
      (5021,752,112,7,141,631), (5051,656,16,7,179,489), (9587,1952,96,6,107,3977)],
     [(2251,129,33,5,37,1973), (2521,369,49,6,111,401), (4337,977,17,6,47,3587),
      (4481,833,193,7,177,463), (6029,2033,49,6,121,2661), (5639,1553,145,7,39,3271),
      (4649,353,545,6,127,1129), (6353,1985,65,7,37,4409), (4943,305,433,7,123,631),
      (5693,929,97,6,67,3117), (5273,449,1,6,123,1423), (5981,641,1,7,101,1011),
      (7703,1745,337,7,201,841)],
     [(2677,210,626,5,43,1487), (3079,354,66,5,61,1739), (4547,866,34,6,57,2963),
      (4523,770,130,7,111,733), (5417,1634,34,6,83,3093), (4283,338,530,6,79,1669),
      (4229,50,114,6,127,1063), (4649,290,162,7,79,953), (5483,818,370,6,43,4467),
      (5303,434,50,7,47,1867), (7643,2018,354,7,29,6343)],
     [(2389,147,83,6,101,383), (2671,339,19,6,43,1077), (2551,195,3,6,97,433),
      (4111,819,147,5,59,2917), (4729,1011,1715,6,41,383), (4373,419,483,6,47,2939),
      (5147,899,3,7,73,1301), (5237,851,403,6,101,1833), (6029,563,115,6,109,1857),
      (7019,755,115,7,159,761), (8867,1811,83,6,89,4337)],
     [(2767,372,52,6,111,437), (2683,180,20,5,59,1489), (4799,980,276,6,83,2183),
      (4133,308,436,7,87,743), (4919,740,356,7,53,1609), (4283,68,4,6,87,1577),
      (6101,932,36,7,89,1249), (6113,740,676,6,87,2281), (7043,1604,196,7,193,789),
      (6653,884,52,6,107,2217), (9029,1556,212,6,79,4597)],
     [(2137,357,37,6,71,537), (2341,453,5,6,23,1907), (2521,165,293,7,13,1481),
      (3691,885,181,6,107,771), (3229,357,37,6,43,1293), (4493,485,293,6,79,1879),
      (4451,437,53,7,29,2557), (4643,629,53,6,41,3923), (5639,1013,117,7,107,991),
      (5147,341,469,7,51,1583), (6143,965,5,6,113,1997), (5987,629,181,6,121,1677),
      (6569,725,85,7,97,1167), (7583,1013,53,6,47,5843), (7823,965,69,7,47,2971)],
     [(2221,294,70,5,53,1437), (2137,102,166,6,39,863), (2179,54,86,5,37,1877),
      (2767,246,54,6,23,2003), (3361,438,22,5,61,1959), (4253,902,6,7,23,3511),
      (4139,710,70,7,33,2243), (4493,758,374,7,29,2713), (4259,326,454,7,193,345),
      (5639,1670,262,7,249,533), (4283,278,214,6,89,1551), (5591,566,502,6,87,2081)],
     [(1997,503,183,6,79,289), (4243,903,39,5,59,3163), (4519,999,423,6,53,1847),
      (4937,1607,7,6,79,3021), (4583,503,119,7,251,307), (4493,359,39,6,71,2081),
      (4889,263,135,7,31,2549), (7583,1559,151,7,93,1709), (8837,1799,135,7,137,1399),
      (8999,1943,535,7,109,1821), (9059,1751,87,7,191,1009), (10163,1703,295,7,93,2221)],
     [(2503,360,40,6,53,831), (4493,920,24,7,43,1979), (4217,536,88,6,83,1731),
      (4751,968,72,7,47,1927), (4157,152,280,7,237,277), (4127,104,168,6,67,1963),
      (5039,968,264,6,127,1483), (6047,1832,168,7,59,2521), (5009,536,24,9,5,4231),
      (6689,728,280,6,59,3867)],
     [(2131,105,169,6,53,633), (2281,105,169,6,69,521), (4337,809,41,8,13,3061),
      (4217,569,953,7,41,1423), (5039,953,57,7,197,481), (5981,1577,105,6,121,2221),
      (4637,137,9,7,211,353), (5417,761,121,7,21,4547), (6761,1577,553,10,3,5927),
      (7823,2009,89,7,239,787), (7109,761,889,7,199,555)],
     [(2089,282,90,6,101,353), (2137,330,10,6,67,561), (2251,90,26,6,67,541),
      (2377,90,26,6,83,461), (3559,426,746,6,31,1459), (4217,842,266,6,61,2539),
      (4373,410,26,7,181,401), (5711,1706,106,6,93,2939), (5021,986,26,6,67,2851),
      (4817,746,106,7,141,607), (4481,122,186,6,67,2131), (5171,506,186,6,43,4009),
      (6563,1610,202,7,109,1329), (5711,506,58,6,109,1749), (8447,1994,586,7,141,1361)],
     [(2411,443,27,5,43,1181), (2143,363,11,5,41,1873), (2287,507,59,6,47,947),
      (2371,219,59,5,59,1333), (2707,267,203,6,19,2329), (4027,507,59,6,71,1019),
      (4519,939,555,7,229,197), (4337,491,299,6,101,1421), (4919,923,1115,6,47,3089),
      (4889,875,107,8,11,4091), (4583,443,59,7,23,3319), (4523,155,219,6,109,1321),
      (4943,539,155,7,83,1003), (5807,587,395,6,47,4079), (6449,923,283,7,107,1077)],
     [(2617,492,172,6,111,437), (2287,156,124,5,47,1569), (2659,156,604,6,33,967),
      (3217,300,396,5,43,2297), (3343,348,124,5,51,2227), (5231,1772,172,6,87,3041),
      (4337,764,124,7,21,3727), (4271,668,220,6,39,3823), (4703,1004,44,6,109,1669),
      (4691,956,316,7,51,1721), (4721,956,188,8,13,3433), (4259,476,156,6,59,2417),
      (4751,908,12,7,103,863), (4523,668,28,7,193,411), (4817,812,108,6,41,4253),
      (4463,284,860,6,31,3943), (5003,620,44,6,49,3511), (4583,188,892,6,53,2319),
      (5351,956,124,6,93,2143), (6491,1676,12,7,97,1523), (5897,956,60,7,151,719),
      (5669,716,12,6,43,4591), (6899,956,124,6,53,4695), (7727,1676,12,7,191,877),
      (8171,1772,812,6,61,5557)],
     [(2179,477,157,6,93,443), (2689,909,205,6,71,951), (2287,381,445,6,57,613),
      (2887,861,29,6,103,673), (2221,189,125,6,43,841), (2659,429,77,5,47,2047),
      (3049,477,157,6,57,967), (3499,429,45,7,11,2803), (4973,1613,13,6,127,1893),
      (4217,749,301,6,93,1609), (4229,701,61,7,69,1091), (4523,749,301,6,57,2797),
      (4787,989,157,6,71,2577), (4217,221,29,6,47,2903), (4457,461,13,6,89,1677),
      (4337,221,541,6,69,1901), (5927,461,13,6,59,3327), (6047,509,125,7,193,521),
      (6323,605,477,7,191,541), (6659,701,317,7,127,887)],
     [(2053,318,254,6,19,1789), (2053,270,206,6,73,463), (2851,414,94,6,61,831),
      (3511,990,30,6,53,1637), (2857,222,62,5,41,2299), (4211,638,62,6,97,1519),
      (5333,974,654,6,53,3527), (6329,1838,494,6,103,2917), (4817,206,334,7,219,347),
      (7043,2030,110,7,83,2131), (5903,878,750,7,41,2383), (6833,1550,334,6,89,3261),
      (6857,782,142,7,93,1279), (6977,782,654,7,67,1709)],
     [(2521,495,175,6,61,771), (2287,255,31,5,39,1979), (4831,783,719,6,59,1361),
      (4217,767,383,7,31,2399), (5297,1679,15,7,89,1447), (4253,239,111,7,161,427),
      (4283,239,111,7,37,1871), (4337,287,159,7,67,1049), (5189,671,159,9,5,4483),
      (5591,767,191,6,49,4003), (5849,575,191,7,31,3167)]]
      let group := (rows[k%16]?).getD []
      ((group.find? (fun row => row.1 == p && row.2.1 == k)).getD (0,0,0,0,0,0)).2.2)
    _ _ rfl rfl ?_
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨l,rfl⟩ := hl
  rw [← pow_mul,show 8=(2:ℕ)^3 by decide,← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at dl
  rw [← pow_mul,show 32=(2:ℕ)^5 by decide,← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at du
  rw [← pow_add] at size
  clear * - small dl du size
  rcases small with rfl|rfl|rfl
  all_goals
    have E := Nat.pow_right_injective (a:=2) (by decide)
    first | have X : d+l = 8 := E (by exact size.symm)
          | have X : d+l = 9 := E (by exact size.symm)
          | have X : d+l = 10 := E (by exact size.symm)
    have el : l = (d+l-3)/3 := by omega
    rw [X] at el
    have ed : d = (d+l) - l := by omega
    rw [X] at ed
    rw [ed, el]
    intro sieve g
    unfold sieve
    fin_cases g <;> apply all_i <;> decide +kernel

end VFinite


theorem four_classes {n : ℕ} (pos : 0<n)
    (res : n%15=0 ∨ n%15=1 ∨ n%15=6 ∨ n%15=10) :
    (∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) ↔ n≠15 := by
  constructor
  · rintro w rfl
    exact fifteen_bad w
  intro ne
  by_cases small : n ≤ 512
  · exact VSmall.tiny pos small ne res
  have sq3 : IsSquare (8*(n : ZMod 3)+1) := by
    rw [←show ((n%3:ℕ) : ZMod 3) = n from (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq n 3)]
    rcases show n%3=0 ∨ n%3=1 by omega with a|a
    · rw [a]; exact ⟨1,by decide⟩
    · rw [a]; exact ⟨0,by decide⟩
  have h5 : IsSquare (8*(n : ZMod 5)+1) ∧ 8*(n : ZMod 5)+1≠0 := by
    rw [←show ((n%5:ℕ) : ZMod 5) = n from (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq n 5)]
    rcases show n%5=0 ∨ n%5=1 by omega with a|a
    · rw [a];exact ⟨⟨1,by decide⟩,by decide⟩
    · rw [a];exact ⟨⟨2,by decide⟩,by decide⟩
  obtain ⟨D,hd,ld,hi,choice⟩ := first_cover n
  by_cases h : 512*D^2 ≤ n
  · exact twenty hd ld h hi h5.1 h5.2
  rcases choice with rfl|lo
  · norm_num at h;omega
  have two : 2 ≤ D := by
    by_contra! lt
    have : D=1 := by omega
    rw [this] at h
    norm_num at h;omega
  have u : n+345*D ≤ 720*D^2 := by nlinarith
  exact VSmall.overlap hd two lo u sq3 h5.1 h5.2


/-- Complete classification on seven residue classes, without a size threshold. -/
theorem seven_classes {n : ℕ} (pos : 0<n)
    (res : n%15=0 ∨ n%15=1 ∨ n%15=3 ∨ n%15=6 ∨ n%15=9 ∨ n%15=10 ∨ n%15=12) :
    (∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) ↔ n≠15 := by
  by_cases h : 3 ∣ n
  · exact ⟨fun w eq => fifteen_bad (eq ▸ w), VThree.mult_three pos h⟩
  exact four_classes pos (by omega)



set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a373443_R2_H1_R1.H2 := by
  intro h₁ h₂ h k p q r D L he hh kh pp lp up pq lq uq mq eq pr lr er res hw hs hd hl size loL dl du
  obtain ⟨G,hg,eg⟩ := divide_binary he 2 (by omega)
  change h=4*G at eg
  subst eg
  simp only [show 2*(4*G)=8*G by omega, show 4*(4*G)=16*G by omega,
    show 9*(4*G)=36*G by omega, show 3*(4*G)=12*G by omega] at *
  intro bottom fam
  let n := k*(2*k-1)+8*G*p
  by_contra fail
  have gl : 64 ≤ G := by
    have : 50 ≤ G := by clear * - hh; omega
    obtain ⟨i,ei⟩ := hg
    have g : 6 ≤ i := by
      clear * - this ei
      by_contra! l
      have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 5 by omega)
      omega
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) g
    rw [ei]; exact a
  obtain ⟨rl,pl,reg⟩ := UFive.region hg gl kh up pr er fail
  obtain ⟨a,b,c,_⟩ := VShift.shifts G k p r hg gl kh up lp er pr (by omega) res fail
  have bound : 512 ≤ G := by
    by_contra! less
    obtain ⟨i,ei⟩ := hg
    have il : 6 ≤ i := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by rw [←ei]; exact gl)
    have iu : i<9 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by rw [←ei]; exact less)
    have small : G=64 ∨ G=128 ∨ G=256 := by
      clear * - ei il iu
      interval_cases i <;> norm_num at ei <;> omega
    exact fail (VFinite.small small kh pp lp up pq lq eq pr er res hw hs
      hd hl size dl du fam bottom rl reg a b c)
  have en : n=k*(2*k-1)+8*G*p := rfl
  obtain ⟨m3,v3,sq3⟩ := triple hg gl pr (by omega) er res en
  have m5 : n%5=2 ∨ n%5=3 ∨ n%5=4 := by
    by_contra bad
    have sq5 : IsSquare (8*(n : ZMod 5)+1) ∧ 8*(n : ZMod 5)+1≠0 := by
      rw [←show ((n%5:ℕ) : ZMod 5) = n from (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq n 5)]
      rcases show n%5=0 ∨ n%5=1 by clear * - bad; omega with z|z
      · rw [z];exact ⟨⟨1,by decide⟩,by decide⟩
      · rw [z];exact ⟨⟨2,by decide⟩,by decide⟩
    exact fail (three_five (by change 524288 ≤ n; clear * - bottom; exact le_trans (by decide : 524288 ≤ 1332329) bottom.le) sq3 sq5.1 sq5.2)
  have m7 : 2147483648 ≤ n → IsSquare (8*(n : ZMod 7)+1) → 8*(n : ZMod 7)+1=0 := by
    intro hn sq
    by_contra nz
    exact fail (three_seven hn sq3 sq nz)

  have uq' : q≤56*G-5 := by rw [show 56*G=14*(4*G) by ring]; exact uq
  apply fail
  rcases lt_or_ge k (4*G) with l|l
  · have low : 128*G^2<n := by
      have h := Nat.mul_lt_mul_of_pos_left lp (show 0<8*G by clear * - gl; omega)
      linarith only [h,en,Nat.zero_le (k*(2*k-1))]
    have high : n<288*G^2 := by
      have h := Nat.mul_le_mul_left (8*G) (show p ≤ 32*G by clear * - up l gl; omega)
      linarith only [h,en,hex_poly k,Nat.pow_lt_pow_left l (by decide : (2:ℕ) ≠ 0),Nat.zero_le k]
    exact h₁ G k p q r D L hg bound l pp lp pl up pq lq uq' mq eq pr rl er res hw hs
      hd hl size loL dl du low high fam m3 v3 m5 m7 a b
  · obtain ⟨⟨s,ps,es,ls⟩,kl⟩ := reg l
    have low : 390*G^2≤n := by
      have h := Nat.mul_le_mul_left (4*G) (show 104*G ≤ 2*p+4*k+5 by clear * - es ls gl; omega)
      have w : 12*G*k ≤ k^2+36*G^2 := by nlinarith only [sq_nonneg ((k:ℤ)-6*G)]
      linarith only [h,en,hex_poly k,w,Nat.mul_le_mul_left G kl,kh,Nat.mul_le_mul_left G gl,gl]
    have high : n ≤ 512*G^2 := by
      have h := Nat.mul_le_mul_left (8*G) (show p ≤ 48*G by clear * - up kh gl; omega)
      linarith only [h,en,hex_poly k,Nat.pow_le_pow_left kh.le 2,Nat.zero_le k]
    exact h₂ G k p q r D L hg bound (by clear * - kl; omega) kh pp lp pl up pq lq uq' mq eq pr rl er res hw hs
      hd hl size loL dl du low high fam m3 v3 m5 m7 ⟨s,ps,es,ls⟩ (a (by clear * - kl; omega)) (b (by clear * - kh es ls gl; omega)) c

end OMA.R_oeis_a373443_R2_H1_R1_H2_R1
