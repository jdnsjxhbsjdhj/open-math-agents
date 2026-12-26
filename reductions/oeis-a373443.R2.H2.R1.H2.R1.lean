import OMAReductions.R_oeis_a373443_R2_H2_R1

-- Reduction oeis-a373443.R2.H2.R1.H2.R1 of step oeis-a373443.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Practical plus hexagonal numbers on the factor-three branch

Source: https://oeis.org/A373443
Somu and Tran's conjecture as stated by darealpandaboi. This builds on
#362135 and #364121. See also ddanila's discriminant tests, Ali Romman's
divisor argument and ordinarybob's small-scale checks in note 3139996.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons

Put H(x) = x(2x−1). The quotient at k−8G has a factor of three.
At k−20G and k+4G this forces a multiple of 12G. In the absence of
a representation both resulting quotients must be prime.

For a prime r, a square root of 8n+1 modulo r supplies a residue of x
for which r divides n−H(x). On the progression starting at k−20G we
already have a divisor 6G. Stepping by 6G for r=7 or 3G for r=13
covers all but one residue, and each hit gives a practical remainder.
At r=17 we combine the progression from k−23G with three other indices.
The only possible square is zero, with the root at the missing residue.
For 7 and 13 the two exceptional ranges of k are disjoint.

The variable-modulus argument goes beyond any fixed list of primes.
For every fixed prime ℓ > 3 there is a cutoff depending only on ℓ.
Above it, 8n+1 cannot be a nonzero square modulo ℓ. Indeed such a root
lifts to each power M of ℓ. For a suitable power of two D we combine
the roots modulo M, 3 and D, obtaining j below 3DM. The divisors
of 3D cover all sums below 8D−3. Extending first by M and then by
(n−H(j))/(3DM) proves practicality.

To arrange these sizes, pigeonhole the leading binary digits of powers
of ℓ. For L = 39 and 43 we can put 3 times some ℓ^a strictly between
L and L+1 times 2^b. The cutoff is the least N allowing both choices
with 16 times 2^b times ℓ^a at most N. Split at n = 3900G² and take
D = G/2^b. The two intervals cover the full range 3200G² to 4608G².

The residual cases have different discriminants modulo five. On the
zero branch, k ≥ 28G and three more primes are forced at k−14G,
k−4G and k+G. A kernel-checked finite search covers the binary scales
from 64 to 512. Both residual prime patterns remain open for G ≥ 1024.
-/

namespace OMA.R_oeis_a373443_R2_H2_R1_H2_R1
open OMA.S_oeis_a373443

-- The quotient at k−24G is prime.
def H1 : Prop :=
  ∀ (G k p q r s t w : ℕ), (∃ e : ℕ, G = 2^e) → 1024 ≤ G →
    24*G < k → k < 32*G → p.Prime → 64*G < p → 2*p < 4*k+32*G-1 →
    q.Prime → q+32*G+1=2*p+4*k →
    r.Prime → r+4*k+16*G=4*p+1 →
    w.Prime → w+12*k+72*G=8*p+3 →
    s+16*G+1=4*p+4*k → t+144*G+3=4*p+12*k →
    ((∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime)) →
    (60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime) →
    (∃ b : ℕ, b.Prime ∧ s=3*b ∧ 64*G-3 < b) →
    (26*G ≤ k → ∃ y : ℕ, y+72*G+3=8*p+12*k ∧ y.Prime) →
    (∃ u : ℕ, 3*u+4*k+8*G=8*p+1 ∧ u.Prime) →
    (∃ v : ℕ, 3*v+200*G+5=8*p+20*k ∧ v.Prime) →
    (let n := k*(2*k-1)+32*G*p
     (n%3=1 ∧ n%9 ≠ 1) ∧
     (∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
       M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
       ¬ IsSquare (8*(n : ZMod M)+1)) ∧
     (∀ ℓ : ℕ, ℓ.Prime → 3 < ℓ → 8*(n : ZMod ℓ)+1 ≠ 0 →
       IsSquare (8*(n : ZMod ℓ)+1) → G < sInf {N : ℕ | ∀ L : ℕ, L=39 ∨ L=43 →
        ∃ a b : ℕ, L*2^b < 3*ℓ^a ∧ 3*ℓ^a < (L+1)*2^b ∧ 16*2^b*ℓ^a ≤ N}) ∧
     (IsSquare (8*(n : ZMod 7)+1) →
       8*(n : ZMod 7)+1=0 ∧ k < 26*G ∧ 4*(k : ZMod 7)=104*G+1) ∧
     (IsSquare (8*(n : ZMod 13)+1) →
       8*(n : ZMod 13)+1=0 ∧ 31*G < k ∧ 4*(k : ZMod 13)=92*G+1) ∧
     (IsSquare (8*(n : ZMod 17)+1) →
       8*(n : ZMod 17)+1=0 ∧ 4*(k : ZMod 17)=4*G+1)) →
    t.Prime →
    (let n := k*(2*k-1)+32*G*p
     (8*n+1)%5=2 ∨ (8*n+1)%5=3) →
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)

-- The quotient at k−24G is five times a prime.
def H2 : Prop :=
  ∀ (G k p q r s t w : ℕ), (∃ e : ℕ, G = 2^e) → 1024 ≤ G →
    24*G < k → k < 32*G → p.Prime → 64*G < p → 2*p < 4*k+32*G-1 →
    q.Prime → q+32*G+1=2*p+4*k →
    r.Prime → r+4*k+16*G=4*p+1 →
    w.Prime → w+12*k+72*G=8*p+3 →
    s+16*G+1=4*p+4*k → t+144*G+3=4*p+12*k →
    ((∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime)) →
    (60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime) →
    (∃ b : ℕ, b.Prime ∧ s=3*b ∧ 64*G-3 < b) →
    (26*G ≤ k → ∃ y : ℕ, y+72*G+3=8*p+12*k ∧ y.Prime) →
    (∃ u : ℕ, 3*u+4*k+8*G=8*p+1 ∧ u.Prime) →
    (∃ v : ℕ, 3*v+200*G+5=8*p+20*k ∧ v.Prime) →
    (let n := k*(2*k-1)+32*G*p
     (n%3=1 ∧ n%9 ≠ 1) ∧
     (∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
       M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
       ¬ IsSquare (8*(n : ZMod M)+1)) ∧
     (∀ ℓ : ℕ, ℓ.Prime → 3 < ℓ → 8*(n : ZMod ℓ)+1 ≠ 0 →
       IsSquare (8*(n : ZMod ℓ)+1) → G < sInf {N : ℕ | ∀ L : ℕ, L=39 ∨ L=43 →
        ∃ a b : ℕ, L*2^b < 3*ℓ^a ∧ 3*ℓ^a < (L+1)*2^b ∧ 16*2^b*ℓ^a ≤ N}) ∧
     (IsSquare (8*(n : ZMod 7)+1) →
       8*(n : ZMod 7)+1=0 ∧ k < 26*G ∧ 4*(k : ZMod 7)=104*G+1) ∧
     (IsSquare (8*(n : ZMod 13)+1) →
       8*(n : ZMod 13)+1=0 ∧ 31*G < k ∧ 4*(k : ZMod 13)=92*G+1) ∧
     (IsSquare (8*(n : ZMod 17)+1) →
       8*(n : ZMod 17)+1=0 ∧ 4*(k : ZMod 17)=4*G+1)) →
    (∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c) → 28*G ≤ k →
    (let n := k*(2*k-1)+32*G*p
     (8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0) →
    (∃ u : ℕ, 15*u+196*G+7=16*p+28*k ∧ u.Prime) →
    (∃ v : ℕ, 5*v+8*G+1=8*p+4*k ∧ v.Prime) →
    (∃ z : ℕ, 15*z+4*k+2*G=32*p+1 ∧ z.Prime) →
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)

namespace HexSieve

open Finset OMA.R_oeis_a373443_R2 OMA.R_oeis_a373443_R2_H2_R1.Shift

/-- Use the multiplier 21 at twice the binary scale. -/
theorem practical_42 {G e m : ℕ} (hg : G = 2^e) (h : 64 ≤ G)
    (hd : 42*G ∣ m) (hp : 0 < m) (hb : m ≤ 4608*G^2) : IsPractical m := by
  obtain ⟨b, rfl⟩ := hd
  have bound : 42*b ≤ 4608*G := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < G by omega)
    convert hb using 1 <;> ring
  rw [show 42*G*b = (2*G)*(21*b) by ring]
  apply mult21 ⟨e+1, by rw [hg, pow_succ']⟩ (by omega)
  · exact Nat.pos_of_mul_pos_left hp
  · omega

/-- As in Shift.cover21, use disjoint divisor groups. Scaling the second
group by 13 gives all sums through 14 times the range for the first. -/
lemma cover39 {G e : ℕ} (hg : G = 2^e) (h : 64 ≤ G)
    (j : ℕ) (hj : j ≤ 112*G-56) :
    ∃ u ⊆ (39*G).divisors, ∑ d ∈ u, d = j := by
  have cov (i : ℕ) (hi : i ≤ 8*G-4) :
      ∃ r ⊆ (G*3).divisors, ∑ d ∈ r, d = i :=
    prime_cover ⟨e,hg⟩ Nat.prime_three (by decide) (by omega) i (by omega)
  let a := min (j/13) (8*G-4)
  have lo : 13*a ≤ j := by unfold a; omega
  obtain ⟨r,hr,er⟩ := cov (j-13*a) (by unfold a; omega)
  obtain ⟨s,hs,es⟩ := cov a (min_le_right _ _)
  have dis : Disjoint r (s.image (fun x => 13*x)) := by
    rw [disjoint_left]
    intro x hx hmem
    obtain ⟨y,_,rfl⟩ := mem_image.mp hmem
    have div : 13 ∣ G*3 :=
      (Nat.dvd_mul_right 13 y).trans (Nat.dvd_of_mem_divisors (hr hx))
    have prime : Nat.Prime 13 := by decide
    have dg : 13 ∣ G := (prime.dvd_mul.mp div).resolve_right (by decide)
    rw [hg] at dg
    exact (show ¬13 ∣ 2 by decide) (prime.dvd_of_dvd_pow dg)
  obtain ⟨u,hu,eu⟩ := join_disjoint (by omega : 0 < G*3) (by decide) hr hs dis
  rw [show G*3*13 = 39*G by ring] at hu
  exact ⟨u,hu,eu.trans (by rw [er,es,Nat.sub_add_cancel lo])⟩

theorem practical_39 {G e m : ℕ} (hg : G = 2^e) (h : 64 ≤ G)
    (hd : 39*G ∣ m) (hp : 0 < m) (hb : m ≤ 4320*G^2) : IsPractical m := by
  obtain ⟨b, rfl⟩ := hd
  have bound : 39*b ≤ 4320*G := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < G by omega)
    convert hb using 1 <;> ring
  have pos : 0 < b := Nat.pos_of_mul_pos_left hp
  refine ⟨hp, ?_⟩
  intro j hj
  have lt := Nat.mod_lt j pos
  have qlt : j / b < 39*G := (Nat.div_lt_iff_lt_mul pos).mpr hj
  obtain ⟨r,hr,er⟩ := cover39 hg h (j%b) (by omega)
  obtain ⟨s,hs,es⟩ := cover39 hg h (j/b) (by omega)
  have dis : Disjoint r (s.image (fun x => b*x)) := by
    rw [disjoint_left]
    intro x hx hmem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hmem
    have le := single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    rw [er] at le
    exact lt.not_ge ((Nat.le_mul_of_pos_right b (Nat.pos_of_mem_divisors (hs hy))).trans le)
  obtain ⟨u,hu,eu⟩ := join_disjoint (by omega : 0 < 39*G) pos hr hs dis
  exact ⟨u,hu,eu.trans (by rw [er,es]; exact Nat.mod_add_div j b)⟩

/-- A multiple of 3 in the quotient at scale 12G would make 8n+1
a square modulo 9. The residue obstruction rules this out. The least
factor in a composite quotient is therefore large enough for the
divisor-cover argument of Shift.rough, now at a nonbinary scale. -/
lemma prime_at_shift {G n j a : ℕ} (hg : ∃ e : ℕ, G = 2^e) (h : 64 ≤ G)
    (hj : 0 < j) (eq : n = 12*G*a+j*(2*j-1))
    (res : n%3=2 ∨ (n%3=1 ∧ n%9 ≠ 1)) (odd : a%2=1) (hi : a ≤ 360*G)
    (fail : ¬∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1)) : a.Prime := by
  have n3 : ¬3 ∣ a := by
    rintro ⟨t,rfl⟩
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    have sq : 8*n+1 = (4*i+3)^2 + 9*(32*G*t) := by
      rw [eq, show 2*(i+1)-1=2*i+1 by omega]
      ring
    have sq9 : (4*i+3)^2 % 9 = 0 ∨ (4*i+3)^2 % 9 = 1 ∨
        (4*i+3)^2 % 9 = 4 ∨ (4*i+3)^2 % 9 = 7 := by
      rw [Nat.pow_mod]
      have lt := Nat.mod_lt (4*i+3) (by decide : 0 < 9)
      interval_cases (4*i+3)%9 <;> decide
    omega
  have cov : ∀ m : ℕ, m < 2*(12*G) →
      ∃ s ⊆ (12*G).divisors, ∑ d ∈ s, d = m := by
    obtain ⟨e,he⟩ := hg
    have ht : 4*G=2^(e+2) := by rw [he,pow_add]; ring
    rw [show 12*G=4*G*3 by ring]
    apply extend_cover (by decide) (by omega)
    rw [ht]
    exact binary_cover _
  have bad : ¬IsPractical (12*G*a) := fun good => fail ⟨_,j,good,eq⟩
  have big : 2*(12*G) < a := by
    by_contra! small
    exact bad ⟨Nat.mul_pos (by omega) (by omega),
      fun m hm => extend_cover (by omega) small cov m (by omega)⟩
  by_contra np
  let p := a.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have sq : p^2 ≤ a := Nat.minFac_sq_le_self (by omega) np
  have small : p ≤ 2*(12*G) := by nlinarith
  obtain ⟨b,hb⟩ := Nat.minFac_dvd a
  change a = p*b at hb
  have large : 5 ≤ p := by
    have lo := pp.two_le
    by_contra! tiny
    interval_cases p <;> omega
  have bp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ (show 0 < a by omega) : 0 < p*b)
  have bound : b ≤ 2*(12*G*p) := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    rw [← hb, show p*(2*(12*G*p))=24*G*p^2 by ring]
    exact hi.trans (by nlinarith [Nat.mul_le_mul_left (24*G) (show 25 ≤ p^2 by nlinarith)])
  rw [hb,← mul_assoc] at bad
  exact bad ⟨by positivity, fun m hm =>
    extend_cover bp bound (extend_cover pp.pos small cov) m (by omega)⟩

theorem pair_shifts (G k p s : ℕ)
    (hg : ∃ e : ℕ, G=2^e) (h : 64 ≤ G) (hk : 24*G < k) (uk : k < 32*G)
    (lp : 64*G < p) (up : 2*p < 4*k+32*G-1)
    (es : s+16*G+1=4*p+4*k) (ds : 3 ∣ s)
    (res : let n := k*(2*k-1)+32*G*p
           n%3=2 ∨ (n%3=1 ∧ n%9 ≠ 1))
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)) :
    (∃ u : ℕ, 3*u+4*k+8*G=8*p+1 ∧ u.Prime) ∧
    (∃ v : ℕ, 3*v+200*G+5=8*p+20*k ∧ v.Prime) := by
  constructor
  · let u := (8*p+1-(4*k+8*G))/3
    have eu : 3*u+4*k+8*G=8*p+1 := by unfold u; omega
    refine ⟨u,eu,prime_at_shift hg h (j:=k+4*G) (by omega) ?_ res (by omega) (by omega) fail⟩
    rw [hex_add k (4*G) (by omega)]
    have e : 8*p = 3*u + (4*k+2*(4*G)-1) := by omega
    linear_combination 4*G*e
  · let v := (8*p+20*k-(200*G+5))/3
    have ev : 3*v+200*G+5=8*p+20*k := by unfold v; omega
    refine ⟨v,ev,prime_at_shift hg h (j:=k-20*G) (by omega) ?_ res (by omega) (by omega) fail⟩
    have e := hex_add (k-20*G) (20*G) (by omega)
    rw [show k-20*G+20*G=k by omega] at e
    rw [e]
    have aux : 8*p+5*(4*(k-20*G)+2*(20*G)-1)=3*v := by omega
    linear_combination 4*G*aux

theorem missing {r : ℕ} [Fact r.Prime] (a d z : ZMod r)
    (odd : (2 : ZMod r) ≠ 0) (hd : d ≠ 0)
    (h : ∀ i : ℕ, i+1 < r → (a+d*i)^2 ≠ z)
    (hz : IsSquare z) : z = 0 ∧ a = d := by
  have last (y : ZMod r) (hy : y^2 = z) : y = a-d := by
    let j := (y-a)/d
    have e : a+d*(j.val : ZMod r) = y := by
      rw [ZMod.natCast_zmod_val]
      unfold j
      field_simp
      ring
    have b : j.val < r := j.val_lt
    have lb : ¬ j.val + 1 < r := fun hi => h j.val hi (by rw [e,hy])
    have E : (j.val : ZMod r) + 1 = 0 := by
      rw [← Nat.cast_succ, show j.val.succ=r by omega, ZMod.natCast_self]
    linear_combination -e + d*E
  obtain ⟨y,hy⟩ := hz
  have h1 := last y (by rw [hy,pow_two])
  have h2 := last (-y) (by rw [hy,neg_sq,pow_two])
  have yy : y = 0 := (mul_eq_zero.mp (show 2*y = 0 by linear_combination h1 - h2)).resolve_left odd
  rw [yy] at h1 hy
  exact ⟨by rw [hy,zero_mul], sub_eq_zero.mp h1.symm⟩

lemma hex_poly (x : ℕ) : x*(2*x-1)+x=2*x^2 := by
  rcases x with _|x
  · rfl
  · have h : 2*x.succ-1=2*x+1 := by omega
    rw [h]
    ring

lemma hex_mono {x y : ℕ} (h : x ≤ y) : x*(2*x-1) ≤ y*(2*y-1) :=
  Nat.mul_le_mul h (by omega)

lemma hex_congr {x y m : ℕ} (h : x ≡ y [MOD m]) :
    x*(2*x-1) ≡ y*(2*y-1) [MOD m] := by
  apply Nat.ModEq.add_right_cancel h
  rw [hex_poly,hex_poly]
  exact (h.pow 2).mul_left 2

lemma test {r : ℕ} [Fact r.Prime] (n x D G B : ℕ)
    (odd : (2 : ZMod r) ≠ 0) (hd : (D : ZMod r) ≠ 0)
    (hpos : x*(2*x-1) < n) (hb : n ≤ x*(2*x-1)+B*G^2)
    (hcong : x*(2*x-1) ≡ n [MOD D])
    (cover : ∀ {m : ℕ}, r*D ∣ m → 0 < m → m ≤ B*G^2 → IsPractical m)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    (4*(x : ZMod r)-1)^2 ≠ 8*(n : ZMod r)+1 := by
  intro he
  have ex : ((x*(2*x-1) : ℕ) : ZMod r) + x = 2*(x : ZMod r)^2 := by
    rw [← Nat.cast_add, hex_poly]
    push_cast
    rfl
  have hy : x*(2*x-1) ≡ n [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    apply mul_left_cancel₀ (show (8 : ZMod r) ≠ 0 from by
      rw [show (8 : ZMod r) = 2^3 by norm_num]
      exact pow_ne_zero _ odd)
    linear_combination he + 8*ex
  have cp : Nat.Coprime r D := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr
    (mt (ZMod.natCast_eq_zero_iff D r).mpr hd)
  have h := cp.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hpos.le).mp hy)
    ((Nat.modEq_iff_dvd' hpos.le).mp hcong)
  exact fail ⟨_,x,cover h (by omega) (by omega), by omega⟩

lemma progression {r : ℕ} [Fact r.Prime] (n x D G B : ℕ)
    (odd : (2 : ZMod r) ≠ 0) (hd : (D : ZMod r) ≠ 0)
    (len : D*(r-2) ≤ 33*G)
    (hpos : (x+33*G)*(2*(x+33*G)-1) < n) (hb : n ≤ x*(2*x-1)+B*G^2)
    (hcong : x*(2*x-1) ≡ n [MOD D])
    (cover : ∀ {m : ℕ}, r*D ∣ m → 0 < m → m ≤ B*G^2 → IsPractical m)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (hz : IsSquare (8*(n : ZMod r)+1)) :
    8*(n : ZMod r)+1 = 0 ∧ 4*(x : ZMod r)-1 = 4*D := by
  apply missing _ _ _ odd (mul_ne_zero (by rw [show (4 : ZMod r) = 2^2 by norm_num]; exact pow_ne_zero _ odd) hd) _ hz
  intro i hi
  have he : x+D*i ≡ x [MOD D] := by
    symm
    apply (Nat.modEq_iff_dvd' (show x ≤ x+D*i by omega)).mpr
    simp
  have h := test n (x+D*i) D G B odd hd
    (lt_of_le_of_lt (hex_mono (Nat.add_le_add_left (le_trans (Nat.mul_le_mul_left D
      (show i ≤ r-2 by omega)) len) x)) hpos)
    (le_trans hb (Nat.add_le_add_right (hex_mono (by omega)) _))
    ((hex_congr he).trans hcong) cover fail
  push_cast at h
  convert h using 2
  ring

lemma hex_bounds (G k p s n x : ℕ) (hG : 64 ≤ G) (hk : 24*G < k) (uk : k < 32*G)
    (lp : 64*G < p) (up : 2*p < 4*k+32*G-1) (es : s+16*G+1=4*p+4*k) (hs : 3 ∣ s)
    (en : n = k*(2*k-1)+32*G*p) (ex : x+20*G=k) :
    (x+33*G)*(2*(x+33*G)-1) < n ∧ n ≤ x*(2*x-1)+4320*G^2 ∧
    x*(2*x-1) ≡ n [MOD 6*G] ∧ n ≤ 4608*G^2 := by
  have h1 := hex_poly k
  have h2 := hex_poly x
  have h3 := hex_poly (x+33*G)
  have e1 : 2*k^2 = 2*x^2+80*G*x+800*G^2 := by rw [←ex]; ring
  have e3 : 64*G^2 < G*p := by nlinarith [Nat.mul_lt_mul_of_pos_left lp (show 0 < G by omega)]
  have e4 : G*p ≤ 80*G^2 := by
    nlinarith [Nat.mul_le_mul_left G (show p ≤ 80*G by omega)]
  have e5 : G*x ≤ 12*G^2 := by
    nlinarith [Nat.mul_le_mul_left G (show x ≤ 12*G by omega)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h1,h3,en,ex,e1,e3,e5,hG,sq_nonneg G]
  · linarith only [h1,h2,en,ex,e1,e4,e5,hG]
  · have E : 6 ∣ 20*(4*x+40*G-1)+32*p := by omega
    obtain ⟨z,hz⟩ := E
    have eq : n=x*(2*x-1)+6*G*z := by
      rw [en, ←ex, hex_add _ _ (show 0 < 20*G by omega)]
      rw [show 4*x+2*(20*G)-1=4*x+40*G-1 by omega]
      linear_combination G*hz
    rw [eq]
    apply (Nat.modEq_iff_dvd' (show x*(2*x-1) ≤ x*(2*x-1)+6*G*z by omega)).mpr
    simp
  · have e6 : k^2 ≤ (32*G)^2 := Nat.pow_le_pow_left uk.le _
    linarith only [en,h1,e6,e4, Nat.zero_le k]

lemma extra_step {r : ℕ} [Fact r.Prime] (n x D G B : ℕ)
    (odd : (2 : ZMod r) ≠ 0) (hd : (D : ZMod r) ≠ 0)
    (hpos : (x+33*G)*(2*(x+33*G)-1) < n)
    (hcong : x*(2*x-1) ≡ n [MOD D])
    (cover : ∀ {m : ℕ}, r*D ∣ m → 0 < m → m ≤ B*G^2 → IsPractical m)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (hz : 8*(n : ZMod r)+1 = 0) (hx : 4*(x : ZMod r)-1 = 4*D) (le : D ≤ x) :
    (x-D)*(2*(x-D)-1)+B*G^2 < n := by
  by_contra! h
  have he : x-D ≡ x [MOD D] := by
    apply (Nat.modEq_iff_dvd' (show x-D ≤ x by omega)).mpr
    rw [Nat.sub_sub_self le]
  have ht := test n (x-D) D G B odd hd
    (lt_of_le_of_lt (hex_mono (by omega)) hpos) h ((hex_congr he).trans hcong) cover fail
  apply ht
  rw [Nat.cast_sub le, hz,show (4*((x : ZMod r)-D)-1) = 0 by linear_combination hx]
  norm_num

theorem sieve (G k p s n : ℕ) (hg : ∃ e : ℕ, G = 2^e) (hG : 64 ≤ G)
    (hk : 24*G < k) (uk : k < 32*G)
    (lp : 64*G < p) (up : 2*p < 4*k+32*G-1) (es : s+16*G+1=4*p+4*k) (hs : 3 ∣ s)
    (en : n = k*(2*k-1)+32*G*p)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    (IsSquare (8*(n : ZMod 7)+1) →
      8*(n : ZMod 7)+1 = 0 ∧ k < 26*G ∧ 4*(k : ZMod 7)=104*G+1) ∧
    (IsSquare (8*(n : ZMod 13)+1) →
      8*(n : ZMod 13)+1 = 0 ∧ 31*G < k ∧ 4*(k : ZMod 13)=92*G+1) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨e,he⟩ := hg
  let x := k-20*G
  have ex : x+20*G=k := by unfold x; omega
  obtain ⟨hp,hb,hc,hn⟩ := hex_bounds G k p s n x hG hk uk lp up es hs en ex
  constructor
  · intro hz
    have hh : ((6*G : ℕ) : ZMod 7) ≠ 0 := by
      rw [he, Nat.cast_mul, Nat.cast_pow]
      exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
    have cov : ∀ {m : ℕ}, 7*(6*G) ∣ m → 0 < m → m ≤ 4608*G^2 → IsPractical m := by
      rw [←mul_assoc]
      exact fun {_} => practical_42 he hG
    have bnd : n ≤ x*(2*x-1)+4608*G^2 := by omega
    obtain ⟨z,a⟩ := progression n x (6*G) G 4608 (by decide : (2 : ZMod 7) ≠ 0)
      hh (by omega) hp bnd hc cov fail hz
    refine ⟨z,?_,?_⟩
    · by_contra! big
      have := extra_step n x (6*G) G 4608 (by decide : (2 : ZMod 7) ≠ 0)
        hh hp hc cov fail z a (by omega)
      omega
    · rw [←ex]
      push_cast at a ⊢
      linear_combination a
  · intro hz
    have hh : ((3*G : ℕ) : ZMod 13) ≠ 0 := by
      rw [he, Nat.cast_mul, Nat.cast_pow]
      exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
    have cov : ∀ {m : ℕ}, 13*(3*G) ∣ m → 0 < m → m ≤ 4320*G^2 → IsPractical m := by
      rw [←mul_assoc]
      exact fun {_} => practical_39 he hG
    have hc' := hc.of_dvd (show 3*G ∣ 6*G by exact ⟨2, by ring⟩)
    obtain ⟨z,a⟩ := progression n x (3*G) G 4320 (by decide : (2 : ZMod 13) ≠ 0)
      hh (by omega) hp hb hc' cov fail hz
    refine ⟨z,?_,?_⟩
    · have ht := extra_step n x (3*G) G 4320 (by decide : (2 : ZMod 13) ≠ 0)
        hh hp hc' cov fail z a (by omega)
      by_contra! small
      let y := x-3*G
      have ey : y+23*G=k := by unfold y; omega
      change y*(2*y-1)+4320*G^2 < n at ht
      have e1 : 2*k^2 = 2*y^2+92*G*y+1058*G^2 := by rw [←ey]; ring
      have e2 : G*p ≤ 78*G^2 := by
        nlinarith [Nat.mul_le_mul_left G (show p ≤ 78*G by omega)]
      have e3 : G*y ≤ 8*G^2 := by
        nlinarith [Nat.mul_le_mul_left G (show y ≤ 8*G by omega)]
      linarith only [ey,en,hex_poly k,hex_poly y,ht,e1,e2,e3,hG,sq_nonneg G]
    · rw [←ex]
      push_cast at a ⊢
      linear_combination a

lemma simple_cover {G e m B t : ℕ} (hg : G = 2^e) (hG : 64 ≤ G)
    (ht : t ≤ 7) (hB : B ≤ 2*(17*t)^2)
    (hd : 17*(t*G) ∣ m) (hp : 0 < m) (hb : m ≤ B*G^2) : IsPractical m := by
  have hd' : G*(17*t) ∣ m := by rw [show G*(17*t) = 17*(t*G) by ring]; exact hd
  obtain ⟨b,rfl⟩ := hd'
  have pos := Nat.pos_of_mul_pos_left hp
  have ht' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hp)
  have le : b ≤ 2*(G*(17*t)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_mul_pos_right hp)
    exact hb.trans ((Nat.mul_le_mul_right _ hB).trans (le_of_eq (by ring)))
  have cov := binary_cover e
  rw [← hg] at cov
  exact ⟨hp, fun i hi => extend_cover pos le (extend_cover ht' (by omega : 17*t ≤ 2*G) cov) i (by omega)⟩

lemma test17 {n x G t B e : ℕ} (hg : G = 2^e) (hG : 64 ≤ G)
    (ht : t ≤ 7) (ht' : 0 < t)
    (hB : B ≤ 2*(17*t)^2)
    (hpos : x*(2*x-1) < n) (hb : n ≤ x*(2*x-1)+B*G^2)
    (hc : x*(2*x-1) ≡ n [MOD t*G])
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    (4*(x : ZMod 17)-1)^2 ≠ 8*(n : ZMod 17)+1 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hd : ((t*G : ℕ) : ZMod 17) ≠ 0 := by
    rw [hg, Nat.cast_mul, Nat.cast_pow]
    apply mul_ne_zero _ (pow_ne_zero _ (by decide))
    exact mt (ZMod.natCast_eq_zero_iff t 17).mp (by omega)
  exact test n x (t*G) G B (by decide : (2 : ZMod 17) ≠ 0) hd hpos hb hc
    (fun {_} => simple_cover hg hG (by omega) hB) fail

lemma periodic {k G n y t : ℕ} (hc : k*(2*k-1) ≡ n [MOD t*G])
    (h : ∃ i j : ℕ, y+t*G*i=k+t*G*j) : y*(2*y-1) ≡ n [MOD t*G] := by
  obtain ⟨i,j,he⟩ := h
  have a : t*G*i ≡ t*G*j [MOD t*G] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  exact (hex_congr (Nat.ModEq.add_right_cancel a (by rw [he]))).trans hc

theorem sieve17 (G k p s n : ℕ) (hg : ∃ e : ℕ, G = 2^e) (hG : 64 ≤ G)
    (hk : 24*G < k) (uk : k < 32*G)
    (lp : 64*G < p) (up : 2*p < 4*k+32*G-1) (es : s+16*G+1=4*p+4*k) (hs : 3 ∣ s)
    (en : n = k*(2*k-1)+32*G*p)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (hz : IsSquare (8*(n : ZMod 17)+1)) :
    8*(n : ZMod 17)+1 = 0 ∧ 4*(k : ZMod 17)=4*G+1 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨e,he⟩ := hg
  let x := k-20*G
  have ex : x+20*G=k := by unfold x; omega
  obtain ⟨hp,_,hc,hn⟩ := hex_bounds G k p s n x hG hk uk lp up es hs en ex
  have hpos (y : ℕ) (hy : y ≤ k+13*G) : y*(2*y-1) < n :=
    lt_of_le_of_lt (hex_mono (by omega)) hp
  have h4 : k*(2*k-1) ≡ n [MOD 4*G] := by
    rw [en]
    apply (Nat.modEq_iff_dvd' (show k*(2*k-1) ≤ k*(2*k-1)+32*G*p by omega)).mpr
    rw [Nat.add_sub_cancel_left]
    exact ⟨8*p,by ring⟩
  have hd : 12*(G : ZMod 17) ≠ 0 := by
    rw [he,Nat.cast_pow]
    exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
  have z17 : (17 : ZMod 17) = 0 := by decide
  have sub (i : ℕ) (hi : i+1 < 17) :
      (4*((k : ZMod 17)+2*G)-1+12*G*i)^2 ≠ 8*(n : ZMod 17)+1 := by
    rcases i with _|(_|(_|i))
    · have b2 : n ≤ (k+2*G)*(2*(k+2*G)-1)+2312*G^2 := by
        have mul' : G*p ≤ 2*(G*k)+16*G^2 := by
          nlinarith [Nat.mul_le_mul_left G (show p ≤ 2*k+16*G by omega)]
        have mul'' : G*k ≤ 32*G^2 := by nlinarith [Nat.mul_le_mul_left G uk.le]
        linarith only [en,hex_poly k,hex_poly (k+2*G),mul',mul'',hG,
          Nat.mul_le_mul_left G hG]
      have aux := test17 he hG (by decide : 2 ≤ 7) (by decide) (by decide : 2312 ≤ 2*(17*2)^2)
        (hpos (k+2*G) (by omega)) b2
        (periodic (h4.of_dvd (show 2*G ∣ 4*G from ⟨2,by ring⟩)) ⟨0,1,by ring⟩) fail
      simpa using aux
    · let y := k-12*G
      have ey : y+12*G=k := by unfold y; omega
      have aux := test17 he hG (by decide : 4 ≤ 7) (by decide) (by decide : 4608 ≤ 2*(17*4)^2)
        (hpos y (by omega)) (by omega)
        (periodic h4 ⟨3,0,by rw [←ey]; ring⟩) fail
      rw [←ey]
      push_cast
      convert aux using 2
      linear_combination 4*(G : ZMod 17) * z17
    · have aux := test17 he hG (by decide : 4 ≤ 7) (by decide) (by decide : 4608 ≤ 2*(17*4)^2)
        (hpos (k+8*G) (by omega)) (by omega)
        (periodic h4 ⟨0,2,by ring⟩) fail
      push_cast at aux ⊢
      convert aux using 2
      ring
    · let y := x-3*G+3*G*i
      have ey : y+23*G=k+3*G*i := by unfold y; omega
      have le : 3*G*i ≤ 36*G := by
        nlinarith [Nat.mul_le_mul_left (3*G) (show i ≤ 12 by omega)]
      have aux := test17 he hG (by decide : 3 ≤ 7) (by decide) (by decide : 4608 ≤ 2*(17*3)^2)
        (hpos y (by omega)) (by omega)
        (periodic (hc.of_dvd (show 3*G ∣ 6*G from ⟨2, by ring⟩)) ⟨1,i,by omega⟩) fail
      have ey' := congrArg (Nat.cast : ℕ → ZMod 17) ey
      push_cast at ey' ⊢
      convert aux using 2
      linear_combination -4*ey' + 8*(G : ZMod 17)*z17
  obtain ⟨z,a⟩ := missing _ _ _ (by decide : (2 : ZMod 17) ≠ 0) hd sub hz
  exact ⟨z,by linear_combination a⟩

lemma force {G D u k p x : ℕ} (hg : ∃ e : ℕ, G = 2^e) (hG : 64 ≤ G)
    (d : 1 ≤ D) (dl : D ≤ 128) (hp : 0 < u)
    (hi : u ≤ 8*(D*G) ∨ (u%2=1 ∧ u ≤ 16*(D*G)))
    (eq : k*(2*k-1)+32*G*p=D*G*u+x*(2*x-1))
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)) :
    2*(D*G) < u ∧ u.Prime := by
  have ge := Nat.mul_le_mul_right G d
  apply prime_test (by omega) hp _ hi
  · exact fun h => fail ⟨_,x,h,eq⟩
  · rw [mul_comm D G]
    obtain ⟨e,he⟩ := hg
    have cov := binary_cover e
    rw [←he] at cov
    exact extend_cover d (by omega) cov

set_option maxHeartbeats 1000000 in
theorem five (G k p s t : ℕ) (hg : ∃ e : ℕ, G = 2^e) (hG : 64 ≤ G)
    (hk : 24*G < k) (uk : k < 32*G)
    (lp : 64*G < p) (up : 2*p < 4*k+32*G-1) (es : s+16*G+1=4*p+4*k) (hs : 3 ∣ s)
    (et : t+144*G+3=4*p+12*k) (ht : 5 ∣ t)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)) :
    (∃ u : ℕ, 15*u+196*G+7=16*p+28*k ∧ u.Prime) ∧
    (∃ v : ℕ, 5*v+8*G+1=8*p+4*k ∧ v.Prime) ∧
    (∃ w : ℕ, 15*w+4*k+2*G=32*p+1 ∧ w.Prime) := by
  refine ⟨?_,?_,?_⟩
  · let u := (16*p+28*k-(196*G+7))/15
    have eu : 15*u+196*G+7=16*p+28*k := by unfold u; omega
    refine ⟨u,eu,(force (D:=30) (u:=u) (x:=k-14*G) hg hG (by decide) (by decide) (by omega)
      (Or.inl (by omega)) ?_ fail).2⟩
    have e := hex_add (k-14*G) (14*G) (by omega)
    rw [show k-14*G+14*G=k by omega] at e
    rw [e]
    have aux : 16*p+7*(4*(k-14*G)+2*(14*G)-1)=15*u := by omega
    linear_combination 2*G*aux
  · let v := (8*p+4*k-(8*G+1))/5
    have ev : 5*v+8*G+1=8*p+4*k := by unfold v; omega
    refine ⟨v,ev,(force (D:=20) (u:=v) (x:=k-4*G) hg hG (by decide) (by decide) (by omega)
      (Or.inl (by omega)) ?_ fail).2⟩
    have e := hex_add (k-4*G) (4*G) (by omega)
    rw [show k-4*G+4*G=k by omega] at e
    rw [e]
    have aux : 8*p+(4*(k-4*G)+2*(4*G)-1)=5*v := by omega
    linear_combination 4*G*aux
  · let w := (32*p+1-(4*k+2*G))/15
    have ew : 15*w+4*k+2*G=32*p+1 := by unfold w; omega
    refine ⟨w,ew,(force (D:=15) (u:=w) (x:=k+G) hg hG (by decide) (by decide) (by omega)
      (Or.inr ⟨by omega,by omega⟩) ?_ fail).2⟩
    rw [hex_add k G (by omega)]
    have aux : 32*p=15*w+(4*k+2*G-1) := by omega
    linear_combination G*aux

theorem classify (G k p q r s t b n : ℕ) (hg : ∃ e : ℕ, G = 2^e) (hG : 64 ≤ G)
    (hk : 24*G < k) (uk : k < 32*G) (pp : p.Prime) (lp : 64*G < p)
    (pq : q.Prime) (eq : q+32*G+1=2*p+4*k)
    (pr : r.Prime) (er : r+4*k+16*G=4*p+1)
    (es : s+16*G+1=4*p+4*k) (pb : b.Prime) (eb : s=3*b)
    (et : t+144*G+3=4*p+12*k) (en : n=k*(2*k-1)+32*G*p)
    (res : (8*n+1)%5=2 ∨ (8*n+1)%5=3 ∨ ((8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0)) :
    (t.Prime → (8*n+1)%5=2 ∨ (8*n+1)%5=3) ∧
    (5 ∣ t → (8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have chk : ∀ g a z : ZMod 5, g ≠ 0 → z ≠ 0 →
      2*z+4*a-32*g-1 ≠ 0 → 4*z+1-4*a-16*g ≠ 0 →
      4*z+4*a-16*g-1 ≠ 0 →
      let T := 4*z+12*a-144*g-3
      let D := (4*a-1)^2+256*g*z
      (D=0 → T=0) ∧ (T=0 → D=0 ∨ D=1 ∨ D=4) := by decide +kernel
  have ng : (G : ZMod 5) ≠ 0 := by
    obtain ⟨e,rfl⟩ := hg
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (by decide)
  have np (a : ℕ) (pa : a.Prime) (ha : 5 < a) : (a : ZMod 5) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff a 5).mp (not_multiple (by decide) pa ha)
  have cast {i j : ℕ} (h : i=j) : (i : ZMod 5)=j := congrArg (Nat.cast : ℕ → ZMod 5) h
  have cq := cast eq
  have cr := cast er
  have cs := cast es
  have ct := cast et
  have ns := cast eb
  have cn := cast en
  have hp := cast (hex_poly k)
  have nd : ((8*n+1 : ℕ) : ZMod 5) = (4*(k : ZMod 5)-1)^2+256*G*p := by
    push_cast at cn hp ⊢
    linear_combination 8*cn + 8*hp
  push_cast at cq cr cs ct ns
  have h := chk G k p ng (np p pp (by omega))
    (by rw [show 2*(p : ZMod 5)+4*k-32*G-1 = q by linear_combination -cq]; exact np q pq (by omega))
    (by rw [show 4*(p : ZMod 5)+1-4*k-16*G = r by linear_combination -cr]; exact np r pr (by omega))
    (by rw [show 4*(p : ZMod 5)+4*k-16*G-1 = s by linear_combination -cs,ns]
        exact mul_ne_zero (by decide) (np b pb (by omega)))
  dsimp only at h
  rw [←nd,show 4*(p : ZMod 5)+12*k-144*G-3 = t by linear_combination -ct] at h
  constructor
  · intro pt
    have ht := np t pt (by omega)
    have ne := mt h.1 ht
    rw [ZMod.natCast_eq_zero_iff] at ne
    omega
  · intro ht
    have z := h.2 ((ZMod.natCast_eq_zero_iff t 5).mpr ht)
    rcases z with h0|h1|h4
    · rw [ZMod.natCast_eq_zero_iff] at h0
      omega
    · have h1' := (ZMod.natCast_eq_natCast_iff (8*n+1) 1 5).mp (by simpa using h1)
      unfold Nat.ModEq at h1'
      omega
    · have h4' := (ZMod.natCast_eq_natCast_iff (8*n+1) 4 5).mp (by simpa using h4)
      unfold Nat.ModEq at h4'
      omega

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
  obtain ⟨u,hu,eu⟩ := join_disjoint pos ht hr hs dis
  exact ⟨u,hu,eu.trans (by rw [er,es]; exact Nat.mod_add_div j t)⟩

/-- A root at a binary scale times 3 and an adaptive multiplier suffices.
Both multiplier steps preserve the full initial interval from 3D. -/
theorem adaptive (n D M : ℕ) (hd : ∃ e : ℕ, D = 2^e) (hD : 2 ≤ D)
    (hm : 0 < M) (um : M ≤ 8*D-3) (lo : 2*(3*D*M)^2 ≤ n)
    (hi : n ≤ (3*D*M)*((8*D-3)*M))
    (h : ∃ j : ℕ, j < 3*D*M ∧ j*(2*j-1) ≡ n [MOD 3*D*M]) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  obtain ⟨j,hj,he⟩ := h
  have lt : j*(2*j-1) < n := calc
    _ ≤ j*(2*j) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*j^2 := by ring
    _ < 2*(3*D*M)^2 := by gcongr
    _ ≤ n := lo
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp he
  have pos : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have p3 : 0 < 3*D := by omega
  have pM := Nat.mul_pos p3 hm
  have bound : t ≤ (8*D-3)*M := Nat.le_of_mul_le_mul_left (by rw [← et]; omega) pM
  have cov (m : ℕ) (h : m < 8*D-3) :
      ∃ s ⊆ (3*D).divisors, ∑ d ∈ s, d = m := by
    rw [mul_comm 3 D]
    exact prime_cover hd Nat.prime_three (by decide) (by omega) m (by omega)
  have lim : 3*D*M*t ≤ (8*D-3)*M*t :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M (by omega))
  refine ⟨3*D*M*t,j,⟨Nat.mul_pos pM pos,?_⟩,by omega⟩
  exact fun i h => lift_cover pM pos bound (lift_cover p3 hm um cov) i (h.trans_le lim)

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

theorem roots (n D M : ℕ) (hd : ∃ e : ℕ, D=2^e)
    (mo : Odd M) (cop : Nat.Coprime 3 M) (hn : n%3=1)
    (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ j : ℕ, j < 3*D*M ∧ j*(2*j-1) ≡ n [MOD 3*D*M] := by
  obtain ⟨e,rfl⟩ := hd
  obtain ⟨k,_,hk⟩ := hex_root n e
  have hr : ∃ a : ℕ, a*(2*a-1) ≡ n [MOD 3] := ⟨1, hn.symm⟩
  have rc := combine ((show Nat.Coprime 3 2 by decide).pow_right e) hr ⟨k,hk⟩
  have cp := cop.mul_left ((Nat.coprime_two_left.mpr mo).pow_left e)
  obtain ⟨j,hj⟩ := combine cp rc (odd_root n M mo sq)
  exact ⟨j%(3*2^e*M),Nat.mod_lt _ (by have := mo.pos; positivity),
    (hex_congr (Nat.mod_modEq _ _)).trans hj⟩

lemma third (n x G : ℕ) (hc : x*(2*x-1) ≡ n [MOD 6*G])
    (res : n%3=2 ∨ (n%3=1 ∧ n%9 ≠ 1)) : n%3=1 ∧ n%9 ≠ 1 := by
  have hx := hc.of_dvd (show 3 ∣ 6*G from ⟨2*G, by ring⟩)
  have h := (hex_congr (Nat.mod_modEq x 3)).trans hx
  have lt := Nat.mod_lt x (by decide : 0 < 3)
  generalize x%3 = i at h lt
  unfold Nat.ModEq at h
  interval_cases i <;> norm_num at h <;> omega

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

/-- Pigeonhole the leading binary intervals of powers of an odd integer. -/
lemma near_binary {p : ℕ} (hp : 1 < p) :
    ∃ a b : ℕ, 0 < a ∧ 100*p^a < 101*2^b ∧ 100*2^b < 101*p^a := by
  let L (i : ℕ) := Nat.log 2 (p^i)
  have pos (i : ℕ) : 0 < 2^L i := by positivity
  have low (i : ℕ) : 2^L i ≤ p^i :=
    Nat.pow_log_le_self _ (pow_ne_zero _ (by omega))
  have bound (i : ℕ) : 100*p^i / 2^L i < 200 := by
    apply (Nat.div_lt_iff_lt_mul (pos i)).mpr
    have t : p^i < 2^(L i+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at t
    omega
  let f (i : Fin 201) : Fin 200 := ⟨_,bound i⟩
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have close (i j : ℕ) (e : 100*p^i / 2^L i = 100*p^j / 2^L j) :
      100*p^i * 2^L j < 101*p^j * 2^L i := by
    have a := Nat.lt_mul_div_succ (100*p^i) (pos i)
    rw [e] at a
    have b := Nat.div_mul_le_self (100*p^j) (2^L j)
    have c : (100*p^j / 2^L j+1)*2^L j ≤ 101*p^j := by
      rw [add_mul,one_mul]
      have := low j
      omega
    calc
      _ < 2^L i*(100*p^j / 2^L j+1)*2^L j := Nat.mul_lt_mul_of_pos_right a (pos j)
      _ = ((100*p^j / 2^L j+1)*2^L j)*2^L i := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ c
  obtain ⟨i,j,lt,e⟩ : ∃ i j : ℕ, i < j ∧ 100*p^i / 2^L i = 100*p^j / 2^L j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨u,v,h,congrArg Fin.val eq⟩
    · exact ⟨v,u,h,congrArg Fin.val eq.symm⟩
  have mono : L i ≤ L j := Nat.log_mono_right (Nat.pow_le_pow_right (by omega) lt.le)
  have mul : 0 < p^i*2^L i := by positivity
  refine ⟨j-i,L j-L i,by omega,?_,?_⟩
  · apply (Nat.mul_lt_mul_right mul).mp
    calc
      _ = 100*(p^(j-i)*p^i)*2^L i := by ring
      _ < 101*p^i*(2^(L j-L i)*2^L i) := by
        rw [pow_sub_mul_pow _ lt.le,pow_sub_mul_pow _ mono]
        exact close j i e.symm
      _ = _ := by ring
  · apply (Nat.mul_lt_mul_right mul).mp
    calc
      _ = 100*p^i*(2^(L j-L i)*2^L i) := by ring
      _ < 101*(p^(j-i)*p^i)*2^L i := by
        rw [pow_sub_mul_pow _ lt.le,pow_sub_mul_pow _ mono]
        exact close i j e
      _ = _ := by ring

lemma unequal {p a b : ℕ} (hp : 1 < p) (ho : Odd p) (ha : 0 < a) :
    p^a ≠ 2^b := by
  intro e
  have h := ((Nat.coprime_two_right.mpr ho).pow a b).eq_one_of_dvd (dvd_of_eq e)
  have u := Nat.pow_lt_pow_right hp ha
  rw [pow_zero, h] at u
  omega

lemma near_above {p : ℕ} (hp : 1 < p) (ho : Odd p) :
    ∃ a b : ℕ, 2^b < p^a ∧ 100*p^a < 101*2^b := by
  obtain ⟨a,b,ha,hp',hb'⟩ := near_binary hp
  rcases lt_or_gt_of_ne (unequal (b:=b) hp ho ha) with lt|gt
  · have bp : 0 < b := by
      by_contra! h
      rw [show b=0 by omega,pow_zero] at lt
      have : 0 < p^a := by positivity
      omega
    let q := (2:ℚ)^b / (p:ℚ)^a
    have lq : 1 < q := by
      unfold q
      apply (one_lt_div (by positivity)).mpr
      exact_mod_cast lt
    have uq : q < 101/100 := by
      unfold q
      rw [div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm _ (100:ℚ)]
      exact_mod_cast hb'
    obtain ⟨m,lo,hi⟩ := exists_nat_pow_near (by norm_num : (1:ℚ) ≤ 2) lq
    have mp : 0 < m := by
      by_contra! h
      rw [show m=0 by omega,pow_one] at hi
      linarith
    have hmb : 1 ≤ b*m := Nat.mul_pos bp mp
    have e : (2:ℚ)^(b*m) = 2^(b*m-1)*2 := by
      rw [←pow_succ,Nat.sub_add_cancel hmb]
    have h' : 2 < q^m*(101/100) := by
      rw [pow_succ] at hi
      exact hi.trans (mul_lt_mul_of_pos_left uq (by positivity))
    unfold q at lo h'
    rw [div_pow,←pow_mul,←pow_mul,e,div_le_iff₀ (by positivity)] at lo
    rw [div_pow,←pow_mul,←pow_mul,e,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at h'
    have low : 2^(b*m-1) ≤ p^(a*m) := by
      exact_mod_cast (show (2:ℚ)^(b*m-1) ≤ (p:ℚ)^(a*m) by linarith)
    refine ⟨a*m,b*m-1,lt_of_le_of_ne low (unequal hp ho (Nat.mul_pos ha mp)).symm,?_⟩
    exact_mod_cast (show 100*(p:ℚ)^(a*m) < 101*(2:ℚ)^(b*m-1) by linarith)
  · exact ⟨a,b,gt,hp'⟩

/-- The two applications put 3 times a prime power between 39 and
40, or between 43 and 44, times a power of two. -/
lemma between_binary {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (L : ℕ) (hl : 3 ≤ L) (lu : L ≤ 100) :
    ∃ a b : ℕ, L*2^b < 3*p^a ∧ 3*p^a < (L+1)*2^b := by
  obtain ⟨a,b,low,high⟩ := near_above hp ho
  let q := (p:ℚ)^a / (2:ℚ)^b
  have lq : 1 < q := (one_lt_div (by positivity)).mpr (by exact_mod_cast low)
  have uq : q < 101/100 := by
    unfold q
    rw [div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm _ (100:ℚ)]
    exact_mod_cast high
  have hl' : 3 ≤ (L:ℚ) := by exact_mod_cast hl
  have lu' : (L:ℚ) ≤ 100 := by exact_mod_cast lu
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ (L:ℚ)/3 by linarith) lq
  have top : q^(m+1) < ((L:ℚ)+1)/3 := by
    rw [pow_succ]
    have h := mul_lt_mul_of_pos_left uq (show 0 < q^m by positivity)
    linarith
  unfold q at hi top
  rw [div_pow,←pow_mul,←pow_mul,div_lt_div_iff₀ (by norm_num) (by positivity),mul_comm _ (3:ℚ)] at hi
  rw [div_pow,←pow_mul,←pow_mul,div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm _ (3:ℚ)] at top
  exact ⟨a*(m+1),b*(m+1),by exact_mod_cast hi,by exact_mod_cast top⟩

lemma scaled {G b M : ℕ} (hg : ∃ e : ℕ, G=2^e) (hm : 0 < M) (bound : 16*2^b*M ≤ G) :
    ∃ D : ℕ, (∃ e : ℕ, D=2^e) ∧ 16*M ≤ D ∧ G=2^b*D := by
  obtain ⟨e,rfl⟩ := hg
  have h : 2^b ≤ 2^e := le_trans (by omega) ((Nat.le_mul_of_pos_right (16*2^b) hm).trans bound)
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have eq : 2^e = 2^b*2^(e-b) := by rw [←pow_add,Nat.add_sub_of_le le]
  refine ⟨2^(e-b),⟨_,rfl⟩,?_,eq⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
  rw [←eq,show 2^b*(16*M)=16*2^b*M by ring]
  exact bound

lemma range_bounds (G D M n L : ℕ)
    (hc : (L=39 ∧ 3200*G^2 ≤ n ∧ n ≤ 3900*G^2) ∨
      (L=43 ∧ 3900*G^2 ≤ n ∧ n ≤ 4608*G^2))
    (hD : 16 ≤ D) (lo : L*G ≤ 3*D*M) (hi : 3*D*M ≤ (L+1)*G) :
    2*(3*D*M)^2 ≤ n ∧ n ≤ (3*D*M)*((8*D-3)*M) := by
  have e : 13*(3*D*M)^2 ≤ 5*((3*D*M)*((8*D-3)*M)) := by
    have cmp : 13*(3*D*M) ≤ 5*((8*D-3)*M) := by
      rw [←mul_assoc, ←mul_assoc 5]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_two,←mul_assoc, mul_left_comm 5, mul_comm (3*D*M) (5*_)]
    exact Nat.mul_le_mul_right _ cmp
  have h1 := Nat.pow_le_pow_left lo 2
  have h2 := Nat.pow_le_pow_left hi 2
  rcases hc with ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩
  · constructor <;> linarith only [h1,h2,l,u,e,sq_nonneg G]
  · constructor <;> linarith only [h1,h2,l,u,e,sq_nonneg G]

theorem obstruction (G n ℓ : ℕ) (hg : ∃ e : ℕ, G=2^e)
    (lo : 3200*G^2 ≤ n) (hi : n ≤ 4608*G^2)
    (pl : ℓ.Prime) (hl : 3 < ℓ)
    (sq : ∀ a : ℕ, IsSquare (8*(n : ZMod (ℓ^a))+1))
    (bad : ∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
      M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
      ¬ IsSquare (8*(n : ZMod M)+1)) :
    G < sInf {N : ℕ | ∀ L : ℕ, L=39 ∨ L=43 →
        ∃ a b : ℕ, L*2^b < 3*ℓ^a ∧ 3*ℓ^a < (L+1)*2^b ∧ 16*2^b*ℓ^a ≤ N} := by
  have odd := pl.odd_of_ne_two (by omega)
  let S := {N : ℕ | ∀ L : ℕ, L=39 ∨ L=43 →
      ∃ a b : ℕ, L*2^b < 3*ℓ^a ∧ 3*ℓ^a < (L+1)*2^b ∧ 16*2^b*ℓ^a ≤ N}
  have existsS : S.Nonempty := by
    obtain ⟨a,b,l,u⟩ := between_binary pl.one_lt odd 39 (by decide) (by decide)
    obtain ⟨c,d,r,t⟩ := between_binary pl.one_lt odd 43 (by decide) (by decide)
    refine ⟨max (16*2^b*ℓ^a) (16*2^d*ℓ^c),?_⟩
    rintro L (rfl | rfl)
    · exact ⟨a,b,l,u,le_max_left _ _⟩
    · exact ⟨c,d,r,t,le_max_right _ _⟩
  change G < sInf S
  by_contra! bound
  obtain ⟨L,hL⟩ : ∃ L : ℕ, (L=39 ∧ 3200*G^2 ≤ n ∧ n ≤ 3900*G^2) ∨
      (L=43 ∧ 3900*G^2 ≤ n ∧ n ≤ 4608*G^2) := by
    rcases le_total n (3900*G^2) with h|h
    · exact ⟨39,Or.inl ⟨rfl,lo,h⟩⟩
    · exact ⟨43,Or.inr ⟨rfl,h,hi⟩⟩
  obtain ⟨a,b,h₁,h₂,h₃⟩ := Nat.sInf_mem existsS L (hL.imp And.left And.left)
  have hm : 0 < ℓ^a := pow_pos pl.pos _
  obtain ⟨D,hd,up,eq⟩ := scaled hg hm (h₃.trans bound)
  obtain ⟨l,u⟩ := range_bounds G D (ℓ^a) n L hL (by omega)
    (by rw [eq,←mul_assoc, mul_right_comm 3]; exact Nat.mul_le_mul_right _ h₁.le)
    (by rw [eq,←mul_assoc (L+1),mul_right_comm 3]; exact Nat.mul_le_mul_right _ h₂.le)
  have cp := Nat.prime_three.coprime_iff_not_dvd.mpr (not_multiple Nat.prime_three pl hl)
  exact bad D (ℓ^a) hd (by omega) odd.pow (cp.pow_right _) (by omega) l u (sq a)

lemma scale_lower (G k p : ℕ) (hk : 24*G < k) (lp : 64*G < p) :
    3200*G^2 ≤ k*(2*k-1)+32*G*p := by
  have a := Nat.mul_le_mul (show 24*G ≤ k by omega) (show 48*G ≤ 2*k-1 by omega)
  linarith only [a,Nat.mul_le_mul_left (32*G) lp.le]

theorem uniform (G k p s n : ℕ) (hg : ∃ e : ℕ, G=2^e)
    (hG : 64 ≤ G) (hk : 24*G < k) (uk : k < 32*G)
    (lp : 64*G < p) (up : 2*p < 4*k+32*G-1) (es : s+16*G+1=4*p+4*k) (hs : 3 ∣ s)
    (en : n=k*(2*k-1)+32*G*p)
    (res : n%3=2 ∨ (n%3=1 ∧ n%9 ≠ 1))
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    (n%3=1 ∧ n%9 ≠ 1) ∧
    (∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
       M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
       ¬ IsSquare (8*(n : ZMod M)+1)) ∧
    (∀ ℓ : ℕ, ℓ.Prime → 3 < ℓ → 8*(n : ZMod ℓ)+1 ≠ 0 →
       IsSquare (8*(n : ZMod ℓ)+1) → G < sInf {N : ℕ | ∀ L : ℕ, L=39 ∨ L=43 →
        ∃ a b : ℕ, L*2^b < 3*ℓ^a ∧ 3*ℓ^a < (L+1)*2^b ∧ 16*2^b*ℓ^a ≤ N}) := by
  obtain ⟨_,_,hc,hi⟩ := hex_bounds G k p s n (k-20*G) hG hk uk lp up es hs en (by omega)
  have hm := third n (k-20*G) G hc res
  have lo : 3200*G^2 ≤ n := by rw [en]; exact scale_lower G k p hk lp
  have bad : (∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
       M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
       ¬ IsSquare (8*(n : ZMod M)+1)) := by
    intro D M hd hD mo co um l u sq
    exact fail (adaptive n D M hd hD mo.pos um l u (roots n D M hd mo co hm.1 sq))
  refine ⟨hm,bad,?_⟩
  intro ℓ pl hl nz sq
  exact obstruction G n ℓ hg lo hi pl hl (hensel_square n ℓ pl (by omega) nz sq) bad

end HexSieve

namespace PFinite
open OMA.R_oeis_a373443_R2 OMA.S_oeis_a373443

private lemma pass {x : ℕ} (h : x.Prime) (l : 509 < x) :
    x.Coprime (Nat.factorial 509) := by
  exact h.coprime_iff_not_dvd.mpr (by
    intro hd
    have := (h.dvd_factorial).mp hd
    omega)

-- Set a bit for each candidate that survives division by the small primes.
private lemma maskbit {f : ℕ → ℕ} {n i : ℕ} (hi : i < n)
    (h : Nat.gcd (f i) (Nat.factorial 509) = 1) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun a mask =>
      if Nat.gcd (f a) (Nat.factorial 509) = 1 then mask ||| 2^a else mask) n).testBit i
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

/-- Write p = 80G−3−6i and k = 32G−2−3j using parity and the residues modulo 3.
The strict upper bound on p gives j < i. In these coordinates q, r, s/3 and u
are affine functions of i+j, 2i−j, 2i+j and 4i−j respectively. For fixed i
we shift four bit masks and intersect them to sieve the entire range of j.
The other prime tests and the practical number certificate run on the
surviving pairs only. -/
private lemma sweep {G k p q r s t w : ℕ}
    (lg : 64 ≤ G) (small : G = 64 ∨ G = 128 ∨ G = 256 ∨ G = 512)
    (_hk : 24*G < k) (uk : k < 32*G)
    (hp : p.Prime) (lp : 64*G < p) (up : 2*p < 4*k+32*G-1)
    (hq : q.Prime) (eq : q+32*G+1=2*p+4*k)
    (hr : r.Prime) (er : r+4*k+16*G=4*p+1)
    (hw : w.Prime) (ew : w+12*k+72*G=8*p+3)
    (es : s+16*G+1=4*p+4*k) (et : t+144*G+3=4*p+12*k)
    (ht : t.Prime ∨ ∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c)
    (hs : ∃ b : ℕ, b.Prime ∧ s=3*b ∧ 64*G-3 < b)
    (hy : 26*G ≤ k → ∃ y : ℕ, y+72*G+3=8*p+12*k ∧ y.Prime)
    (extra : ∃ u v : ℕ, 3*u+4*k+8*G=8*p+1 ∧ 3*v+200*G+5=8*p+20*k ∧
      u.Prime ∧ v.Prime)
    (cert : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ)
    (N : ℕ) (eN : N=(16*G+3)/6)
    (checked :
    let sieve := fun (m : ℕ) (f : ℕ → ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun a mask =>
        if Nat.gcd (f a) (Nat.factorial 509) = 1 then mask ||| 2^a else mask) m
    let Q := sieve (2*N) (fun a => 256*G-15-12*a)
    let R := sieve (2*N) (fun a => 176*G-3-12*(2*N-1-a))
    let B := sieve (3*N) (fun a => 144*G-7-4*a)
    let U := sieve (4*N) (fun a => 168*G-5-4*(4*N-1-a))
    ∀ i : Fin N, let p := 80*G-3-6*i.val
    Nat.gcd p (Nat.factorial 509) = 1 →
    let mask := ((Q >>> i.val) &&& (R >>> (2*N-1-2*i.val)) &&&
      (B >>> (2*i.val)) &&& (U >>> (4*N-1-4*i.val))) % (2^i.val)
    let check := fun j : ℕ => let k := 32*G-2-3*j
      decide (
        Nat.gcd ((8*p+3-(12*k+72*G)) * ((8*p+20*k-(200*G+5))/3))
          (Nat.factorial 509) = 1 →
        (let t := 4*p+12*k-(144*G+3)
         Nat.gcd t (Nat.factorial 509) = 1 ∨
           (t%5 = 0 ∧ Nat.gcd (t/5) (Nat.factorial 509) = 1)) →
        (26*G ≤ k → Nat.gcd (8*p+12*k-(72*G+3)) (Nat.factorial 509) = 1) →
        let (b,e,a,c) := cert p k
        0 < a ∧ a ≤ 2*2^e ∧ 0 < c ∧ c ≤ 2*(2^e*a) ∧
          k*(2*k-1)+32*G*p = 2^e*a*c + b*(2*b-1))
    Nat.rec (motive := fun _ => ℕ → Bool) (fun m => m == 0)
      (fun _ tail m => if m = 0 then true else check m.log2 && tail (m % 2^m.log2))
      32 mask = true) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1) := by
  obtain ⟨b,hb,eb,lb⟩ := hs
  obtain ⟨u,v,eu,ev,hu,hv⟩ := extra
  have p3 : p%3 ≠ 0 := fun h =>
    (show 3 ≠ p by clear * - lg lp; omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero h))
  have p2 : p%2 ≠ 0 := fun h =>
    (show 2 ≠ p by clear * - lg lp; omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.dvd_of_mod_eq_zero h))
  have q3 : q%3 ≠ 0 := fun h =>
    (show 3 ≠ q by clear * - lg eq lp; omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      (Nat.dvd_of_mod_eq_zero h))
  have g3 : G%3 ≠ 0 := by clear * - small; rcases small with h|h|h|h <;> omega
  have ps : (p+G)%3 = 0 := by
    have qs : q+2*p+16*G = 3*b := by clear * - eq es eb; omega
    have pv : p = 3*(p/3)+1 ∨ p = 3*(p/3)+2 := by clear * - p3; omega
    have gv : G = 3*(G/3)+1 ∨ G = 3*(G/3)+2 := by clear * - g3; omega
    clear * - qs pv gv q3
    rcases pv with h|h <;> rcases gv with l|l <;> omega
  clear p3 q3 g3 small
  let i := (80*G-3-p)/6
  let j := (32*G-2-k)/3
  have pi : 80*G-3 = p+6*i := by clear * - ps p2 up uk i; dsimp [i]; omega
  have kj : 32*G-2 = k+3*j := by clear * - es eb ps uk j; dsimp [j]; omega
  clear_value i j
  clear ps p2
  have iN : i < N := by clear * - eN pi lp; omega
  have ji : j < i := by clear * - pi kj up; omega
  have eQ : 256*G-15-12*(i+j) = q := by clear * - pi kj eq; omega
  have eR : 176*G-3-12*(2*N-1-(2*N-1-2*i+j)) = r := by clear * - pi kj er iN ji; omega
  have eB : 144*G-7-4*(2*i+j) = b := by clear * - pi kj es eb; omega
  have eU : 168*G-5-4*(4*N-1-(4*N-1-4*i+j)) = u := by clear * - pi kj eu iN ji; omega
  have Q := maskbit (f := fun a => 256*G-15-12*a) (show i+j < 2*N by clear * - iN ji; omega)
    (by rw [eQ]; exact pass hq (by clear * - lg eq lp; omega))
  have R := maskbit (f := fun a => 176*G-3-12*(2*N-1-a))
    (show 2*N-1-2*i+j < 2*N by clear * - iN ji; omega)
    (by rw [eR]; exact pass hr (by clear * - lg er lp uk; omega))
  have B := maskbit (f := fun a => 144*G-7-4*a) (show 2*i+j < 3*N by clear * - iN ji; omega)
    (by rw [eB]; exact pass hb (by clear * - lg lb; omega))
  have U := maskbit (f := fun a => 168*G-5-4*(4*N-1-a))
    (show 4*N-1-4*i+j < 4*N by clear * - iN ji; omega)
    (by rw [eU]; exact pass hu (by clear * - lg eu lp uk; omega))
  have hh := checked ⟨i,iN⟩
  dsimp only at hh
  rw [show 80*G-3-6*i = p by clear * - pi; omega] at hh
  have ok := every_bit (n := 32) (j := j) (check := fun j : ℕ => let k := 32*G-2-3*j
      decide (
        Nat.gcd ((8*p+3-(12*k+72*G)) * ((8*p+20*k-(200*G+5))/3))
          (Nat.factorial 509) = 1 →
        (let t := 4*p+12*k-(144*G+3)
         Nat.gcd t (Nat.factorial 509) = 1 ∨
           (t%5 = 0 ∧ Nat.gcd (t/5) (Nat.factorial 509) = 1)) →
        (26*G ≤ k → Nat.gcd (8*p+12*k-(72*G+3)) (Nat.factorial 509) = 1) →
        let (b,e,a,c) := cert p k
        0 < a ∧ a ≤ 2*2^e ∧ 0 < c ∧ c ≤ 2*(2^e*a) ∧
          k*(2*k-1)+32*G*p = 2^e*a*c + b*(2*b-1))) (hh (pass hp (by clear * - lg lp; omega))) (by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight,
      Q, R, B, U, decide_eq_true ji, Bool.and_self])
  try dsimp only at ok
  rw [show 32*G-2-3*j = k by clear * - kj; omega] at ok
  have check := of_decide_eq_true ok
  rw [show 8*p+3-(12*k+72*G) = w by clear * - ew; omega, show (8*p+20*k-(200*G+5))/3 = v by clear * - ev; omega,
    show 4*p+12*k-(144*G+3) = t by clear * - et; omega] at check
  have ta : Nat.gcd t (Nat.factorial 509) = 1 ∨
      (t%5 = 0 ∧ Nat.gcd (t/5) (Nat.factorial 509) = 1) := by
    rcases ht with h|⟨c,hc,ec,lc⟩
    · exact Or.inl (pass h (by clear * - lg et lp; omega))
    · right
      refine ⟨by clear * - ec; omega, ?_⟩
      rw [show t/5=c by clear * - ec; omega]
      exact pass hc (by clear * - lg lc; omega)
  have hcert := check ((pass hw (by clear * - lg ew lp uk; omega)).mul_left (pass hv (by clear * - lg ev lp; omega))) ta (by
    intro l
    obtain ⟨y,ey,py⟩ := hy l
    rw [show 8*p+12*k-(72*G+3) = y by clear * - ey; omega]
    exact pass py (by clear * - lg lp ey; omega))
  obtain ⟨z,e,a,c,h⟩ : ∃ z e a c, cert p k = (z,e,a,c) := by
    obtain ⟨z,e,a,c⟩ := cert p k
    exact ⟨z,e,a,c,rfl⟩
  rw [h] at hcert
  try dsimp only at hcert
  obtain ⟨ha,hA,hc,hC,he⟩ := hcert
  refine ⟨2^e*a*c, z, ⟨by positivity, ?_⟩, he⟩
  intro m hm
  exact extend_cover hc hC (extend_cover ha hA (binary_cover e)) m (by clear * - hm; omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small {G k p q r s t w : ℕ}
    (lg : 64 ≤ G) (small : G = 64 ∨ G = 128 ∨ G = 256 ∨ G = 512)
    (hk : 24*G < k) (uk : k < 32*G)
    (hp : p.Prime) (lp : 64*G < p) (up : 2*p < 4*k+32*G-1)
    (hq : q.Prime) (eq : q+32*G+1=2*p+4*k)
    (hr : r.Prime) (er : r+4*k+16*G=4*p+1)
    (hw : w.Prime) (ew : w+12*k+72*G=8*p+3)
    (es : s+16*G+1=4*p+4*k) (et : t+144*G+3=4*p+12*k)
    (ht : t.Prime ∨ ∃ c : ℕ, c.Prime ∧ t=5*c ∧ 96*G-5 < c)
    (hs : ∃ b : ℕ, b.Prime ∧ s=3*b ∧ 64*G-3 < b)
    (hy : 26*G ≤ k → ∃ y : ℕ, y+72*G+3=8*p+12*k ∧ y.Prime)
    (extra : ∃ u v : ℕ, 3*u+4*k+8*G=8*p+1 ∧ 3*v+200*G+5=8*p+20*k ∧
      u.Prime ∧ v.Prime) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1) := by
  -- Entries are (p,k,z,e,a,c). Missing rows cannot certify a positive multiplier.
  refine sweep lg small hk uk hp lp up hq eq hr er hw ew es et ht hs hy extra (fun p k =>
    let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    [(9829,3944,360,9,29,4789), (9421,3782,70,7,159,3301), (9007,3980,140,8,113,2369),
     (8677,3788,204,9,107,1171), (8623,3302,486,8,361,613),
     (19697,8178,370,7,237,9719), (18701,7848,168,9,283,1907), (17921,7893,213,9,277,1913),
     (17807,7518,222,7,181,11171), (17681,7653,101,7,139,14723), (17123,7746,66,9,793,641),
     (17021,6525,253,7,177,9907), (16823,6642,242,8,139,6349), (16553,6792,8,7,151,11789),
     (16487,6390,630,7,199,8477),
     (39181,16169,41,8,467,9743), (39043,16190,190,7,223,40773), (38083,15953,81,9,983,2251),
     (37507,15347,243,8,281,15089), (36913,15422,574,9,885,2383), (36277,16076,1228,9,159,13613),
     (35569,13982,30,7,191,39829), (35461,15998,638,10,233,4577), (35461,14279,455,9,347,5563),
     (35281,14729,393,11,2729,181), (34759,14594,770,9,149,13033), (34747,15977,361,8,283,14901),
     (34537,14447,367,8,339,11327), (34039,16172,300,9,727,2903), (33889,13007,79,7,251,27813),
     (33613,12953,793,7,197,35097), (33577,15371,11,10,157,6361), (33529,13154,98,8,107,32687),
     (33409,13244,444,9,137,12799), (33013,15893,405,7,241,33899), (33013,12680,136,8,491,6861),
     (32971,15683,67,8,327,12329), (32971,12818,18,9,431,3937), (32803,12923,1659,10,23,36767),
     (32779,14957,109,9,347,5541)]
    ((rows.find? (fun row => row.1 == p && row.2.1 == k)).getD (0,0,0,0,0,0)).2.2)
    _ rfl ?_
  rcases small with rfl|rfl|rfl|rfl <;> decide +kernel

end PFinite

open HexSieve

lemma cutoff {G k p t c : ℕ} (h : 64 ≤ G) (up : 2*p < 4*k+32*G-1)
    (et : t+144*G+3=4*p+12*k) (ec : t=5*c) (lc : 96*G-5 < c) :
    28*G ≤ k := by omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a373443_R2_H2_R1.H2 := by
  intro h₁ h₂ G k p q r s t w hg hG hk uk pp lp up pq eq pr er pw ew es et ht hv hz res hb hy
  by_contra fail
  obtain ⟨b,pb,eb,lb⟩ := hb
  have hs : 3 ∣ s := ⟨b,eb⟩
  let n := k*(2*k-1)+32*G*p
  obtain ⟨hu,hd⟩ := pair_shifts G k p s hg hG hk uk lp up es hs res.1 fail
  obtain ⟨seven,thirteen⟩ := sieve G k p s n hg hG hk uk lp up es hs rfl fail
  have seventeen := sieve17 G k p s n hg hG hk uk lp up es hs rfl fail
  obtain ⟨mod3,avoid,eventually⟩ := uniform G k p s n hg hG hk uk lp up es hs rfl res.1 fail
  obtain ⟨fst,snd⟩ := classify G k p q r s t b n hg hG hk uk pp lp pq eq pr er es pb eb et rfl res.2

  have bound : 1024 ≤ G := by
    by_contra! less
    obtain ⟨e,he⟩ := hg
    have lo : 6 ≤ e := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [←he]
      exact hG
    have high : e < 10 := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [←he]
      exact less
    have small : G=64 ∨ G=128 ∨ G=256 ∨ G=512 := by
      interval_cases e <;> norm_num at he <;> omega
    obtain ⟨u,eu,pu⟩ := hu
    obtain ⟨v,ev,pv⟩ := hd
    exact fail (PFinite.small hG small hk uk pp lp up pq eq pr er pw ew es et ht
      ⟨b,pb,eb,lb⟩ hy ⟨u,v,eu,ev,pu,pv⟩)
  apply fail
  rcases ht with pt|⟨c,pc,ec,lc⟩
  · exact h₁ G k p q r s t w hg bound hk uk pp lp up pq eq pr er pw ew es et hv hz
      ⟨b,pb,eb,lb⟩ hy hu hd ⟨mod3,avoid,eventually,seven,thirteen,seventeen⟩ pt (fst pt)
  · have ht : 5 ∣ t := ⟨c,ec⟩
    obtain ⟨a₁,a₂,a₃⟩ := five G k p s t hg hG hk uk lp up es hs et ht fail
    have large := cutoff hG up et ec lc
    exact h₂ G k p q r s t w hg bound hk uk pp lp up pq eq pr er pw ew es et hv hz
      ⟨b,pb,eb,lb⟩ hy hu hd ⟨mod3,avoid,eventually,seven,thirteen,seventeen⟩ ⟨c,pc,ec,lc⟩ large
      (snd ht) a₁ a₂ a₃

end OMA.R_oeis_a373443_R2_H2_R1_H2_R1
