import OMAReductions.R_oeis_a373443_R2_H1_R1

-- Reduction oeis-a373443.R2.H1.R1.H3.R1 of step oeis-a373443.R2.H1.R1.H3
-- Credit: @MonMothma1ABY

/-!
# Practical plus hexagonal exceptions in the upper factor-five branch

Source: https://oeis.org/A373443
Conjecture of Sai Teja Somu and Duc Van Khanh Tran, stated by darealpandaboi.
This continues our #362135 and #364408. See ddanila's earlier work on
residues and Ali Romman's multiplier argument.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons

The proof reuses our divisor covers from #364121, congruence and search
lemmas from #366634 and the flexible construction from #366765.
Source: https://github.com/lefttosolve2/open-math-agents/blob/8e874f0b15ba521ca3c805c8e67e5a5f40b18d03/reductions/oeis-a373443.R2.H2.R1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/09d8956b6aa5bc64d8e8099e09bc51485993f8fa/reductions/oeis-a373443.R2.H2.R1.H2.R1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/268b476094847a470ed1592ef19f57f5b165e751/reductions/oeis-a373443.R2.H2.R1.H1.R1.lean

Let H(x) = x(2x−1). The quotient at k+h/2 is five times a prime.
We prove that the quotient at k−h/2 must be prime. A factor seven
there would make the remainder practical. A factor five would give
two simple roots modulo five. Put T = h/32. For x = k+zT the equation
H(x) ≡ n modulo 125T forces z = 56 or 64 modulo 125 under the
nonrepresentation hypothesis. We lift 64 three more times. For each
new digit, a translate of x gives a practical remainder or the root
stays 64. At the final level every digit gives a representation.
One shift uses the entire divisor interval at 625 times a binary power.

The remaining root is double modulo five. In fact 5 divides 8n+1
exactly once, n is 2 modulo 3, and 8n+1 is a nonsquare modulo 7.
Four more quotients must be prime after division by five. A finite
check covers h through 8192. The two open cases depend on whether
the shift at k+7h/4 leaves a positive remainder.

The independent bound five_count applies to any set of exceptions
between 26h² and 32h² with square discriminant modulo five. Given
Q primes in each of three short intervals, a fourth moment gives
cardinality times Q² at most 300000 L⁶. No prime distribution estimate
is assumed in the individual nonresidue test.
-/

namespace OMA.R_oeis_a373443_R2_H1_R1_H3_R1
open OMA.S_oeis_a373443

-- The shift at k+7h/4 has nonpositive remainder.

def H1 : Prop :=
  ∀ h k p q r D L w s G : ℕ, (∃ e : ℕ, h=2^e) → 16384 ≤ h → h=4*G →
    15*G<2*k → k<2*h →
    p.Prime → k+31*G<p → p≤4*k+4*h-1 →
    q.Prime → 2*h<q → q≤14*h-5 → q%4=3 → q+4*k+2*h=2*p+1 →
    r.Prime → 6*h<r → 5*r+4*k+h=4*p+1 →
    w.Prime → h<w → w+12*k+9*h=4*p+3 →
    s.Prime → h<s → s+h+1=4*p+4*k →
    (∃ e : ℕ, D=2^e) → (∃ e : ℕ, L=2^e) → h=D*L → 2≤L → 8*L^2≤D → D≤32*L^2 →
    let n := k*(2*k-1)+2*h*p
    26*h^2 ≤ n → n ≤ 32*h^2 → n%3=2 → ¬IsSquare (8*(n : ZMod 7)+1) →
    (∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 3*h<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) →
    (∀ A t : ℕ, (∃ e : ℕ, A=2^e) → 5 ≤ A → t.Prime → 5<t → t ≤ 10*A →
      2*(5*A*t)^2 ≤ n → 5*n ≤ 11*(5*A*t)^2 → ¬IsSquare (8*(n : ZMod t)+1)) →
    (∃ u : ℕ, u.Prime ∧ 5*u+18*G+3=8*p+12*k) →
    8*p+7 ≤ 28*k+98*G →
    (4*k+2*h)%5=1 → (8*n+1)%5=0 → (8*n+1)%25 ≠ 0 →
    (∃ a : ℕ, a.Prime ∧ 5*a+121*G+11=16*p+44*k) →
    (∃ b : ℕ, b.Prime ∧ 5*b+G+1=16*p+4*k) →
    (∃ c : ℕ, c.Prime ∧ 5*c+36*k+81*G=16*p+9) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)

-- The shift at k+7h/4 has a prime quotient after removing five.

def H2 : Prop :=
  ∀ h k p q r D L w s G : ℕ, (∃ e : ℕ, h=2^e) → 16384 ≤ h → h=4*G →
    15*G<2*k → k<2*h →
    p.Prime → k+31*G<p → p≤4*k+4*h-1 →
    q.Prime → 2*h<q → q≤14*h-5 → q%4=3 → q+4*k+2*h=2*p+1 →
    r.Prime → 6*h<r → 5*r+4*k+h=4*p+1 →
    w.Prime → h<w → w+12*k+9*h=4*p+3 →
    s.Prime → h<s → s+h+1=4*p+4*k →
    (∃ e : ℕ, D=2^e) → (∃ e : ℕ, L=2^e) → h=D*L → 2≤L → 8*L^2≤D → D≤32*L^2 →
    let n := k*(2*k-1)+2*h*p
    26*h^2 ≤ n → n ≤ 32*h^2 → n%3=2 → ¬IsSquare (8*(n : ZMod 7)+1) →
    (∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 3*h<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) →
    (∀ A t : ℕ, (∃ e : ℕ, A=2^e) → 5 ≤ A → t.Prime → 5<t → t ≤ 10*A →
      2*(5*A*t)^2 ≤ n → 5*n ≤ 11*(5*A*t)^2 → ¬IsSquare (8*(n : ZMod t)+1)) →
    (∃ u : ℕ, u.Prime ∧ 5*u+18*G+3=8*p+12*k) →
    (∃ v : ℕ, v.Prime ∧ 12*G ≤ v+1 ∧ 5*v+28*k+98*G=8*p+7) →
    (4*k+2*h)%5=1 → (8*n+1)%5=0 → (8*n+1)%25 ≠ 0 →
    (∃ a : ℕ, a.Prime ∧ 5*a+121*G+11=16*p+44*k) →
    (∃ b : ℕ, b.Prime ∧ 5*b+G+1=16*p+4*k) →
    (∃ c : ℕ, c.Prime ∧ 5*c+36*k+81*G=16*p+9) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)

open Finset OMA.R_oeis_a373443_R2 OMA.R_oeis_a373443_R2_H1_R1.Upper


lemma hex_poly (x : ℕ) : x*(2*x-1)+x=2*x^2 := by
  rcases x with _|x
  · rfl
  · have h : 2*x.succ-1=2*x+1 := by omega
    rw [h]
    ring


lemma char_sum (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∑ a ∈ range p, quadraticChar (ZMod p) (8*(a : ZMod p)+1) = 0 := by
  have two : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have eight : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2^3 by norm_num]
    exact pow_ne_zero _ two
  have h : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  calc
    _ = ∑ x : ZMod p, quadraticChar (ZMod p) x := by
      refine sum_bij (fun a _ => 8*(a : ZMod p)+1) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a ha b hb eq
        have e := mul_left_cancel₀ eight (add_right_cancel eq)
        exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff a b p).mp e)
          (mem_range.mp ha) (mem_range.mp hb)
      · intro y _
        let z : ZMod p := (y-1)/8
        refine ⟨z.val,mem_range.mpr z.val_lt,?_⟩
        rw [ZMod.natCast_zmod_val]
        unfold z
        field_simp
        ring
    _ = 0 := MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one h)

lemma char_bd (p : ℕ) [Fact p.Prime] (x : ZMod p) : |quadraticChar (ZMod p) x| ≤ 1 := by
  by_cases h : x=0
  · simp [h]
  rcases quadraticChar_dichotomy h with h1|h1 <;> rw [h1] <;> norm_num

lemma char_neg (p n : ℕ) [Fact p.Prime] (h : ¬IsSquare (8*(n : ZMod p)+1)) :
    quadraticChar (ZMod p) (8*((n%p : ℕ) : ZMod p)+1) = -1 := by
  rw [show ((n%p : ℕ) : ZMod p)=n from
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq n p)]
  exact quadraticChar_neg_one_iff_not_isSquare.mpr h

theorem residue_three (h k p q r n : ℕ) (hg : ∃ e : ℕ, h=2^e) (hh : 200 ≤ h)
    (pp : p.Prime) (lp : 4*h<p) (pq : q.Prime) (lq : 2*h<q)
    (eq : q+4*k+2*h=2*p+1) (pr : r.Prime) (lr : h*5<r)
    (er : 5*r+4*k+h=4*p+1) (en : n=k*(2*k-1)+2*h*p) : n%3=2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have chk : ∀ g a z : ZMod 3, g ≠ 0 → z ≠ 0 →
      2*z+1-4*a-2*g ≠ 0 → 4*z+1-4*a-g ≠ 0 →
      2*a^2-a+2*g*z=2 := by decide +kernel
  have ng : (h : ZMod 3) ≠ 0 := by
    obtain ⟨e,rfl⟩ := hg
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (by decide)
  have np (a : ℕ) (pa : a.Prime) (ha : 3 < a) : (a : ZMod 3) ≠ 0 := by
    intro w
    have d := (ZMod.natCast_eq_zero_iff a 3).mp w
    exact ha.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pa).mp d)
  have cast {i j : ℕ} (h : i=j) : (i : ZMod 3)=j := congrArg (Nat.cast : ℕ → ZMod 3) h
  have cq := cast eq
  have cr := cast er
  have cn := cast en
  have hp := cast (hex_poly k)
  push_cast at cq cr cn hp
  have a := chk h k p ng (np p pp (by omega))
    (by rw [show 2*(p : ZMod 3)+1-4*k-2*h=q by linear_combination -cq]
        exact np q pq (by omega))
    (by rw [show 4*(p : ZMod 3)+1-4*k-h=5*r by linear_combination -cr]
        exact mul_ne_zero (by decide) (np r pr (by omega)))
  have hh' : (n : ZMod 3)=2 := by linear_combination cn + hp + a
  exact (ZMod.natCast_eq_natCast_iff n 2 3).mp (by simpa using hh')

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

/-- At binary scale G, a failed quotient 5a with a ≤ 110G must have
a prime whenever a is odd and coprime to three. For a ≤ 80G the latter
restriction is unnecessary, since a cofactor 15 already costs 450G. -/
lemma prime_five {G n j a : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 50 ≤ G)
    (eq : n=j*(2*j-1)+G*(5*a)) (odd : a%2=1) (hi : a ≤ 110*G)
    (n3 : ¬3 ∣ a ∨ a ≤ 80*G)
    (fail : ¬∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1)) :
    a.Prime ∧ 12*G-5 < a := by
  have bad : ¬IsPractical (G*(5*a)) := fun hf => fail ⟨_,j,hf,eq.trans (add_comm _ _)⟩
  have bound : 12*G-5 < a := by
    by_contra! h
    exact bad (extra hg (by decide) (by decide) (by omega) (by omega) (by omega))
  refine ⟨?_,bound⟩
  have cov : ∀ m : ℕ, m < 2*(G*5) →
      ∃ s ⊆ (G*5).divisors, ∑ d ∈ s, d = m :=
    fun m hm => prime_cover hg (by decide) (by decide) (by omega) m (by omega)
  rw [← mul_assoc] at bad
  by_contra np
  let p := a.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have sq : p^2 ≤ a := Nat.minFac_sq_le_self (by omega) np
  have small : p ≤ 2*(G*5) := by nlinarith
  obtain ⟨b,hb⟩ := Nat.minFac_dvd a
  change a = p*b at hb
  have bp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ (show 0 < a by omega) : 0 < p*b)
  have bound' : b ≤ 2*(G*5*p) := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    rw [← hb, show p*(2*(G*5*p))=10*G*p^2 by ring]
    have plo : 3 ≤ p := by
      have h := pp.two_le
      by_contra! h'
      rw [show p=2 by omega] at hb
      omega
    rcases n3 with h|h
    · have p4 : 4 ≤ p := by
        by_contra! h'
        rw [show p=3 by omega] at hb
        omega
      exact hi.trans (by nlinarith [Nat.mul_le_mul_left (10*G) (show 16 ≤ p^2 by nlinarith)])
    · exact h.trans (by nlinarith [Nat.mul_le_mul_left (10*G) (show 9 ≤ p^2 by nlinarith)])
  rw [hb,← mul_assoc] at bad
  have gp : 0 < G := by omega
  exact bad ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos gp (by decide)) pp.pos) bp, fun m hm =>
    extend_cover bp bound' (extend_cover pp.pos small cov) m (by omega)⟩

/-- Write h=4G. At the middle shift the stronger divisor cover increases
the lower bound on r. Since r is prime, the candidate 24G−3 is excluded. -/
lemma middle {G k p r : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 50 ≤ G)
    (rp : r.Prime) (mid : 5*r+4*k+4*G=4*p+1)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1)) :
    24*G<r ∧ k+31*G<p := by
  have hd : ∃ e : ℕ, 2*G=2^e := by
    obtain ⟨e,rfl⟩ := hg
    exact ⟨e+1,by rw [pow_succ,mul_comm]⟩
  have high : 24*G-5 < r := by
    by_contra! h
    refine fail ⟨_,k+2*G,extra hd (by decide : Nat.Prime 5) (by decide)
      (by omega) rp.pos (by omega),?_⟩
    rw [hex_add k (2*G) (by omega)]
    have e : 4*p=5*r+(4*k+2*(2*G)-1) := by omega
    linear_combination 2*G*e
  have nd : ¬3 ∣ r := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp dv
    omega
  have ee : r=24*G-3 ∨ 24*G<r := by omega
  rcases ee with ee|ee
  · exfalso; apply nd; omega
  · omega

/-- At k−3G a factor three is impossible by comparison with p.
At k+7G an even stronger size bound saves this comparison. -/
theorem dichotomy {G k p r : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 50 ≤ G)
    (kh : k < 8*G) (pp : p.Prime) (up : p ≤ 4*k+16*G-1)
    (rp : r.Prime) (mid : 5*r+4*k+4*G=4*p+1)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1)) :
    24*G<r ∧ k+31*G<p ∧ 15*G<2*k ∧
    (∃ u : ℕ, u.Prime ∧ 5*u+18*G+3=8*p+12*k) ∧
    (8*p+7 ≤ 28*k+98*G ∨
      ∃ v : ℕ, v.Prime ∧ 12*G ≤ v+1 ∧ 5*v+28*k+98*G=8*p+7) := by
  obtain ⟨hr,hp⟩ := middle hg lo rp mid fail
  have k3 : 3*G < k := by omega
  have pn : ¬3 ∣ p := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dv
    omega
  let u := (8*p+12*k-(18*G+3))/5
  have eu : 5*u+18*G+3=8*p+12*k := by unfold u; omega
  have pu : u.Prime := by
    refine (prime_five hg lo (j:=k-3*G) ?_ (by omega) (by omega)
      (Or.inl (by omega)) fail).1
    have e := hex_add (k-3*G) (3*G) (by omega)
    rw [show k-3*G+3*G=k by omega] at e
    rw [e]
    have aux : 8*p+3*(4*(k-3*G)+2*(3*G)-1)=5*u := by omega
    linear_combination G*aux
  by_cases h : 8*p+7 ≤ 28*k+98*G
  · exact ⟨hr,hp,by omega,⟨u,pu,eu⟩,Or.inl h⟩
  let v := (8*p+7-(28*k+98*G))/5
  have ev : 5*v+28*k+98*G=8*p+7 := by unfold v; omega
  have pv : v.Prime ∧ 12*G-5 < v := by
    refine prime_five hg lo (j:=k+7*G) ?_ (by omega) (by omega)
      (Or.inr (by omega)) fail
    rw [hex_add k (7*G) (by omega)]
    have aux : 8*p=5*v+7*(4*k+2*(7*G)-1) := by omega
    linear_combination G*aux
  have ge : 2 ∣ G := by
    obtain ⟨e,rfl⟩ := hg
    cases e with
    | zero => simp at lo
    | succ e => rw [pow_succ]; exact dvd_mul_left _ _
  have hv : 12*G ≤ v+1 := by omega
  refine ⟨hr,hp,?_,⟨u,pu,eu⟩,Or.inr ⟨v,pv.1,hv,ev⟩⟩
  by_contra! hk
  have kv : 2*k=15*G-2 := by omega
  have pe : p=46*G-5 := by omega
  have dv : 11 ∣ u := by
    refine ⟨8*G-1,?_⟩
    omega
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pu).mp dv
  omega

/-- Seven is impossible as the cofactor at k−2G. Its full divisor
cover requires a quotient larger than the whole available interval. -/
lemma no_seven {G k p d s : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 50 ≤ G)
    (kh : k < 8*G) (lk : 15*G < 2*k) (up : p ≤ 4*k+16*G-1)
    (left : d*s+4*G+1=4*p+4*k)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1)) :
    d ≠ 7 := by
  rintro rfl
  have hd : ∃ e : ℕ, 2*G=2^e := by
    obtain ⟨e,rfl⟩ := hg
    exact ⟨e+1,by rw [pow_succ,mul_comm]⟩
  refine fail ⟨_,k-2*G,extra hd (by decide : Nat.Prime 7) (by decide)
    (by omega) (show 0 < s by omega) (by omega),?_⟩
  have e := hex_add (k-2*G) (2*G) (by omega)
  rw [show k-2*G+2*G=k by omega] at e
  rw [e]
  have aux : 4*p+(4*(k-2*G)+2*(2*G)-1)=7*s := by omega
  linear_combination 2*G*aux

/-- With a second factor five at k−2G the shifts k+3G and k−7G
also yield prime quotients. The last quotient cannot be divisible
by three, by comparison with r. -/
lemma two_more {G k p r s : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 50 ≤ G)
    (kh : k < 8*G) (lk : 15*G < 2*k) (up : p ≤ 4*k+16*G-1)
    (rp : r.Prime) (hr : 24*G < r) (mid : 5*r+4*k+4*G=4*p+1)
    (left : 5*s+4*G+1=4*p+4*k)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1)) :
    (∃ a : ℕ, a.Prime ∧ 5*a+12*k+18*G=8*p+3) ∧
    (∃ b : ℕ, b.Prime ∧ 5*b+98*G+7=8*p+28*k) := by
  constructor
  · let a := (8*p+3-(12*k+18*G))/5
    have ea : 5*a+12*k+18*G=8*p+3 := by unfold a; omega
    refine ⟨a,?_,ea⟩
    refine (prime_five hg lo (j:=k+3*G) ?_ (by omega) (by omega)
      (Or.inr (by omega)) fail).1
    rw [hex_add k (3*G) (by omega)]
    have aux : 8*p=5*a+3*(4*k+2*(3*G)-1) := by omega
    linear_combination G*aux
  · have rn : ¬3 ∣ r := by
      intro dv
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp dv
      omega
    let b := (8*p+28*k-(98*G+7))/5
    have eb : 5*b+98*G+7=8*p+28*k := by unfold b; omega
    refine ⟨b,?_,eb⟩
    refine (prime_five hg lo (j:=k-7*G) ?_ (by omega) (by omega)
      (Or.inl (by omega)) fail).1
    have e := hex_add (k-7*G) (7*G) (by omega)
    rw [show k-7*G+7*G=k by omega] at e
    rw [e]
    have aux : 8*p+7*(4*(k-7*G)+2*(7*G)-1)=5*b := by omega
    linear_combination G*aux

end UFive

namespace UFive
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- At half the previous scale the quotient bound is four times larger.
For the double root modulo five, the three new quotients after removing
the forced five are prime to both three and five. -/
lemma prime_half {G n j a : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 25 ≤ G)
    (eq : n=j*(2*j-1)+G*(5*a)) (odd : a%2=1) (hi : a ≤ 400*G)
    (n3 : ¬3 ∣ a) (n5 : ¬5 ∣ a)
    (fail : ¬∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1)) :
    a.Prime ∧ 12*G-5 < a := by
  have bad : ¬IsPractical (G*(5*a)) := fun hf => fail ⟨_,j,hf,eq.trans (add_comm _ _)⟩
  have bound : 12*G-5 < a := by
    by_contra! h
    exact bad (extra hg (by decide) (by decide) (by omega) (by omega) (by omega))
  refine ⟨?_,bound⟩
  have cov : ∀ m : ℕ, m < 2*(G*5) →
      ∃ s ⊆ (G*5).divisors, ∑ d ∈ s, d = m :=
    fun m hm => prime_cover hg (by decide) (by decide) (by omega) m (by omega)
  rw [← mul_assoc] at bad
  by_contra np
  let p := a.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have sq : p^2 ≤ a := Nat.minFac_sq_le_self (by omega) np
  have small : p ≤ 2*(G*5) := by nlinarith
  obtain ⟨b,hb⟩ := Nat.minFac_dvd a
  change a = p*b at hb
  have bp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ (show 0 < a by omega) : 0 < p*b)
  have bound' : b ≤ 2*(G*5*p) := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    rw [← hb, show p*(2*(G*5*p))=10*G*p^2 by ring]
    have large : 7 ≤ p := by
      have h := pp.two_le
      by_contra! tiny
      interval_cases p <;> omega
    exact hi.trans (by nlinarith [Nat.mul_le_mul_left (10*G) (show 49 ≤ p^2 by nlinarith)])
  rw [hb,← mul_assoc] at bad
  have gp : 0 < G := by omega
  exact bad ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos gp (by decide)) pp.pos) bp, fun m hm =>
    extend_cover bp bound' (extend_cover pp.pos small cov) m (by omega)⟩

/-- For the double root use F=G/2 and move by −11F, −F and +9F.
After removing the forced five each quotient is congruent to 4r modulo
five, and its residue modulo three is governed by r, q or p. -/
lemma three_more {G k p q r : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 50 ≤ G)
    (kh : k < 8*G) (lk : 15*G < 2*k) (pp : p.Prime) (up : p ≤ 4*k+16*G-1)
    (qp : q.Prime) (eq : q+4*k+8*G=2*p+1)
    (rp : r.Prime) (hr : 24*G < r) (mid : 5*r+4*k+4*G=4*p+1)
    (dbl : (k+2*G)%5=4)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1)) :
    (∃ a : ℕ, a.Prime ∧ 5*a+121*G+11=16*p+44*k) ∧
    (∃ b : ℕ, b.Prime ∧ 5*b+G+1=16*p+4*k) ∧
    (∃ c : ℕ, c.Prime ∧ 5*c+36*k+81*G=16*p+9) := by
  obtain ⟨F,hf,hG⟩ : ∃ F : ℕ, (∃ e : ℕ, F=2^e) ∧ G=2*F := by
    obtain ⟨e,rfl⟩ := hg
    cases e with
    | zero => simp at lo
    | succ e => exact ⟨2^e,⟨e,rfl⟩,by rw [pow_succ,mul_comm]⟩
  have f : 25 ≤ F := by omega
  have nr : ¬5 ∣ r := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) rp).mp dv
    omega
  have not3 (m : ℕ) (hp : m.Prime) (hm : 3 < m) : ¬3 ∣ m := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp dv
    omega
  refine ⟨?_,?_,?_⟩
  · have rn := not3 r rp (by omega)
    let a := (16*p+44*k-(121*G+11))/5
    have ea : 5*a+121*G+11=16*p+44*k := by unfold a; omega
    refine ⟨a,?_,ea⟩
    refine (prime_half hf f (j:=k-11*F) ?_ (by omega) (by omega)
      (by omega) (by omega) fail).1
    have e := hex_add (k-11*F) (11*F) (by omega)
    rw [show k-11*F+11*F=k by omega] at e
    rw [e,hG]
    have aux : 16*p+11*(4*(k-11*F)+2*(11*F)-1)=5*a := by omega
    linear_combination F*aux
  · have qn := not3 q qp (by omega)
    let b := (16*p+4*k-(G+1))/5
    have eb : 5*b+G+1=16*p+4*k := by unfold b; omega
    refine ⟨b,?_,eb⟩
    refine (prime_half hf f (j:=k-F) ?_ (by omega) (by omega)
      (by omega) (by omega) fail).1
    have e := hex_add (k-F) F (by omega)
    rw [show k-F+F=k by omega] at e
    rw [e,hG]
    have aux : 16*p+(4*(k-F)+2*F-1)=5*b := by omega
    linear_combination F*aux
  · have pn := not3 p pp (by omega)
    let c := (16*p+9-(36*k+81*G))/5
    have ec : 5*c+36*k+81*G=16*p+9 := by unfold c; omega
    refine ⟨c,?_,ec⟩
    refine (prime_half hf f (j:=k+9*F) ?_ (by omega) (by omega)
      (by omega) (by omega) fail).1
    rw [hex_add k (9*F) (by omega),hG]
    have aux : 16*p=5*c+9*(4*k+2*(9*F)-1) := by omega
    linear_combination F*aux

end UFive

namespace UFive
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- A forced factor five at scale F excludes seven in the same
quotient. Otherwise adjoining 35 gives enough room for the remainder. -/
lemma no35 {F n a j : ℕ} (hf : ∃ e : ℕ, F=2^e) (lo : 25 ≤ F)
    (eq : n=j*(2*j-1)+F*a) (d5 : 5 ∣ a) (pos : 0 < a) (hi : a ≤ 2450*F)
    (fail : ¬∃ x y : ℕ, IsPractical x ∧ n=x+y*(2*y-1)) : ¬7 ∣ a := by
  intro d7
  obtain ⟨b,eb⟩ : 35 ∣ a := by omega
  have cov : ∀ m : ℕ, m < 2*F → ∃ s ⊆ F.divisors, ∑ d ∈ s, d = m := by
    obtain ⟨e,rfl⟩ := hf
    exact binary_cover _
  have bp : 0 < b := by omega
  have ub : b ≤ 2*(F*35) := by omega
  rw [eb,← mul_assoc] at eq
  refine fail ⟨F*35*b,j,⟨Nat.mul_pos (by omega) bp,?_⟩,eq.trans (add_comm _ _)⟩
  exact fun m hm => extend_cover bp ub (extend_cover (by decide) (by omega) cov) m (by omega)

/-- Relative to the half-scale F=G/2 the seven shifts
0, 8, 9, −4, 4, 12, −1 run through all residues modulo seven.
At 9 and −1 the forced factor five excludes an additional seven. -/
lemma seven_shifts {G k p q r w d s : ℕ} (hg : ∃ e : ℕ, G=2^e) (lo : 50 ≤ G)
    (kh : k < 8*G) (lk : 15*G < 2*k) (pp : p.Prime) (up : p ≤ 4*k+16*G-1)
    (qp : q.Prime) (eq : q+4*k+8*G=2*p+1)
    (rp : r.Prime) (hr : 24*G < r) (mid : 5*r+4*k+4*G=4*p+1)
    (wp : w.Prime) (ew : w+12*k+36*G=4*p+3)
    (sp : s.Prime) (left : d*s+4*G+1=4*p+4*k) (ds : d=1 ∨ d=5)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1)) :
    ∀ i : ℕ, i<7 → ¬ 16*p+i ≡ i*(4*k+i*G) [MOD 7] := by
  obtain ⟨F,hf,hG⟩ : ∃ F : ℕ, (∃ e : ℕ, F=2^e) ∧ G=2*F := by
    obtain ⟨e,rfl⟩ := hg
    cases e with
    | zero => simp at lo
    | succ e => exact ⟨2^e,⟨e,rfl⟩,by rw [pow_succ,mul_comm]⟩
  have f : 25 ≤ F := by omega
  have nd (m : ℕ) (hp : m.Prime) (hm : 7 < m) : ¬7 ∣ m := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp dv
    omega
  have pn := nd p pp (by omega)
  have qn := nd q qp (by omega)
  have rn := nd r rp (by omega)
  have wn := nd w wp (by omega)
  have sn : ¬7 ∣ d*s := by
    have := nd s sp (by rcases ds with h|h <;> subst d <;> omega)
    rcases ds with h|h <;> subst d <;> omega
  let a := 16*p+9-(36*k+81*G)
  have ea : a+36*k+81*G=16*p+9 := by unfold a; omega
  have an : ¬7 ∣ a := by
    refine no35 hf f (j:=k+9*F) ?_ (by omega) (by omega) (by omega) fail
    rw [hex_add k (9*F) (by omega),hG]
    have aux : 16*p=a+9*(4*k+2*(9*F)-1) := by omega
    linear_combination F*aux
  let b := 16*p+4*k-(G+1)
  have eb : b+G+1=16*p+4*k := by unfold b; omega
  have bn : ¬7 ∣ b := by
    refine no35 hf f (j:=k-F) ?_ (by omega) (by omega) (by omega) fail
    have e := hex_add (k-F) F (by omega)
    rw [show k-F+F=k by omega] at e
    rw [e,hG]
    have aux : 16*p+(4*(k-F)+2*F-1)=b := by omega
    linear_combination F*aux
  intro i hi
  unfold Nat.ModEq
  interval_cases i <;> omega

/-- The seven excluded shifts amount to a quadratic nonresidue,
since the shift to the square root is invertible in the field modulo seven. -/
lemma seven_nonresidue {G k p : ℕ} (hg : ∃ e : ℕ, G=2^e) (hk : 0 < k)
    (test : ∀ i : ℕ, i<7 → ¬ 16*p+i ≡ i*(4*k+i*G) [MOD 7]) :
    ¬ IsSquare ((8*(k*(2*k-1)+8*G*p)+1 : ℕ) : ZMod 7) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have gn : (G : ZMod 7) ≠ 0 := by
    obtain ⟨e,rfl⟩ := hg
    push_cast
    exact pow_ne_zero _ (by decide)
  rintro ⟨z,hz⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)] at hz
  push_cast at hz
  let i : ZMod 7 := (z-(4*k-1))/(2*G)
  have iz : z = (4*k-1)+i*(2*G) := by
    unfold i
    rw [div_mul_cancel₀ _ (mul_ne_zero (by decide) gn)]
    ring
  rw [iz] at hz
  apply test i.val (ZMod.val_lt i)
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  apply mul_left_cancel₀ (show (4:ZMod 7)*G ≠ 0 from mul_ne_zero (by decide) gn)
  linear_combination hz

lemma seven_residues {n : ℕ} (ns : ¬ IsSquare ((8*n+1 : ℕ) : ZMod 7)) :
    (8*n+1)%7=3 ∨ (8*n+1)%7=5 ∨ (8*n+1)%7=6 := by
  have no (z : ℕ) : (8*n+1)%7 ≠ (z*z)%7 := by
    intro h
    exact ns ⟨z,by simpa using (ZMod.natCast_eq_natCast_iff (8*n+1) (z*z) 7).mpr h⟩
  have h0 := no 0
  have h1 := no 1
  have h2 := no 2
  have h3 := no 3
  omega

end UFive

namespace Shell

/-- The two surviving lower-shift cofactors have distinct behavior modulo
five. In the ramified case the prime r makes the valuation exactly one. -/
theorem classify {h k p q r w d s n : ℕ} (hg : ∃ e : ℕ, h=2^e) (hh : 200 ≤ h)
    (pp : p.Prime) (lp : 4*h<p) (pq : q.Prime) (lq : 2*h<q)
    (eq : q+4*k+2*h=2*p+1) (pr : r.Prime) (lr : h*5<r)
    (er : 5*r+4*k+h=4*p+1) (pw : w.Prime) (lw : h<w)
    (ew : w+12*k+9*h=4*p+3) (ps : s.Prime) (ls : h*d<s)
    (es : d*s+h+1=4*p+4*k) (dd : d=1 ∨ d=5) (en : n=k*(2*k-1)+2*h*p) :
    (d=1 → (4*k+2*h)%5=1 ∧ (8*n+1)%5=0 ∧ (8*n+1)%25 ≠ 0) ∧
    (d=5 → k%5=4 ∧ 8*(n : ZMod 5)+1 ≠ 0) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have chk : ∀ g a z : ZMod 5, g ≠ 0 → z ≠ 0 →
      2*z+1-4*a-2*g ≠ 0 → 4*z+1-4*a-g = 0 → 4*z+3-12*a-9*g ≠ 0 →
      (4*z+4*a-g-1 ≠ 0 → 4*a+2*g=1) ∧
      (4*z+4*a-g-1 = 0 → a=4 ∧ 4*a+2*g ≠ 1) := by decide +kernel
  have ng : (h : ZMod 5) ≠ 0 := by
    obtain ⟨e,rfl⟩ := hg
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (by decide)
  have np (a : ℕ) (pa : a.Prime) (ha : 5 < a) : (a : ZMod 5) ≠ 0 := by
    intro ha0
    exact ha.ne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pa).mp
      ((ZMod.natCast_eq_zero_iff a 5).mp ha0))
  have disc : 8*n+1+2*(4*k+2*h)=(4*k+2*h)^2+1+20*h*r := by
    linear_combination 8*en + 8*(hex_poly k) - 4*h*er
  have cast {i j : ℕ} (h : i=j) : (i : ZMod 5)=j := congrArg (Nat.cast : ℕ → ZMod 5) h
  have cq := cast eq
  have cr := cast er
  have cw := cast ew
  have cs := cast es
  have cd := cast disc
  push_cast at cq cr cw cs cd
  have z5 : (5 : ZMod 5) = 0 := by decide
  have cases5 := chk h k p ng (np p pp (by omega))
    (by rw [show 2*(p : ZMod 5)+1-4*k-2*h=q by linear_combination -cq]
        exact np q pq (by omega))
    (by linear_combination -cr + (r : ZMod 5)*z5)
    (by rw [show 4*(p : ZMod 5)+3-12*k-9*h=w by linear_combination -cw]
        exact np w pw (by omega))
  have ds : 4*(p : ZMod 5)+4*k-h-1=d*s := by linear_combination -cs
  rw [ds] at cases5
  have ns := np s ps (by rcases dd with h|h <;> rw [h] at ls <;> omega)
  constructor
  · intro e
    have lin := cases5.1 (by simpa [e] using ns)
    have mod5 : (4*k+2*h)%5=1 :=
      (ZMod.natCast_eq_natCast_iff (4*k+2*h) 1 5).mp (by push_cast; exact lin)
    obtain ⟨a,ha⟩ : ∃ a : ℕ, 4*k+2*h = 5*a+1 := ⟨(4*k+2*h)/5,by omega⟩
    rw [ha] at disc
    have expr : 8*n+1=25*a^2+5*(4*h*r) := by linarith only [disc]
    have nr := np r pr (by omega)
    have nd : ¬5 ∣ 4*h*r := by
      intro dv
      have hu := (ZMod.natCast_eq_zero_iff _ _).mpr dv
      push_cast at hu
      exact mul_ne_zero (mul_ne_zero (by decide) ng) nr hu
    exact ⟨mod5,by omega,by omega⟩
  · intro e
    obtain ⟨lk,ne⟩ := cases5.2 (by rw [e,Nat.cast_ofNat,z5,zero_mul])
    refine ⟨(ZMod.natCast_eq_natCast_iff k 4 5).mp (by simpa using lk),?_⟩
    intro bad
    have square : (4*(k : ZMod 5)+2*h-1)^2=0 := by
      linear_combination -cd + bad - 4*(h : ZMod 5)*r*z5
    exact ne (sub_eq_zero.mp (sq_eq_zero_iff.mp square))

end Shell

namespace UFive

/-- Lift a simple root from modulus m to modulus 5m. The linear
correction lives in the field modulo five. -/
lemma lift_step {D k p z m : ℕ} (dn : (D : ZMod 5) ≠ 0)
    (hk : (k : ZMod 5) = 4) (dm : 5 ∣ m)
    (hz : z < m) (zn : (z : ZMod 5) ≠ 0)
    (root : 64*p+z ≡ z*(4*k+2*z*D) [MOD m]) :
    ∃ y : ℕ, y < m*5 ∧ y%5=z%5 ∧ (∃ a : ℕ, a<5 ∧ y=z+m*a) ∧ 64*p+y ≡ y*(4*k+2*y*D) [MOD m*5] := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A := 64*p+z
  let B := z*(4*k+2*z*D)
  let a := A/m
  let b := B/m
  let L : ZMod 5 := 4*k+4*z*D-1
  have ln : L ≠ 0 := by
    have le : L = 4*z*D := by
      unfold L
      rw [hk]
      rw [show (4:ZMod 5)*4=1 by decide]
      ring
    rw [le]
    exact mul_ne_zero (mul_ne_zero (by decide) zn) dn
  let j : ZMod 5 := ((a : ZMod 5)-b)/L
  have mj : (m : ZMod 5) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff m 0 5).mpr (Nat.modEq_zero_iff_dvd.mpr dm)
  have adj : a+j.val ≡ b+j.val*(4*k+4*z*D+2*m*j.val*D) [MOD 5] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val,mj]
    have eq : j*L=a-b := div_mul_cancel₀ _ ln
    unfold L at eq
    linear_combination -eq
  refine ⟨z+m*j.val,?_,?_,⟨j.val,ZMod.val_lt j,rfl⟩,?_⟩
  · have := Nat.mul_le_mul_left m (show j.val ≤ 4 from Nat.le_of_lt_succ (ZMod.val_lt j))
    omega
  · rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd dm]
    simp
  · change A%m=B%m at root
    calc
      64*p+(z+m*j.val) = A%m + m*(a+j.val) := by
        unfold a
        rw [mul_add,← add_assoc (A%m),Nat.mod_add_div]
        unfold A
        ring
      _ ≡ A%m + m*(b+j.val*(4*k+4*z*D+2*m*j.val*D)) [MOD m*5] :=
        (adj.mul_left' m).add_left _
      _ = (z+m*j.val)*(4*k+2*(z+m*j.val)*D) := by
        unfold b
        rw [root,mul_add,←add_assoc,Nat.mod_add_div]
        unfold B
        ring

/-- The two simple roots ±1 modulo five lift twice. -/
theorem lift125 {D k p t : ℕ} (hd : ∃ e : ℕ, D=2^e) (hk : k%5=4)
    (hp : p%5=(8*D)%5) (ht : t=1 ∨ t=4) :
    ∃ z : ℕ, z<125 ∧ z%5=t ∧ 64*p+z ≡ z*(4*k+2*z*D) [MOD 125] := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have dn : (D : ZMod 5) ≠ 0 := by
    obtain ⟨e,rfl⟩ := hd
    push_cast
    exact pow_ne_zero _ (by decide)
  have ke : (k : ZMod 5)=4 := by
    simpa using (ZMod.natCast_eq_natCast_iff k 4 5).mpr hk
  have pe : (p : ZMod 5)=8*D := by
    simpa using (ZMod.natCast_eq_natCast_iff p (8*D) 5).mpr hp
  have tn : (t : ZMod 5) ≠ 0 := by rcases ht with rfl|rfl <;> decide
  have root : 64*p+t ≡ t*(4*k+2*t*D) [MOD 5] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ke,pe]
    have ts : (t : ZMod 5)^2=1 := by rcases ht with rfl|rfl <;> decide
    rw [← mul_assoc (64 : ZMod 5),show (64:ZMod 5)*8=2 by decide,
      show (4:ZMod 5)*4=1 by decide]
    linear_combination -2*(D : ZMod 5)*ts
  obtain ⟨y,hy,ey,_,ry⟩ := lift_step dn ke (by decide) (by omega) tn root
  have yn : (y : ZMod 5) ≠ 0 := ((ZMod.natCast_eq_natCast_iff y t 5).mpr ey).symm ▸ tn
  obtain ⟨z,hz,ez,_,rz⟩ := lift_step dn ke (by decide) hy yn ry
  exact ⟨z,hz,by omega,rz⟩

end UFive

namespace UFive
open Finset OMA.R_oeis_a373443_R2

/-- The new divisors have a further factor of 5, so all of the
previous divisor sums can be combined with a scaled binary sum. -/
lemma add_five_layer {D A L : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 64 ≤ D)
    (pa : 0 < A) (gap : 5*A ≤ (2*D-1)*L+1)
    (cov : ∀ i : ℕ, i ≤ (2*D-1)*L → ∃ r ⊆ (D*A).divisors, ∑ d ∈ r, d = i)
    (m : ℕ) (hm : m ≤ (2*D-1)*(L+5*A)) :
    ∃ u ⊆ (D*(5*A)).divisors, ∑ d ∈ u, d = m := by
  have ta : 0 < 5*A := by omega
  let j := min (m/(5*A)) (2*D-1)
  have small : j < 2*D := by unfold j; omega
  have le : 5*A*j ≤ m :=
    (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  have rem : m-5*A*j ≤ (2*D-1)*L := by
    unfold j
    rcases le_total (m/(5*A)) (2*D-1) with h | h
    · rw [min_eq_left h]
      have := Nat.mod_add_div m (5*A)
      have := Nat.mod_lt m ta
      omega
    · rw [min_eq_right h, mul_comm (5*A)]
      rw [mul_add] at hm
      omega
  obtain ⟨r,hr,er⟩ := cov _ rem
  obtain ⟨e,he⟩ := hd
  have bin := binary_cover e
  rw [← he] at bin
  obtain ⟨s,hs,es⟩ := bin j small
  have dis : Disjoint r (s.image (fun x => 5*A*x)) := by
    rw [disjoint_left]
    intro x hx hmem
    obtain ⟨y,_,rfl⟩ := mem_image.mp hmem
    have div : 5*A ∣ D*A :=
      (Nat.dvd_mul_right _ y).trans (Nat.dvd_of_mem_divisors (hr hx))
    have d5 : 5 ∣ D := Nat.dvd_of_mul_dvd_mul_right pa div
    rw [he] at d5
    exact (show ¬5 ∣ 2 by decide) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow d5)
  refine ⟨r ∪ s.image (fun x => 5*A*x), ?_, ?_⟩
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, (Nat.mul_pos (show 0 < D by omega) ta).ne'⟩
    rcases mem_union.mp hx with h|h
    · exact (Nat.dvd_of_mem_divisors (hr h)).trans (Nat.mul_dvd_mul_left D (Nat.dvd_mul_left A 5))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rw [mul_comm D]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hs hy))
  · rw [sum_union dis, sum_image, ← mul_sum, er, es, Nat.sub_add_cancel le]
    exact fun _ _ _ _ eq => Nat.mul_left_cancel ta eq

lemma full625 {D : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 64 ≤ D)
    (m : ℕ) (hm : m ≤ (2*D-1)*781) :
    ∃ s ⊆ (D*625).divisors, ∑ d ∈ s, d = m := by
  have base (i : ℕ) (hi : i ≤ (2*D-1)*1) :
      ∃ s ⊆ (D*1).divisors, ∑ d ∈ s, d = i := by
    obtain ⟨e,rfl⟩ := hd
    rw [mul_one]
    exact binary_cover e i (by omega)
  have c5 := add_five_layer hd lo (by decide : 0 < 1) (L:=1) (by omega) base
  have c25 := add_five_layer hd lo (by decide : 0 < 5) (L:=6) (by omega) c5
  have c125 := add_five_layer hd lo (by decide : 0 < 25) (L:=31) (by omega) c25
  exact add_five_layer hd lo (by decide : 0 < 125) (L:=156) (by omega) c125 m hm

end UFive

namespace UFive
open OMA.R_oeis_a373443_R2

/-- Cancel the scale D in the gap at k+137D. Only at D=64
do we need the two congruences to sharpen the linear estimate. -/
theorem tight {D k p n : ℕ} (hd : ∃ i : ℕ, D=2^i) (lo : 64 ≤ D)
    (lk : 480*D < k) (uk : k < 488*D) (up : 8*p+7 ≤ 28*k+6272*D)
    (km : (4*k+1920*D)%125=1) (pm : (p+896*D)%125=0)
    (en : n=k*(2*k-1)+512*D*p) :
    n ≤ (k+137*D)*(2*(k+137*D)-1)+625*D*((2*D-1)*781+1) := by
  have gap : 512*p ≤ 137*(4*k+2*(137*D)-1)+625*((2*D-1)*781+1) := by
    by_cases h : 128 ≤ D
    · clear * - up uk h lk
      omega
    have e : D=64 := by
      clear * - hd lo h
      obtain ⟨i,rfl⟩ := hd
      by_cases hi : i ≤ 6
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) hi
        omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ i by omega)
        omega
    clear * - km pm up uk e
    subst D
    have kmod : k%125=124 := by
      clear * - km
      have h : 4*k+1920*64 ≡ 1 [MOD 125] := km
      have aux := h.mul_left 94
      rw [show 94*(4*k+1920*64) = (k+95)+125*(3*k+92405) by ring] at aux
      unfold Nat.ModEq at aux
      rw [Nat.add_mul_mod_self_left] at aux
      omega
    clear km
    by_cases top : k=31124
    · subst k
      have hp : p ≤ 159031 := by omega
      omega
    · clear pm
      have hk : k ≤ 30999 := by omega
      omega
  clear * - en lo gap
  rw [en,hex_add k (137*D) (by omega),add_assoc]
  apply Nat.add_le_add_left
  calc
    512*D*p = D*(512*p) := by ring
    _ ≤ D*(137*(4*k+2*(137*D)-1)+625*((2*D-1)*781+1)) := Nat.mul_le_mul_left D gap
    _ = _ := by ring

end UFive

namespace Fourth
open Finset OMA.R_oeis_a373443_R2_H1_R1.Upper

lemma unit_product {x y : ℤ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul hx hy (abs_nonneg _) (by decide : (0:ℤ) ≤ 1)

/-- One zero mean is enough to cancel each full period in the CRT sum. -/
lemma single_cross {p r B : ℕ} (cp : p.Coprime r) (hp : 0 < p) (hr : 0 < r)
    (f g : ℕ → ℤ) (zf : ∑ a ∈ range p, f a = 0)
    (bf : ∀ a, |f a| ≤ 1) (bg : ∀ a, |g a| ≤ 1) :
    (∑ n ∈ range B, f (n%p) * g (n%r)) ≤ ((p*r : ℕ) : ℤ) := by
  have hz : (∑ a ∈ range (p*r), f (a%p) * g (a%r)) = 0 := by
    rw [pair_sum cp hp hr, zf, zero_mul]
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases h : p*r ≤ B
    · have lt : B-p*r < B := by have := Nat.mul_pos hp hr; omega
      rw [← Nat.add_sub_of_le h, sum_range_add, hz, zero_add]
      simp only [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_right]
      exact ih _ lt
    · calc
        _ ≤ ∑ _n ∈ range B, (1:ℤ) :=
          sum_le_sum fun _ _ => (le_abs_self _).trans (unit_product (bf _) (bg _))
        _ = B := by simp
        _ ≤ _ := by exact_mod_cast (not_le.mp h).le

lemma single_quad {P : Finset ℕ} {L B : ℕ} {f : ℕ → ℕ → ℤ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≤ L)
    (mean : ∀ p ∈ P, ∑ a ∈ range p, f p a = 0)
    (bd : ∀ p ∈ P, ∀ a, |f p a| ≤ 1)
    {i j k l : ℕ} (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (hl : l ∈ P)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) :
    (∑ n ∈ range B, f i (n%i) * (f j (n%j) * (f k (n%k) * f l (n%l)))) ≤ (L:ℤ)^4 := by
  let g := fun n => f j (n%j) * (f k (n%k) * f l (n%l))
  have per (n : ℕ) : g (n%(j*k*l)) = g n := by
    have jdvd : j ∣ j*k*l := (Nat.dvd_mul_right j k).trans (Nat.dvd_mul_right _ _)
    have kdvd : k ∣ j*k*l := (Nat.dvd_mul_left k j).trans (Nat.dvd_mul_right _ _)
    simp only [g, Nat.mod_mod_of_dvd _ jdvd, Nat.mod_mod_of_dvd _ kdvd,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left l (j*k))]
  obtain ⟨pi,ui⟩ := pr i hi
  obtain ⟨pj,uj⟩ := pr j hj
  obtain ⟨pk,uk⟩ := pr k hk
  obtain ⟨pl,ul⟩ := pr l hl
  have cp : i.Coprime (j*k*l) := (((Nat.coprime_primes pi pj).mpr ij).mul_right
    ((Nat.coprime_primes pi pk).mpr ik)).mul_right ((Nat.coprime_primes pi pl).mpr il)
  have bg (n : ℕ) : |g n| ≤ 1 := unit_product (bd j hj _)
    (unit_product (bd k hk _) (bd l hl _))
  have h := single_cross (B:=B) cp pi.pos (Nat.mul_pos (Nat.mul_pos pj.pos pk.pos) pl.pos)
    (f i) g (mean i hi) (bd i hi) bg
  simp only [per] at h
  refine h.trans ?_
  have lim : i*(j*k*l) ≤ L^4 := by
    rw [show L^4=L*(L*L*L) by ring]
    gcongr
  exact_mod_cast lim

/-- Unless the four positions can be paired, one of the primes occurs
exactly once. Charge a full interval for each possible pairing. -/
lemma quad_bound {P : Finset ℕ} {L B : ℕ} {f : ℕ → ℕ → ℤ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≤ L)
    (mean : ∀ p ∈ P, ∑ a ∈ range p, f p a = 0)
    (bd : ∀ p ∈ P, ∀ a, |f p a| ≤ 1)
    {i j k l : ℕ} (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (hl : l ∈ P) :
    (∑ n ∈ range B, f i (n%i) * (f j (n%j) * (f k (n%k) * f l (n%l)))) ≤
      (if i=l then if j=k then (B:ℤ) else 0 else 0) +
      (if j=l then if i=k then (B:ℤ) else 0 else 0) +
      (if k=l then if i=j then (B:ℤ) else 0 else 0) + (L:ℤ)^4 := by
  have lower (x y z w : ℕ) :
      (0:ℤ) ≤ (if x=y then if z=w then (B:ℤ) else 0 else 0) := by
    split_ifs <;> simp
  by_cases pair : (i=l ∧ j=k) ∨ (j=l ∧ i=k) ∨ (k=l ∧ i=j)
  · have triv : (∑ n ∈ range B, f i (n%i) * (f j (n%j) * (f k (n%k) * f l (n%l)))) ≤
        (B:ℤ) := by
      calc
        _ ≤ ∑ _n ∈ range B, (1:ℤ) :=
          sum_le_sum fun _ _ => (le_abs_self _).trans (unit_product (bd i hi _)
            (unit_product (bd j hj _) (unit_product (bd k hk _) (bd l hl _))))
        _ = _ := by simp
    refine triv.trans ?_
    have pos : 0 ≤ (L:ℤ)^4 := by positivity
    have h1 := lower i l j k
    have h2 := lower j l i k
    have h3 := lower k l i j
    rcases pair with ⟨e,t⟩|⟨e,t⟩|⟨e,t⟩ <;> rw [if_pos e,if_pos t] <;> omega
  · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg
      (add_nonneg (lower i l j k) (lower j l i k)) (lower k l i j)))
    have single : (i ≠ j ∧ i ≠ k ∧ i ≠ l) ∨ (j ≠ i ∧ j ≠ k ∧ j ≠ l) ∨
        (k ≠ i ∧ k ≠ j ∧ k ≠ l) ∨ (l ≠ i ∧ l ≠ j ∧ l ≠ k) := by grind
    rcases single with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact single_quad pr mean bd hi hj hk hl a b c
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using
        single_quad (B:=B) pr mean bd hj hi hk hl a b c
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using
        single_quad (B:=B) pr mean bd hk hi hj hl a b c
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using
        single_quad (B:=B) pr mean bd hl hi hj hk a b c

theorem fourth_moment {B L : ℕ} (P E : Finset ℕ) (f : ℕ → ℕ → ℤ)
    (sub : E ⊆ range B) (pr : ∀ p ∈ P, p.Prime ∧ p ≤ L)
    (mean : ∀ p ∈ P, ∑ a ∈ range p, f p a = 0)
    (bd : ∀ p ∈ P, ∀ a, |f p a| ≤ 1)
    (neg : ∀ n ∈ E, ∀ p ∈ P, f p (n%p) = -1) :
    E.card * P.card^4 ≤ 3*B*P.card^2 + L^4*P.card^4 := by
  let F := fun i j k l => ∑ n ∈ range B,
    f i (n%i) * (f j (n%j) * (f k (n%k) * f l (n%l)))
  have last (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) (k : ℕ) (hk : k ∈ P) :
      (∑ l ∈ P, F i j k l) ≤ (if j=k then (B:ℤ) else 0) +
        (if i=k then (B:ℤ) else 0) + (if i=j then (B:ℤ) else 0) +
        P.card * (L:ℤ)^4 := by
    simpa only [sum_add_distrib, sum_ite_eq, if_pos hi, if_pos hj, if_pos hk,
      sum_const, nsmul_eq_mul] using
      sum_le_sum (s:=P) (fun l hl => quad_bound (B:=B) pr mean bd hi hj hk hl)
  have two (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) :
      (∑ k ∈ P, ∑ l ∈ P, F i j k l) ≤ (B:ℤ) + B +
        P.card * (if i=j then (B:ℤ) else 0) + P.card * (P.card * (L:ℤ)^4) := by
    simpa only [sum_add_distrib, sum_ite_eq, if_pos hi, if_pos hj,
      sum_const, nsmul_eq_mul] using sum_le_sum (last i hi j hj)
  have three (i : ℕ) (hi : i ∈ P) :
      (∑ j ∈ P, ∑ k ∈ P, ∑ l ∈ P, F i j k l) ≤
        3*(B:ℤ)*P.card + (L:ℤ)^4*(P.card:ℤ)^3 := by
    refine (sum_le_sum (two i hi)).trans ?_
    simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos hi, sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have expansion : (∑ n ∈ range B, (∑ i ∈ P, f i (n%i))^4) =
      ∑ i ∈ P, ∑ j ∈ P, ∑ k ∈ P, ∑ l ∈ P, F i j k l := by
    simp only [show ∀ x : ℤ, x^4 = x*(x*(x*x)) by intro x; ring, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun n _ => ?_
    ring
  have bound : (E.card:ℤ) * (P.card:ℤ)^4 ≤
      3*(B:ℤ)*(P.card:ℤ)^2 + (L:ℤ)^4*(P.card:ℤ)^4 := by
    calc
      _ = ∑ _n ∈ E, (P.card:ℤ)^4 := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ n ∈ E, (∑ i ∈ P, f i (n%i))^4 := by
        refine sum_congr rfl fun n hn => ?_
        rw [sum_congr (s₂:=P) (g:=fun _ => (-1:ℤ)) rfl (neg n hn),
          sum_const, nsmul_eq_mul]
        ring
      _ ≤ ∑ n ∈ range B, (∑ i ∈ P, f i (n%i))^4 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [expansion]
        refine (sum_le_sum three).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact le_of_eq (by ring)
  exact_mod_cast bound

end Fourth

namespace Shell
open Finset

/-- Three overlapping height slices each admit a common band of primes.
The fourth-moment estimate on each slice saves two powers of the smallest
band count, including when one band is empty. -/
theorem shell_count {h D L Q : ℕ} (E : Finset ℕ) (size : h=D*L) (lo : 2 ≤ L)
    (up : D ≤ 32*L^2) (shell : ∀ n ∈ E, 26*h^2 ≤ n ∧ n ≤ 32*h^2)
    (count : ∀ P F : Finset ℕ, F ⊆ E → (∀ p ∈ P, p.Prime ∧ 5<p ∧ p ≤ L) →
      (∀ n ∈ F, ∀ p ∈ P, 2*(5*D*p)^2 ≤ n ∧ 5*n ≤ 11*(5*D*p)^2) →
      F.card * P.card^4 ≤ 3*(32*h^2+1)*P.card^2 + L^4*P.card^4)
    (qa : Q ≤ ((range (L+1)).filter fun p =>
      p.Prime ∧ 5<p ∧ 714*L ≤ 1000*p ∧ 1000*p ≤ 720*L).card)
    (qb : Q ≤ ((range (L+1)).filter fun p =>
      p.Prime ∧ 5<p ∧ 739*L ≤ 1000*p ∧ 1000*p ≤ 748*L).card)
    (qc : Q ≤ ((range (L+1)).filter fun p =>
      p.Prime ∧ 5<p ∧ 763*L ≤ 1000*p ∧ 1000*p ≤ 774*L).card) :
    E.card*Q^2 ≤ 300000*L^6 := by
  by_cases zero : Q=0
  · simp [zero]
  let F := fun r s => E.filter fun n => r*h^2 ≤ n ∧ n ≤ s*h^2
  have band (r s a b : ℕ) (lower : 50*b^2 ≤ 1000000*r)
      (upper : 5*1000000*s ≤ 275*a^2)
      (q : Q ≤ ((range (L+1)).filter fun p =>
        p.Prime ∧ 5<p ∧ a*L ≤ 1000*p ∧ 1000*p ≤ b*L).card) :
      (F r s).card*Q^2 ≤ 100000*L^6 := by
    let P := (range (L+1)).filter fun p =>
      p.Prime ∧ 5<p ∧ a*L ≤ 1000*p ∧ 1000*p ≤ b*L
    change Q ≤ P.card at q
    have pr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 5<p ∧ p ≤ L := by
      obtain ⟨m,l,g,_⟩ := mem_filter.mp hp
      exact ⟨l,g,Nat.le_of_lt_succ (mem_range.mp m)⟩
    have bounds (n : ℕ) (hn : n ∈ F r s) (p : ℕ) (hp : p ∈ P) :
        2*(5*D*p)^2 ≤ n ∧ 5*n ≤ 11*(5*D*p)^2 := by
      obtain ⟨_,hl,hu⟩ := mem_filter.mp hn
      obtain ⟨_,_,_,ha,hb⟩ := mem_filter.mp hp
      rw [size] at hl hu
      constructor
      · linarith only [hl, Nat.mul_le_mul_left (D^2) (Nat.pow_le_pow_left hb 2),
          Nat.mul_le_mul_right ((D*L)^2) lower]
      · linarith only [hu, Nat.mul_le_mul_left (D^2) (Nat.pow_le_pow_left ha 2),
          Nat.mul_le_mul_right ((D*L)^2) upper]
    have raw := count P (F r s) (filter_subset _ _) pr bounds
    have pos : 0 < P.card := by omega
    have cancel : (F r s).card*P.card^2 ≤ 3*(32*h^2+1) + L^4*P.card^2 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < P.card^2 by positivity)
      linear_combination raw
    have cap : P.card ≤ L+1 := by
      simpa using card_le_card (show P ⊆ range (L+1) from filter_subset _ _)
    have hh : h^2 ≤ 1024*L^6 := by
      rw [size]
      linarith only [Nat.mul_le_mul_right (L^2) (Nat.pow_le_pow_left up 2)]
    have lp : 1 ≤ L^6 := by exact Nat.one_le_pow 6 _ (by omega)
    have pp := Nat.pow_le_pow_left (show P.card ≤ 2*L by omega) 2
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q 2)).trans (cancel.trans ?_)
    linarith only [hh,lp,Nat.mul_le_mul_left (L^4) pp]
  have c1 := band 26 28 714 720 (by decide) (by decide) qa
  have c2 := band 28 30 739 748 (by decide) (by decide) qb
  have c3 := band 30 32 763 774 (by decide) (by decide) qc
  have cover : E ⊆ F 26 28 ∪ F 28 30 ∪ F 30 32 := by
    intro n hn
    have := shell n hn
    simp only [F, mem_union, mem_filter, hn, true_and]
    omega
  have card : E.card ≤ (F 26 28).card + (F 28 30).card + (F 30 32).card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  exact (Nat.mul_le_mul_right (Q^2) card).trans (by rw [add_mul,add_mul]; omega)

end Shell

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

open UFive

theorem joint_root (n q D M : ℕ) (hd : ∃ e : ℕ, D=2^e)
    (qo : Odd q) (mo : Odd M) (co : Nat.Coprime q M)
    (sq : IsSquare (8*(n : ZMod q)+1)) (sm : IsSquare (8*(n : ZMod M)+1)) :
    ∃ j : ℕ, j < q*D*M ∧ j*(2*j-1) ≡ n [MOD q*D*M] := by
  obtain ⟨e,rfl⟩ := hd
  obtain ⟨k,_,hk⟩ := hex_root n e
  have rc := combine ((Nat.coprime_two_right.mpr qo).pow_right e)
    (odd_root n q qo sq) ⟨k,hk⟩
  have cp := co.mul_left ((Nat.coprime_two_left.mpr mo).pow_left e)
  obtain ⟨j,hj⟩ := combine cp rc (odd_root n M mo sm)
  have := mo.pos
  have := qo.pos
  exact ⟨j%(q*2^e*M),Nat.mod_lt _ (by positivity),
    (hex_congr (Nat.mod_modEq _ _)).trans hj⟩

theorem flexible (n q D M : ℕ) (hd : ∃ e : ℕ, D = 2^e) (pq : q.Prime)
    (oq : 2 < q) (hq : q ≤ D) (mo : Odd M) (co : Nat.Coprime q M)
    (um : M ≤ 2*(q*D)) (lo : 2*(q*D*M)^2 ≤ n)
    (hi : q*n ≤ (2*q+1)*(q*D*M)^2)
    (sq : IsSquare (8*(n : ZMod q)+1)) (sm : IsSquare (8*(n : ZMod M)+1)) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  obtain ⟨j,hj,he⟩ := joint_root n q D M hd (pq.odd_of_ne_two (by omega)) mo co sq sm
  have lt : j*(2*j-1) < n := calc
    _ ≤ j*(2*j) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*j^2 := by ring
    _ < 2*(q*D*M)^2 := by gcongr
    _ ≤ n := lo
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp he
  have pos : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have pR := Nat.mul_pos pq.pos (show 0 < D by omega)
  have pB := Nat.mul_pos pR mo.pos
  let A := (2*q+1)*D
  have low : 2*(q*D) ≤ A := by unfold A; nlinarith
  have ah : n ≤ (q*D*M)*(A*M) := by
    apply Nat.le_of_mul_le_mul_left _ pq.pos
    exact hi.trans (le_of_eq (by unfold A; ring))
  have bt : t ≤ A*M := Nat.le_of_mul_le_mul_left (by rw [←et]; omega) pB
  have cov (m : ℕ) (h : m < A) :
      ∃ s ⊆ (q*D).divisors, ∑ d ∈ s, d = m := by
    rw [mul_comm q D]
    apply prime_cover hd pq oq (by omega)
    unfold A at h
    rw [Nat.sub_mul, one_mul]
    apply Nat.le_sub_of_add_le
    linarith only [h,hq]
  have lim : q*D*M*t ≤ A*M*t :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨q*D*M*t,j,⟨Nat.mul_pos pB pos,?_⟩,by omega⟩
  exact fun i h => lift_cover pB pos bt (lift_cover pR mo.pos (um.trans low) cov) i (h.trans_le lim)




lemma square_five {h k p r n : ℕ} (er : 5*r+4*k+h=4*p+1)
    (en : n=k*(2*k-1)+2*h*p) : IsSquare (8*(n : ZMod 5)+1) := by
  have cast {i j : ℕ} (h : i=j) : (i : ZMod 5)=j := congrArg (Nat.cast : ℕ → ZMod 5) h
  have cr := cast er
  have cn := cast en
  have hp := cast (hex_poly k)
  push_cast at cr cn hp
  rw [show (5:ZMod 5)=0 by decide] at cr
  refine ⟨4*(k : ZMod 5)-1+2*h,?_⟩
  linear_combination 8*cn + 8*hp - 4*(h : ZMod 5)*cr

theorem exclude_five {n D t : ℕ} (sq : IsSquare (8*(n : ZMod 5)+1))
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (hd : ∃ e : ℕ, D=2^e) (ld : 5 ≤ D) (pt : t.Prime) (lt : 5 < t)
    (ut : t ≤ 10*D) (lo : 2*(5*D*t)^2 ≤ n) (hi : 5*n ≤ 11*(5*D*t)^2) :
    ¬IsSquare (8*(n : ZMod t)+1) := by
  intro sm
  exact fail (flexible n 5 D t hd (by decide) (by decide) ld (pt.odd_of_ne_two (by omega))
    ((Nat.coprime_primes (by decide : Nat.Prime 5) pt).mpr (by omega)) (by omega) lo hi sq sm)

theorem five_moment {B D L : ℕ} (P E : Finset ℕ)
    (hd : ∃ e : ℕ, D=2^e) (ld : 5 ≤ D) (ul : L ≤ 10*D) (sub : E ⊆ range B)
    (pr : ∀ t ∈ P, t.Prime ∧ 5<t ∧ t ≤ L)
    (obs : ∀ n ∈ E, IsSquare (8*(n : ZMod 5)+1) ∧
      ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (win : ∀ n ∈ E, ∀ p ∈ P, 2*(5*D*p)^2 ≤ n ∧ 5*n ≤ 11*(5*D*p)^2) :
    E.card * P.card^4 ≤ 3*B*P.card^2 + L^4*P.card^4 := by
  let f : ℕ → ℕ → ℤ := fun p a => if hp : p.Prime then
    by
      let _ : Fact p.Prime := ⟨hp⟩
      exact quadraticChar (ZMod p) (8*(a : ZMod p)+1)
    else 0
  apply Fourth.fourth_moment P E f sub (fun p hp => ⟨(pr p hp).1,(pr p hp).2.2⟩)
  · intro p hp
    obtain ⟨pp,lt,_⟩ := pr p hp
    let _ : Fact p.Prime := ⟨pp⟩
    simp only [f,dif_pos pp]
    exact char_sum p (by omega)
  · intro p hp a
    have pp := (pr p hp).1
    let _ : Fact p.Prime := ⟨pp⟩
    simp only [f,dif_pos pp]
    exact char_bd _ _
  · intro n hn p hp
    obtain ⟨pp,lt,up⟩ := pr p hp
    let _ : Fact p.Prime := ⟨pp⟩
    simp only [f,dif_pos pp]
    exact char_neg p n (exclude_five (obs n hn).1 (obs n hn).2 hd ld pp lt
      (up.trans ul) (win n hn p hp).1 (win n hn p hp).2)



/-- Count all exceptional integers in this range with square discriminant
modulo 5. This statement uses no quotient primality assumptions. -/
theorem five_count {h D L Q : ℕ} (E : Finset ℕ) (hd : ∃ e : ℕ, D=2^e)
    (size : h=D*L) (lo : 2 ≤ L) (ld : 8*L^2 ≤ D) (up : D ≤ 32*L^2)
    (shell : ∀ n ∈ E, 26*h^2 ≤ n ∧ n ≤ 32*h^2)
    (obs : ∀ n ∈ E, IsSquare (8*(n : ZMod 5)+1) ∧
      ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (qa : Q ≤ ((range (L+1)).filter fun p =>
      p.Prime ∧ 5<p ∧ 714*L ≤ 1000*p ∧ 1000*p ≤ 720*L).card)
    (qb : Q ≤ ((range (L+1)).filter fun p =>
      p.Prime ∧ 5<p ∧ 739*L ≤ 1000*p ∧ 1000*p ≤ 748*L).card)
    (qc : Q ≤ ((range (L+1)).filter fun p =>
      p.Prime ∧ 5<p ∧ 763*L ≤ 1000*p ∧ 1000*p ≤ 774*L).card) :
    E.card*Q^2 ≤ 300000*L^6 := by
  apply Shell.shell_count E size lo up shell _ qa qb qc
  intro P F sub pr win
  apply five_moment P F hd (by nlinarith) (by nlinarith) _ pr (fun n hn => obs n (sub hn)) win
  intro n hn
  exact mem_range.mpr (Nat.lt_succ_of_le (shell n (sub hn)).2)

lemma improved_height (h k p : ℕ) (lo : 200 ≤ h) (kh : k < 2*h)
    (kl : 15*h < 8*k) (pl : 4*k+31*h < 4*p) :
    26*h^2 ≤ k*(2*k-1)+2*h*p := by
  have a := Nat.pow_le_pow_left kl.le 2
  have b := Nat.mul_le_mul_left h pl.le
  have c := Nat.mul_le_mul_left h kl.le
  have d := Nat.mul_le_mul_left h lo
  linarith only [a,b,c,d,hex_poly k,kh]



/-- Once the residue is known, extend the divisor interval at 5D
by M and then by the remaining factor. No coprimality is needed. -/
lemma at_root {n D M j : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 5 ≤ D)
    (pm : 0 < M) (le : M ≤ 11*D) (he : j*(2*j-1) ≡ n [MOD (5*M)*D])
    (lt : j*(2*j-1)<n) (up : n ≤ j*(2*j-1)+(5*M)*D*(11*D*M)) :
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp he
  have pos : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have base : 0 < (5*M)*D := by positivity
  have bound : t ≤ 11*D*M := Nat.le_of_mul_le_mul_left (by rw [← et]; omega) base
  have cov (m : ℕ) (hm : m < 11*D) :
      ∃ s ⊆ (D*5).divisors, ∑ d ∈ s, d = m :=
    UFive.prime_cover hd (by decide) (by decide) (by omega) m (by omega)
  have cov' := lift_cover (by omega : 0 < D*5) pm le cov
  rw [show D*5*M = (5*M)*D by ring] at cov'
  have lim : (5*M)*D*t ≤ 11*D*M*t :=
    Nat.mul_le_mul_right _ (by nlinarith)
  refine ⟨(5*M)*D*t,j,⟨Nat.mul_pos base pos,?_⟩,by omega⟩
  exact fun i hi => lift_cover base pos bound cov' i (hi.trans_le lim)



lemma any_root {m k p D z n : ℕ} (en : n=k*(2*k-1)+64*D*p)
    (hz : 64*p+z ≡ z*(4*k+2*z*D) [MOD m]) :
    (k+z*D)*(2*(k+z*D)-1) ≡ n [MOD m*D] := by
  have h := hz.mul_right' D
  have a := hex_poly (k+z*D)
  have b := hex_poly k
  have e : n+z*D = k*(2*k-1)+(64*p+z)*D := by rw [en];ring
  have f : (k+z*D)*(2*(k+z*D)-1)+z*D = k*(2*k-1)+z*(4*k+2*z*D)*D := by
    linear_combination a-b
  apply Nat.ModEq.add_right_cancel' (z*D)
  rw [e,f]
  exact h.symm.add_left _

lemma descend {k p D t n F m a j : ℕ}
    (en : n=k*(2*k-1)+64*D*p) (root : 64*p+t ≡ t*(4*k+2*t*D) [MOD m])
    (df : F ∣ D) (ej : j+a*(m*F)=k+t*D) : j*(2*j-1) ≡ n [MOD m*F] := by
  have hx : j ≡ k+t*D [MOD m*F] := by
    rw [←ej]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨a,by rw [Nat.add_sub_cancel_left,mul_comm]⟩
  exact (hex_congr hx).trans ((any_root en root).of_dvd (Nat.mul_dvd_mul_left m df))

lemma five_power {F : ℕ} (hf : ∃ e : ℕ, F=2^e) (lf : 4 ≤ F) (i : ℕ) :
    ∀ m : ℕ, m < 2*(F*5^i) → ∃ s ⊆ (F*5^i).divisors, ∑ d ∈ s, d = m := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    obtain ⟨e,rfl⟩ := hf
    exact binary_cover e
  | succ i ih =>
    rw [pow_succ,←mul_assoc F]
    have : 1 ≤ 5^i := Nat.one_le_pow i 5 (by decide)
    exact extend_cover (by decide : 0 < 5) (by nlinarith) ih

lemma via_cover {n j B A : ℕ} (pos : 0<B) (big : B≤A)
    (cover : ∀ i : ℕ, i<A → ∃ s ⊆ B.divisors, ∑ d ∈ s, d=i)
    (he : j*(2*j-1) ≡ n [MOD B]) (lt : j*(2*j-1)<n)
    (up : n≤j*(2*j-1)+B*A) : ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) := by
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp he
  have pt : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have bound : t ≤ A := Nat.le_of_mul_le_mul_left (by rw [← et]; omega) pos
  refine ⟨B*t,j,⟨Nat.mul_pos pos pt,?_⟩,by omega⟩
  exact fun i hi => lift_cover pos pt bound cover i (hi.trans_le (Nat.mul_le_mul_right t big))

lemma scales_five {D R : ℕ} (hd : ∃ e : ℕ, D=2^e)
    (hr : ∃ e : ℕ, R=2^e) (ge : 4*R ≤ D) :
    ∃ F : ℕ, (∃ e : ℕ, F=2^e) ∧ 4 ≤ F ∧ D=R*F := by
  obtain ⟨i,rfl⟩ := hd
  obtain ⟨j,rfl⟩ := hr
  have le : j ≤ i := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have e : 2^i=2^j*2^(i-j) := by rw [←pow_add,Nat.add_sub_of_le le]
  exact ⟨2^(i-j),⟨_,rfl⟩,Nat.le_of_mul_le_mul_left (by rw [←e,mul_comm];exact ge)
    (by positivity : 0 < 2^j),e⟩

lemma fit {D k p n t m : ℕ} (hd : ∃ e : ℕ, D=2^e) (ld : 512 ≤ D)
    (lk : 60*D<k) (uk : k<61*D) (en : n=k*(2*k-1)+64*D*p)
    (low : 26900*D^2 ≤ n) (up : n ≤ 27400*D^2)
    (root : 64*p+t ≡ t*(4*k+2*t*D) [MOD m])
    (R a b i : ℕ) (hr : ∃ e : ℕ, R=2^e) (ur : R ≤ 128) (mi : m=5^i)
    (shift : b+a*m=(60+t)*R)
    (cl : 2*(b+R)^2 ≤ 26900*R^2) (cu : 27400*R^2+(b+R) ≤ 2*b^2+2*m^2) :
    ∃ v w : ℕ, IsPractical v ∧ n=v+w*(2*w-1) := by
  obtain ⟨F,hf,lf,eq⟩ := scales_five hd hr (by omega)
  have e : b*F+a*(m*F)=60*D+t*D := by
    rw [eq]
    linear_combination F*shift
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show a*(m*F) ≤ k+t*D by omega)
  have hm := descend en root (show F ∣ D from ⟨R,by rw [eq,mul_comm]⟩)
    (show j+a*(m*F)=k+t*D by omega)
  have jl : b*F<j := by omega
  have ju : j < (b+R)*F := by rw [add_mul,←eq];omega
  have cov := five_power hf lf i
  rw [←mi,mul_comm F m] at cov
  have pos : 0 < m*F := by rw [mi];positivity
  apply via_cover pos (by omega : m*F ≤ 2*(m*F)) cov hm
  · rw [eq] at low
    linarith only [low,Nat.mul_le_mul_right (F^2) cl,
      Nat.pow_lt_pow_left ju (by decide : (2:ℕ) ≠ 0), hex_poly j, Nat.zero_le j]
  · rw [eq] at up
    have le : j ≤ (b+R)*F^2 := ju.le.trans (Nat.mul_le_mul_left _ (by nlinarith))
    linarith only [up,le,Nat.mul_le_mul_right (F^2) cu,Nat.pow_le_pow_left jl.le 2,hex_poly j]

lemma narrow {D k p n z : ℕ} (hd : ∃ e : ℕ, D=2^e) (ld : 128 ≤ D)
    (lk : 60*D < k) (uk : k < 64*D) (lp : k+248*D<p)
    (en : n=k*(2*k-1)+64*D*p) (up : n ≤ 32*(32*D)^2)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (uz : z<125) (hz : 64*p+z ≡ z*(4*k+2*z*D) [MOD 125]) :
    54<z ∧ k+z*D < 125*D ∧ n ≤ (k+z*D)*(2*(k+z*D)-1) := by
  have full := any_root en hz
  have avoid (j : ℕ) (hj : j*(2*j-1) ≡ n [MOD 125*D]) : n ≤ j*(2*j-1) := by
    by_contra! lt
    exact fail (at_root (M:=25) hd (by omega) (by decide) (by omega) hj lt
      (by linarith only [up,sq_nonneg D,Nat.zero_le (j*(2*j-1))]))
  have bot := avoid _ full
  have low : 54<z := by
    by_contra! hz'
    have hj := Nat.mul_le_mul_right D hz'
    have h := Nat.pow_le_pow_left (Nat.add_le_add_left hj k) 2
    have u := Nat.mul_le_mul_right D uk.le
    have a := Nat.mul_le_mul_right D lp.le
    have b := Nat.mul_le_mul_right D ld
    linarith only [a,b,u,h,en,bot,hex_poly k,hex_poly (k+z*D),ld,Nat.zero_le (z*D)]
  refine ⟨low,?_,bot⟩
  by_contra! le
  let j := k+z*D-125*D
  have eq : j+125*D=k+z*D := by unfold j;omega
  have c : j ≡ k+z*D [MOD 125*D] := by
    rw [←eq]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨1,by omega⟩
  have h := avoid j ((hex_congr c).trans full)
  have jle : j ≤ k := by
    have := Nat.mul_le_mul_right D uz.le
    omega
  have e := Nat.mul_le_mul jle (show 2*j-1 ≤ 2*k-1 by omega)
  have ppos : 0<p := by omega
  have : 0 < 64*D*p := by positivity
  omega

lemma avoid61 {D k p n : ℕ} (hd : ∃ e : ℕ, D=2^e) (ld : 128 ≤ D)
    (lk : 60*D < k) (uk : k < 64*D) (lp : k+248*D<p)
    (en : n=k*(2*k-1)+64*D*p) (up : n ≤ 32*(32*D)^2)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (bad : 64*p+61 ≡ 61*(4*k+2*61*D) [MOD 125]) : False := by
  have hz : 16*p+9 ≡ 36*k+648*D [MOD 25] := by
    unfold Nat.ModEq at bad ⊢
    omega
  have e : n+36*D=k*(2*k-1)+(16*p+9)*(4*D) := by rw [en];ring
  have f : (k+36*D)*(2*(k+36*D)-1)+36*D=k*(2*k-1)+(36*k+648*D)*(4*D) := by
    linear_combination hex_poly (k+36*D)-hex_poly k
  have he : (k+36*D)*(2*(k+36*D)-1) ≡ n [MOD 25*(4*D)] := by
    apply Nat.ModEq.add_right_cancel' (36*D)
    rw [e,f]
    exact (hz.mul_right' (4*D)).symm.add_left _
  have hd4 : ∃ i : ℕ, 4*D=2^i := by
    obtain ⟨i,hi⟩ := hd
    exact ⟨2+i,by rw [pow_add,hi];rfl⟩
  apply fail
  apply at_root (M:=5) hd4 (by omega) (by decide) (by omega) he
  · have a := Nat.mul_le_mul_right D lp.le
    have b := Nat.mul_le_mul_right D uk.le
    have c := Nat.mul_le_mul_right D ld
    linarith only [a,b,c,en,f,ld]
  · have a := Nat.pow_le_pow_left (show 96*D ≤ k+36*D by omega) 2
    have b := Nat.mul_le_mul_right D ld
    linarith only [a,b,uk,up,hex_poly (k+36*D),ld]

set_option maxHeartbeats 1300000 in
theorem paired {D k p s n z w : ℕ} (hd : ∃ e : ℕ, D=2^e) (ld : 128 ≤ D)
    (lk : 60*D < k) (uk : k < 64*D) (lp : k+248*D<p) (ps : s.Prime)
    (es : 5*s+32*D+1=4*p+4*k)
    (en : n=k*(2*k-1)+64*D*p) (up : n ≤ 32*(32*D)^2)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (uz : z<125) (mz : z%5=1) (hz : 64*p+z ≡ z*(4*k+2*z*D) [MOD 125])
    (uw : w<125) (mw : w%5=4) (hw : 64*p+w ≡ w*(4*k+2*w*D) [MOD 125]) :
    k < 61*D ∧ 8*p+7 ≤ 28*k+784*D ∧ (4*k+240*D)%125=1 ∧ (p+112*D)%125=0 ∧
    64*p+64 ≡ 64*(4*k+2*64*D) [MOD 125] := by
  have near (t : ℕ) (ut : t<125) (ht : 64*p+t ≡ t*(4*k+2*t*D) [MOD 125]) :
      54<t ∧ t<65 ∧ k+t*D<125*D ∧ n ≤ (k+t*D)*(2*(k+t*D)-1) := by
    obtain ⟨a,b,c⟩ := narrow hd ld lk uk lp en up fail ut ht
    exact ⟨a,by by_contra! le; have := Nat.mul_le_mul_right D le;omega,b,c⟩
  obtain ⟨a,b,_,c⟩ := near z uz hz
  obtain ⟨e,f,g,_⟩ := near w uw hw
  have z56 : z=56 := by
    by_contra ne
    have : z=61 := by omega
    rw [this] at hz
    exact avoid61 hd ld lk uk lp en up fail hz
  have w64 : w=64 := by
    by_contra ne
    have : w=59 := by omega
    rw [this] at hw
    unfold Nat.ModEq at hw
    have : 5 ∣ s := by omega
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) ps).mp this
    omega
  subst z w
  have h : 8*p+7 ≤ 28*k+784*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*D by omega)
    linarith only [en,c,hex_poly k,hex_poly (k+56*D)]
  refine ⟨by omega,h,?_⟩
  obtain ⟨i,hi⟩ := Nat.modEq_iff_dvd.mp hz
  obtain ⟨j,hj⟩ := Nat.modEq_iff_dvd.mp hw
  have eqk : 1 ≡ 4*k+240*D [MOD 125] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨47*(j-i)-3*(4*(k:ℤ)+240*D-1),?_⟩
    push_cast at hi hj ⊢
    linear_combination 47*hj-47*hi
  have eqp : 0 ≡ p+112*D [MOD 125] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨84*(7*j-8*i)-43*((p:ℤ)+112*D),?_⟩
    push_cast at hi hj ⊢
    linear_combination 588*hj-672*hi
  exact ⟨eqk.symm,eqp.symm,hw⟩

/-- The root 564 uses the entire divisor interval, including the
last partial interval beyond twice the modulus. -/
lemma avoid564 {D k p n : ℕ} (hd : ∃ e : ℕ, D=2^e) (ld : 512 ≤ D)
    (lk : 60*D<k) (uk : k<61*D) (en : n=k*(2*k-1)+64*D*p)
    (lp : k+248*D < p) (up : 8*p+7 ≤ 28*k+784*D)
    (km : (4*k+240*D)%125=1) (pm : (p+112*D)%125=0)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    ¬ 64*p+564 ≡ 564*(4*k+2*564*D) [MOD 625] := by
  intro root
  obtain ⟨F,hf,_,e⟩ := scales_five hd (show ∃ e : ℕ, 8=2^e from ⟨3,rfl⟩) (by omega)
  have lf : 64 ≤ F := by omega
  have eq : k+137*F+7*(625*F)=k+564*D := by omega
  have h := descend en root (show F ∣ D from ⟨8,by omega⟩) eq
  have cov (i : ℕ) (hi : i < (2*F-1)*781+1) :
      ∃ s ⊆ (625*F).divisors, ∑ d ∈ s, d=i := by
    rw [mul_comm 625 F]
    exact UFive.full625 hf lf i (by omega)
  have ef : n=k*(2*k-1)+512*F*p := by rw [show 512*F=64*D by omega]; exact en
  have u := UFive.tight hf lf (by omega : 480*F < k) (by omega) (by omega : 8*p+7 ≤ 28*k+6272*F)
    (by omega) (by omega) ef
  apply fail
  apply via_cover (by omega : 0 < 625*F) (by omega) cov h _ u
  have pl := Nat.mul_le_mul_right F (show 2464*F ≤ p by omega)
  have ku := Nat.mul_le_mul_right F (show k ≤ 488*F by omega)
  linarith only [pl,ku,ef,hex_poly k,hex_poly (k+137*F),lf,Nat.mul_le_mul_right F lf]


/- Every possible next digit either produces a representation or
forces the very same root 64 at the next power of five. -/
set_option maxHeartbeats 1600000 in
theorem digits {D k p n : ℕ} (hd : ∃ e : ℕ, D=2^e) (ld : 512 ≤ D)
    (lk : 60*D<k) (uk : k<61*D) (en : n=k*(2*k-1)+64*D*p)
    (lp : k+248*D < p) (up : 8*p+7 ≤ 28*k+784*D)
    (hk : k%5=4)
    (bad : ¬ 64*p+564 ≡ 564*(4*k+2*564*D) [MOD 625])
    (r3 : 64*p+64 ≡ 64*(4*k+2*64*D) [MOD 125])
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) : False := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have dn : (D : ZMod 5) ≠ 0 := by
    obtain ⟨e,rfl⟩ := hd
    push_cast
    exact pow_ne_zero _ (by decide)
  have ke : (k : ZMod 5)=4 := by
    simpa using (ZMod.natCast_eq_natCast_iff k 4 5).mpr hk
  have lo : 26900*D^2 ≤ n := by
    have a := Nat.mul_le_mul_right D (show 308*D ≤ p by omega)
    have b := Nat.pow_le_pow_left lk.le 2
    linarith only [en,a,b,uk,hex_poly k,Nat.mul_le_mul_right D ld,ld]
  have hi : n ≤ 27400*D^2 := by
    have a := Nat.mul_le_mul_right D (show 8*p ≤ 2492*D by omega)
    have b := Nat.pow_le_pow_left uk.le 2
    linarith only [en,a,b,hex_poly k,Nat.zero_le k,sq_nonneg D]
  have r4 : 64*p+64 ≡ 64*(4*k+2*64*D) [MOD 625] := by
    obtain ⟨y,_,_,⟨a,ha,rfl⟩,root⟩ := UFive.lift_step dn ke
      (by decide : 5 ∣ 125) (by decide : 64<125) (by decide) r3
    interval_cases a
    · exact root
    · exfalso; exact fail (fit hd ld lk uk en lo hi root 4 1 371 4
        ⟨2,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
    · exfalso; exact fail (fit hd ld lk uk en lo hi root 4 2 246 4
        ⟨2,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
    · exfalso; exact fail (fit hd ld lk uk en lo hi root 4 3 121 4
        ⟨2,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
    · exact False.elim (bad root)
  have r5 : 64*p+64 ≡ 64*(4*k+2*64*D) [MOD 3125] := by
    obtain ⟨y,_,_,⟨a,ha,rfl⟩,root⟩ := UFive.lift_step dn ke
      (by decide : 5 ∣ 625) (by decide : 64<625) (by decide) r4
    interval_cases a
    · exact root
    · exfalso; exact fail (fit hd ld lk uk en lo hi root 32 7 2093 5
        ⟨5,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
    · exfalso; exact fail (fit hd ld lk uk en lo hi root 32 13 3343 5
        ⟨5,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
    · exfalso; exact fail (fit hd ld lk uk en lo hi root 8 5 367 5
        ⟨3,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
    · exfalso; exact fail (fit hd ld lk uk en lo hi root 32 26 2718 5
        ⟨5,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
  obtain ⟨y,_,_,⟨a,ha,rfl⟩,root⟩ := UFive.lift_step dn ke
    (by decide : 5 ∣ 3125) (by decide : 64<3125) (by decide) r5
  interval_cases a
  · exact fail (fit hd ld lk uk en lo hi root 128 1 247 6
      ⟨7,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
  · exact fail (fit hd ld lk uk en lo hi root 128 26 9622 6
      ⟨7,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
  · exact fail (fit hd ld lk uk en lo hi root 128 52 3372 6
      ⟨7,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
  · exact fail (fit hd ld lk uk en lo hi root 128 77 12747 6
      ⟨7,rfl⟩ (by decide) rfl rfl (by decide) (by decide))
  · exact fail (fit hd ld lk uk en lo hi root 128 103 6497 6
      ⟨7,rfl⟩ (by decide) rfl rfl (by decide) (by decide))


/-- The simple-root case for the two neighbouring fifths has no
exception at any of the remaining binary scales. -/
theorem impossible {D k p s n : ℕ} (hd : ∃ e : ℕ, D=2^e) (ld : 512 ≤ D)
    (lk : 60*D < k) (uk : k < 64*D) (lp : k+248*D<p) (ps : s.Prime)
    (es : 5*s+32*D+1=4*p+4*k)
    (en : n=k*(2*k-1)+64*D*p) (up : n ≤ 32*(32*D)^2)
    (hk : k%5=4) (hp : p%5=(8*D)%5)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) : False := by
  obtain ⟨z,uz,mz,hz⟩ := UFive.lift125 hd hk hp (Or.inl rfl)
  obtain ⟨y,uy,my,hy⟩ := UFive.lift125 hd hk hp (Or.inr rfl)
  obtain ⟨kk,pb,km,pm,r3⟩ := paired hd (by omega) lk uk lp ps es en up fail uz mz hz uy my hy
  have bad := avoid564 hd ld lk kk en lp pb km pm fail
  exact digits hd ld lk kk en lp pb hk bad r3 fail


namespace UFinite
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

/-- For h = 4H write k = 8H−1−i and r = 24H−3+4u. The equation at r gives
p = 39H−5+5u−i and q = 38H−5+10u+2i. Split u = 4v+g and i = 2a+(g mod 2) by parity. For each
v and g, three shifted masks for p, q and w sieve all a at once. -/
private lemma sweep {h k p q r D L : ℕ}
    (small : h = 256 ∨ h = 512 ∨ h = 1024 ∨ h = 2048 ∨ h = 4096 ∨ h = 8192)
    (kh : k < 2*h) (hp : p.Prime) (lp : 4*h < p) (up : p ≤ 4*k+4*h-1)
    (hq : q.Prime) (lq : 2*h < q) (eq : q+4*k+2*h=2*p+1)
    (hr : r.Prime) (er : 5*r+4*k+h=4*p+1)
    (hw : ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3)
    (hs : ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧ (d=1 ∨ d=5 ∨ d=7))
    (lk : 15*(h/4)-12 ≤ 2*k) (lr : 6*h-5 < r)
    (hd : ∃ e : ℕ, D=2^e)
    (fam : let n := k*(2*k-1)+2*h*p
      ∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
        ∀ i, let b := k%D+D*i.val
             n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
               2*D*c i<P i ∧ 3*h<P i ∧
               (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1))
    (cert : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ)
    (H M : ℕ) (eH : H = h/4) (eM : M = H/4+3)
    (checked :
    let sieve := fun (m : ℕ) (f : ℕ → ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun a mask =>
        if Nat.gcd (f a) (Nat.factorial 509) = 1 then mask ||| 2^a else mask) m
    ∀ g : Fin 4,
    let P := sieve (5*H+M) (fun a => 49*H-5+5*g.val-g.val%2-2*a)
    let Q := sieve (5*H+M) (fun a => 38*H-5+10*g.val+2*(g.val%2)+4*a)
    let W := sieve (5*(H/2)+M) (fun a => 24*H-5+20*g.val+8*(g.val%2)+16*a)
    ∀ v : ℕ, v < H/2 →
    let u := 4*v+g.val
    Nat.gcd (24*H-3+4*u) (Nat.factorial 509) = 1 →
    let mask := ((P >>> (5*H-10*v)) &&& (Q >>> (10*v)) &&& (W >>> (5*v))) % (2^M)
    let check := fun a : ℕ =>
      let i := 2*a+g.val%2
      let k := 2*h-1-i
      let p := 39*H-5+5*u-i
      let S := 4*p+4*k-(h+1)
      decide (p ≤ 4*k+4*h-1 →
        (Nat.gcd S (Nat.factorial 509) = 1 ∨
         (S%5 = 0 ∧ Nat.gcd (S/5) (Nat.factorial 509) = 1) ∨
         (S%7 = 0 ∧ Nat.gcd (S/7) (Nat.factorial 509) = 1)) →
        (∀ j : Fin (3*L/4), let z := k%D+D*j.val
          Nat.gcd ((k*(2*k-1)+2*h*p-z*(2*z-1))/D) (Nat.factorial 509) < 4*L) →
        let (b,e,a,c) := cert p k
        0 < a ∧ a ≤ 2*2^e ∧ 0 < c ∧ c ≤ 2*(2^e*a) ∧
          k*(2*k-1)+2*h*p = 2^e*a*c + b*(2*b-1))
    Nat.rec (motive := fun _ => ℕ → Bool) (fun m => m == 0)
      (fun _ tail m => if m = 0 then true else check m.log2 && tail (m % 2^m.log2))
      64 mask = true) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+2*h*p=a+b*(2*b-1) := by
  have hh : h = 4*H ∧ 64 ≤ H ∧ H%2=0 ∧ H%4=0 := by
    clear * - small eH
    rcases small with h|h|h|h|h|h <;> omega
  clear small
  let i := 2*h-1-k
  let u := (r+3-24*H)/4
  have ki : 2*h-1 = k+i := by clear * - kh i; dsimp [i]; omega
  have ru : 24*H-3+4*u = r := by clear * - er lr hh u; dsimp [u]; omega
  clear_value i u
  have uH : u < 2*H := by clear * - up er kh ru hh; omega
  have ep : 39*H-5+5*u-i = p := by clear * - hh ki ru er; omega
  have odd : p%2 ≠ 0 := fun bad =>
    (show 2 ≠ p by clear * - hh lp; omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero bad))
  let g := u%4
  let v := u/4
  let a := i/2
  have ge : g < 4 := by dsimp [g]; omega
  have ve : 4*v+g = u := by dsimp [v,g]; omega
  have ie : 2*a+g%2 = i := by
    clear * - ep hh odd lp a g
    dsimp [g,a]
    omega
  have am : a < M := by clear * - ie lk hh ki eM; omega
  have vh : v < H/2 := by clear * - ve hh uH; omega
  clear_value v a g
  obtain ⟨w,pw,_,ew⟩ := hw
  have cw : 509 < w := by clear * - ew hh ru er kh; omega
  have eP : 49*H-5+5*g-g%2-2*(5*H-10*v+a) = p :=
    by clear * - ep hh vh ve ie; omega
  have eQ : 38*H-5+10*g+2*(g%2)+4*(10*v+a) = q :=
    by clear * - hh ki ru er eq ve ie; omega
  have eW : 24*H-5+20*g+8*(g%2)+16*(5*v+a) = w :=
    by clear * - hh ki ru er ew ve ie; omega
  have P := maskbit (f := fun z => 49*H-5+5*g-g%2-2*z)
    (show 5*H-10*v+a < 5*H+M by clear * - vh am; omega)
    (by rw [eP]; exact pass hp (by clear * - lp hh; omega))
  have Q := maskbit (f := fun z => 38*H-5+10*g+2*(g%2)+4*z)
    (show 10*v+a < 5*H+M by clear * - vh am; omega)
    (by rw [eQ]; exact pass hq (by clear * - lq hh; omega))
  have W := maskbit (f := fun z => 24*H-5+20*g+8*(g%2)+16*z)
    (show 5*v+a < 5*(H/2)+M by clear * - vh am; omega)
    (by rw [eW]; exact pass pw cw)
  have row := checked ⟨g,ge⟩ v vh
  dsimp only at row
  rw [ve, ru] at row
  have ok := every_bit (n := 64) (j := a) (check := fun a : ℕ =>
      let i := 2*a+g%2
      let k := 2*h-1-i
      let p := 39*H-5+5*u-i
      let S := 4*p+4*k-(h+1)
      decide (p ≤ 4*k+4*h-1 →
        (Nat.gcd S (Nat.factorial 509) = 1 ∨
         (S%5 = 0 ∧ Nat.gcd (S/5) (Nat.factorial 509) = 1) ∨
         (S%7 = 0 ∧ Nat.gcd (S/7) (Nat.factorial 509) = 1)) →
        (∀ j : Fin (3*L/4), let z := k%D+D*j.val
          Nat.gcd ((k*(2*k-1)+2*h*p-z*(2*z-1))/D) (Nat.factorial 509) < 4*L) →
        let (b,e,a,c) := cert p k
        0 < a ∧ a ≤ 2*2^e ∧ 0 < c ∧ c ≤ 2*(2^e*a) ∧
          k*(2*k-1)+2*h*p = 2^e*a*c + b*(2*b-1)))
      (row (pass hr (by clear * - lr hh; omega))) (by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight,
      P, Q, W, decide_eq_true am, Bool.and_self])
  dsimp only at ok
  rw [ie, show 2*h-1-i = k by clear * - ki; omega, ep] at ok
  have check := of_decide_eq_true ok
  -- Since A = c*P with P > 509 prime, gcd(A,509!) divides c.
  have red : ∀ j : Fin (3*L/4), let z := k%D+D*j.val
      Nat.gcd ((k*(2*k-1)+2*h*p-z*(2*z-1))/D) (Nat.factorial 509) < 4*L := by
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
  have hcert := check up (by
    obtain ⟨d,s,ps,ls,es,hd⟩ := hs
    rcases hd with rfl|rfl|rfl
    · left
      rw [show 4*p+4*k-(h+1) = s by clear * - es; omega]
      exact pass ps (by clear * - es hh lp; omega)
    · right; left
      rw [show 4*p+4*k-(h+1) = 5*s by clear * - es; omega]
      refine ⟨by clear * - s; omega, ?_⟩
      rw [show 5*s/5=s by clear * - s; omega]
      exact pass ps (by clear * - ls hh; omega)
    · right; right
      rw [show 4*p+4*k-(h+1) = 7*s by clear * - es; omega]
      refine ⟨by clear * - s; omega, ?_⟩
      rw [show 7*s/7=s by clear * - s; omega]
      exact pass ps (by clear * - ls hh; omega)) red
  obtain ⟨z,e,a,c,hz⟩ : ∃ z e a c, cert p k = (z,e,a,c) := by
    obtain ⟨z,e,a,c⟩ := cert p k
    exact ⟨z,e,a,c,rfl⟩
  rw [hz] at hcert
  try dsimp only at hcert
  obtain ⟨ha,hA,hc,hC,he⟩ := hcert
  refine ⟨2^e*a*c, z, ⟨by positivity, ?_⟩, he⟩
  intro m hm
  exact extend_cover hc hC (extend_cover ha hA (binary_cover e)) m (by clear * - hm; omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem small {h k p q r D L : ℕ}
    (small : h = 256 ∨ h = 512 ∨ h = 1024 ∨ h = 2048 ∨ h = 4096 ∨ h = 8192)
    (kh : k < 2*h) (hp : p.Prime) (lp : 4*h < p) (up : p ≤ 4*k+4*h-1)
    (hq : q.Prime) (lq : 2*h < q) (eq : q+4*k+2*h=2*p+1)
    (hr : r.Prime) (er : 5*r+4*k+h=4*p+1)
    (hw : ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3)
    (hs : ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧ (d=1 ∨ d=5 ∨ d=7))
    (lk : 15*(h/4)-12 ≤ 2*k) (lr : 6*h-5 < r)
    (hd : ∃ e : ℕ, D=2^e) (hl : ∃ e : ℕ, L=2^e)
    (size : h=D*L) (dl : 8*L^2 ≤ D) (du : D ≤ 32*L^2)
    (fam : let n := k*(2*k-1)+2*h*p
      ∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
        ∀ i, let b := k%D+D*i.val
             n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
               2*D*c i<P i ∧ 3*h<P i ∧
               (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) :
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+2*h*p=a+b*(2*b-1) := by
  -- Rows are (p,k,b,e,a,c). The two multiplier bounds
  -- prove that 2^e*a*c is practical. A missing row fails the positivity test.
  refine sweep small kh hp lp up hq lq eq hr er hw hs lk lr hd fam (fun p k =>
    let group : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      [(2909,484,36,6,41,745), (20173,4090,1146,7,209,4241),
       (20287,4084,628,7,127,7115), (21523,3925,85,8,287,1619),
       (43319,7909,357,7,155,24179), (45971,7756,332,8,209,9283),
       (80077,16183,311,9,331,10831), (80833,16189,61,8,487,14827),
       (81773,15374,14,10,1889,937), (87083,16319,447,9,131,29207),
       (86693,15419,59,10,31,59723), (92987,15828,1748,8,163,48371)]
    ((group.find? (fun row => row.1 == p && row.2.1 == k)).getD (0,0,0,0,0,0)).2.2)
    _ _ rfl rfl ?_
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨l,rfl⟩ := hl
  rw [← pow_mul,show 8=(2:ℕ)^3 by decide,← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at dl
  rw [← pow_mul,show 32=(2:ℕ)^5 by decide,← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at du
  rw [← pow_add] at size
  clear * - small dl du size
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have E := Nat.pow_right_injective (a:=2) (by decide)
    first | have X : d+l = 8 := E (by exact size.symm)
          | have X : d+l = 9 := E (by exact size.symm)
          | have X : d+l = 10 := E (by exact size.symm)
          | have X : d+l = 11 := E (by exact size.symm)
          | have X : d+l = 12 := E (by exact size.symm)
          | have X : d+l = 13 := E (by exact size.symm)
    have el : l = (d+l-3)/3 := by omega
    rw [X] at el
    have ed : d = (d+l) - l := by omega
    rw [X] at ed
    rw [ed, el]
    intro sieve g
    unfold sieve
    fin_cases g <;> apply all_i <;> decide +kernel

end UFinite


set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a373443_R2_H1_R1.H3 := by
  intro h₁ h₂ h k p q r D L he hh kh pp lp up pq lq uq mq eq pr lr er hw hs hd hl
    size loL dl du n _hn fam
  by_contra fail
  obtain ⟨T,ht,et⟩ : ∃ T : ℕ, (∃ i : ℕ, T=2^i) ∧ h=32*T := by
    obtain ⟨i,hi⟩ := he
    have ge : 5 ≤ i := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [←hi]
      omega
    exact ⟨2^(i-5),⟨_,rfl⟩,by rw [hi,←show (2:ℕ)^5=32 by decide,←pow_add,Nat.add_sub_of_le ge]⟩
  let G := 8*T
  have eg : h=4*G := by unfold G;omega
  have hg : ∃ i : ℕ, G=2^i := by
    obtain ⟨i,hi⟩ := ht
    exact ⟨3+i,by rw [pow_add];unfold G;rw [hi];rfl⟩
  have gl : 50 ≤ G := by omega
  have ku : k < 8*G := by omega
  have pu : p ≤ 4*k+16*G-1 := by omega
  have mid : 5*r+4*k+4*G=4*p+1 := by omega
  have gf : ¬∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+8*G*p=a+b*(2*b-1) := by
    rw [show 8*G=2*h by omega]
    exact fail
  obtain ⟨rl,pl,kl,extra,far⟩ := UFive.dichotomy hg gl ku pp pu pr mid gf
  have bound : 16384 ≤ h := by
    by_contra! less
    obtain ⟨i,hi⟩ := he
    have lo : 8 ≤ i := by
      by_contra! l
      have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 7 by omega)
      rw [←hi] at a
      omega
    have high : i < 14 := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [←hi]
      exact less
    have small : h=256 ∨ h=512 ∨ h=1024 ∨ h=2048 ∨ h=4096 ∨ h=8192 := by
      interval_cases i <;> norm_num at hi <;> omega
    exact fail (UFinite.small small kh pp lp up pq lq eq pr er hw hs
      (by omega) (by omega) hd hl size dl du fam)
  obtain ⟨w,pw,lw,ew⟩ := hw
  obtain ⟨d,s,ps,ls,es,dd⟩ := hs
  have left : d*s+4*G+1=4*p+4*k := by omega
  have no7 := UFive.no_seven hg gl ku kl pu left gf
  have cases : d=1 ∨ d=5 := by omega
  obtain ⟨first,second⟩ := Shell.classify he hh pp lp pq lq eq pr lr er pw lw ew ps ls es cases
    (show n=k*(2*k-1)+2*h*p from rfl)
  have mod3 := residue_three h k p q r n he hh pp lp pq lq eq pr lr er rfl
  have sq := square_five er (show n=k*(2*k-1)+2*h*p from rfl)
  have av : ∀ A t : ℕ, (∃ e : ℕ, A=2^e) → 5 ≤ A → t.Prime → 5<t → t ≤ 10*A →
      2*(5*A*t)^2 ≤ n → 5*n ≤ 11*(5*A*t)^2 → ¬IsSquare (8*(n : ZMod t)+1) :=
    fun _ _ => exclude_five sq fail
  have nl : 26*h^2 ≤ n := improved_height h k p hh kh (by omega) (by omega)
  have nu : n ≤ 32*h^2 := (height hh kh lp up).2
  have test := UFive.seven_shifts hg gl ku kl pp pu pq (by omega : q+4*k+8*G=2*p+1)
    pr rl mid pw (by omega : w+12*k+36*G=4*p+3) ps left cases gf
  have ns : ¬ IsSquare (8*(n : ZMod 7)+1) := by
    have nn := UFive.seven_nonresidue hg (by omega) test
    rw [show k*(2*k-1)+8*G*p=n by rw [show 8*G=2*h by omega]] at nn
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using nn
  apply fail
  rcases cases with rfl|rfl
  · obtain ⟨dbl,zero,unit⟩ := first rfl
    obtain ⟨a,b,c⟩ := UFive.three_more hg gl ku kl pp pu pq (by omega : q+4*k+8*G=2*p+1)
      pr rl mid (by omega) gf
    have sb : h < s := by omega
    have se : s+h+1=4*p+4*k := by omega
    have rb : 6*h<r := by omega
    rcases far with low|v
    · exact h₁ h k p q r D L w s G he bound eg kl kh pp pl up pq lq uq mq eq pr rb er
        pw lw ew ps sb se hd hl size loL dl du nl nu mod3 ns fam av extra low dbl zero unit a b c
    · exact h₂ h k p q r D L w s G he bound eg kl kh pp pl up pq lq uq mq eq pr rb er
        pw lw ew ps sb se hd hl size loL dl du nl nu mod3 ns fam av extra v dbl zero unit a b c
  · have hk := (second rfl).1
    have hp : p%5=(8*T)%5 := by omega
    have en : n=k*(2*k-1)+64*T*p := by rw [show 64*T=2*h by omega]
    exact (impossible ht (by omega) (by omega : 60*T < k) (by omega)
      (by omega : k+248*T<p) ps (by omega) en (by rw [←et];exact nu) hk hp fail).elim

end OMA.R_oeis_a373443_R2_H1_R1_H3_R1
