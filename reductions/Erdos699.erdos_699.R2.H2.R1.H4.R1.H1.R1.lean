import OMAReductions.R_Erdos699_erdos_699_R2_H2_R1_H4_R1

-- Reduction Erdos699.erdos_699.R2.H2.R1.H4.R1.H1.R1 of step Erdos699.erdos_699.R2.H2.R1.H4.R1.H1
-- Credit: @Antimony67

/-!
# Forbidden ranges for the integral quotient branch of Erdős 699

For a pair with no common odd prime, the column must stay away from
the left edge, the center, one third, and certain rational slopes. We use
integer arithmetic only, with no table of tested rows. At one third
the nonzero residue is forced by the condition that 3 does not divide
n − 1. The two remaining cases distinguish n divisible by 3 from
n − 2 divisible by 3.

The first quotient x and the divisibility of x(x−1) by M=(n−2)/2
are from the argument in section 8 of the Plasma AI residue-group note.
The first cancellation here uses R = 4k(x+1)−t². The next uses
P = R²+9Rw+27Rt+36R−81w², with w = 2k. Its sign switches between
the consecutive integers R = 125 and R = 126 when 320j ≤ n−2.
This gives an exclusion of order n^(9/11). A degree-three integer in
t,w,R then gives an exclusion of order n^(14/17). Its normalized
numerator has a fixed sign by the rational Horner bounds below.
For the middle of
the row we use the central identity in Martini's Center699, with an
additional multiple of eight. At one third the analogous integer
has a nonzero residue modulo three.

The translated determinant also gives a bound for every pair of
integers a,b with 0 ≤ 2a ≤ b, 1 ≤ b, b not dividing 27 a^6 (5n+22).
This includes every reduced fraction with denominator a multiple of
five. Put S = n−2 and D = |bj−an| + 8b. Necessarily either 8964 b^5 D ≥ S
or 648 b D^5 > S^4. For each fixed such fraction this excludes a
neighborhood of width comparable to n^(4/5) for sufficiently large n.
The constants depend on the denominator.
https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_residue_groups
https://github.com/rolottr/erdos-699-binomial-gcd/blob/main/Center699.lean
https://www.erdosproblems.com/699

The two remaining hypotheses are open. This is a reduction.
-/

namespace OMA.R_Erdos699_erdos_699_R2_H2_R1_H4_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/Erdos699.erdos_699.R1.H2.R2.lean#L127-L140 (via LTS Wiki)
private theorem odd_cancel {d A B x y : ℕ} (ho : ¬ 2 ∣ d)
    (no : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd A B)
    (ha : d ∣ A*x) (hb : d ∣ B*y) : d ∣ x*y := by
  have cop : d.Coprime (Nat.gcd A B) := by
    by_contra hn
    obtain ⟨p, pp, hpd, hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hne : p ≠ 2 := fun e => ho (e ▸ hpd)
    have := pp.two_le
    exact no ⟨p, pp, by omega, hpg⟩
  apply cop.dvd_of_dvd_mul_left
  rw [← Nat.gcd_mul_right]
  apply Nat.dvd_gcd
  · rw [← Nat.mul_assoc]; exact dvd_mul_of_dvd_left ha _
  · rw [Nat.mul_comm x y, ← Nat.mul_assoc]; exact dvd_mul_of_dvd_left hb _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/Erdos699.erdos_699.R2.H2.R1.H4.R1.lean#L22-L32
-- Credit: @TheBeems
private theorem six_choose (n : ℕ) : n*(n-1)*(n-2) = 6*n.choose 3 := by
  simpa [Nat.descFactorial, Nat.factorial, mul_comm, mul_left_comm, mul_assoc] using
    Nat.descFactorial_eq_factorial_mul_choose n 3

private theorem choose_times_index {n j : ℕ} (hj : 1 ≤ j) :
    n.choose j * j = n*(n-1).choose (j-1) := by
  simpa only [Nat.choose_one_right] using (Nat.choose_mul (n:=n) hj)

private theorem row_four {n j : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n)
    (he : n % 2 = 0) (h3 : ¬ 3 ∣ n-1) (hpair : n-1 ∣ j*(j-1))
    (no : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    4 ∣ n := by
  by_contra bad
  have ho : ¬ 2 ∣ n/2 := by omega
  have ha : n/2 ∣ n.choose 3 * 3 := by
    refine ⟨(n-1)*(n-2), ?_⟩
    have e : n*(n-1)*(n-2) = 2*(n/2)*((n-1)*(n-2)) := by
      rw [show 2*(n/2) = n by omega, mul_assoc]
    rw [six_choose] at e
    rw [mul_assoc 2] at e
    omega
  have hb : n/2 ∣ n.choose j * j := by
    rw [choose_times_index (by omega : 1 ≤ j)]
    exact dvd_mul_of_dvd_left (show n/2 ∣ n from ⟨2, by omega⟩) _
  obtain ⟨b, hb⟩ := odd_cancel ho no ha hb
  have hb' : 6*j = n*b := by
    calc
      _ = 2*(3*j) := by ring
      _ = _ := by rw [hb, ← mul_assoc, show 2*(n/2) = n by omega]
  have hbpos : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega, mul_zero] at hb'
    omega
  have hbmax : b ≤ 3 := by
    by_contra! h
    nlinarith
  obtain ⟨q,hq⟩ := hpair
  zify [show 1 ≤ j by omega, show 1 ≤ n by omega] at hq
  zify at hb' hbpos hbmax
  have hd : ((n : ℤ)-1) ∣ (b : ℤ)*(6-b) := by
    refine ⟨(b : ℤ)^2*(n+1)-6*b-36*q, ?_⟩
    linear_combination (6*(j : ℤ)+(n : ℤ)*b-6)*hb' - 36*hq
  have hbig : 10 < n := by omega
  have hpos : 0 < (b : ℤ)*(6-b) := by
    exact mul_pos (by omega) (by omega)
  have hle := Int.le_of_dvd hpos hd
  nlinarith [sq_nonneg ((b : ℤ)-3)]

private theorem odd_transfer {d n j : ℕ} (ho : ¬ 2 ∣ d) (hd : d ∣ n-2) (hj : 3 ≤ j)
    (no : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    d ∣ j*(j-1)*(j-2) := by
  have cop : d.Coprime (Nat.gcd (n.choose 3) (n.choose j)) := by
    by_contra hn
    obtain ⟨p, pp, hpd, hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hne : p ≠ 2 := fun e => ho (e ▸ hpd)
    have := pp.two_le
    exact no ⟨p, pp, by omega, hpg⟩
  have hmul : n.choose 3 ∣ Nat.gcd (n.choose 3) (n.choose j) * j.choose 3 := by
    rw [← Nat.gcd_mul_right]
    apply Nat.dvd_gcd
    · exact dvd_mul_right _ _
    · rw [Nat.choose_mul hj]
      exact dvd_mul_right _ _
  rw [six_choose]
  apply cop.dvd_of_dvd_mul_left
  rw [mul_left_comm]
  apply dvd_trans _ (Nat.mul_dvd_mul_left 6 hmul)
  rw [← six_choose]
  exact dvd_mul_of_dvd_right hd _

private theorem int_gap {k t x : ℤ} (hke : 2 ∣ k) (hpos : 0 < 4*k*(x+1)-t^2) :
    4 ≤ 4*k*(x+1)-t^2 := by
  obtain ⟨a, ha⟩ := hke
  have hd : 8 ∣ 4*k*(x+1) := ⟨a*(x+1), by rw [ha]; ring⟩
  obtain ⟨b,hb⟩ := hd
  have ht : t^2 % 8 = 0 ∨ t^2 % 8 = 1 ∨ t^2 % 8 = 4 := by
    simp only [sq, Int.mul_emod, Int.emod_emod]
    have h₀ := Int.emod_nonneg t (by decide : (8 : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 8)
    interval_cases t % 8 <;> decide
  omega

private theorem cancel_two {M a : ℤ} (ho : ¬ 2 ∣ M) (h : M ∣ 2*a) : M ∣ a := by
  obtain ⟨s,hs⟩ : ∃ s, M = 2*s+1 := ⟨M/2, by omega⟩
  obtain ⟨b,hb⟩ := h
  refine ⟨a-s*b, ?_⟩
  linear_combination -s*hb - a*hs

-- A second cancellation, now between products of the integral quotients.
set_option maxHeartbeats 1000000 in
private theorem eleventh_identity {S j q t w R : ℤ}
    (hq : j*(j-1) = (S+1)*q) (ht : S*t = q*(j-2)) (hw : S*w = q*(q-2))
    (hr : S^2*R = q^2*(3*j-4-q)-4*S*q) :
    S^4*(R^2+9*R*w+27*R*t+36*R-81*w^2) =
      2*(q^3*S^2)*(126-R) - (q^4*(q^2-9*q-16+15*j) +
      S*q^3*(267*j-320-117*q) + 164*S^2*q^2 + 144*S^3*q) := by
  calc
    _ = (S^2*R)^2 + 9*S*(S^2*R)*(S*w) + 27*S*(S^2*R)*(S*t) +
          36*S^2*(S^2*R) - 81*S^2*(S*w)^2 := by ring
    _ = _ := by
      rw [hr, hw, ht]
      linear_combination (9*q^4+81*S*q^3)*hq + 2*q^3*hr

set_option maxHeartbeats 1600000 in
private theorem eleventh_size {S j q t w R : ℤ}
    (h0 : 4 ≤ j) (hb : 320*j ≤ S) (hp : 4 ≤ q)
    (hq : j*(j-1) = (S+1)*q) (ht : S*t = q*(j-2)) (hw : S*w = q*(q-2))
    (hr : S^2*R = q^2*(3*j-4-q)-4*S*q) (hw4 : 4 ≤ w) (hr4 : 4 ≤ R) :
    S^9 ≤ 189*j^11 := by
  have hsp : 0 < S := by omega
  have hjp : 0 < j := by omega
  have hqp : 0 < q := by omega
  have hrp : 0 < R := by omega
  have hqs : q*S ≤ j^2 := by nlinarith only [hq,hqp,hjp]
  have hqj : 2*q < j := by
    by_contra! hn
    nlinarith only [hqs,mul_le_mul_of_nonneg_left hb hqp.le,
      mul_le_mul_of_nonneg_right hn hjp.le,mul_pos hqp hjp]
  have hqs' : q ≤ S := by omega
  have hw' : 4*S ≤ q*(q-2) := by
    nlinarith only [hw,mul_le_mul_of_nonneg_left hw4 hsp.le]
  have hbot : q^2*j ≤ S^2*R := by
    have h1 := mul_le_mul_of_nonneg_right hw' hqp.le
    have h2 := mul_le_mul_of_nonneg_left (show 0 ≤ 2*j-2-2*q by omega) (sq_nonneg q)
    linarith only [hr,h1,h2]
  have htop : S^2*R ≤ 3*q^2*j := by
    linarith only [hr,mul_pos hsp hqp,pow_pos hqp 3,sq_nonneg q]
  have hfour : 4*S^2 ≤ 3*q^2*j := by
    linarith only [htop,mul_le_mul_of_nonneg_left hr4 (sq_nonneg S)]
  have hcube : q^3 ≤ R*j*S := by
    apply le_of_mul_le_mul_right _ hsp
    linarith only [mul_le_mul_of_nonneg_right hqs (sq_nonneg q),
      mul_le_mul_of_nonneg_right hbot hjp.le]
  let E := q^4*(q^2-9*q-16+15*j) + S*q^3*(267*j-320-117*q) +
           164*S^2*q^2 + 144*S^3*q
  let L := q^3*S^2
  let P := R^2+9*R*w+27*R*t+36*R-81*w^2
  have hi : S^4*P = 2*L*(126-R)-E := eleventh_identity hq ht hw hr
  have hl : 0 < L := by dsimp [L]; positivity
  have he : 0 < E := by
    have ha : 0 < q^2-9*q-16+15*j := by nlinarith only [h0,hqj,sq_nonneg q]
    have hc : 0 < 267*j-320-117*q := by omega
    dsimp [E]
    positivity
  have hE1 : E ≤ (R+513)*j*q^3*S := by
    have h1 := mul_le_mul_of_nonneg_right hcube (show 0 ≤ q^3 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hqs' (show 0 ≤ j*q^3 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hqs' (show 0 ≤ S^2*q by positivity)
    have h4 := mul_le_mul_of_nonneg_right hfour (show 0 ≤ S*q by positivity)
    dsimp [E]
    linarith only [h1,h2,h3,h4, pow_pos hqp 5,pow_pos hqp 4,
      show 0 < S*q^3 by positivity,show 0 < S*q^4 by positivity]
  have hE2 : 320*E ≤ (R+513)*L := by
    have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ (R+513)*q^3*S by positivity)
    dsimp [L]
    linarith only [hE1,h]
  have hne : P ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hi
    rcases (show R ≤ 125 ∨ 126 ≤ R by omega) with h | h
    · linarith only [mul_le_mul_of_nonneg_left h hl.le,hE2,hi,hl]
    · linarith only [mul_le_mul_of_nonneg_left h hl.le,he,hi]
  have hbound : S^4 ≤ 63*R*L := by
    have h4 := mul_le_mul_of_nonneg_left hr4 hl.le
    rcases (show P ≤ -1 ∨ 1 ≤ P by omega) with h | h
    · linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ S^4 by positivity),hi,hE2,h4,hl]
    · linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ S^4 by positivity),hi,he,h4,hl]
  dsimp [L] at hbound
  have hmain : S^4 ≤ 189*q^5*j := by
    linarith only [hbound,mul_le_mul_of_nonneg_right htop (show 0 ≤ q^3 by positivity)]
  have hp5 : (q*S)^5 ≤ (j^2)^5 := by gcongr
  linarith only [mul_le_mul_of_nonneg_right hmain (show 0 ≤ S^5 by positivity),
    mul_le_mul_of_nonneg_right hp5 hjp.le]

private theorem edge_ineq {n j M x k t : ℤ}
    (hj : 4 ≤ j) (hn : 2*j ≤ n) (hM : n = 2*M+2) (hx : 2 ≤ x)
    (h : j*(j-1) = 2*x*(n-1)) (hk : x*(x-1) = M*k) (ht : x*(j-2) = M*t)
    (hke : 2 ∣ k) :
    4*n^4 < 3*j^5 ∧ (320*j ≤ n-2 → (n-2)^9 ≤ 189*j^11) := by
  have hMp : 0 < M := by omega
  have hxp : 0 < x := by omega
  have hjp : 0 < j := by omega
  have hn1 : 0 < n-1 := by omega
  have hn2 : 0 < n-2 := by omega
  have hn0 : 0 < n := by omega
  have hxj : 4*x < j := by
    nlinarith only [h, hjp, mul_nonneg hxp.le (show 0 ≤ n-2*j by omega), hj]
  have hk1 : 1 ≤ k := by
    by_contra! hkk
    have hkn := mul_nonpos_of_nonneg_of_nonpos hMp.le (show k ≤ 0 by omega)
    nlinarith
  have hl : M ≤ x*(x-1) := by nlinarith only [hk,hMp,hk1]
  -- The cubic terms in the two products cancel.
  have identity : M^2 * (4*k*(x+1)-t^2) = x^2*(3*j-4-2*x)-4*M*x := by
    linear_combination -4*M*(x+1)*hk + (x*(j-2)+M*t)*ht - x^2*h - 2*x^3*hM
  have hpos : 0 < 4*k*(x+1)-t^2 := by
    by_contra! hr
    have hbad := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M) hr
    have hp := mul_pos (sq_pos_of_pos hxp) (show 0 < 3*j-6*x by omega)
    nlinarith only [hbad, identity, hp, mul_le_mul_of_nonneg_right hl hxp.le]
  have hgap := int_gap hke hpos
  have hb11 : 320*j ≤ n-2 → (n-2)^9 ≤ 189*j^11 := by
    intro hb
    have h2k : 4 ≤ 2*k := by omega
    apply eleventh_size (q:=2*x) (t:=t) (w:=2*k) (R:=4*k*(x+1)-t^2) hj hb
      (by omega) _ _ _ _ h2k hgap
    · rw [h]; ring
    · rw [show n-2 = 2*M by omega]
      linear_combination -2*ht
    · rw [show n-2 = 2*M by omega]
      linear_combination -4*hk
    · rw [show n-2 = 2*M by omega]
      linear_combination 4*identity
  refine ⟨?_,hb11⟩
  have hc : 4*M^2 < x^2*(3*j-4) := by
    have hmul := mul_le_mul_of_nonneg_left hgap (sq_nonneg M)
    nlinarith only [hmul, identity, mul_pos hMp hxp, pow_pos hxp 3]
  have hscaled : 4*(n-2)^2*(n-1)^2 < j^2*(j-1)^2*(3*j-4) := by
    have hh := mul_lt_mul_of_pos_right hc (show 0 < 4*(n-1)^2 by positivity)
    rw [show n-2 = 2*M by omega]
    rw [← mul_pow, h]
    linarith only [hh]
  have hcross : n*(j-1) ≤ j*(n-2) := by nlinarith only [hn]
  have hcross2 : n^2*(3*j-4) < 3*j*(n-1)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hn hn0.le, sq_nonneg n, hj]
  have aux : (4*n^4)*((n-2)^2*(n-1)^2) < (3*j^5)*((n-2)^2*(n-1)^2) := by
    calc
      _ = n^4*(4*(n-2)^2*(n-1)^2) := by ring
      _ < n^4*(j^2*(j-1)^2*(3*j-4)) := by gcongr
      _ = j^2*(n*(j-1))^2*(n^2*(3*j-4)) := by ring
      _ ≤ j^2*(j*(n-2))^2*(3*j*(n-1)^2) := by
        have ha : 0 < j-1 := by omega
        have hb : 0 < 3*j-4 := by omega
        gcongr
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right aux (by positivity)

private theorem edge_from_multiple {n j M q : ℤ}
    (hj : 4 ≤ j) (hn : 2*j ≤ n) (hM : n = 2*M+2) (ho : ¬ 2 ∣ M)
    (hq : j*(j-1) = (n-1)*q) (hc : M ∣ j*(j-1)*(j-2)) :
    4*n^4 < 3*j^5 ∧ (320*j ≤ n-2 → (n-2)^9 ≤ 189*j^11) := by
  have hMp : 0 < M := by omega
  have he : 2 ∣ q := by
    have h2 : 2 ∣ j*(j-1) := by
      rcases (show 2 ∣ j ∨ 2 ∣ j-1 by omega) with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    rw [hq, show n-1 = 2*M+1 by omega, add_mul, one_mul] at h2
    exact (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right 2 M) q)).mp h2
  obtain ⟨x, hxq⟩ := he
  have h : j*(j-1) = 2*x*(n-1) := by rw [hq,hxq,mul_comm]
  have hxp : 0 < x := by
    by_contra! hx
    nlinarith only [h, hj, mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ n-1 by omega)]
  have hd : M ∣ 2*(x*(j-2)) := by
    rw [h, show n-1 = 2*M+1 by omega] at hc
    obtain ⟨b,hb⟩ := hc
    exact ⟨b-4*x*(j-2), by linear_combination hb⟩
  obtain ⟨t, ht⟩ := cancel_two ho hd
  have hx2 : 2 ≤ x := by
    by_contra! hsmall
    rw [show x = 1 by omega, one_mul] at ht
    have hh := Int.le_of_dvd (show 0 < j-2 by omega) (show M ∣ j-2 from ⟨t,ht⟩)
    omega
  have hd2 : M ∣ 2*(x*(x-1)) := by
    refine ⟨t*(j+1)-4*x^2, ?_⟩
    linear_combination (j+1)*ht - x*h - 2*x^2*hM
  obtain ⟨k, hk⟩ := cancel_two ho hd2
  have hke : 2 ∣ k := by
    have hc2 : 2 ∣ x*(x-1) := by
      rcases (show 2 ∣ x ∨ 2 ∣ x-1 by omega) with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    rw [hk] at hc2
    obtain ⟨s, hs⟩ : ∃ s, M = 2*s+1 := ⟨M/2, by omega⟩
    rw [hs,add_mul,one_mul] at hc2
    exact (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right 2 s) k)).mp hc2
  exact edge_ineq hj hn hM hx2 h hk ht hke

theorem near_edge {n j : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n) (he : n%2 = 0)
    (h3 : ¬ 3 ∣ n - 1) (hpair : n - 1 ∣ j*(j-1)) (hsmall : 3*j^5 ≤ 4*n^4) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra no
  have h4 := row_four hj hn he h3 hpair no
  let M := n/2-1
  have hM : n = 2*M+2 := by dsimp [M]; omega
  have ho : ¬ 2 ∣ M := by omega
  have hd : M ∣ n-2 := ⟨2, by omega⟩
  have hc := odd_transfer ho hd (by omega : 3 ≤ j) no
  obtain ⟨q,hq⟩ := hpair
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ j := by omega
  zify [h1,h2,show 1 ≤ j by omega] at hj hn hM ho hq hc hsmall
  exact (not_lt_of_ge hsmall) (edge_from_multiple hj hn hM ho hq hc).1

theorem edge_eleven {n j : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n) (he : n%2 = 0)
    (h3 : ¬ 3 ∣ n - 1) (hpair : n - 1 ∣ j*(j-1)) (hb : 320*j ≤ n-2) (hsmall : 189*j^11 < (n-2)^9) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra no
  have h4 := row_four hj hn he h3 hpair no
  let M := n/2-1
  have hM : n = 2*M+2 := by dsimp [M]; omega
  have ho : ¬ 2 ∣ M := by omega
  have hd : M ∣ n-2 := ⟨2, by omega⟩
  have hc := odd_transfer ho hd (by omega : 3 ≤ j) no
  obtain ⟨q,hq⟩ := hpair
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ j := by omega
  zify [h1,h2,show 1 ≤ j by omega,show 2 ≤ n by omega] at hj hn hM ho hq hc hsmall hb
  exact (not_lt_of_ge ((edge_from_multiple hj hn hM ho hq hc).2 hb)) hsmall

-- The central quotient uses the cubic identity from N. F. Martini's
-- Center699.lean (rolottr/erdos-699-binomial-gcd), specialized to the
-- integral-denominator branch. We retain divisibility by eight.
/-- For integral endpoint quotients there is a uniform central gap. -/
private theorem center_int {n j M q : ℤ}
    (hj : 4 ≤ j) (hn : 2*j ≤ n) (hM : n = 2*M+2) (ho : ¬ 2 ∣ M)
    (hq : j*(j-1) = (n-1)*q) (hc : M ∣ j*(j-1)*(j-2)) :
    (n-1)^3*(n-2)^2 < (n-2*j)^6 := by
  let d := n-2*j
  let y := n+1-4*j+4*q
  have hm : 3 ≤ M := by omega
  have hMp : 0 < M := by omega
  have hd : 0 ≤ d := by dsimp [d]; omega
  have he : d^2 = (2*M+1)*y+1 := by
    dsimp [d,y]
    linear_combination 4*hq + (n+1-4*j+4*q)*hM
  have hym : y % 4 = 1 := by dsimp [y]; omega
  have hy0 : 0 ≤ y := by
    by_contra! hneg
    have := mul_le_mul_of_nonneg_left (show y ≤ -1 by omega) (show 0 ≤ 2*M+1 by omega)
    nlinarith only [this,he,hm,sq_nonneg d]
  have ha : M ∣ d*(d^2-4) := by
    obtain ⟨a,ha⟩ := hc
    refine ⟨2*(d^2+d*(2-2*j)+(2-2*j)^2-4)-8*a,?_⟩
    dsimp [d]
    linear_combination ((n-2*j)^2+(n-2*j)*(2-2*j)+(2-2*j)^2-4)*hM - 8*ha
  obtain ⟨v,hv⟩ : M ∣ d*(y-3) := by
    obtain ⟨a,ha⟩ := ha
    exact ⟨a-2*d*y, by linear_combination ha - d*he⟩
  let z := d*v-2*y*(y-3)
  have hz : (y-3)*(y+1) = M*z := by
    dsimp [z]
    linear_combination d*hv - (y-3)*he
  have hy : 5 ≤ y := by
    by_contra! h
    rw [show y = 1 by omega] at hz
    have h4 : M ∣ 2*(2*1) := ⟨-z,by linear_combination -hz⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (cancel_two ho (cancel_two ho h4))
    omega
  let W := v^2-2*(y-4)*z
  have hi : M^2*W = (y+1)*(y-3)^2+8*M*(y-3) := by
    dsimp [W]
    linear_combination -(d*(y-3)+M*v)*hv + (y-3)^2*he + 2*M*(y-4)*hz
  have hWpos : 0 < W := by
    by_contra! h
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M) h
    have h2 : 0 < y-3 := by omega
    have h3 : 0 < y := by omega
    have h4 : 0 < (y+1)*(y-3)^2+8*M*(y-3) := by positivity
    linarith
  have hw : 8 ∣ W := by
    have h8 : 8 ∣ M^2-1 := by
      have hs : M^2 % 8 = 1 := by
        simp only [sq, Int.mul_emod, Int.emod_emod]
        have hod : M % 8 = 1 ∨ M % 8 = 3 ∨ M % 8 = 5 ∨ M % 8 = 7 := by omega
        rcases hod with h | h | h | h <;> rw [h] <;> decide
      omega
    obtain ⟨a,ha⟩ : ∃ a, y = 4*a+1 := ⟨y/4,by omega⟩
    have h8' : 8 ∣ M^2*W := by
      refine ⟨(2*a+1)*(2*a-1)^2+M*(y-3),?_⟩
      rw [hi,ha]
      ring
    have hc := dvd_sub h8' (dvd_mul_of_dvd_left h8 W)
    rwa [show M^2*W-(M^2-1)*W = W by ring] at hc
  have hW := Int.le_of_dvd hWpos hw
  have hmain : 4*M^2 < y^3 := by
    by_contra! hh
    have h1 : 2*(y-3) < M := by
      by_contra! h
      have hh1 := mul_nonneg hy0 (sq_nonneg (y-8))
      have hh2 : M^2 ≤ (2*(y-3))^2 := by gcongr
      nlinarith only [hh1,hh2,hy,hh]
    have h2 := mul_lt_mul_of_pos_left h1 hMp
    have h3 := mul_le_mul_of_nonneg_left hW (sq_nonneg M)
    nlinarith only [h2, h3, hh, hi, hy, sq_nonneg (y-1)]
  have hp : 0 < n-1 := by omega
  have hh : (n-1)*y < d^2 := by rw [he,show n-1 = 2*M+1 by omega]; omega
  calc
    _ = (n-1)^3*(4*M^2) := by rw [show n-2 = 2*M by omega]; ring
    _ < (n-1)^3*y^3 := by gcongr
    _ = ((n-1)*y)^3 := by ring
    _ < (d^2)^3 := by gcongr
    _ = _ := by dsimp [d]; ring

theorem near_center {n j : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n) (he : n%2 = 0)
    (h3 : ¬ 3 ∣ n-1) (hpair : n-1 ∣ j*(j-1))
    (hsmall : (n-2*j)^6 ≤ (n-1)^3*(n-2)^2) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra no
  have h4 := row_four hj hn he h3 hpair no
  let M := n/2-1
  have hM : n = 2*M+2 := by dsimp [M]; omega
  have ho : ¬ 2 ∣ M := by omega
  have hd : M ∣ n-2 := ⟨2, by omega⟩
  have hc := odd_transfer ho hd (by omega : 3 ≤ j) no
  obtain ⟨q,hq⟩ := hpair
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ j := by omega
  zify [h1,show 2 ≤ n by omega,hn] at hsmall
  zify [h1,h2,show 1 ≤ j by omega] at hj hn hM ho hq hc
  exact (not_lt_of_ge hsmall) (center_int hj hn hM ho hq hc)

-- Shift the two row identities to d = 3*j - n.  The error term J
-- has a nonzero residue mod 3 on this branch, including for negative d.
private theorem third_size {S d B J D : ℤ}
    (hs : 32768 ≤ S) (hD : 8 ≤ D) (hd : -D+8 ≤ d ∧ d ≤ D-8)
    (hB : (S+1)*B = d^2-d-8-6*S)
    (hid : S^2*J = (3*d-B-12)*B^2 + 16*(d-2)*B-64-S*(24*B+64))
    (hj : J ≠ 0) :
    S^4 < 32*D^5 := by
  by_contra! hpow
  have hp : 0 < S := by omega
  have hd0 : 0 < D := by omega
  have hds : 16*D ≤ S := by
    by_contra! hbad
    have hlt : S^5 < (16*D)^5 := by gcongr
    nlinarith only [hlt,hpow,mul_le_mul_of_nonneg_right hs (sq_nonneg (S^2))]
  let U := max B (-B)
  have hu : 0 ≤ U := by dsimp [U]; omega
  have hb1 : -U ≤ B ∧ B ≤ U := by dsimp [U]; omega
  have hb2 : B^2 = U^2 := by
    dsimp [U]
    rcases le_total B (-B) with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]
  have hsu : S*U ≤ D^2+6*S := by
    have hd2 := mul_nonneg (show 0 ≤ D-8-d by omega) (show 0 ≤ D-8+d by omega)
    dsimp [U]
    rcases le_total B (-B) with h | h
    · rw [max_eq_right h]
      nlinarith only [hd2,hd.1,hd.2,hB,hD,sq_nonneg d,h]
    · rw [max_eq_left h]
      nlinarith only [hd2,hd.1,hd.2,hB,hD,sq_nonneg d,h]
  have hud : U ≤ D := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hsu,mul_le_mul_of_nonneg_right hds hd0.le,
      mul_le_mul_of_nonneg_left hD hp.le]
  have hprod : -(D*U) ≤ (d-2)*B ∧ (d-2)*B ≤ D*U := by
    have hl : -D ≤ d-2 := by omega
    have hr : d-2 ≤ D := by omega
    have hl' := mul_le_mul_of_nonneg_right hl hu
    have hr' := mul_le_mul_of_nonneg_right hr hu
    rcases (show B = U ∨ B = -U by dsimp [U]; omega) with h | h
    · rw [h]
      constructor <;> linarith only [hl',hr']
    · rw [h]
      constructor <;> linarith only [hl',hr']
  have hlow := mul_le_mul_of_nonneg_right (show -(6*D) ≤ 3*d-B-12 by omega) (sq_nonneg U)
  have hhigh := mul_le_mul_of_nonneg_right (show 3*d-B-12 ≤ 6*D by omega) (sq_nonneg U)
  have hslo := mul_le_mul_of_nonneg_left (show -(24*U+64) ≤ 24*B+64 by omega) hp.le
  have hshi := mul_le_mul_of_nonneg_left (show 24*B+64 ≤ 24*U+64 by omega) hp.le
  have hm : S^2 ≤ 6*D*U^2+16*D*U+64+S*(24*U+64) := by
    rw [hb2] at hid
    rcases (show J ≤ -1 ∨ 1 ≤ J by omega) with hn | hn
    · linarith only [hid,hlow,hprod.1,hshi,mul_le_mul_of_nonneg_left hn (sq_nonneg S)]
    · linarith only [hid,hhigh,hprod.2,hslo,mul_le_mul_of_nonneg_left hn (sq_nonneg S)]
  have hsimp : S^2 ≤ 6*D*U^2+41*D^2+208*S := by
    nlinarith only [hm, hsu, mul_le_mul_of_nonneg_left hud hd0.le, hD]
  have hus : (S*U)^2 ≤ (D^2+6*S)^2 := by gcongr
  have hus' : S^2*U^2 ≤ 2*D^4+72*S^2 := by
    nlinarith only [hus, sq_nonneg (D^2-6*S)]
  have ha : S^4 ≤ 12*D^5+95*D^2*S^2+208*S^3 := by
    have h54 : 432*D ≤ 54*D^2 := by nlinarith only [hD]
    linarith only [mul_le_mul_of_nonneg_right hsimp (sq_nonneg S),
      mul_le_mul_of_nonneg_left hus' hd0.le,
      mul_le_mul_of_nonneg_right h54 (sq_nonneg S)]
  have hsq : (16*D)^2 ≤ S^2 := by gcongr
  have ht : 832 ≤ S := by omega
  linarith only [ha,hpow,mul_le_mul_of_nonneg_right hsq (sq_nonneg S),
    mul_le_mul_of_nonneg_right ht (pow_pos hp 3).le,pow_pos hp 4]

private theorem third_int {n j M q D : ℤ}
    (hM : n = 2*M+2) (ho : ¬ 2 ∣ M)
    (hq : j*(j-1) = (n-1)*q) (hc : M ∣ j*(j-1)*(j-2))
    (h3 : ¬ 3 ∣ n-1) (hn : 32770 ≤ n)
    (hD : 8 ≤ D) (hd : -D+8 ≤ 3*j-n ∧ 3*j-n ≤ D-8) :
    (n-2)^4 < 32*D^5 := by
  have he : 2 ∣ q := by
    have h2 : 2 ∣ j*(j-1) := by
      rcases (show 2 ∣ j ∨ 2 ∣ j-1 by omega) with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    rw [hq, show n-1 = 2*M+1 by omega, add_mul, one_mul] at h2
    exact (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right 2 M) q)).mp h2
  obtain ⟨x, hxq⟩ := he
  have hh : j*(j-1) = 2*x*(n-1) := by rw [hq,hxq,mul_comm]
  have hmx : M ∣ 2*(x*(j-2)) := by
    rw [hh, show n-1 = 2*M+1 by omega] at hc
    obtain ⟨b,hb⟩ := hc
    exact ⟨b-4*x*(j-2), by linear_combination hb⟩
  obtain ⟨t, ht⟩ := cancel_two ho hmx
  have hqt : q*(j-2) = (n-2)*t := by
    rw [hxq,show n-2=2*M by omega]
    linear_combination 2*ht
  let S := n-2
  let d := 3*j-n
  let u := 9*q-6*j+n+2
  let v := 27*t-27*q+9*j-n
  let B := u-6
  let w := (d+1)*v-u*B
  let J := B*w-v^2+8*v
  have hu : (S+1)*u = (d-2)*(d+1) := by
    dsimp [S,u,d]
    linear_combination -9*hq
  have hv : S*v = (d-2)*B-8 := by
    dsimp [S,v,B,d,u]
    linear_combination -27*hqt + 18*hq
  have hw : S*w = u*B-8*(d+1) := by
    dsimp [w]
    linear_combination (d+1)*hv - B*hu
  have hi : S^2*J = (3*d-B-12)*B^2+16*(d-2)*B-64-S*(24*B+64) := by
    change S^2*(B*w-v^2+8*v) = _
    have hh' : (S+1)*(B+6) = (d-2)*(d+1) := by
      rw [show B+6 = u by dsimp [B]; ring]
      exact hu
    have hw' : S*w = (B+6)*B-8*(d+1) := by
      rw [show B+6 = u by dsimp [B]; ring]
      exact hw
    linear_combination S*B*hw' + (8*S-S*v-((d-2)*B-8))*hv + B^2*hh'
  have hjn : J ≠ 0 := by
    have hres : (d%3 = 0 ∧ B%3 = 2 ∧ v%3 = 0) ∨
        (d%3 = 1 ∧ B%3 = 1 ∧ v%3 = 1) := by
      dsimp [d,B,u,v]
      omega
    suffices hJ : J % 3 ≠ 0 by
      intro h0
      rw [h0] at hJ
      contradiction
    dsimp [J,w]
    rw [show u = B+6 by dsimp [B]; ring]
    rcases hres with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
      simp only [sq, Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod, h1,h2,h3] <;>
      decide
  have hb : (S+1)*B = d^2-d-8-6*S := by
    dsimp [B]
    linear_combination hu
  exact third_size (S:=S) (d:=d) (B:=B) (J:=J) (D:=D)
    (by dsimp [S]; omega) hD hd hb hi hjn

theorem near_third {n j D : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n) (he : n%2 = 0)
    (h3 : ¬ 3 ∣ n-1) (hpair : n-1 ∣ j*(j-1))
    (hs : 32770 ≤ n) (hlo : n+8 ≤ 3*j+D) (hhi : 3*j+8 ≤ n+D)
    (hsmall : 32*D^5 ≤ (n-2)^4) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra no
  have h4 := row_four hj hn he h3 hpair no
  let M := n/2-1
  have hM : n = 2*M+2 := by dsimp [M]; omega
  have ho : ¬ 2 ∣ M := by omega
  have hc := odd_transfer ho (show M ∣ n-2 from ⟨2, by omega⟩) (by omega : 3 ≤ j) no
  obtain ⟨q,hq⟩ := hpair
  zify [show 1 ≤ j by omega,show 2 ≤ j by omega,show 1 ≤ n by omega,
    show 2 ≤ n by omega] at hM ho hq hc h3 hs hlo hhi hsmall
  exact (not_lt_of_ge hsmall) (third_int hM ho hq hc h3 hs (by omega) (by constructor <;> omega))

private theorem even_row {n j : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n)
    (no : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    n % 2 = 0 := by
  by_contra bad
  have ho : ¬ 2 ∣ n := by omega
  have ha : n ∣ n.choose 3 * 3 := by
    refine ⟨((n-1)/2)*(n-2), ?_⟩
    have e : n*(n-1)*(n-2) = 2*(n*(((n-1)/2)*(n-2))) := by
      calc
        _ = n*(2*((n-1)/2))*(n-2) := by rw [show 2*((n-1)/2) = n-1 by omega]
        _ = _ := by ring
    rw [six_choose] at e
    omega
  have hb : n ∣ n.choose j * j := by
    rw [choose_times_index (by omega : 1 ≤ j)]
    exact dvd_mul_right _ _
  obtain ⟨b,hb⟩ := odd_cancel ho no ha hb
  have hb1 : b = 1 := by
    by_contra hh
    rcases (show b = 0 ∨ 2 ≤ b by omega) with h0 | h2
    · rw [h0,mul_zero] at hb
      omega
    · nlinarith
  rw [hb1,mul_one] at hb
  have hm : ¬ 2 ∣ n-2 := by omega
  obtain ⟨c,hc⟩ := odd_transfer hm (dvd_refl _) (by omega : 3 ≤ j) no
  zify [show 1 ≤ j by omega, show 2 ≤ j by omega, show 2 ≤ n by omega] at hc
  zify at hb
  have h8 : ((n : ℤ)-2) ∣ 8 := by
    refine ⟨27*c - (9*(j : ℤ)^2-21*j+4), ?_⟩
    linear_combination 27*hc - (9*(j : ℤ)^2-21*j+4)*hb
  have hle := Int.le_of_dvd (by decide : (0 : ℤ)<8) h8
  omega

private theorem times_pair {n j : ℕ} (hj : 2 ≤ j) :
    n.choose j * (j*(j-1)) = n*(n-1)*(n-2).choose (j-2) := by
  have h2 (m : ℕ) : m*(m-1) = 2*m.choose 2 := by
    simpa [Nat.descFactorial, Nat.factorial, mul_comm, mul_left_comm, mul_assoc] using
      Nat.descFactorial_eq_factorial_mul_choose m 2
  calc
    _ = 2*(n.choose j * j.choose 2) := by rw [h2 j]; ring
    _ = 2*(n.choose 2 * (n-2).choose (j-2)) := by rw [Nat.choose_mul hj]
    _ = _ := by rw [h2 n]; ring

private theorem pair_multiple {n j : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n) (he : n % 2 = 0)
    (no : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    n-1 ∣ 3*(j*(j-1)) := by
  have ho : ¬ 2 ∣ n-1 := by omega
  have ha : n-1 ∣ n.choose 3 * 3 := by
    refine ⟨(n/2)*(n-2), ?_⟩
    have e : n*(n-1)*(n-2) = 2*((n-1)*((n/2)*(n-2))) := by
      calc
        _ = 2*(n/2)*(n-1)*(n-2) := by rw [show 2*(n/2) = n by omega]
        _ = _ := by ring
    rw [six_choose] at e
    omega
  have hb : n-1 ∣ n.choose j * (j*(j-1)) := by
    rw [times_pair (by omega : 2 ≤ j)]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact odd_cancel ho no ha hb

private theorem row_four_scaled {n j : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n)
    (he : n % 2 = 0) (hbig : 10 < n) (hpair : n-1 ∣ 3*(j*(j-1)))
    (no : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    4 ∣ n := by
  by_contra bad
  have ho : ¬ 2 ∣ n/2 := by omega
  have ha : n/2 ∣ n.choose 3 * 3 := by
    refine ⟨(n-1)*(n-2), ?_⟩
    have e : n*(n-1)*(n-2) = 2*(n/2)*((n-1)*(n-2)) := by
      rw [show 2*(n/2) = n by omega, mul_assoc]
    rw [six_choose] at e
    rw [mul_assoc 2] at e
    omega
  have hb : n/2 ∣ n.choose j * j := by
    rw [choose_times_index (by omega : 1 ≤ j)]
    exact dvd_mul_of_dvd_left (show n/2 ∣ n from ⟨2, by omega⟩) _
  obtain ⟨b, hb⟩ := odd_cancel ho no ha hb
  have hb' : 6*j = n*b := by
    calc
      _ = 2*(3*j) := by ring
      _ = _ := by rw [hb, ← mul_assoc, show 2*(n/2) = n by omega]
  have hbpos : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega, mul_zero] at hb'
    omega
  have hbmax : b ≤ 3 := by
    by_contra! h
    nlinarith
  obtain ⟨q,hq⟩ := hpair
  zify [show 1 ≤ j by omega, show 1 ≤ n by omega] at hq
  zify at hb' hbpos hbmax
  have hd : ((n : ℤ)-1) ∣ (b : ℤ)*(6-b) := by
    refine ⟨(b : ℤ)^2*(n+1)-6*b-12*q, ?_⟩
    linear_combination (6*(j : ℤ)+(n : ℤ)*b-6)*hb' - 12*hq
  have hpos : 0 < (b : ℤ)*(6-b) := by
    exact mul_pos (by omega) (by omega)
  have hle := Int.le_of_dvd hpos hd
  nlinarith [sq_nonneg ((b : ℤ)-3)]

private theorem tri_sub (u v : ℤ) : |u-v| ≤ |u|+|v| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)

/-- The final estimate only uses a nonzero integer, a quadratic bound and a size bound. -/
private theorem slope_finish {S b D U : ℤ}
    (hs : 0 < S) (hb : 1 ≤ b) (hd : 8*b ≤ D) (hds : D ≤ S)
    (hu : 0 ≤ U) (hu1 : S*U ≤ 3*D^2+9*b^2*S)
    (hsize : S^2 ≤ 18*b*D*U^2 + 72*b^3*D*U + 432*b^6 +
      S*(198*b^4*U+216*b^5*D+432*b^6)) :
    S^4 ≤ 324*b*D^5+4482*b^5*D*S^3 := by
  have hbp : 0 < b := by omega
  have hdp : 0 < D := by omega
  have hu2 : U ≤ 6*b*D := by
    apply le_of_mul_le_mul_left _ hs
    have ha : D^2 ≤ b*D*S := by
      calc
        _ = 1*D*D := by ring
        _ ≤ _ := by gcongr
    have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ b*S by positivity)
    linarith only [ha,h2,hu1,show 0 < b*D*S by positivity]
  have hsim : S^2 ≤ 18*b*D*U^2+1053*b^4*D^2+2214*b^6*S+216*b^5*D*S := by
    have hm := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ b^3*D by positivity)
    have hn := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ b^4 by positivity)
    have hp := mul_le_mul_of_nonneg_left
      (show (8*b)^2 ≤ D^2 by gcongr) (show 0 ≤ b^4 by positivity)
    linarith only [hsize,hm,hn,hp,show 0 ≤ b^4*D^2 by positivity]
  have hus : (S*U)^2 ≤ (3*D^2+9*b^2*S)^2 := by gcongr
  have hsq : S^2*U^2 ≤ 18*D^4+162*b^4*S^2 := by
    nlinarith only [hus,sq_nonneg (3*D^2-9*b^2*S)]
  have hD : D ≤ b*S := by nlinarith only [hds,hs,hb]
  have h₁ := mul_le_mul_of_nonneg_left hsim (sq_nonneg S)
  have h₂ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ b*D by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hD (show 0 ≤ b^4*D*S^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hd (show 0 ≤ b^5*S^3 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (show 1 ≤ S by omega) (show 0 ≤ b^5*D*S^2 by positivity)
  -- 2916+1053+277+216 = 4462, leaving twenty units of slack.
  linarith only [h₁,h₂,h₃,h₄,h₅,show 0 ≤ b^6*S^3 by positivity,show 0 ≤ b^5*D*S^3 by positivity]

set_option maxHeartbeats 1200000 in
private theorem slope_size {S d b c A e B J D : ℤ} (hs : 0 < S)
    (hb : 1 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b)
    (ha : 0 ≤ A) (hab : A ≤ b^2) (he : e = A-2*c^2)
    (hd : |d| + 8*b ≤ D) (hds : D ≤ S)
    (hu : (S+1)*B = 3*(d^2-c*d-A)-9*(S+1)*A)
    (hj : J ≠ 0)
    (hid : S^2*J =
        (9*c*d-B-12*A-12*c^2)*B^2 + 72*A*c*(d-2*c)*B - 432*A^2*c^2
          + S*(-9*(e*(3*A+e)+12*A*c^2)*B+108*A*c*e*(d+c)-432*A^2*c^2)) :
    S^4 ≤ 324*b*D^5+4482*b^5*D*S^3 := by
  have hbp : 0 < b := by omega
  have hD : 8*b ≤ D := by linarith [abs_nonneg d]
  have hdp : 0 < D := by omega
  have hdD : |d| ≤ D := by omega
  have hc2 : c^2 ≤ b^2 := by gcongr
  have he2 : |e| ≤ 2*b^2 := by
    rw [he]
    apply abs_le.mpr
    constructor <;> linarith only [ha,hab,hc2,sq_nonneg c]
  have h3 : |3*A+e| ≤ 5*b^2 := by
    have h := abs_add_le (3*A) e
    rw [abs_of_nonneg (show 0 ≤ 3*A by positivity)] at h
    linarith only [h,he2,hab]
  have hE : |e*(3*A+e)+12*A*c^2| ≤ 22*b^4 := by
    calc
      _ ≤ |e*(3*A+e)| + |12*A*c^2| := abs_add_le _ _
      _ = |e| * |3*A+e| + 12*A*c^2 := by
        rw [abs_mul,abs_of_nonneg (show 0 ≤ 12*A*c^2 by positivity)]
      _ ≤ (2*b^2)*(5*b^2) + 12*b^2*b^2 := by gcongr
      _ = _ := by ring
  have hsu : S* |B| ≤ 3*D^2+9*b^2*S := by
    have hbound : |3*(d^2-c*d-A)-9*(S+1)*A| ≤ 3*D^2+9*b^2*S := by
      have h1 := tri_sub (3*(d^2-c*d-A)) (9*(S+1)*A)
      rw [abs_mul,abs_of_nonneg (show (0 : ℤ) ≤ 3 by decide),
        abs_of_nonneg (show 0 ≤ 9*(S+1)*A by positivity)] at h1
      have h2 := tri_sub (d^2-c*d) A
      rw [abs_of_nonneg ha] at h2
      have h3' := tri_sub (d^2) (c*d)
      rw [abs_pow,abs_mul,abs_of_nonneg hc] at h3'
      have h4 := mul_le_mul_of_nonneg_right hcb (abs_nonneg d)
      have h5 := mul_le_mul_of_nonneg_right hab hs.le
      have h6 : (|d| + 8*b)^2 ≤ D^2 := by gcongr
      linarith only [h1,h2,h3',h4,h5,h6,hab,sq_nonneg b,
        mul_nonneg hbp.le (abs_nonneg d)]
    rw [← hu,abs_mul,abs_of_nonneg (show 0 ≤ S+1 by positivity)] at hbound
    linarith only [hbound,abs_nonneg B]
  have huD : |B| ≤ 6*b*D := by
    apply le_of_mul_le_mul_left _ hs
    have ha' : D^2 ≤ b*D*S := by
      calc
        _ = 1*D*D := by ring
        _ ≤ _ := by gcongr
    have h2 := mul_le_mul_of_nonneg_left hD (show 0 ≤ b*S by positivity)
    linarith only [ha',h2,hsu,show 0 < b*D*S by positivity]
  have hcoef : |9*c*d-B-12*A-12*c^2| ≤ 18*b*D := by
    have h1 := tri_sub (9*c*d-B-12*A) (12*c^2)
    have h2 := tri_sub (9*c*d-B) (12*A)
    have h4 := tri_sub (9*c*d) B
    rw [abs_of_nonneg (show 0 ≤ 12*c^2 by positivity)] at h1
    rw [abs_of_nonneg (show 0 ≤ 12*A by positivity)] at h2
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 9*c by positivity)] at h4
    have h5 : c* |d| ≤ b*D := by gcongr
    linarith only [h1,h2,h4,h5,huD,hab,hc2,mul_le_mul_of_nonneg_left hD hbp.le]
  have hdc : |d-2*c| ≤ D := by
    have h := tri_sub d (2*c)
    rw [abs_of_nonneg (show 0 ≤ 2*c by positivity)] at h
    linarith only [h,hd,hcb,hbp]
  have hdcp : |d+c| ≤ D := by
    have h := abs_add_le d c
    rw [abs_of_nonneg hc] at h
    linarith only [h,hd,hcb,hbp]
  have hL : |(9*c*d-B-12*A-12*c^2)*B^2 + 72*A*c*(d-2*c)*B - 432*A^2*c^2| ≤
      18*b*D* |B|^2+72*b^3*D* |B|+432*b^6 := by
    apply (tri_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_pow,abs_mul (72*A*c*(d-2*c)),abs_mul (72*A*c),
        abs_of_nonneg (show 0 ≤ 72*A*c by positivity),
        abs_of_nonneg (show 0 ≤ 432*A^2*c^2 by positivity)]
    calc
      _ ≤ 18*b*D* |B|^2 + 72*b^2*b*D* |B| + 432*(b^2)^2*b^2 := by gcongr
      _ = _ := by ring
  have hR : |(-9 : ℤ)*(e*(3*A+e)+12*A*c^2)*B+108*A*c*e*(d+c)-432*A^2*c^2| ≤
      198*b^4* |B|+216*b^5*D+432*b^6 := by
    apply (tri_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul (-9 : ℤ),show |(-9 : ℤ)| = 9 by decide,
        abs_mul (108*A*c*e),abs_mul (108*A*c),
        abs_of_nonneg (show 0 ≤ 108*A*c by positivity),
        abs_of_nonneg (show 0 ≤ 432*A^2*c^2 by positivity)]
    calc
      _ ≤ 9*(22*b^4)* |B| + 108*b^2*b*(2*b^2)*D + 432*(b^2)^2*b^2 := by gcongr
      _ = _ := by ring
  apply slope_finish (U:=|B|) hs hb hD hds (abs_nonneg _) hsu
  have habs : 1 ≤ |J| := by
    rcases lt_or_gt_of_ne hj with hn | hn
    · rw [abs_of_neg hn]; omega
    · rw [abs_of_pos hn]; omega
  calc
    S^2 ≤ |S^2*J| := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg S)]
      simpa using mul_le_mul_of_nonneg_left habs (sq_nonneg S)
    _ = _ := congrArg (fun v : ℤ => |v|) hid
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul S,abs_of_nonneg hs.le]
      exact add_le_add hL (mul_le_mul_of_nonneg_left hR hs.le)

set_option maxHeartbeats 1200000 in
private theorem slope_residue {n j a b q t : ℤ} (hm : ¬ b ∣ 27*a^6*(5*n+22)) :
    let S := n-2
    let d := b*j-a*n
    let c := b-2*a
    let A := a*(b-a)
    let e := A-2*c^2
    let u := b^2*q-3*a*b*(2*j-1)+3*a^2*(n-1)
    let B := u-9*A
    let T := b^3*(n-1)*t-3*a*b^2*(3*j^2-6*j+2)+9*a^2*b*S*(j-1)-3*a^3*S^2
    let v := T-(d-2*c)*u
    let w := 3*(d+c)*v-u*B
    (B-3*e)*w-3*v^2+36*A*c*v ≠ 0 := by
  let S := n-2
  let f := fun r : ℤ =>
    let d := r*j-a*n
    let c := r-2*a
    let A := a*(r-a)
    let e := A-2*c^2
    let u := r^2*q-3*a*r*(2*j-1)+3*a^2*(n-1)
    let B := u-9*A
    let T := r^3*(n-1)*t-3*a*r^2*(3*j^2-6*j+2)+9*a^2*r*S*(j-1)-3*a^3*S^2
    let v := T-(d-2*c)*u
    let w := 3*(d+c)*v-u*B
    (B-3*e)*w-3*v^2+36*A*c*v
  change f b ≠ 0
  have h0 : f 0 = 27*a^6*(5*n+22) := by dsimp [f,S]; ring
  have hb : b ≡ 0 [ZMOD b] := Int.modEq_zero_iff_dvd.mpr (dvd_refl b)
  have hc : f b ≡ f 0 [ZMOD b] := by
    dsimp only [f]
    gcongr
  intro h
  rw [h,h0] at hc
  exact hm (Int.modEq_zero_iff_dvd.mp hc.symm)

set_option maxHeartbeats 1600000 in
private theorem slope_int {n j a b q t D : ℤ}
    (hn : 10 < n) (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : 2*a ≤ b)
    (hq : 3*(j*(j-1)) = (n-1)*q) (ht : q*(j-2) = (n-2)*t)
    (hm : ¬ b ∣ 27*a^6*(5*n+22)) (hd : |b*j-a*n|+8*b ≤ D) (hds : D ≤ n-2) :
    (n-2)^4 ≤ 324*b*D^5+4482*b^5*D*(n-2)^3 := by
  let S := n-2
  let d := b*j-a*n
  let c := b-2*a
  let A := a*(b-a)
  let e := A-2*c^2
  let u := b^2*q-3*a*b*(2*j-1)+3*a^2*(n-1)
  let B := u-9*A
  let T := b^3*(n-1)*t-3*a*b^2*(3*j^2-6*j+2)+9*a^2*b*S*(j-1)-3*a^3*S^2
  let v := T-(d-2*c)*u
  let w := 3*(d+c)*v-u*B
  let J := (B-3*e)*w-3*v^2+36*A*c*v
  have hu : (S+1)*u = 3*(d^2-c*d-A) := by
    dsimp [S,u,d,c,A]
    linear_combination -b^2*hq
  have hv : S*v = (d-2*c)*B-12*A*c := by
    dsimp [v,T,S,B,d,c,A,u]
    linear_combination -b^3*(n-1)*ht + b^2*a*(4-n)*hq
  have hw : S*w = (u+3*e)*B-36*A*c*(d+c) := by
    change S*(3*(d+c)*v-u*B) = _
    rw [show e = A-2*c^2 from rfl]
    linear_combination 3*(d+c)*hv - B*hu
  have hbu : (S+1)*B = 3*(d^2-c*d-A)-9*(S+1)*A := by
    dsimp [B]
    linear_combination hu
  have hi : S^2*J =
        (9*c*d-B-12*A-12*c^2)*B^2 + 72*A*c*(d-2*c)*B - 432*A^2*c^2
          + S*(-9*(e*(3*A+e)+12*A*c^2)*B+108*A*c*e*(d+c)-432*A^2*c^2) := by
    change S^2*((B-3*e)*w-3*v^2+36*A*c*v) = _
    rw [show u = B+9*A by dsimp [B]; ring] at hw
    linear_combination S*(B-3*e)*hw +
      (36*S*A*c-3*S*v-3*((d-2*c)*B-12*A*c))*hv + B^2*hbu
  have hJ : J ≠ 0 := slope_residue (j:=j) (q:=q) (t:=t) hm
  have hA : 0 ≤ A := mul_nonneg ha (by omega)
  have hAb : A ≤ b^2 := by
    dsimp [A]
    nlinarith only [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  exact slope_size (S:=S) (b:=b) (D:=D) (by dsimp [S]; omega) hb
    (show 0 ≤ c by dsimp [c]; omega) (show c ≤ b by dsimp [c]; omega) hA hAb
    (show e = A-2*c^2 from rfl) hd hds hbu hJ hi

/-- A necessary estimate for a hypothetical cubic counterexample.
It applies at once to every rational slope with the displayed nondivisibility. -/
theorem rational_bands {n j : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n) (hbig : 10 < n)
    (no : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j))
    (a b D : ℤ) (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : 2*a ≤ b)
    (hm : ¬ b ∣ 27*a^6*(5*n+22)) (hd : |b*j-a*n|+8*b ≤ D) (hds : D ≤ (n:ℤ)-2) :
    ((n:ℤ)-2)^4 ≤ 324*b*D^5+4482*b^5*D*((n:ℤ)-2)^3 := by
  have he := even_row hj hn no
  have hp := pair_multiple hj hn he no
  have h4 := row_four_scaled hj hn he hbig hp no
  let M := n/2-1
  have hM : n = 2*M+2 := by dsimp [M]; omega
  have ho : ¬ 2 ∣ M := by omega
  have hc := odd_transfer ho (show M ∣ n-2 from ⟨2, by omega⟩) (by omega : 3 ≤ j) no
  obtain ⟨q, hq⟩ := hp
  zify [show 1 ≤ j by omega,show 2 ≤ j by omega,show 1 ≤ n by omega] at hM ho hq hc hbig
  have hq2 : (2:ℤ) ∣ (q:ℤ) := by
    have h2 : (2:ℤ) ∣ (j:ℤ)*(j-1) := by
      rcases (show (2:ℤ) ∣ (j:ℤ) ∨ (2:ℤ) ∣ (j:ℤ)-1 by omega) with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    replace h2 := dvd_mul_of_dvd_right h2 (3 : ℤ)
    rw [hq, show (n:ℤ)-1 = 2*M+1 by omega, add_mul, one_mul] at h2
    exact (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right 2 (M:ℤ)) (q:ℤ))).mp h2
  obtain ⟨x,hx⟩ := hq2
  have hmx : (M:ℤ) ∣ 2*(x*((j:ℤ)-2)) := by
    replace hc := dvd_mul_of_dvd_right hc (3:ℤ)
    rw [← mul_assoc, hq, hx, show (n:ℤ)-1=2*M+1 by omega] at hc
    obtain ⟨r,hr⟩ := hc
    exact ⟨r-4*x*((j:ℤ)-2),by linear_combination hr⟩
  obtain ⟨t,ht⟩ := cancel_two ho hmx
  have hqt : (q:ℤ)*(j-2) = ((n:ℤ)-2)*t := by
    rw [hx,show (n:ℤ)-2=2*M by omega]
    linear_combination 2*ht
  exact slope_int hbig ha hb hab hq hqt hm hd hds

private theorem horner_step {x v b : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1)
    (c : ℚ) (hv : |v| ≤ b) : |c + x*v| ≤ |c| + b/100 := by
  have h := abs_add_le c (x*v)
  rw [abs_mul, abs_of_nonneg hx] at h
  linarith only [h, hv, mul_le_mul_of_nonneg_right hs (abs_nonneg v)]

-- A single polynomial with rational coefficients witnesses both statements.
-- The twelve rows below use Horner evaluation; the clearing equality checks
-- all coefficients against the original cubic expression.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem horner_certificate :
    ∃ H : ℚ → ℚ → ℚ,
      (∀ {x y : ℚ}, 0 < x → 100*x ≤ 1 → 0 ≤ y → y ≤ 21 →
        -14*x-300000*y^2 ≤ H x y ∧ H x y < 0) ∧
      (∀ x y : ℚ,
        let g := 1+x^5*y
        let a := 1-x^4*y
        let t := a*(1-2*x^4*y)
        let u := a*(a-2*x^3*y*g)
        let v := a^2*((3-4*x^4*y)*g-x*a)-4*x^2*y*a*g^2
        (-v^3*x^3 - 27*v^2*u*x^2*g - 135*v^2*t*x*g^2 + 567*v*u^2*x*g^2 + 486*v*u*t*g^3 - 1458*u^3*g^3 - 1611*v^2*x^3*y*g^3 - 7695*v*u*x^2*y*g^4 - 25029*v*t*x*y*g^5 + 75087*u^2*x*y*g^5 - 33372*v*x^3*y^2*g^6) = x^4*H x y) := by
  let edgeCoeff1 (x : ℚ) : ℚ :=
    5652 + x*((-3096) + x*(768 + x*((-72) + x*(111 + x*((-18))))))

  have edgeCoeff1_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff1 x| ≤ 6000 := by
    dsimp only [edgeCoeff1]
    exact (horner_step hx hs 5652
        (horner_step hx hs (-3096)
        (horner_step hx hs 768
        (horner_step hx hs (-72)
        (horner_step hx hs 111
        (le_refl |((-18) : ℚ)|)))))).trans (by norm_num)

  let edgeCoeff2 (x : ℚ) : ℚ :=
    261765 + x*((-127611) + x*(28773 + x*((-16539) + x*((-39087) + x*(42837 + x*((-14727) + x*(2169 + x*((-708) + x*(147)))))))))

  have edgeCoeff2_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff2 x| ≤ 300000 := by
    dsimp only [edgeCoeff2]
    exact (horner_step hx hs 261765
        (horner_step hx hs (-127611)
        (horner_step hx hs 28773
        (horner_step hx hs (-16539)
        (horner_step hx hs (-39087)
        (horner_step hx hs 42837
        (horner_step hx hs (-14727)
        (horner_step hx hs 2169
        (horner_step hx hs (-708)
        (le_refl |(147 : ℚ)|)))))))))).trans (by norm_num)

  let edgeCoeff3 (x : ℚ) : ℚ :=
    133488 + x*(0 + x*(146268 + x*(708588 + x*((-2515751) + x*(2081034 + x*((-785211) + x*(226560 + x*(49875 + x*((-212706) + x*(111169 + x*((-22644) + x*(3630 + x*((-720))))))))))))))

  have edgeCoeff3_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff3 x| ≤ 140000 := by
    dsimp only [edgeCoeff3]
    exact (horner_step hx hs 133488
        (horner_step hx hs 0
        (horner_step hx hs 146268
        (horner_step hx hs 708588
        (horner_step hx hs (-2515751)
        (horner_step hx hs 2081034
        (horner_step hx hs (-785211)
        (horner_step hx hs 226560
        (horner_step hx hs 49875
        (horner_step hx hs (-212706)
        (horner_step hx hs 111169
        (horner_step hx hs (-22644)
        (horner_step hx hs 3630
        (le_refl |((-720) : ℚ)|)))))))))))))).trans (by norm_num)

  let edgeCoeff4 (x : ℚ) : ℚ :=
    (-133488) + x*(1067904 + x*((-292536) + x*(315288 + x*(5976663 + x*((-10900056) + x*(6779589 + x*((-2177280) + x*(426840 + x*(451605 + x*((-431805) + x*(122106 + x*((-16305) + x*(2355)))))))))))))

  have edgeCoeff4_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff4 x| ≤ 12000000 := by
    dsimp only [edgeCoeff4]
    exact (horner_step hx hs (-133488)
        (horner_step hx hs 1067904
        (horner_step hx hs (-292536)
        (horner_step hx hs 315288
        (horner_step hx hs 5976663
        (horner_step hx hs (-10900056)
        (horner_step hx hs 6779589
        (horner_step hx hs (-2177280)
        (horner_step hx hs 426840
        (horner_step hx hs 451605
        (horner_step hx hs (-431805)
        (horner_step hx hs 122106
        (horner_step hx hs (-16305)
        (le_refl |(2355 : ℚ)|)))))))))))))).trans (by norm_num)

  let edgeCoeff5 (x : ℚ) : ℚ :=
    (-1067904) + x*(3883932 + x*((-1811556) + x*((-2381505) + x*(21490074 + x*((-25338351) + x*(12009600 + x*((-3218940) + x*((-62280) + x*(919275 + x*((-390204) + x*(57027 + x*((-5418)))))))))))))

  have edgeCoeff5_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff5 x| ≤ 12000000 := by
    dsimp only [edgeCoeff5]
    exact (horner_step hx hs (-1067904)
        (horner_step hx hs 3883932
        (horner_step hx hs (-1811556)
        (horner_step hx hs (-2381505)
        (horner_step hx hs 21490074
        (horner_step hx hs (-25338351)
        (horner_step hx hs 12009600
        (horner_step hx hs (-3218940)
        (horner_step hx hs (-62280)
        (horner_step hx hs 919275
        (horner_step hx hs (-390204)
        (horner_step hx hs 57027
        (le_refl |((-5418) : ℚ)|))))))))))))).trans (by norm_num)

  let edgeCoeff6 (x : ℚ) : ℚ :=
    (-3737664) + x*(8499204 + x*((-4412800) + x*((-12846681) + x*(42758034 + x*((-34791175) + x*(12587868 + x*((-2297424) + x*((-932228) + x*(774177 + x*((-142818) + x*(8989)))))))))))

  have edgeCoeff6_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff6 x| ≤ 12000000 := by
    dsimp only [edgeCoeff6]
    exact (horner_step hx hs (-3737664)
        (horner_step hx hs 8499204
        (horner_step hx hs (-4412800)
        (horner_step hx hs (-12846681)
        (horner_step hx hs 42758034
        (horner_step hx hs (-34791175)
        (horner_step hx hs 12587868
        (horner_step hx hs (-2297424)
        (horner_step hx hs (-932228)
        (horner_step hx hs 774177
        (horner_step hx hs (-142818)
        (le_refl |(8989 : ℚ)|)))))))))))).trans (by norm_num)

  let edgeCoeff7 (x : ℚ) : ℚ :=
    (-7475328) + x*(12415788 + x*((-4816140) + x*((-27746574) + x*(51037644 + x*((-28920294) + x*(7656888 + x*((-246384) + x*((-935856) + x*(249504 + x*((-10836)))))))))))

  have edgeCoeff7_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff7 x| ≤ 12000000 := by
    dsimp only [edgeCoeff7]
    exact (horner_step hx hs (-7475328)
        (horner_step hx hs 12415788
        (horner_step hx hs (-4816140)
        (horner_step hx hs (-27746574)
        (horner_step hx hs 51037644
        (horner_step hx hs (-28920294)
        (horner_step hx hs 7656888
        (horner_step hx hs (-246384)
        (horner_step hx hs (-935856)
        (horner_step hx hs 249504
        (le_refl |((-10836) : ℚ)|))))))))))).trans (by norm_num)

  let edgeCoeff8 (x : ℚ) : ℚ :=
    (-9344160) + x*(12594708 + x*((-815640) + x*((-33025722) + x*(36864063 + x*((-14074425) + x*(2216700 + x*(594468 + x*((-300720) + x*(9420)))))))))

  have edgeCoeff8_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff8 x| ≤ 12000000 := by
    dsimp only [edgeCoeff8]
    exact (horner_step hx hs (-9344160)
        (horner_step hx hs 12594708
        (horner_step hx hs (-815640)
        (horner_step hx hs (-33025722)
        (horner_step hx hs 36864063
        (horner_step hx hs (-14074425)
        (horner_step hx hs 2216700
        (horner_step hx hs 594468
        (horner_step hx hs (-300720)
        (le_refl |(9420 : ℚ)|)))))))))).trans (by norm_num)

  let edgeCoeff9 (x : ℚ) : ℚ :=
    (-7475328) + x*(8857044 + x*(3665284 + x*((-22848477) + x*(15259638 + x*((-3501136) + x*((-29952) + x*(245040 + x*((-5760)))))))))

  have edgeCoeff9_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff9 x| ≤ 12000000 := by
    dsimp only [edgeCoeff9]
    exact (horner_step hx hs (-7475328)
        (horner_step hx hs 8857044
        (horner_step hx hs 3665284
        (horner_step hx hs (-22848477)
        (horner_step hx hs 15259638
        (horner_step hx hs (-3501136)
        (horner_step hx hs (-29952)
        (horner_step hx hs 245040
        (le_refl |((-5760) : ℚ)|))))))))).trans (by norm_num)

  let edgeCoeff10 (x : ℚ) : ℚ :=
    (-3737664) + x*(4139532 + x*(4068624 + x*((-8730645) + x*(3054624 + x*((-234192) + x*((-128928) + x*(2352)))))))

  have edgeCoeff10_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff10 x| ≤ 12000000 := by
    dsimp only [edgeCoeff10]
    exact (horner_step hx hs (-3737664)
        (horner_step hx hs 4139532
        (horner_step hx hs 4068624
        (horner_step hx hs (-8730645)
        (horner_step hx hs 3054624
        (horner_step hx hs (-234192)
        (horner_step hx hs (-128928)
        (le_refl |(2352 : ℚ)|)))))))).trans (by norm_num)

  let edgeCoeff11 (x : ℚ) : ℚ :=
    (-1067904) + x*(1157364 + x*(1823340 + x*((-1489536) + x*(152064 + x*(39552 + x*((-576)))))))

  have edgeCoeff11_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff11 x| ≤ 12000000 := by
    dsimp only [edgeCoeff11]
    exact (horner_step hx hs (-1067904)
        (horner_step hx hs 1157364
        (horner_step hx hs 1823340
        (horner_step hx hs (-1489536)
        (horner_step hx hs 152064
        (horner_step hx hs 39552
        (le_refl |((-576) : ℚ)|))))))).trans (by norm_num)

  let edgeCoeff12 (x : ℚ) : ℚ :=
    (-133488) + x*(146268 + x*(313280 + x*((-32064) + x*((-5376) + x*(64)))))

  have edgeCoeff12_bound {x : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1) :
      |edgeCoeff12 x| ≤ 12000000 := by
    dsimp only [edgeCoeff12]
    exact (horner_step hx hs (-133488)
        (horner_step hx hs 146268
        (horner_step hx hs 313280
        (horner_step hx hs (-32064)
        (horner_step hx hs (-5376)
        (le_refl |(64 : ℚ)|)))))).trans (by norm_num)

  let edgeTail (x y : ℚ) : ℚ :=
    edgeCoeff4 x + (x^5*y)*(edgeCoeff5 x + (x^5*y)*(edgeCoeff6 x + (x^5*y)*(edgeCoeff7 x + (x^5*y)*(edgeCoeff8 x + (x^5*y)*(edgeCoeff9 x + (x^5*y)*(edgeCoeff10 x + (x^5*y)*(edgeCoeff11 x + (x^5*y)*(edgeCoeff12 x))))))))

  have sum_step {x v u : ℚ} (hx : 0 ≤ x) (h : 2*x ≤ 1)
      (hu : |u| ≤ 12000000) (hv : |v| ≤ 24000000) :
      |u+x*v| ≤ 24000000 := by
    have ht := abs_add_le u (x*v)
    rw [abs_mul, abs_of_nonneg hx] at ht
    linarith only [ht, hu, hv, mul_le_mul_of_nonneg_right h (abs_nonneg v)]

  have edgeTail_bound {x y : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1)
      (hy : 0 ≤ y) (ht : y ≤ 21) : |edgeTail x y| ≤ 24000000 := by
    have h : 2*(x^5*y) ≤ 1 := by
      calc
        _ ≤ 2*((1/100 : ℚ)^5*21) := by
          have hxx : x ≤ 1/100 := by linarith
          gcongr
        _ ≤ 1 := by norm_num
    have hn : 0 ≤ x^5*y := by positivity
    dsimp only [edgeTail]
    apply sum_step hn h (edgeCoeff4_bound hx hs)
    apply sum_step hn h (edgeCoeff5_bound hx hs)
    apply sum_step hn h (edgeCoeff6_bound hx hs)
    apply sum_step hn h (edgeCoeff7_bound hx hs)
    apply sum_step hn h (edgeCoeff8_bound hx hs)
    apply sum_step hn h (edgeCoeff9_bound hx hs)
    apply sum_step hn h (edgeCoeff10_bound hx hs)
    apply sum_step hn h (edgeCoeff11_bound hx hs)
    exact (edgeCoeff12_bound hx hs).trans (by norm_num)

  let edgeRest (x y : ℚ) : ℚ :=
    edgeCoeff2 x + y * edgeCoeff3 x + x^4*y^2 * edgeTail x y

  let edgeH (x y : ℚ) : ℚ :=
    -9*x + x^2 + x*y*edgeCoeff1 x - 236196*y^2 + x*y^2 * edgeRest x y

  have rest_bound {x y : ℚ} (hx : 0 ≤ x) (hs : 100*x ≤ 1)
      (hy : 0 ≤ y) (ht : y ≤ 21) : |edgeRest x y| ≤ 4000000 := by
    have hxx : x ≤ 1/100 := by linarith
    dsimp only [edgeRest]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul y,abs_mul (x^4*y^2),abs_of_nonneg hy,
      abs_of_nonneg (show 0 ≤ x^4*y^2 by positivity)]
    calc
      _ ≤ 300000+21*140000+(1/100:ℚ)^4*21^2*24000000 := by
        have h1 := edgeCoeff2_bound hx hs
        have h2 := edgeCoeff3_bound hx hs
        have h3 := edgeTail_bound hx hs hy ht
        gcongr
      _ ≤ _ := by norm_num

  have H_bounds {x y : ℚ} (hx : 0 < x) (hs : 100*x ≤ 1)
      (hy : 0 ≤ y) (ht : y ≤ 21) :
      -14*x-300000*y^2 ≤ edgeH x y ∧ edgeH x y < 0 := by
    have hu := abs_le.mp (edgeCoeff1_bound hx.le hs)
    have hv := abs_le.mp (rest_bound hx.le hs hy ht)
    have hpos : 0 ≤ x*y := by positivity
    have hpos2 : 0 ≤ x*y^2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hu.1 hpos
    have h2 := mul_le_mul_of_nonneg_left hu.2 hpos
    have h3 := mul_le_mul_of_nonneg_left hv.1 hpos2
    have h4 := mul_le_mul_of_nonneg_left hv.2 hpos2
    have h5 := mul_nonneg hx.le (sq_nonneg (2-1500*y))
    have h6 := mul_le_mul_of_nonneg_right hs (sq_nonneg y)
    have h7 := mul_le_mul_of_nonneg_right hs hx.le
    dsimp only [edgeH]
    constructor <;> linarith only [hx, h1,h2,h3,h4,h5,h6,h7,sq_nonneg x,sq_nonneg y]

  let polyScaled (x y g t u v : ℚ) : ℚ :=
    -v^3*x^3 - 27*v^2*u*x^2*g - 135*v^2*t*x*g^2 +
    567*v*u^2*x*g^2 + 486*v*u*t*g^3 - 1458*u^3*g^3 -
    1611*v^2*x^3*y*g^3 - 7695*v*u*x^2*y*g^4 - 25029*v*t*x*y*g^5 +
    75087*u^2*x*y*g^5 - 33372*v*x^3*y^2*g^6
  have cleared (x y : ℚ) :
      let g := 1+x^5*y
      let a := 1-x^4*y
      let t := a*(1-2*x^4*y)
      let u := a*(a-2*x^3*y*g)
      let v := a^2*((3-4*x^4*y)*g-x*a)-4*x^2*y*a*g^2
      polyScaled x y g t u v = x^4*edgeH x y := by
    dsimp only [polyScaled,edgeH,edgeRest,edgeTail,
      edgeCoeff1,edgeCoeff2,edgeCoeff3,edgeCoeff4,edgeCoeff5,edgeCoeff6,
      edgeCoeff7,edgeCoeff8,edgeCoeff9,edgeCoeff10,edgeCoeff11,edgeCoeff12]
    ring

  exact ⟨edgeH,@H_bounds,cleared⟩

set_option maxHeartbeats 2000000 in
private theorem cleared_value (edgeH : ℚ → ℚ → ℚ)
    (cleared : ∀ x y : ℚ,
        let g := 1+x^5*y
        let a := 1-x^4*y
        let t := a*(1-2*x^4*y)
        let u := a*(a-2*x^3*y*g)
        let v := a^2*((3-4*x^4*y)*g-x*a)-4*x^2*y*a*g^2
        (-v^3*x^3 - 27*v^2*u*x^2*g - 135*v^2*t*x*g^2 + 567*v*u^2*x*g^2 + 486*v*u*t*g^3 - 1458*u^3*g^3 - 1611*v^2*x^3*y*g^3 - 7695*v*u*x^2*y*g^4 - 25029*v*t*x*y*g^5 + 75087*u^2*x*y*g^5 - 33372*v*x^3*y^2*g^6) = x^4*edgeH x y)
    {S j q t w R x y : ℚ} (hs : 0 < S) (hj : 0 < j)
    (hq : j*(j-1) = (S+1)*q) (ht : S*t = q*(j-2)) (hw : S*w = q*(q-2))
    (hr : S^2*R = q^2*(3*j-4-q)-4*S*q) (hx : x = j/S) (hy : y = S^4/j^5) :
    y^3*(1+x^5*y)^9*(fun T U V : ℚ => -V^3 - 27*V^2*U - 135*V^2*T + 567*V*U^2 + 486*V*U*T - 1458*U^3 - 1611*V^2-7695*V*U-25029*V*T+75087*U^2-33372*V) t w R = x*edgeH x y := by
  let g := 1+x^5*y
  let a := 1-x^4*y
  have hx0 : 0 < x := by rw [hx]; positivity
  have hs1 : S*x^5*y = 1 := by rw [hx,hy]; field_simp
  have hj1 : j*x^4*y = 1 := by rw [hx,hy]; field_simp
  have hg : g = (S+1)/S := by dsimp [g]; rw [hx,hy]; field_simp
  have ha : a = q*(x^3*y*g) := by
    dsimp only [a]
    rw [hg,hx,hy]
    field_simp
    linear_combination hq
  have htn : a*(1-2*x^4*y) = t*(x^2*y*g) := by
    have hld : S*x = j := by rw [hx]; field_simp
    have hterm : S*x*(1-2*x^4*y) = j-2 := by rw [hld]; linear_combination -2*hj1
    rw [ha]
    apply mul_left_cancel₀ hs.ne'
    linear_combination q*x^2*y*g*hterm - x^2*y*g*ht
  have hwn : a*(a-2*x^3*y*g) = w*(x*y*g^2) := by
    calc
      _ = q*(q-2)*x^6*y^2*g^2 := by rw [ha]; ring
      _ = (S*x^5*y)*(w*(x*y*g^2)) := by rw [← hw]; ring
      _ = _ := by rw [hs1,one_mul]
  have hvn : a^2*((3-4*x^4*y)*g-x*a)-4*x^2*y*a*g^2 = R*(y*g^3) := by
    have hcf : (3-4*x^4*y)*g-x*a = x^4*y*g*(3*j-4-q) := by
      rw [ha]
      linear_combination -3*g*hj1
    calc
      _ = x^10*y^3*g^3*(q^2*(3*j-4-q)-4*S*q) := by
        rw [hcf,ha]
        linear_combination 4*q*x^5*y^2*g^3*hs1
      _ = (S*x^5*y)^2*(R*(y*g^3)) := by rw [← hr]; ring
      _ = _ := by rw [hs1]; ring
  let polyScaled (x y g t u v : ℚ) : ℚ :=
    -v^3*x^3 - 27*v^2*u*x^2*g - 135*v^2*t*x*g^2 +
    567*v*u^2*x*g^2 + 486*v*u*t*g^3 - 1458*u^3*g^3 -
    1611*v^2*x^3*y*g^3 - 7695*v*u*x^2*y*g^4 - 25029*v*t*x*y*g^5 +
    75087*u^2*x*y*g^5 - 33372*v*x^3*y^2*g^6
  have hclear := cleared x y
  change polyScaled x y g (a*(1-2*x^4*y)) (a*(a-2*x^3*y*g))
      (a^2*((3-4*x^4*y)*g-x*a)-4*x^2*y*a*g^2) = x^4*edgeH x y at hclear
  rw [htn,hwn,hvn] at hclear
  change y^3*g^9*(fun T U V : ℚ => -V^3 - 27*V^2*U - 135*V^2*T + 567*V*U^2 + 486*V*U*T - 1458*U^3 - 1611*V^2-7695*V*U-25029*V*T+75087*U^2-33372*V) t w R = _
  apply mul_left_cancel₀ (pow_ne_zero 3 hx0.ne')
  dsimp only [polyScaled] at hclear
  dsimp only
  linear_combination hclear

set_option maxHeartbeats 1200000 in
private theorem seventeen_ineq {S j q t w R B C : ℚ} (hs : 0 < S) (hj : 0 < j)
    (hsmall : 100*j ≤ S) (hf : S^4 ≤ 21*j^5) (he : S^9 ≤ C*j^11)
    (hq : j*(j-1) = (S+1)*q) (ht : S*t = q*(j-2)) (hw : S*w = q*(q-2))
    (hr : S^2*R = q^2*(3*j-4-q)-4*S*q) (hb : 0 < B)
    (hz : ∃ m : ℤ, (m : ℚ) = B*(fun T U V : ℚ => -V^3 - 27*V^2*U - 135*V^2*T + 567*V*U^2 + 486*V*U*T - 1458*U^3 - 1611*V^2-7695*V*U-25029*V*T+75087*U^2-33372*V) t w R) :
    S^14 ≤ B*(14+300000*C)*j^17 := by
  let x := j/S
  let y := S^4/j^5
  let g := 1+x^5*y
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hx1 : 100*x ≤ 1 := by
    dsimp [x]
    rw [← mul_div_assoc,div_le_iff₀ hs,one_mul]
    exact hsmall
  have hy1 : y ≤ 21 := (div_le_iff₀ (by positivity : 0 < j^5)).mpr hf
  obtain ⟨edgeH,H_bounds,cleared⟩ := horner_certificate
  obtain ⟨hl,hu⟩ := H_bounds hx hx1 hy.le hy1
  have hi : y^3*g^9*(fun T U V : ℚ => -V^3 - 27*V^2*U - 135*V^2*T + 567*V*U^2 + 486*V*U*T - 1458*U^3 - 1611*V^2-7695*V*U-25029*V*T+75087*U^2-33372*V) t w R = x*edgeH x y := cleared_value edgeH cleared hs hj hq ht hw hr rfl rfl
  have hg : 1 ≤ g := by dsimp [g]; exact le_add_of_nonneg_right (by positivity)
  have hg0 : 0 < g := by linarith
  obtain ⟨m,hm⟩ := hz
  have hid : y^3*g^9*(m:ℚ) = B*x*edgeH x y := by rw [hm]; linear_combination B*hi
  have hmneg : (m:ℚ) < 0 := by
    by_contra! bad
    have hn : 0 ≤ y^3*g^9*(m:ℚ) := by positivity
    have ht' := mul_neg_of_pos_of_neg (show 0 < B*x by positivity) hu
    linarith only [hid,hn,ht']
  have hneg : m < 0 := by exact_mod_cast hmneg
  have hm1 : (m:ℚ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
  have hg9 : 1 ≤ g^9 := one_le_pow₀ hg
  have hineq : y^3 ≤ B*(14*x^2+300000*x*y^2) := by
    have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ B*x by positivity)
    have h2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ y^3*g^9 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hg9 (show 0 ≤ y^3 by positivity)
    linarith only [hid,h1,h2,h3]
  have hint : S^14 ≤ B*(14*j^17+300000*S^9*j^6) := by
    dsimp [y,x] at hineq
    field_simp at hineq
    linarith only [hineq]
  linarith only [hint,mul_le_mul_of_nonneg_right he (show 0 ≤ B*j^6 by positivity)]

private theorem power_seventeen {S j q t w : ℚ} (hs : 0 < S) (hj : 0 < j)
    (hsmall : 100*j ≤ S) (hf : S^4 ≤ 21*j^5)
    (C B : ℚ) (he : S^9 ≤ C*j^11) (hb : 0 < B)
    (hq : j*(j-1) = (S+1)*q) (ht : S*t = q*(j-2)) (hw : S*w = q*(q-2))
    (hz : ∃ m : ℤ, (m : ℚ) = B*(fun T U V : ℚ => -V^3 - 27*V^2*U - 135*V^2*T + 567*V*U^2 + 486*V*U*T - 1458*U^3 - 1611*V^2-7695*V*U-25029*V*T+75087*U^2-33372*V) t w ((q+2)*w-t^2)) :
    S^14 ≤ B*(14+300000*C)*j^17 := by
  have hr : S^2*((q+2)*w-t^2) = q^2*(3*j-4-q)-4*S*q := by
    linear_combination S*(q+2)*hw - (S*t+q*(j-2))*ht - q^2*hq
  exact seventeen_ineq hs hj hsmall hf he hq ht hw hr hb hz

private theorem integral17 {S j q t : ℤ} (hs : 0 < S) (hj : 0 < j)
    (hsmall : 100*j ≤ S) (hf : S^4 ≤ 21*j^5) (he : S^9 ≤ 189*j^11)
    (hq : j*(j-1) = (S+1)*q) (ht : S*t = q*(j-2)) :
    S^14 ≤ 56700014*j^17 := by
  let w := (j+1)*t-q^2
  have hw : S*w = q*(q-2) := by
    dsimp [w]
    linear_combination (j+1)*ht + q*hq
  have hz : ∃ m : ℤ, (m : ℚ) = 1*(fun T U V : ℚ => -V^3 - 27*V^2*U - 135*V^2*T + 567*V*U^2 + 486*V*U*T - 1458*U^3 - 1611*V^2-7695*V*U-25029*V*T+75087*U^2-33372*V) (t:ℚ) w (((q:ℚ)+2)*w-(t:ℚ)^2) := by
    refine ⟨(fun T U V : ℤ => -V^3 - 27*V^2*U - 135*V^2*T + 567*V*U^2 + 486*V*U*T - 1458*U^3 - 1611*V^2-7695*V*U-25029*V*T+75087*U^2-33372*V) t w ((q+2)*w-t^2),?_⟩
    rw [one_mul]
    dsimp only
    push_cast
    ring
  have h := power_seventeen (S:=(S:ℚ)) (j:=(j:ℚ)) (q:=(q:ℚ)) (t:=(t:ℚ)) (w:=(w:ℚ))
    (by exact_mod_cast hs) (by exact_mod_cast hj) (by exact_mod_cast hsmall)
    (by exact_mod_cast hf) 189 1 (by exact_mod_cast he) (by norm_num)
    (by exact_mod_cast hq) (by exact_mod_cast ht) (by exact_mod_cast hw) hz
  norm_num at h
  exact_mod_cast h

private theorem quotient17 {n j M q k : ℤ}
    (hM : n = 2*M+2) (ho : ¬ 2 ∣ M) (hq : k*(j*(j-1)) = (n-1)*q)
    (hc : M ∣ j*(j-1)*(j-2)) : ∃ t, (n-2)*t = q*(j-2) := by
  have he : 2 ∣ q := by
    have h2 : 2 ∣ j*(j-1) := by
      rcases (show 2 ∣ j ∨ 2 ∣ j-1 by omega) with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    replace h2 := dvd_mul_of_dvd_right h2 k
    rw [hq, show n-1 = 2*M+1 by omega, add_mul, one_mul] at h2
    exact (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right 2 M) q)).mp h2
  obtain ⟨x, hxq⟩ := he
  have hmx : M ∣ 2*(x*(j-2)) := by
    replace hc := dvd_mul_of_dvd_right hc k
    rw [← mul_assoc, hq, hxq, show n-1=2*M+1 by omega] at hc
    obtain ⟨r,hr⟩ := hc
    exact ⟨r-4*x*(j-2),by linear_combination hr⟩
  obtain ⟨t,ht⟩ := cancel_two ho hmx
  refine ⟨t,?_⟩
  rw [hxq,show n-2=2*M by omega]
  linear_combination -2*ht

theorem edge_seventeen {n j : ℕ} (hj : 4 ≤ j) (hn : 2*j ≤ n) (he : n%2 = 0)
    (h3 : ¬ 3 ∣ n - 1) (hpair : n - 1 ∣ j*(j-1)) (hb : 320*j ≤ n-2)
    (hsmall : 56700014*j^17 < (n-2)^14) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra no
  have h11 : (n-2)^9 ≤ 189*j^11 :=
    le_of_not_gt fun h => no (edge_eleven hj hn he h3 hpair hb h)
  have h5 : 4*n^4 < 3*j^5 :=
    lt_of_not_ge fun h => no (near_edge hj hn he h3 hpair h)
  have hf : (n-2)^4 ≤ 21*j^5 := by
    have hle : (n-2)^4 ≤ n^4 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    omega
  have h4 := row_four hj hn he h3 hpair no
  let M := n/2-1
  have hM : n = 2*M+2 := by dsimp [M]; omega
  have ho : ¬ 2 ∣ M := by omega
  have hc := odd_transfer ho (show M ∣ n-2 from ⟨2, by omega⟩) (by omega : 3 ≤ j) no
  obtain ⟨q,hq⟩ := hpair
  zify [show 1 ≤ j by omega,show 2 ≤ j by omega,show 1 ≤ n by omega,
    show 2 ≤ n by omega] at hj hM ho hq hc hb h11 hf hsmall
  obtain ⟨t,ht⟩ := quotient17 (k:=1) (q:=(q:ℤ)) hM ho (by simpa using hq) hc
  have hq' : (j:ℤ)*(j-1) = ((n:ℤ)-2+1)*q := by linarith only [hq]
  have h := integral17 (by omega : 0 < (n:ℤ)-2) (by omega : 0 < (j:ℤ))
    (by omega) hf h11 hq' ht
  exact (not_lt_of_ge h) hsmall

def H1 : Prop :=
  ∀ n j : ℕ, 4 ≤ j → 2*j ≤ n → n % 12 = 0 →
    2 < (n/2-1).primeFactors.card → ¬ 3 ∣ n.choose 3 →
    n-1 ∣ j*(j-1) → n/2-1 ∣ j*(j-1)*(j-2) →
    (∀ m : ℕ, m ∣ n → ¬ 2 ∣ m → m ∣ 3*j) →
    4*n^4 < 3*j^5 →
    (320*j ≤ n-2 → (n-2)^9 ≤ 189*j^11) →
    (320*j ≤ n-2 → (n-2)^14 ≤ 56700014*j^17) →
    (n-1)^3*(n-2)^2 < (n-2*j)^6 →
    (n < 32770 ∨ (n-2)^4 < 32*((3*j-n)+(n-3*j)+8)^5) →
    (∀ a b D : ℤ, 0 ≤ a → 1 ≤ b → 2*a ≤ b → ¬ b ∣ 27*a^6*(5*n+22) →
      |b*j-a*n|+8*b ≤ D → D ≤ (n:ℤ)-2 →
      ((n:ℤ)-2)^4 ≤ 324*b*D^5+4482*b^5*D*((n:ℤ)-2)^3) →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

def H2 : Prop :=
  ∀ n j : ℕ, 4 ≤ j → 2*j ≤ n → n % 12 = 8 →
    2 < (n/2-1).primeFactors.card → ¬ 3 ∣ n.choose 3 →
    n-1 ∣ j*(j-1) → n/2-1 ∣ j*(j-1)*(j-2) →
    (∀ m : ℕ, m ∣ n → ¬ 2 ∣ m → m ∣ 3*j) →
    4*n^4 < 3*j^5 →
    (320*j ≤ n-2 → (n-2)^9 ≤ 189*j^11) →
    (320*j ≤ n-2 → (n-2)^14 ≤ 56700014*j^17) →
    (n-1)^3*(n-2)^2 < (n-2*j)^6 →
    (n < 32770 ∨ (n-2)^4 < 32*((3*j-n)+(n-3*j)+8)^5) →
    (∀ a b D : ℤ, 0 ≤ a → 1 ≤ b → 2*a ≤ b → ¬ b ∣ 27*a^6*(5*n+22) →
      |b*j-a*n|+8*b ≤ D → D ≤ (n:ℤ)-2 →
      ((n:ℤ)-2)^4 ≤ 324*b*D^5+4482*b^5*D*((n:ℤ)-2)^3) →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R2_H2_R1_H4_R1.H1 := by
  intro h1 h2 n j hj hhalf hcard h3c he h3 hpair
  have hn : 2*j ≤ n := by omega
  by_contra no
  have h4 := row_four hj hn he h3 hpair no
  have hd : n/2-1 ∣ n-2 := ⟨2, by omega⟩
  have hc := odd_transfer (by omega : ¬ 2 ∣ n/2-1) hd (by omega : 3 ≤ j) no
  have hrow : ∀ m : ℕ, m ∣ n → ¬ 2 ∣ m → m ∣ 3*j := by
    intro m hmn hm
    have ha : m ∣ n.choose 3 * 3 := by
      have hmn2 : m ∣ n/2 := by
        have hcop := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hm
        apply hcop.symm.dvd_of_dvd_mul_left
        rw [show 2*(n/2) = n by omega]
        exact hmn
      have hz : n.choose 3 * 3 = n/2*((n-1)*(n-2)) := by
        have e : n*(n-1)*(n-2) = 2*(n/2)*((n-1)*(n-2)) := by
          rw [show 2*(n/2) = n by omega, mul_assoc]
        rw [six_choose, mul_assoc 2] at e
        omega
      rw [hz]
      exact dvd_mul_of_dvd_left hmn2 _
    have hb : m ∣ n.choose j * j := by
      rw [choose_times_index (by omega : 1 ≤ j)]
      exact dvd_mul_of_dvd_left hmn _
    exact odd_cancel hm no ha hb
  have hL : 4*n^4 < 3*j^5 :=
    lt_of_not_ge fun h => no (near_edge hj hn he h3 hpair h)
  have h11 : 320*j ≤ n-2 → (n-2)^9 ≤ 189*j^11 := by
    intro hb
    exact le_of_not_gt fun h => no (edge_eleven hj hn he h3 hpair hb h)
  have h17 : 320*j ≤ n-2 → (n-2)^14 ≤ 56700014*j^17 := by
    intro hb
    exact le_of_not_gt fun h => no (edge_seventeen hj hn he h3 hpair hb h)
  have hC : (n-1)^3*(n-2)^2 < (n-2*j)^6 :=
    lt_of_not_ge fun h => no (near_center hj hn he h3 hpair h)
  have hT : n < 32770 ∨ (n-2)^4 < 32*((3*j-n)+(n-3*j)+8)^5 := by
    rcases lt_or_ge n 32770 with hs | hs
    · exact Or.inl hs
    · right
      exact lt_of_not_ge fun h => no (near_third hj hn he h3 hpair hs (by omega) (by omega) h)
  have hbig : 10 < n := by
    by_contra! h
    have hn8 : n = 8 := by omega
    have hj4 : j = 4 := by omega
    rw [hn8,hj4] at hpair
    exact (by decide : ¬ (8:ℕ)-1 ∣ 4*(4-1)) hpair
  have hR := rational_bands hj hn hbig no
  rcases (show n % 12 = 0 ∨ n % 12 = 8 by omega) with hr | hr
  · exact no (h1 n j hj hn hr hcard h3c hpair hc hrow hL h11 h17 hC hT hR)
  · exact no (h2 n j hj hn hr hcard h3c hpair hc hrow hL h11 h17 hC hT hR)

end OMA.R_Erdos699_erdos_699_R2_H2_R1_H4_R1_H1_R1
