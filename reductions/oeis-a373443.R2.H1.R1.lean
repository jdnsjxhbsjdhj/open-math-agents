import OMAReductions.R_oeis_a373443_R2

-- Reduction oeis-a373443.R2.H1.R1 of step oeis-a373443.R2.H1
-- Credit: @MonMothma1ABY

/-!
# A growing family of prime quotients and a bound for A373443

Source: https://oeis.org/A373443
Somu and Tran's practical plus hexagonal problem, stated by darealpandaboi.
This extends the two binary scales of our #362135. See also the earlier
cofactor and residue work by ddanila and the divisor argument by Ali Romman.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons

Write H(b)=b(2b−1). The upper shift already gives primes at k and k+h.
At k+h/2 the quotient has to be prime or 3 or 5 times a prime. These
are the three remaining problems. They include extra tests at k−h/2 and
k+3h/2, and the following condition whose length grows with the height.

Choose h=DL with D,L powers of two and 8L² ≤ D ≤ 32L². For t=k mod D,
each b=t+Dj with 0 ≤ j < floor(3L/4) forces n−H(b)=DcP where c<4L,
P>3h is prime and 8n+1 is a nonzero square mod P. The P are distinct.

The same argument bounds exceptions over the whole shell (Upper.shell_bound).
For each prime m in (4L,5L] the quotient A=(n−H(t))/D must avoid at
least L/4 residues mod m, since a quadratic takes each value at most twice.
Center the indicator functions of these forbidden sets. Over any two
different primes their product sums to zero on complete periods by CRT.
The second moment over A, followed by a sum over t, gives

    #exceptions in (8h²,32h²] × #primes in (4L,5L] ≤ 440000 D L⁴.

This estimate applies independently of all three remaining hypotheses.
-/

namespace OMA.R_oeis_a373443_R2_H1_R1
open OMA.S_oeis_a373443

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- Multipliers whose prime divisors are at most twice the binary base
preserve the full range of divisor sums, one prime factor at a time. -/
lemma smooth_cover {D u : ℕ} (hd : ∃ e : ℕ, D=2^e) (hu : 0 < u)
    (small : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 2*D) :
    ∀ m : ℕ, m < 2*(D*u) → ∃ s ⊆ (D*u).divisors, ∑ d ∈ s, d = m := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases h : u = 1
    · obtain ⟨e,rfl⟩ := hd
      rw [h,mul_one]
      exact binary_cover e
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd h
    have pl := small p hp dv
    obtain ⟨v,he⟩ := dv
    have hv : 0 < v := Nat.pos_of_mul_pos_left (he ▸ hu : 0 < p*v)
    have lt : v < u := by
      simpa only [he,one_mul] using (Nat.mul_lt_mul_right hv).mpr hp.one_lt
    have vd : v ∣ u := he.symm ▸ Nat.dvd_mul_left _ _
    have hc := ih v lt hv (fun q hq dq => small q hq (dq.trans vd))
    rw [he,mul_comm p,← mul_assoc D v p]
    exact extend_cover hp.pos (pl.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right D hv))) hc

/-- A failed representation below the square bound has a prime divisor
larger than twice the product of the base and the remaining cofactor. -/
theorem bigPrime {D u : ℕ} (hd : ∃ e : ℕ, D=2^e) (hD : 1 ≤ D) (hu : 0 < u)
    (bound : u ≤ 4*D^2) (fail : ¬IsPractical (D*u)) :
    ∃ c p : ℕ, u=c*p ∧ p.Prime ∧ 0<c ∧ c<2*D ∧ 2*D*c<p := by
  have large : ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 2*D < p := by
    by_contra! h
    exact fail ⟨by positivity, fun m hm => smooth_cover hd hu h m (by omega)⟩
  obtain ⟨p,pp,⟨c,he⟩,hp⟩ := large
  have hc : 0 < c := Nat.pos_of_mul_pos_left (he ▸ hu : 0 < p*c)
  have lc : c < 2*D := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < 2*D)).mp
    calc
      2*D*c < p*c := (Nat.mul_lt_mul_right hc).mpr hp
      _ = u := he.symm
      _ ≤ 4*D^2 := bound
      _ = 2*D*(2*D) := by ring
  rw [mul_comm] at he
  refine ⟨c,p,he,pp,hc,lc,?_⟩
  by_contra! lp
  have cover : ∀ m : ℕ, m < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m := by
    obtain ⟨e,rfl⟩ := hd
    exact binary_cover e
  rw [mul_assoc] at lp
  have hh := extend_cover pp.pos lp (extend_cover hc lc.le cover)
  rw [he,← mul_assoc] at fail
  exact fail ⟨Nat.mul_pos (Nat.mul_pos hD hc) pp.pos, fun m hm => hh m (by omega)⟩

end Upper

namespace Upper
open OMA.R_oeis_a373443_R2

theorem large {n h b p D c : ℕ} (hn : 8*h^2 < n) (hb : 4*b ≤ 3*h)
    (pb : n=b*(2*b-1)+D*c*p) (big : 2*D*c < p) : 3*h < p := by
  by_contra! hp
  have hsq := Nat.mul_self_le_mul_self hb
  have psq := Nat.mul_self_le_mul_self hp
  have rem := Nat.mul_le_mul_right p big.le
  have hex := Nat.mul_le_mul_left b (Nat.sub_le (2*b) 1)
  nlinarith only [hn, pb, hsq, psq, rem, hex]

theorem separate {n h b j p D c F d : ℕ} (hn : 8*h^2 < n)
    (hb : 4*b ≤ 3*h) (hj : 4*j ≤ 3*h)
    (pb : n=b*(2*b-1)+D*c*p) (pj : n=j*(2*j-1)+F*d*p)
    (hp : p.Prime) (big : 2*D*c < p) : b=j := by
  have high := large hn hb pb big
  have distinct (x y u v : ℕ) (hx : 4*x ≤ 3*h) (hy : 4*y ≤ 3*h)
      (px : n=x*(2*x-1)+u*p) (py : n=y*(2*y-1)+v*p) (lt : x < y) : False := by
    have diff := hex_add x (y-x) (by omega)
    rw [show x+(y-x)=y by omega] at diff
    rw [diff, add_assoc] at py
    have eq := Nat.add_left_cancel (px.symm.trans py)
    have dvd : p ∣ (y-x)*(4*x+2*(y-x)-1) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_left p v)).mpr
      rw [← eq]
      exact dvd_mul_left p u
    rcases hp.dvd_mul.mp dvd with h₁ | h₂
    · have := Nat.le_of_dvd (by omega : 0 < y-x) h₁
      omega
    · have := Nat.le_of_dvd (by omega : 0 < 4*x+2*(y-x)-1) h₂
      omega
  exact le_antisymm (le_of_not_gt (distinct j b (F*d) (D*c) hj hb pj pb))
    (le_of_not_gt (distinct b j (D*c) (F*d) hb hj pb pj))

end Upper

namespace Upper

lemma split {n h b D c p : ℕ} (hb : 4*b ≤ 3*h) (pb : n=b*(2*b-1)+D*c*p)
    (hp : p.Prime) (big : 3*h < p) :
    ∃ x : ℕ, 0 < x ∧ x < p ∧ x^2 ≡ 8*n+1 [MOD p] ∧ ¬p ∣ 8*n+1 := by
  have root : ∃ x : ℕ, 0 < x ∧ x < p ∧ 8*n+1 = x^2+(8*D*c)*p := by
    rw [pb]
    cases b with
    | zero =>
      refine ⟨1, by decide, hp.one_lt, ?_⟩
      ring
    | succ k =>
      refine ⟨4*k+3, by omega, by omega, ?_⟩
      rw [show 2*(k+1)-1 = 2*k+1 by omega]
      ring
  obtain ⟨x,hx,lt,eq⟩ := root
  refine ⟨x,hx,lt,?_,?_⟩
  · rw [eq]
    simp [Nat.ModEq, Nat.add_mod]
  · rw [eq]
    intro h
    have hs : p ∣ x^2 := (Nat.dvd_add_iff_left (dvd_mul_left p (8*D*c))).mpr h
    exact lt.not_ge (Nat.le_of_dvd hx (hp.dvd_of_dvd_pow hs))

end Upper

namespace Upper
open OMA.S_oeis_a373443

/-- At a binary scale D with h = D L, each sufficiently low hexagonal
root leaves a prime times a cofactor strictly below 4 L. -/
theorem structure_at {n h D L b : ℕ} (hn : 8*h^2 < n) (hu : n ≤ 32*h^2)
    (hD : ∃ e : ℕ, D=2^e) (size : h=D*L) (ok : 8*L^2 ≤ D) (hb : 4*b ≤ 3*h)
    (root : b*(2*b-1) ≡ n [MOD D])
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1)) :
    ∃ c p : ℕ, n=b*(2*b-1)+D*c*p ∧ p.Prime ∧ 0<c ∧ c<4*L ∧ 2*D*c<p := by
  have dp : 0 < D := by
    obtain ⟨e,rfl⟩ := hD
    positivity
  have lb : b*(2*b-1) < n := by
    have sb := Nat.pow_le_pow_left (show b ≤ h by omega) 2
    have sub := Nat.mul_le_mul_left b (Nat.sub_le (2*b) 1)
    nlinarith
  obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' lb.le).mp root
  have en : n = b*(2*b-1)+D*u := by omega
  have up := Nat.pos_of_mul_pos_left (by omega : 0 < D*u)
  have bound : u ≤ 4*D^2 := by
    apply Nat.le_of_mul_le_mul_left _ dp
    calc
      D*u ≤ n := by omega
      _ ≤ 32*h^2 := hu
      _ = 4*D^2*(8*L^2) := by rw [size]; ring
      _ ≤ 4*D^2*D := Nat.mul_le_mul_left _ ok
      _ = D*(4*D^2) := mul_comm _ _
  have bad : ¬ IsPractical (D*u) := fun hp => fail ⟨_,b,hp,en.trans (add_comm _ _)⟩
  obtain ⟨c,p,eu,pp,cp,_,hp⟩ := bigPrime hD dp up bound bad
  rw [eu,← mul_assoc D c p] at en
  refine ⟨c,p,en,pp,cp,?_,hp⟩
  by_contra! hc
  have lt : 32*h^2 < n := by
    calc
      32*h^2 = 2*D^2*(4*L)^2 := by rw [size]; ring
      _ ≤ 2*D^2*c^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)
      _ = D*c*(2*D*c) := by ring
      _ < D*c*p := (Nat.mul_lt_mul_left (Nat.mul_pos dp cp)).mpr hp
      _ ≤ n := by omega
  exact lt.not_ge hu

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

/-- Split the dyadic height at a scale where D / L² lies between 8 and 32. -/
lemma scales {h : ℕ} (he : ∃ e : ℕ, h=2^e) (lo : 200 ≤ h) :
    ∃ D L : ℕ, (∃ e : ℕ, D=2^e) ∧ (∃ e : ℕ, L=2^e) ∧ h=D*L ∧
      2 ≤ L ∧ 8*L^2 ≤ D ∧ D ≤ 32*L^2 := by
  obtain ⟨e,rfl⟩ := he
  have le : 6 ≤ e := by
    by_contra! h
    have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e ≤ 5)
    omega
  let l := (e-3)/3
  let d := e-l
  have lower : 3+l*2 ≤ d := by unfold d l; omega
  have upper : d ≤ 5+l*2 := by unfold d l; omega
  refine ⟨2^d,2^l,⟨d,rfl⟩,⟨l,rfl⟩,?_,?_,?_,?_⟩
  · rw [← pow_add,show d+l=e by unfold d l; omega]
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold l; omega : 1 ≤ l)
  · rw [← pow_mul,show 8=(2:ℕ)^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) lower
  · rw [← pow_mul,show 32=(2:ℕ)^5 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) upper

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

lemma height {h k p : ℕ} (lo : 200 ≤ h) (kh : k < 2*h) (ph : 4*h < p)
    (up : p ≤ 4*k+4*h-1) :
    8*h^2 < k*(2*k-1)+2*h*p ∧ k*(2*k-1)+2*h*p ≤ 32*h^2 := by
  have a := Nat.mul_lt_mul_of_pos_left ph (show 0 < 2*h by omega)
  have b := Nat.mul_le_mul_left (2*h) (show p ≤ 12*h by omega)
  have c := Nat.mul_le_mul kh.le (show 2*k-1 ≤ 4*h by omega)
  constructor <;> nlinarith

lemma translate (r D j : ℕ) :
    (r+D*j)*(2*(r+D*j)-1) ≡ r*(2*r-1) [MOD D] := by
  by_cases h : D*j=0
  · rw [h,add_zero]
  rw [hex_add _ _ (Nat.pos_of_ne_zero h)]
  unfold Nat.ModEq
  rw [mul_assoc D, Nat.add_mul_mod_self_left]

lemma root {h k p D L : ℕ} (size : h=D*L) (j : ℕ) :
    (k%D+D*j)*(2*(k%D+D*j)-1) ≡ k*(2*k-1)+2*h*p [MOD D] := by
  apply (translate _ _ _).trans
  have base := translate (k%D) D (k/D)
  rw [Nat.mod_add_div] at base
  apply base.symm.trans
  rw [size, show 2*(D*L)*p = D*(2*L*p) by ring]
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_left]

lemma low {h k D L j : ℕ} (dp : 0 < D) (size : h=D*L) (jj : j < 3*L/4) :
    4*(k%D+D*j) ≤ 3*h := by
  have a := Nat.mod_lt k dp
  have b := Nat.mul_le_mul_left D (show 4*(j+1) ≤ 3*L by omega)
  rw [size]
  nlinarith

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- A growing family of distinct prime divisors, all with nonzero
discriminant root. For each j the quotient has no divisor in [4L,3h]. -/
theorem family {n h k D L : ℕ} (hn : 8*h^2 < n) (hu : n ≤ 32*h^2)
    (base : (k%D)*(2*(k%D)-1) ≡ n [MOD D]) (hd : ∃ e : ℕ, D=2^e)
    (size : h=D*L) (ok : 8*L^2 ≤ D)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1)) :
    ∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 3*h<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1) := by
  have dp : 0 < D := by obtain ⟨e,rfl⟩ := hd; positivity
  have each (i : Fin (3*L/4)) :=
    structure_at hn hu hd size ok (low (k:=k) dp size i.isLt)
      ((translate _ _ _).trans base) fail
  choose c P hit using each
  refine ⟨c,P,?_,?_⟩
  · intro i j e
    obtain ⟨ei,pi,_,_,bi⟩ := hit i
    have ej := (hit j).1
    rw [← e] at ej
    have same := separate hn (low dp size i.isLt) (low dp size j.isLt) ei ej pi bi
    exact Fin.ext (Nat.mul_left_cancel dp (Nat.add_left_cancel same))
  · intro i
    obtain ⟨ei,pi,ci,ui,bi⟩ := hit i
    have hi := low (k:=k) dp size i.isLt
    have far := large hn hi ei bi
    exact ⟨ei,pi,ci,ui,bi,far,split hi ei pi far⟩

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

lemma hex_progression (t D j : ℕ) :
    (t+D*j)*(2*(t+D*j)-1) = t*(2*t-1)+D*(j*(4*t+2*D*j-1)) := by
  by_cases h : D*j=0
  · rw [← mul_assoc,h,zero_mul,add_zero,add_zero]
  rw [hex_add t _ (Nat.pos_of_ne_zero h),← mul_assoc D j, mul_assoc 2 D j]

/-- No intermediate divisor can occur at any tested index, even a
composite divisor. This gives a simultaneous system of omitted classes. -/
lemma omission {A D L t m j c p : ℕ} (dp : 0<D) (lm : 4*L ≤ m) (mp : m<p)
    (hit : t*(2*t-1)+D*A=(t+D*j)*(2*(t+D*j)-1)+D*c*p)
    (pp : p.Prime) (cp : 0<c) (cl : c<4*L) :
    A % m ≠ (j*(4*t+2*D*j-1)) % m := by
  rw [hex_progression,add_assoc,mul_assoc D c p,← mul_add] at hit
  have e := Nat.mul_left_cancel dp (Nat.add_left_cancel hit)
  intro he
  have dv : m ∣ c*p := by
    have d := (Nat.modEq_iff_dvd' (by omega : j*(4*t+2*D*j-1) ≤ A)).mp he.symm
    rwa [e,Nat.add_sub_cancel_left] at d
  have co : m.Coprime p :=
    (pp.coprime_iff_not_dvd.mpr (fun h => mp.not_ge (Nat.le_of_dvd (by omega) h))).symm
  have small := Nat.le_of_dvd cp (co.dvd_of_dvd_mul_right dv)
  omega

end Upper

namespace Upper
open OMA.R_oeis_a373443_R2 Finset

/-- Modulo an odd prime, equality at distinct indices forces the sum of the
two arguments of the hexagonal polynomial to be the inverse of two. -/
private lemma fiberPair {m D t i j : ℕ} (mp : m.Prime) (nd : ¬m ∣ D)
    (ij : i < j) (jm : j < m)
    (eq : (t+D*i)*(2*(t+D*i)-1) ≡ (t+D*j)*(2*(t+D*j)-1) [MOD m]) :
    2*(t+D*i)+2*(t+D*j) ≡ 1 [MOD m] := by
  have dt : ¬m ∣ D*(j-i) := fun h =>
    jm.not_ge ((Nat.le_of_dvd (by omega : 0 < j-i) ((mp.dvd_mul.mp h).resolve_left nd)).trans
      (Nat.sub_le _ _))
  have pos : 0 < D*(j-i) := Nat.pos_of_ne_zero (fun e => dt (e ▸ dvd_zero _))
  have he := hex_add (t+D*i) (D*(j-i)) pos
  have step : t+D*i+D*(j-i) = t+D*j := by
    rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le ij.le]
  rw [step] at he
  rw [he] at eq
  have hd : m ∣ D*(j-i)*(4*(t+D*i)+2*(D*(j-i))-1) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl ((t+D*i)*(2*(t+D*i)-1)))
    rw [add_zero]
    exact eq.symm
  have hd' := (mp.dvd_mul.mp hd).resolve_left dt
  have hm := Nat.modEq_zero_iff_dvd.mpr hd'
  have hw := hm.add_right 1
  rw [show 4*(t+D*i)+2*(D*(j-i))-1+1 = 2*(t+D*i)+2*(t+D*j) by omega] at hw
  exact hw

lemma many {D L m t : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 2 ≤ L)
    (mp : m.Prime) (lm : 4*L < m) :
    L ≤ 4 * ((Finset.range (3*L/4)).image
      (fun j => ((t+D*j)*(2*(t+D*j)-1)) % m)).card := by
  have n2 : ¬m ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have nd : ¬m ∣ D := by
    obtain ⟨e,rfl⟩ := hd
    exact fun h => n2 (mp.dvd_of_dvd_pow h)
  let f : ℕ → ℕ := fun j => ((t+D*j)*(2*(t+D*j)-1)) % m
  have pair (i j : ℕ) (hi : i < m) (hj : j < m) (ne : i ≠ j) (eq : f i = f j) :
      2*(t+D*i)+2*(t+D*j) ≡ 1 [MOD m] := by
    rcases ne.lt_or_gt with h | h
    · exact fiberPair mp nd h hj eq
    · rw [add_comm]
      exact fiberPair mp nd h hi eq.symm
  have inj (i j : ℕ) (ij : i < j) (jm : j < m)
      (eq : 2*(t+D*i) ≡ 2*(t+D*j) [MOD m]) : False := by
    have step : 2*(t+D*j) = 2*(t+D*i)+2*D*(j-i) := by
      rw [mul_assoc 2 D, ← mul_add, add_assoc, ← Nat.mul_add, Nat.add_sub_of_le ij.le]
    rw [step] at eq
    have hdv : m ∣ 2*D*(j-i) := by
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (2*(t+D*i)))
      rw [add_zero]
      exact eq.symm
    have h := (mp.dvd_mul.mp hdv).resolve_left fun h => nd ((mp.dvd_mul.mp h).resolve_left n2)
    have := Nat.le_of_dvd (by omega : 0 < j-i) h
    omega
  have count := card_le_mul_card_image (f := f) (range (3*L/4)) 2 (by
    intro r _
    by_contra! h
    obtain ⟨i,j,k,hi,hj,hk,nij,nik,njk⟩ := two_lt_card_iff.mp h
    simp only [mem_filter, mem_range] at hi hj hk
    have x := pair i j (by omega) (by omega) nij (hi.2.trans hj.2.symm)
    have y := pair i k (by omega) (by omega) nik (hi.2.trans hk.2.symm)
    have e := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (2*(t+D*i))) (x.trans y.symm)
    rcases njk.lt_or_gt with h | h
    · exact inj j k h (by omega) e
    · exact inj k j h (by omega) e.symm)
  rw [card_range] at count
  change L ≤ 4 * ((range (3*L/4)).image f).card
  omega

lemma many_shift {D L m t : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 2 ≤ L)
    (mp : m.Prime) (lm : 4*L < m) :
    L ≤ 4 * ((Finset.range (3*L/4)).image
      (fun j => (j*(4*t+2*D*j-1)) % m)).card := by
  let f : ℕ → ℕ := fun j => (j*(4*t+2*D*j-1)) % m
  let g : ℕ → ℕ := fun a => (t*(2*t-1)+D*a) % m
  have eq : (fun j => ((t+D*j)*(2*(t+D*j)-1)) % m) = g ∘ f := by
    funext j
    have hex : (t+D*j)*(2*(t+D*j)-1) = t*(2*t-1)+D*(j*(4*t+2*D*j-1)) := by
      by_cases hz : D*j = 0
      · rw [← Nat.mul_assoc D j, hz]
        simp
      · rw [hex_add t (D*j) (Nat.pos_of_ne_zero hz), Nat.mul_assoc 2 D j, Nat.mul_assoc D j]
    simp [g, f, hex, Nat.add_mod, Nat.mul_mod]
  have bound := many (t := t) hd lo mp lm
  rw [eq, ← image_image] at bound
  exact bound.trans (Nat.mul_le_mul_left 4 card_image_le)

end Upper

namespace Upper
open Finset

/-- A complete period visits each pair of residues exactly once. -/
lemma pair_sum {m r : ℕ} (mc : m.Coprime r) (pm : 0 < m) (pr : 0 < r) (f g : ℕ → ℤ) :
    (∑ a ∈ range (m*r), f (a % m) * g (a % r)) =
      (∑ i ∈ range m, f i) * (∑ j ∈ range r, g j) := by
  calc
    _ = ∑ z ∈ range m ×ˢ range r, f z.1 * g z.2 := by
      refine sum_bij (fun a _ => (a%m, a%r)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a _
        exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt a pm), mem_range.mpr (Nat.mod_lt a pr)⟩
      · intro a ha b hb eq
        have he : a ≡ b [MOD m*r] := (Nat.modEq_and_modEq_iff_modEq_mul mc).mp
          ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
        exact he.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
      · rintro ⟨i,j⟩ hj
        obtain ⟨hi,hj⟩ := mem_product.mp hj
        let a := Nat.chineseRemainder mc i j
        refine ⟨a.val, mem_range.mpr (Nat.chineseRemainder_lt_mul mc i j pm.ne' pr.ne'), ?_⟩
        exact Prod.ext (Eq.trans a.property.1 (Nat.mod_eq_of_lt (mem_range.mp hi)))
          (Eq.trans a.property.2 (Nat.mod_eq_of_lt (mem_range.mp hj)))
    _ = _ := by rw [sum_product, sum_mul]; simp only [mul_sum]

/-- If both residue sums vanish, only an incomplete period can contribute. -/
lemma cross {m r B : ℕ} (mc : m.Coprime r) (pm : 0 < m) (pr : 0 < r)
    (f g : ℕ → ℤ) (zf : ∑ a ∈ range m, f a = 0) (zg : ∑ a ∈ range r, g a = 0)
    (bf : ∀ a, |f a| ≤ (m:ℤ)) (bg : ∀ a, |g a| ≤ (r:ℤ)) :
    (∑ a ∈ range B, f (a % m) * g (a % r)) ≤ ((m:ℤ)*r)^2 := by
  have hz : (∑ a ∈ range (m*r), f (a % m) * g (a % r)) = 0 := by
    rw [pair_sum mc pm pr, zf, zg, mul_zero]
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases h : m*r ≤ B
    · have lt : B-m*r < B := by have := Nat.mul_pos pm pr; omega
      rw [← Nat.add_sub_of_le h, sum_range_add, hz, zero_add]
      simp only [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_right]
      exact ih _ lt
    · have lim : (B:ℤ) ≤ (m:ℤ)*r := by exact_mod_cast (not_le.mp h).le
      calc
        _ ≤ ∑ _a ∈ range B, (m:ℤ)*r := by
          apply sum_le_sum
          intro a _
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul (bf _) (bg _) (abs_nonneg _) (Int.natCast_nonneg _)
        _ = (B:ℤ)*((m:ℤ)*r) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ ((m:ℤ)*r)^2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right lim (by positivity)

end Upper

namespace Upper
open Finset

lemma variance {B L : ℕ} (P E : Finset ℕ) (F : ℕ → ℕ → ℤ)
    (sub : E ⊆ range B)
    (lb : ∀ a ∈ E, ∀ m ∈ P, (L : ℤ) ≤ -4 * F m a)
    (diag : ∀ m ∈ P, (∑ a ∈ range B, F m a * F m a) ≤ (B : ℤ) * (5*(L : ℤ))^2)
    (off : ∀ m ∈ P, ∀ r ∈ P, m ≠ r →
      (∑ a ∈ range B, F m a * F r a) ≤ (5*(L : ℤ))^4) :
    (E.card : ℤ) * ((P.card : ℤ)*L)^2 ≤
      16 * ((P.card : ℤ) * B * (5*(L : ℤ))^2 + (P.card : ℤ)^2 * (5*(L : ℤ))^4) := by
  have lower (a : ℕ) (ha : a ∈ E) :
      ((P.card : ℤ)*L)^2 ≤ 16 * (∑ m ∈ P, F m a)^2 := by
    have h : (P.card : ℤ) * L ≤ -4 * (∑ m ∈ P, F m a) := by
      simpa only [sum_const, nsmul_eq_mul, ← mul_sum] using sum_le_sum (lb a ha)
    have h0 : 0 ≤ (P.card : ℤ) * L := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (h0.trans h) h0)]
  have rows (m : ℕ) (hm : m ∈ P) :
      (∑ r ∈ P, ∑ a ∈ range B, F m a * F r a) ≤
        (B : ℤ) * (5*(L : ℤ))^2 + (P.card : ℤ) * (5*(L : ℤ))^4 := by
    calc
      _ ≤ ∑ r ∈ P, ((if m = r then (B : ℤ) * (5*(L : ℤ))^2 else 0) + (5*(L : ℤ))^4) := by
        refine sum_le_sum fun r hr => ?_
        split
        · subst r
          exact (diag m hm).trans (le_add_of_nonneg_right (by positivity))
        · rename_i ne
          simpa only [zero_add] using off m hm r hr ne
      _ = _ := by simp [sum_add_distrib, hm]
  have expansion : (∑ a ∈ range B, (∑ m ∈ P, F m a)^2) =
      ∑ m ∈ P, ∑ r ∈ P, ∑ a ∈ range B, F m a * F r a := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun a _ => mul_comm ..
  calc
    _ = ∑ _a ∈ E, ((P.card : ℤ)*L)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ E, 16 * (∑ m ∈ P, F m a)^2 := sum_le_sum lower
    _ ≤ ∑ a ∈ range B, 16 * (∑ m ∈ P, F m a)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = 16 * (∑ m ∈ P, ∑ r ∈ P, ∑ a ∈ range B, F m a * F r a) := by
      rw [← mul_sum, expansion]
    _ ≤ 16 * (∑ _m ∈ P, ((B : ℤ) * (5*(L : ℤ))^2 + (P.card : ℤ) * (5*(L : ℤ))^4)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum rows) (by norm_num)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

lemma weights {m L : ℕ} (S : Finset ℕ) (sub : S ⊆ range m) (size : L ≤ 4*S.card) :
    let f := fun a => (if a ∈ S then (m:ℤ) else 0) - (S.card:ℤ)
    (∑ a ∈ range m, f a = 0) ∧ (∀ a, |f a| ≤ (m:ℤ)) ∧
      (∀ a, a ∉ S → (L:ℤ) ≤ -4 * f a) := by
  have h := card_le_card sub
  rw [card_range] at h
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have filt : (range m).filter (fun a => a ∈ S) = S := by
      ext a
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hs => sub hs
    rw [sum_sub_distrib, ← sum_filter, filt, sum_const, sum_const, card_range]
    simp only [nsmul_eq_mul]
    ring
  · intro a
    rw [abs_le]
    split <;> omega
  · intro a ha
    rw [if_neg ha]
    omega

lemma diag_bound {B L m : ℕ} (up : m ≤ 5*L) (f : ℕ → ℤ) (bf : ∀ a, |f a| ≤ (m:ℤ)) :
    (∑ a ∈ range B, f (a % m) * f (a % m)) ≤ (B:ℤ)*(5*(L:ℤ))^2 := by
  calc
    _ ≤ ∑ _a ∈ range B, (5*(L:ℤ))^2 := by
      apply sum_le_sum
      intro a _
      rw [← sq, ← sq_abs]
      gcongr
      have := bf (a%m)
      omega
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

lemma off_bound {L m r : ℕ} (up : m ≤ 5*L) (ur : r ≤ 5*L) :
    ((m:ℤ)*r)^2 ≤ (5*(L:ℤ))^4 := by
  rw [show (5*(L:ℤ))^4 = ((5*(L:ℤ))*(5*(L:ℤ)))^2 by ring]
  gcongr <;> omega

end Upper

namespace Upper

lemma simplify_count {E P L : ℕ} (lo : 2 ≤ L) (hp : P ≤ 5*L+1)
    (v : (E:ℤ)*((P:ℤ)*L)^2 ≤
      16 * ((P:ℤ) * ((1025*L^4:ℕ):ℤ) * (5*(L:ℤ))^2 + (P:ℤ)^2 * (5*(L:ℤ))^4)) :
    E*P ≤ 440000*L^4 := by
  by_cases hP : P = 0
  · simp [hP]
  have pos : 0 < P := Nat.pos_of_ne_zero hP
  have bound : P ≤ 3*L^2 := by nlinarith
  have h : E*(P*L)^2 ≤ 16 * (P * (1025*L^4) * (5*L)^2 + P^2 * (5*L)^4) := by
    exact_mod_cast v
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P*L^2 by positivity)
  calc
    _ = E*(P*L)^2 := by ring
    _ ≤ _ := h
    _ = 410000*P*L^6 + (10000*P*L^4)*P := by ring
    _ ≤ 410000*P*L^6 + (10000*P*L^4)*(3*L^2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _
    _ = _ := by ring

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- Count a sifted set of possible normalized heights A. For every medium
prime m the set must miss the quadratic residues of the indicated shifts.
No distribution hypothesis on the primes is needed for this bound. -/
lemma sift {D L t : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 2 ≤ L)
    (P E : Finset ℕ) (sub : E ⊆ range (1025*L^4))
    (pr : ∀ m ∈ P, m.Prime ∧ 4*L < m ∧ m ≤ 5*L)
    (avoid : ∀ A ∈ E, ∀ m ∈ P, ∀ j < 3*L/4, A % m ≠ (j*(4*t+2*D*j-1)) % m) :
    E.card*P.card ≤ 440000*L^4 := by
  let S := fun m => (range (3*L/4)).image (fun j => (j*(4*t+2*D*j-1)) % m)
  let f := fun (m a : ℕ) => (if a ∈ S m then (m:ℤ) else 0) - ((S m).card:ℤ)
  have hw (m : ℕ) (hm : m ∈ P) :
      (∑ a ∈ range m, f m a = 0) ∧ (∀ a, |f m a| ≤ (m:ℤ)) ∧
        (∀ a, a ∉ S m → (L:ℤ) ≤ -4 * f m a) := by
    obtain ⟨pm,lm,_⟩ := pr m hm
    apply weights (S m) _ (many_shift (t:=t) hd lo pm lm)
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ pm.pos)
  have lim : P ⊆ range (5*L+1) := fun m hm => mem_range.mpr (Nat.lt_succ_of_le (pr m hm).2.2)
  have count := card_le_card lim
  rw [card_range] at count
  apply simplify_count lo count
  apply variance P E (fun m a => f m (a%m)) sub
  · intro A ha m hm
    apply (hw m hm).2.2
    intro hit
    obtain ⟨j,hj,e⟩ := mem_image.mp hit
    exact avoid A ha m hm j (mem_range.mp hj) e.symm
  · intro m hm
    exact diag_bound (pr m hm).2.2 (f m) (hw m hm).2.1
  · intro m hm r hr ne
    obtain ⟨pm,_,um⟩ := pr m hm
    obtain ⟨rp,_,ur⟩ := pr r hr
    have cop := (Nat.coprime_primes pm rp).mpr ne
    exact (cross cop pm.pos rp.pos (f m) (f r) (hw m hm).1 (hw r hr).1
      (hw m hm).2.1 (hw r hr).2.1).trans (off_bound um ur)

end Upper

namespace Upper
open Finset

lemma union_bound {D P B : ℕ} (E : Finset ℕ) (S : ℕ → Finset ℕ) (g : ℕ → ℕ → ℕ)
    (bounded : ∀ t < D, (S t).card * P ≤ B)
    (cover : ∀ n ∈ E, ∃ t < D, ∃ a ∈ S t, n = g t a) :
    E.card * P ≤ D * B := by
  have sub : E ⊆ (range D).biUnion (fun t => (S t).image (g t)) := by
    intro n hn
    obtain ⟨t, ht, a, ha, rfl⟩ := cover n hn
    exact mem_biUnion.mpr ⟨t, mem_range.mpr ht, mem_image_of_mem _ ha⟩
  calc
    E.card * P ≤ (∑ t ∈ range D, ((S t).image (g t)).card) * P :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ t ∈ range D, ((S t).image (g t)).card * P := sum_mul ..
    _ ≤ ∑ _t ∈ range D, B := sum_le_sum fun t ht =>
      (Nat.mul_le_mul_right P card_image_le).trans (bounded t (mem_range.mp ht))
    _ = D * B := by simp

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- A finite bound on the total number of exceptions in an entire
dyadic shell, independent of the upper/lower shift choice. P can be
the set of all primes in (4L,5L]. Here h=DL is of order L³. -/
theorem shell_bound {h D L : ℕ} (hd : ∃ e : ℕ, D=2^e)
    (size : h=D*L) (lo : 2 ≤ L) (ok : 8*L^2 ≤ D) (du : D ≤ 32*L^2)
    (P E : Finset ℕ) (pr : ∀ m ∈ P, m.Prime ∧ 4*L < m ∧ m ≤ 5*L)
    (exc : ∀ n ∈ E, 8*h^2 < n ∧ n ≤ 32*h^2 ∧ n ∈ S) :
    E.card * P.card ≤ D * (440000*L^4) := by
  have dp : 0 < D := by obtain ⟨e,rfl⟩ := hd; positivity
  have dl : D ≤ h := size.symm ▸ Nat.le_mul_of_pos_right D (by omega : 0<L)
  have big : 5*L ≤ 3*h := by
    have : 2 ≤ D := by nlinarith
    rw [size]
    nlinarith
  let g := fun (t A : ℕ) => t*(2*t-1)+D*A
  let T := fun t => (range (1025*L^4)).filter (fun A => g t A ∈ E)
  apply union_bound E T g
  · intro t ht
    apply sift (t:=t) hd lo P (T t) (filter_subset _ _) pr
    intro A ha m hm j hj
    obtain ⟨hn,hu,hS⟩ := exc _ (mem_filter.mp ha).2
    have base : (t%D)*(2*(t%D)-1) ≡ g t A [MOD D] := by
      unfold g Nat.ModEq
      rw [Nat.mod_eq_of_lt ht,Nat.add_mul_mod_self_left]
    obtain ⟨c,Q,_,fam⟩ := family hn hu base hd size ok hS.2
    obtain ⟨hit,pq,cp,cl,_,high,_⟩ := fam ⟨j,hj⟩
    dsimp only at hit
    rw [Nat.mod_eq_of_lt ht] at hit
    obtain ⟨_,lm,um⟩ := pr m hm
    exact omission dp lm.le (lt_of_le_of_lt (um.trans big) high) hit pq cp cl
  · intro n hn
    obtain ⟨low,up,_⟩ := exc n hn
    obtain ⟨e,he⟩ := hd
    obtain ⟨t,ht,mod⟩ := hex_root n e
    rw [← he] at ht mod
    have le : t*(2*t-1) ≤ n := by
      have := Nat.mul_le_mul_left t (Nat.sub_le (2*t) 1)
      nlinarith
    obtain ⟨A,hA⟩ := (Nat.modEq_iff_dvd' le).mp mod
    have eq : n = g t A := by unfold g; omega
    have lt : A < 1025*L^4 := by
      apply (Nat.mul_lt_mul_left dp).mp
      calc
        D*A ≤ n := by omega
        _ ≤ 32*h^2 := up
        _ = D*(32*D*L^2) := by rw [size]; ring
        _ ≤ D*(32*(32*L^2)*L^2) := by gcongr
        _ = D*(1024*L^4) := by ring
        _ < D*(1025*L^4) := by gcongr; omega
    exact ⟨t,ht,A,mem_filter.mpr ⟨mem_range.mpr lt,eq ▸ hn⟩,eq⟩

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- At k+h/2 the quotient is odd. It is prime, or exactly 3 or 5 times
a large prime. The same square estimate applies at this coarser scale. -/
lemma middle {h k p n : ℕ} (he : ∃ e : ℕ, h=2^e) (lo : 200 ≤ h)
    (kh : k < 2*h) (ph : 4*h < p) (up : p ≤ 4*k+4*h-1)
    (eq : n=k*(2*k-1)+2*h*p) (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1)) :
    ∃ c r : ℕ, r.Prime ∧ h*c < r ∧ c*r+4*k+h=4*p+1 ∧ (c=1 ∨ c=3 ∨ c=5) := by
  obtain ⟨d,hd,hdh⟩ : ∃ d : ℕ, (∃ e : ℕ, d=2^e) ∧ h=2*d := by
    obtain ⟨e,rfl⟩ := he
    cases e with
    | zero => simp at lo
    | succ e => exact ⟨2^e,⟨e,rfl⟩,by rw [pow_succ,mul_comm]⟩
  let v := 4*p+1-(4*k+h)
  have ve : v+4*k+h=4*p+1 := by unfold v; omega
  have vp : 0<v := by omega
  have cap : v < 39*h := by omega
  have dp : 0<d := by omega
  have eqv : n=(k+d)*(2*(k+d)-1)+d*v := by
    rw [hex_add k d dp, eq]
    have aux : 4*k+2*d-1+v = 4*p := by omega
    rw [add_assoc,← mul_add,aux,hdh]
    ring
  have bad : ¬IsPractical (d*v) := fun hf => fail ⟨_,k+d,hf,eqv.trans (add_comm _ _)⟩
  have bound : v ≤ 4*d^2 := by nlinarith [show 100 ≤ d by omega]
  obtain ⟨c,r,er,rp,cp,_,hr⟩ := bigPrime hd dp vp bound bad
  rw [← hdh] at hr
  have lc : c < 7 := by
    by_contra! hc
    have h₁ := Nat.mul_lt_mul_of_pos_left hr cp
    have h₂ := Nat.mul_le_mul_left h (Nat.pow_le_pow_left hc 2)
    nlinarith
  rw [er] at ve
  refine ⟨c,r,rp,hr,ve,?_⟩
  interval_cases c <;> omega

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

/-- The backward half-step has quotient complementary to q modulo three. -/
lemma prev_prime {h k p q n : ℕ} (he : ∃ e : ℕ, h=2^e) (lo : 200 ≤ h)
    (kh : k < 2*h) (ph : 4*h < p) (up : p ≤ 4*k+4*h-1) (qp : q.Prime)
    (qh : 2*h < q) (rel : q+4*k+2*h=2*p+1) (eq : n=k*(2*k-1)+2*h*p)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1)) (pos : h ≤ 2*k) :
    ∃ c s : ℕ, s.Prime ∧ h*c<s ∧ c*s+h+1=4*p+4*k ∧ (c=1 ∨ c=5 ∨ c=7) := by
  obtain ⟨d,hd,hdh⟩ : ∃ d : ℕ, (∃ e : ℕ, d=2^e) ∧ h=2*d := by
    obtain ⟨e,rfl⟩ := he
    cases e with
    | zero => simp at lo
    | succ e => exact ⟨2^e,⟨e,rfl⟩,by rw [pow_succ,mul_comm]⟩
  let v := 4*p+4*k-(h+1)
  have ve : v+h+1=4*p+4*k := by unfold v; omega
  have vp : 0<v := by omega
  have cap : v < 55*h := by omega
  have dp : 0<d := by omega
  have eqv : n=(k-d)*(2*(k-d)-1)+d*v := by
    have step := hex_add (k-d) d dp
    rw [Nat.sub_add_cancel (show d ≤ k by omega)] at step
    have aux : 4*(k-d)+2*d-1+4*p = v := by omega
    rw [eq, step, ← aux, hdh]
    ring
  have bad : ¬IsPractical (d*v) := fun hf => fail ⟨_,k-d,hf,eqv.trans (add_comm _ _)⟩
  have bound : v ≤ 4*d^2 := by nlinarith [show 100 ≤ d by omega]
  obtain ⟨c,s,er,sp,cp,_,hr⟩ := bigPrime hd dp vp bound bad
  rw [← hdh] at hr
  have lc : c < 8 := by
    by_contra! hc
    have h₁ := Nat.mul_lt_mul_of_pos_left hr cp
    have h₂ := Nat.mul_le_mul_left h (Nat.pow_le_pow_left hc 2)
    nlinarith
  have q3 : ¬3 ∣ q := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) qp).mp dv
    omega
  rw [er] at ve
  refine ⟨c,s,sp,hr,ve,?_⟩
  interval_cases c <;> omega

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2

/-- At the shift by 3h/2 the cofactor is below four, while the
quotient is odd and is congruent to the prime p modulo three. -/
lemma next_prime {h k p n : ℕ} (he : ∃ e : ℕ, h=2^e) (lo : 200 ≤ h)
    (kh : k < 2*h) (pp : p.Prime) (ph : 4*h < p) (up : p ≤ 4*k+4*h-1)
    (eq : n=k*(2*k-1)+2*h*p)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1))
    (pos : 12*k+9*h < 4*p+3) :
    ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3 := by
  obtain ⟨d,hd,hdh⟩ : ∃ d : ℕ, (∃ e : ℕ, d=2^e) ∧ h=2*d := by
    obtain ⟨e,rfl⟩ := he
    cases e with
    | zero => simp at lo
    | succ e => exact ⟨2^e,⟨e,rfl⟩,by rw [pow_succ,mul_comm]⟩
  let w := 4*p+3-(12*k+9*h)
  have we : w+12*k+9*h=4*p+3 := by unfold w; omega
  have wp : 0 < w := by omega
  have cap : w < 15*h := by omega
  have dp : 0 < d := by omega
  have ew : n=(k+3*d)*(2*(k+3*d)-1)+d*w := by
    rw [hex_add k (3*d) (by omega),eq]
    have aux : 3*(4*k+2*(d*3)-1)+w=4*p := by omega
    rw [add_assoc,mul_comm 3 d,mul_assoc d 3,← mul_add,aux,hdh]
    ring
  have bad : ¬IsPractical (d*w) := fun hf => fail ⟨_,k+3*d,hf,ew.trans (add_comm _ _)⟩
  have bound : w ≤ 4*d^2 := by nlinarith [show 100 ≤ d by omega]
  obtain ⟨c,r,er,rp,cp,_,hr⟩ := bigPrime hd dp wp bound bad
  rw [← hdh] at hr
  have lc : c < 4 := by
    by_contra! hc
    have h₁ := Nat.mul_lt_mul_of_pos_left hr cp
    have h₂ := Nat.mul_le_mul_left h (Nat.pow_le_pow_left hc 2)
    nlinarith
  have p3 : ¬3 ∣ p := fun hdv => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp hdv
    omega
  have ec : c=1 := by interval_cases c <;> omega
  rw [ec,one_mul] at er
  rw [ec,mul_one] at hr
  exact ⟨r,rp,hr,by omega⟩

end Upper

namespace Upper
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R2 Finset

lemma triple_residue {h k p q r : ℕ} (he : ∃ e : ℕ, h=2^e) (lo : 200 ≤ h)
    (pp : p.Prime) (ph : 4*h<p) (qp : q.Prime) (qh : 2*h<q)
    (eq : q+4*k+2*h=2*p+1) (mid : 3*r+4*k+h=4*p+1) : k%3=(h+1)%3 := by
  have np : ¬3 ∣ p := fun dv =>
    (show 3 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dv)
  have nq : ¬3 ∣ q := fun dv =>
    (show 3 ≠ q by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dv)
  have nh : ¬3 ∣ h := by
    obtain ⟨e,rfl⟩ := he
    exact fun dv => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dv)
  have pp' : p%3=1 ∨ p%3=2 := by omega
  have hh' : h%3=1 ∨ h%3=2 := by omega
  have kk' : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases pp' with a|a <;> rcases hh' with b|b <;> rcases kk' with c|c|c <;> omega

end Upper

/-- At k+h/2 the quotient is prime. -/
def H1 : Prop :=
  ∀ h k p q r D L : ℕ, (∃ e : ℕ, h=2^e) → 200 ≤ h → k<2*h →
    p.Prime → 4*h<p → p≤4*k+4*h-1 →
    q.Prime → 2*h<q → q≤14*h-5 → q%4=3 → q+4*k+2*h=2*p+1 →
    r.Prime → h<r → r+4*k+h=4*p+1 →
    (12*k+9*h < 4*p+3 → ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3) →
    (h ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧ (d=1 ∨ d=5 ∨ d=7)) →
    (∃ e : ℕ, D=2^e) → (∃ e : ℕ, L=2^e) → h=D*L → 2≤L → 8*L^2≤D → D≤32*L^2 →
    let n := k*(2*k-1)+2*h*p
    1332329 < n →
    (∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 3*h<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)

/-- At k+h/2 the quotient is 3 times a prime. -/
def H2 : Prop :=
  ∀ h k p q r D L : ℕ, (∃ e : ℕ, h=2^e) → 200 ≤ h → k<2*h →
    p.Prime → 4*h<p → p≤4*k+4*h-1 →
    q.Prime → 2*h<q → q≤14*h-5 → q%4=3 → q+4*k+2*h=2*p+1 →
    r.Prime → h*3<r → 3*r+4*k+h=4*p+1 →
    k%3=(h+1)%3 →
    (12*k+9*h < 4*p+3 → ∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3) →
    (h ≤ 2*k → ∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧ (d=1 ∨ d=5 ∨ d=7)) →
    (∃ e : ℕ, D=2^e) → (∃ e : ℕ, L=2^e) → h=D*L → 2≤L → 8*L^2≤D → D≤32*L^2 →
    let n := k*(2*k-1)+2*h*p
    1332329 < n →
    (∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 3*h<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)

/-- At k+h/2 the quotient is 5 times a prime. Both neighbouring odd shifts are active. -/
def H3 : Prop :=
  ∀ h k p q r D L : ℕ, (∃ e : ℕ, h=2^e) → 200 ≤ h → k<2*h →
    p.Prime → 4*h<p → p≤4*k+4*h-1 →
    q.Prime → 2*h<q → q≤14*h-5 → q%4=3 → q+4*k+2*h=2*p+1 →
    r.Prime → h*5<r → 5*r+4*k+h=4*p+1 →
    (∃ w : ℕ, w.Prime ∧ h<w ∧ w+12*k+9*h=4*p+3) →
    (∃ d s : ℕ, s.Prime ∧ h*d<s ∧ d*s+h+1=4*p+4*k ∧ (d=1 ∨ d=5 ∨ d=7)) →
    (∃ e : ℕ, D=2^e) → (∃ e : ℕ, L=2^e) → h=D*L → 2≤L → 8*L^2≤D → D≤32*L^2 →
    let n := k*(2*k-1)+2*h*p
    1332329 < n →
    (∃ c P : Fin (3*L/4) → ℕ, Function.Injective P ∧
      ∀ i, let b := k%D+D*i.val
           n=b*(2*b-1)+D*c i*P i ∧ (P i).Prime ∧ 0<c i ∧ c i<4*L ∧
             2*D*c i<P i ∧ 3*h<P i ∧
             (∃ x : ℕ, 0<x ∧ x<P i ∧ x^2 ≡ 8*n+1 [MOD P i] ∧ ¬P i ∣ 8*n+1)) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373443_R2.H1 := by
  intro h₁ h₂ h₃ h k p q he lo kh pp ph up qp qh uq mq rel bottom
  by_contra fail
  obtain ⟨hn,hu⟩ := Upper.height lo kh ph up
  obtain ⟨D,L,hd,hl,size,loL,ok,du⟩ := Upper.scales he lo
  have base := Upper.root (k:=k) (p:=p) size 0
  simp only [mul_zero,add_zero] at base
  have fam := Upper.family hn hu base hd size ok fail
  have right := Upper.next_prime he lo kh pp ph up rfl fail
  have left := Upper.prev_prime he lo kh ph up qp qh rel rfl fail
  obtain ⟨c,r,rp,hr,mid,cases⟩ := Upper.middle he lo kh ph up rfl fail
  apply fail
  rcases cases with h1 | h3 | h5
  · subst c
    rw [mul_one] at hr
    rw [one_mul] at mid
    exact h₁ h k p q r D L he lo kh pp ph up qp qh uq mq rel rp hr mid
      right left hd hl size loL ok du bottom fam
  · subst c
    have res := Upper.triple_residue he lo pp ph qp qh rel mid
    exact h₂ h k p q r D L he lo kh pp ph up qp qh uq mq rel rp hr mid res
      right left hd hl size loL ok du bottom fam
  · subst c
    have high : 12*k+9*h < 4*p+3 := by clear * - hr mid kh; omega
    have far : h ≤ 2*k := by clear * - hr mid up; omega
    exact h₃ h k p q r D L he lo kh pp ph up qp qh uq mq rel rp hr mid
      (right high) (left far) hd hl size loL ok du bottom fam

end OMA.R_oeis_a373443_R2_H1_R1
