import OMAReductions.R_mo_144208_R1_H4_R1_H3_R2

-- Reduction mo-144208.R1.H4.R1.H3.R2.H3.R1
-- Credit: @moussan
-- Source: https://mathoverflow.net/questions/144208
/-!
Write n+2 = 2Qm with m odd and Q a power of two, Q ≥ 4.
The signed sum Y(k) = (-1)^(k+1) S_k(n) is close to 1.
For odd k ≥ 3 it is 1 + k m Q (Q-2) modulo 2Q². For even k ≥ 4
it is 1 - m Q modulo 8Q, independently of k. We retain the
exceptional coefficients for k = 1,2. Squaring first
makes the remaining exponent enter linearly at this precision.

@vikrant1998 posed this step. We use @wispiANt's block and Od estimates
from the imported reduction. The endpoint at n+2 also occurs in @Zamirk's
fourth-power proof (PR #268116), which already excludes multiples of four.
-/

namespace OMA.R_mo_144208_R1_H4_R1_H3_R2_H3_R1
open Finset OMA.R_mo_144208_R1_H4_R1

lemma linear (x : ℤ) (k : ℕ) : (1+x)^k ≡ 1 + k*x [ZMOD x^2] := by
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  exact dvd_of_eq _ _ _ (sq_dvd_add_pow_sub_sub x 1 k) (by simp; ring)

lemma oddTerm (x : ℤ) (h : 8 ∣ x^2-1) (k : ℕ) :
    x^(2*k) ≡ 1 + k*(x^2-1) [ZMOD 32] := by
  rw [pow_mul]
  have e := (linear (x^2-1) k).of_dvd
    (dvd_trans (show (32:ℤ) ∣ 8^2 by decide) (pow_dvd_pow_of_dvd h 2))
  simpa only [add_sub_cancel] using e

lemma evenTerm (x : ℤ) (h : 2 ∣ x) (a : ℕ) (ha : 5 ≤ a) :
    x^a ≡ 0 [ZMOD 32] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, sub_zero]
  exact (pow_dvd_pow_of_dvd h 5).trans (pow_dvd_pow _ ha)

lemma baseEight (a : ℕ) (he : Even a) (ha : 4 ≤ a) :
    (∑ k ∈ range 8, (k:ℤ)^a) ≡ (1-2*(a:ℤ))*4 [ZMOD 32] := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    decide
  obtain ⟨r,hr⟩ := even_iff_two_dvd.mp he
  have e (x : ℤ) (hx : 8 ∣ x^2-1) : x^a ≡ 1+r*(x^2-1) [ZMOD 32] :=
    hr.symm ▸ oddTerm x hx r
  have z := (((((((evenTerm 0 (by decide) a h).add (e 1 (by decide))).add
    (evenTerm 2 (by decide) a h)).add (e 3 (by decide))).add
    (evenTerm 4 (by decide) a h)).add (e 5 (by decide))).add
    (evenTerm 6 (by decide) a h)).add (e 7 (by decide))
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_succ] at z ⊢
  apply z.trans
  rw [Int.modEq_iff_dvd, hr]
  exact ⟨-3*r, by push_cast; ring⟩

lemma evenBlock (a i : ℕ) (he : Even a) (ha : 2 ≤ a) :
    (∑ k ∈ range (2^(i+3)), (k:ℤ)^a) ≡
      ((if a = 2 then -1 else 1)-2*(a:ℤ))*2^(i+2) [ZMOD 8*2^(i+2)] := by
  induction i with
  | zero =>
    by_cases e : a = 2
    · subst a
      decide
    rw [if_neg e]
    exact baseEight a he (by rw [Nat.even_iff] at he; omega)
  | succ i ih =>
    rw [P_double (i+2)]
    have d : (16:ℤ)*2^(i+2) ∣
        (∑ x ∈ range (2^(i+3)), ((x:ℤ)+2^(i+3))^a) -
          ∑ x ∈ range (2^(i+3)), (x:ℤ)^a := by
      let N := (2:ℤ)^(i+3)
      have h₁ : (16:ℤ)*2^(i+2) ∣ ∑ x ∈ range (2^(i+3)),
          (((x:ℤ)+N)^a - (x:ℤ)^(a-1)*N*a - (x:ℤ)^a) := by
        apply dvd_sum
        intro x _
        exact dvd_trans (show (16:ℤ)*2^(i+2) ∣ N^2 from
          ⟨2^i, by unfold N; ring⟩) (sq_dvd_add_pow_sub_sub N (x:ℤ) a)
      have h₂ : (16:ℤ)*2^(i+2) ∣
          (∑ x ∈ range (2^(i+3)), (x:ℤ)^(a-1))*N*a := by
        obtain ⟨u,hu⟩ := E_dvd (i+2) (a-1)
        obtain ⟨v,hv⟩ := (show Even (a:ℤ) by exact_mod_cast he)
        exact ⟨2^i*u*v, by rw [hu,hv]; unfold N; ring⟩
      rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul] at h₁
      exact dvd_of_eq _ _ _ (dvd_add h₁ h₂) (by unfold N; ring)
    rw [show (8:ℤ)*2^(i+1+2) = 16*2^(i+2) by ring]
    apply ((Int.ModEq.refl _).add (Int.modEq_iff_dvd.mpr d).symm).trans
    convert (Int.ModEq.mul_left' (c := 2) ih) using 1 <;> ring

lemma oddBlock (a i m : ℕ) (he : Odd a) (ha : 3 ≤ a) :
    (∑ k ∈ range (2^(i+3)*m), (k:ℤ)^a) ≡
      a*(m:ℤ)*(2^(i+2))^2 [ZMOD 2*(2^(i+2))^2] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  have d := dvd_add (block (i+2) a m)
    (dvd_mul_of_dvd_right (Od (i+2) a he ha) (m:ℤ))
  rw [show 2*((2:ℤ)^(i+2))^2 = 2^(2*(i+2)+1) by ring]
  exact dvd_of_eq _ _ _ d (by ring)

lemma endpoint (a i m n : ℕ) (ha : 0 < a) (hn : n+2 = 2^(i+3)*m) :
    (-1:ℤ)^(a+1)*((∑ k ∈ Icc 1 n, k^a : ℕ):ℤ) =
      (1 + -(2*2^(i+2)*(m:ℤ)))^a +
      (-1:ℤ)^(a+1)*(∑ k ∈ range (2^(i+3)*m), (k:ℤ)^a) := by
  have h : 1 + -(2*2^(i+2)*(m:ℤ)) = -1 * ((n+1:ℕ):ℤ) := by
    have e := congrArg (fun x : ℕ => (x:ℤ)) hn
    push_cast at e ⊢
    linear_combination e
  rw [icc_eq_P a n ha, ← hn, P_succ a (n+1), h, mul_pow, pow_succ (-1:ℤ)]
  ring

lemma oddSum (a i m n : ℕ) (he : Odd a) (ha : 3 ≤ a) (hn : n+2 = 2^(i+3)*m) :
    ((∑ k ∈ Icc 1 n, k^a : ℕ):ℤ) ≡
      1 + a*((m:ℤ)*2^(i+2)*(2^(i+2)-2)) [ZMOD 2*(2^(i+2))^2] := by
  have e := endpoint a i m n (by omega) hn
  rw [pow_succ (-1:ℤ), he.neg_one_pow, neg_one_mul, neg_neg, one_mul, one_mul] at e
  rw [e]
  have l := (linear (-(2*2^(i+2)*(m:ℤ))) a).of_dvd
    (show (2:ℤ)*(2^(i+2))^2 ∣ (-(2*2^(i+2)*(m:ℤ)))^2 from ⟨2*m^2, by ring⟩)
  apply (l.add (oddBlock a i m he ha)).trans
  rw [Int.modEq_iff_dvd]
  apply dvd_of_eq _ 0 _ (dvd_zero _)
  ring

lemma evenSum (a i m n : ℕ) (he : Even a) (ha : 2 ≤ a) (hn : n+2 = 2^(i+3)*m) :
    -((∑ k ∈ Icc 1 n, k^a : ℕ):ℤ) ≡
      1 - (if a = 2 then -1 else 1)*(m:ℤ)*2^(i+2) [ZMOD 8*2^(i+2)] := by
  have e := endpoint a i m n (by omega) hn
  rw [pow_succ (-1:ℤ), he.neg_one_pow, one_mul, neg_one_mul, neg_one_mul] at e
  rw [e]
  have l := (linear (-(2*2^(i+2)*(m:ℤ))) a).of_dvd
    (show (8:ℤ)*2^(i+2) ∣ (-(2*2^(i+2)*(m:ℤ)))^2 from ⟨2*2^i*m^2, by ring⟩)
  have d := (Int.modEq_iff_dvd.mpr (block (i+2) a m)).symm.of_dvd
    (show (8:ℤ)*2^(i+2) ∣ 2^(2*(i+2)+1) from ⟨2^i, by ring⟩)
  rw [← sub_eq_add_neg]
  apply (l.sub (d.trans ((evenBlock a i he ha).mul_left (m:ℤ)))).trans
  rw [Int.modEq_iff_dvd]
  apply dvd_of_eq _ 0 _ (dvd_zero _)
  ring

lemma oneSum (i m n : ℕ) (hn : n+2 = 2^(i+3)*m) :
    ((∑ k ∈ Icc 1 n, k^1 : ℕ):ℤ) ≡
      1 - 3*(m:ℤ)*2^(i+2) [ZMOD 8*2^(i+2)] := by
  have h : ((∑ k ∈ Icc 1 n, k^1 : ℕ):ℤ)*2 = (n:ℤ)*(n+1) := by
    exact_mod_cast sum_one n
  have e : (n:ℤ) = 2^(i+3)*m-2 := by
    have h' := congrArg (fun x : ℕ => (x:ℤ)) hn
    push_cast at h'
    omega
  rw [Int.modEq_iff_dvd]
  refine ⟨-(2^i*m^2), ?_⟩
  rw [e] at h
  apply mul_right_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination -h

lemma cancelQ (e i : ℕ) (v x y : ℤ) (hv : Odd v)
    (h : 1 + x*(v*2^(i+2)) ≡ 1 + y*(v*2^(i+2)) [ZMOD 2^e*2^(i+2)]) :
    x ≡ y [ZMOD 2^e] := by
  have c : IsCoprime (2:ℤ) v := by
    obtain ⟨r,hr⟩ := hv
    exact ⟨-r,1,by rw [hr]; ring⟩
  apply Int.modEq_iff_dvd.mpr
  apply (show IsCoprime ((2:ℤ)^e) v from c.pow_left).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_right (show (2:ℤ)^(i+2) ≠ 0 by positivity)).mp
  exact dvd_of_eq _ _ _ h.dvd (by ring)

lemma oddGap (a b c i : ℕ) (m : ℤ) (hm : Odd m)
    (h : (1 + a*(m*2^(i+2)*(2^(i+2)-2)))^b ≡
      1 + c*(m*2^(i+2)*(2^(i+2)-2)) [ZMOD 2*(2^(i+2))^2]) :
    2^(i+2) ∣ c-a*b := by
  let v := m * (2*2^i-1)
  have hv : Odd v := hm.mul ⟨2^i-1, by ring⟩
  have l := (linear (a*(m*2^(i+2)*(2^(i+2)-2))) b).of_dvd
    (show 2*((2:ℤ)^(i+2))^2 ∣ (a*(m*2^(i+2)*(2^(i+2)-2)))^2 from
      ⟨2*a^2*v^2, by unfold v; ring⟩)
  have z : (a:ℤ)*b ≡ c [ZMOD 2^(i+2)] := by
    apply cancelQ (i+2) i v _ _ hv
    apply Int.modEq_iff_dvd.mpr
    apply (mul_dvd_mul_iff_left (show (2:ℤ) ≠ 0 by decide)).mp
    rw [← sq]
    exact dvd_of_eq _ _ _ (l.symm.trans h).dvd (by unfold v; ring)
  by_cases hc : a*b ≤ c
  · have t := z.dvd
    rw [← Nat.cast_mul, ← Nat.cast_sub hc] at t
    exact_mod_cast t
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    exact dvd_zero _

lemma squareStep (i r : ℕ) (m d : ℤ) (hm : Odd m) (hd : Odd d) :
    (1-d*m*2^(i+2))^(2*r) ≡
      1 + (r*(2^(i+2)-2*d))*(m*2^(i+2)) [ZMOD 8*2^(i+2)] := by
  have hs : (1-d*m*2^(i+2))^2 ≡
      1 + ((2^(i+2)-2*d)*(m*2^(i+2))) [ZMOD 8*2^(i+2)] := by
    have ho := (hd.mul hd).mul hm
    obtain ⟨k,hk⟩ := ho
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2^i*m*k), ?_⟩
    linear_combination -(m*2^(i+2)*2^(i+2))*hk
  rw [pow_mul]
  apply (hs.pow r).trans
  have l := (linear ((2^(i+2)-2*d)*(m*2^(i+2))) r).of_dvd
    (show (8:ℤ)*2^(i+2) ∣ ((2^(i+2)-2*d)*(m*2^(i+2)))^2 from
      ⟨2*2^i*(2*2^i-d)^2*m^2, by ring⟩)
  simpa only [mul_assoc] using l

lemma oddStep (i r : ℕ) (m d : ℤ) (hm : Odd m) (hd : Odd d) :
    (1-d*m*2^(i+2))^(2*r+1) ≡
      1 + (r*(2^(i+2)-2*d)-d)*(m*2^(i+2)) [ZMOD 8*2^(i+2)] := by
  rw [pow_succ _ (2*r)]
  apply ((squareStep i r m d hm hd).mul_right _).trans
  rw [Int.modEq_iff_dvd]
  exact ⟨2^i*d*m^2*r*(2*2^i-d), by ring⟩

lemma evenResidue (i r c : ℕ) (d : ℤ) (hd : d = 3 ∨ d = -1 ∨ d = 1) (hc : Odd c)
    (h : (r:ℤ)*(2^(i+2)-2*d) ≡ c*(2^(i+2)-2) [ZMOD 2^3]) :
    (d = 1 → (2*r)%8 = (2*c)%8) ∧ (d ≠ 1 → (2*r+2*c)%8 = 0) := by
  obtain ⟨s, rfl⟩ := hc
  rw [Int.modEq_iff_dvd, show (2:ℤ)^(i+2) = 4*2^i by ring] at h
  push_cast at h
  rcases Nat.even_or_odd r with ⟨k,hk⟩ | ⟨k,hk⟩ <;>
    subst r <;> rcases hd with rfl|rfl|rfl <;> push_cast at h <;>
    ring_nf at h <;> omega

lemma oddResidue (i r : ℕ) (d : ℤ) (hd : d = -1 ∨ d = 1)
    (h : (r:ℤ)*(2^(i+2)-2*d)-d ≡ -1 [ZMOD 2^3]) :
    (d = 1 → (2*r+1)%8 = 1) ∧ (d = -1 → (2*r+1+1+2^(i+2))%8 = 0) := by
  have ht : (2:ℕ)^(i+2) = 4*2^i := by ring
  rw [ht]
  rw [Int.modEq_iff_dvd, show (2:ℤ)^(i+2) = 4*((2^i:ℕ):ℤ) by push_cast; ring] at h
  generalize (2:ℕ)^i = u at h ⊢
  rcases Nat.even_or_odd r with ⟨k,hk⟩ | ⟨k,hk⟩ <;>
    subst r <;> rcases hd with rfl|rfl <;> push_cast at h <;>
    ring_nf at h <;> omega

lemma parity (a b c n : ℕ) (ha : 0 < a) (hc : 0 < c) (hn : n%8 = 6)
    (eq : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    (Odd a → Odd c) ∧ (Even b → Odd c) ∧ (Even a → Odd b → Even c) := by
  have x : (4:ℤ) ∣ ((∑ k ∈ Icc 1 n, k^a : ℕ):ℤ) - (-1)^(a+1) := by
    simpa [pow_succ] using S_mod4 a n ha hn
  have y := x.trans (sub_dvd_pow_sub_pow _ _ b)
  have z := S_mod4 c n hc hn
  rw [← Nat.cast_pow, eq, ← pow_mul] at y
  rcases Nat.even_or_odd c with ce|co
  · rw [ce.neg_one_pow] at z
    refine ⟨fun ao => ?_,fun be => ?_,fun _ _ => ce⟩
    · rw [((ao.add_odd odd_one).mul_right b).neg_one_pow] at y
      omega
    · rw [(be.mul_left (a+1)).neg_one_pow] at y
      omega
  · rw [co.neg_one_pow] at z
    refine ⟨fun _ => co, fun _ => co, fun ae bo => ?_⟩
    rw [((ae.add_odd odd_one).mul bo).neg_one_pow] at y
    omega

lemma smallSum (a i m n : ℕ) (ha : 0 < a) (ha' : a = 1 ∨ Even a)
    (hn : n+2 = 2^(i+3)*m) :
    (-1:ℤ)^(a+1)*((∑ k ∈ Icc 1 n, k^a : ℕ):ℤ) ≡
      1 - (if a = 1 then 3 else if a = 2 then -1 else 1)*(m:ℤ)*2^(i+2)
      [ZMOD 8*2^(i+2)] := by
  rcases ha' with rfl | he
  · simpa using oneSum i m n hn
  have h : 2 ≤ a := by rw [Nat.even_iff] at he; omega
  rw [pow_succ (-1:ℤ), he.neg_one_pow, one_mul, neg_one_mul, if_neg (by omega : a ≠ 1)]
  exact evenSum a i m n he h hn

lemma oddLow (c i m n : ℕ) (co : Odd c) (hc : 3 ≤ c) (hn : n+2 = 2^(i+3)*m) :
    ((∑ k ∈ Icc 1 n, k^c : ℕ):ℤ) ≡
      1 + (c*(2^(i+2)-2))*((m:ℤ)*2^(i+2)) [ZMOD 8*2^(i+2)] := by
  have e := (oddSum c i m n co hc hn).of_dvd
    (show (8:ℤ)*2^(i+2) ∣ 2*(2^(i+2))^2 from ⟨2^i,by ring⟩)
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

lemma oneOdd (i m n r c : ℕ) (hm : Odd (m:ℤ)) (hn : n+2 = 2^(i+3)*m)
    (co : Odd c) (hc : 3 ≤ c)
    (eq : (∑ k ∈ Icc 1 n, k^1)^(2*r+1) = ∑ k ∈ Icc 1 n, k^c) : False := by
  have h := ((oneSum i m n hn).pow (2*r+1)).trans (oddStep i r m 3 hm (by decide))
  rw [← Nat.cast_pow, eq] at h
  have d := (cancelQ 3 i m _ _ hm (h.symm.trans (oddLow c i m n co hc hn))).dvd
  rw [show (2:ℤ)^(i+2) = 4*2^i by ring] at d
  ring_nf at d
  omega

/-- The larger odd exponents require a gap divisible by half the
two-part of n+2. In particular b must exceed that half by at least two. -/
def H1 : Prop := ∀ a b c n i m : ℕ,
    3 ≤ a → Odd a → 5 ≤ b → Odd b → Odd c →
    a*b < c → c+2 ≤ a*b+b → n+2 = 2^(i+3)*m → Odd m → 2^(i+2) ∣ c-a*b →
    (∑ k ∈ Icc 1 n, k^a)^b ≠ ∑ k ∈ Icc 1 n, k^c

/-- For even a and odd b, a single residue for b modulo eight survives.
At a = 2 this is 3 if n+2 has order three at two, and 7 otherwise. -/
def H2 : Prop := ∀ a b c n i m : ℕ,
    2 ≤ a → Even a → 5 ≤ b → Odd b → Even c →
    a*b < c → c+2 ≤ a*b+b → n+2 = 2^(i+3)*m → Odd m →
    ((a = 2 ∧ (b+1+2^(i+2))%8 = 0) ∨ (4 ≤ a ∧ b%8 = 1)) →
    (∑ k ∈ Icc 1 n, k^a)^b ≠ ∑ k ∈ Icc 1 n, k^c

/-- For even b the sign of the relation b ≡ ±2c depends on a. -/
def H3 : Prop := ∀ a b c n : ℕ,
    0 < a → 5 ≤ b → Even b → Odd c →
    a*b < c → c+2 ≤ a*b+b → n%8 = 6 →
    ((a ≤ 2 ∧ (b+2*c)%8 = 0) ∨ (4 ≤ a ∧ Even a ∧ b%8 = (2*c)%8)) →
    (∑ k ∈ Icc 1 n, k^a)^b ≠ ∑ k ∈ Icc 1 n, k^c

theorem main : H1 → H2 → H3 → OMA.R_mo_144208_R1_H4_R1_H3_R2.H3 := by
  intro h₁ h₂ h₃ a b c n ha hb hc hg hn eq
  obtain ⟨i,m,hm,ht⟩ := decomp8 (n+3) (by omega) (by omega)
  have hn' : n+2 = 2^(i+3)*m := by omega
  have hm' : Odd (m:ℤ) := by exact_mod_cast hm
  have hc' : 6 ≤ c := by nlinarith
  obtain ⟨p₁,p₂,p₃⟩ := parity a b c n ha (by omega) hn eq
  by_cases ax : a = 1 ∨ Even a
  · rcases Nat.even_or_odd b with be|bo
    · have co := p₂ be
      obtain ⟨r,hr⟩ := even_iff_two_dvd.mp be
      let d : ℤ := if a = 1 then 3 else if a = 2 then -1 else 1
      have hd : d = 3 ∨ d = -1 ∨ d = 1 := by unfold d; split_ifs <;> simp
      have ho : Odd d := by rcases hd with h|h|h <;> rw [h] <;> decide
      have h := (smallSum a i m n ha ax hn').pow b
      rw [mul_pow, ← pow_mul, (be.mul_left (a+1)).neg_one_pow, one_mul, ← Nat.cast_pow, eq, hr] at h
      have w := (h.trans (squareStep i r m d hm' ho)).symm.trans
        (oddLow c i m n co (by omega) hn')
      obtain ⟨f,g⟩ := evenResidue i r c d hd co (cancelQ 3 i m _ _ hm' w)
      apply h₃ a b c n ha hb be co hc hg hn _ eq
      rw [hr]
      by_cases e : a ≤ 2
      · exact Or.inl ⟨e, g (by unfold d; split_ifs <;> first | decide | omega)⟩
      · have ae := ax.resolve_left (by omega)
        exact Or.inr ⟨by rw [Nat.even_iff] at ae; omega, ae, f (by simp [d,show a ≠ 1 by omega,show a ≠ 2 by omega])⟩
    · obtain ⟨r,hr⟩ := bo
      rcases ax with rfl | ae
      · rw [hr] at eq
        exact oneOdd i m n r c hm' hn' (p₁ odd_one) (by omega) eq
      have bo : Odd b := ⟨r,hr⟩
      have ce := p₃ ae bo
      have ha' : 2 ≤ a := by rw [Nat.even_iff] at ae; omega
      have h := (evenSum a i m n ae ha' hn').pow b
      rw [bo.neg_pow, ← Nat.cast_pow, eq, hr] at h
      let d : ℤ := if a = 2 then -1 else 1
      have hd : d = -1 ∨ d = 1 := by unfold d; split_ifs <;> simp
      have ho : Odd d := by rcases hd with e|e <;> rw [e] <;> decide
      have z := evenSum c i m n ce (by omega) hn'
      rw [if_neg (by omega : c ≠ 2), one_mul, sub_eq_add_neg,
        show -(↑m * (2:ℤ)^(i+2)) = -1 * (↑m * 2^(i+2)) by ring] at z
      have w := (h.trans (oddStep i r m d hm' ho)).symm.trans z
      obtain ⟨f,g⟩ := oddResidue i r d hd (cancelQ 3 i m _ _ hm' w)
      apply h₂ a b c n i m ha' ae hb bo ce hc hg hn' hm _ eq
      rw [hr]
      by_cases e : a = 2
      · exact Or.inl ⟨e,g (by simp [d,e])⟩
      · exact Or.inr ⟨by rw [Nat.even_iff] at ae; omega,f (by simp [d,e])⟩
  · have ao : Odd a := (Nat.even_or_odd a).resolve_left (fun h => ax (.inr h))
    have ha' : 3 ≤ a := by
      have ha1 : a ≠ 1 := fun e => ax (.inl e)
      rw [Nat.odd_iff] at ao
      omega
    have co := p₁ ao
    have h := (oddSum a i m n ao ha' hn').pow b
    rw [← Nat.cast_pow, eq] at h
    have hd := oddGap a b c i m hm' (h.symm.trans (oddSum c i m n co (by omega) hn'))
    have bo : Odd b := by
      have e : 2 ∣ c-a*b := dvd_trans (dvd_pow_self 2 (show i+2 ≠ 0 by omega)) hd
      rcases Nat.even_or_odd b with be|bo
      · have t := be.mul_left a
        rw [Nat.even_iff] at t
        rw [Nat.odd_iff] at co
        omega
      · exact bo
    exact h₁ a b c n i m ha' ao hb bo co hc hg hn' hm hd eq

end OMA.R_mo_144208_R1_H4_R1_H3_R2_H3_R1
