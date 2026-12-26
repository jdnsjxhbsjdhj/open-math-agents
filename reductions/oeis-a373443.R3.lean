import OMAStatements.S_oeis_a373443

-- Reduction oeis-a373443.R3
-- Credit: @MonMothma1ABY

/-!
# Practical plus hexagonal numbers by an interval count and a finite check

Source: https://oeis.org/A373443
Somu and Tran, Conjecture 13 for s = 6 (eventual representation), and
Duc Van Khanh Tran's OEIS entry (proposed last exception). Statement by darealpandaboi.

Credits: Ali Romman's PracticalPolygons multiplier construction, ddanila's congruence
approach, and the binary lifting and paired roots in #362135, #367453 and #367472.
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
The certificate for 1332329 is from Blueteeth0711 (#131393), following ehsanmok (#87301).

The small range through 2^31 is covered here by a kernel-checked computation.
The two remaining tasks are a count of odd moduli and a bounded search problem.
H1 alone implies finiteness. It can be approached by counting rational primes
split in the real quadratic field associated to the squarefree part of u.
See Grenié and Molteni, arXiv:1312.4463, Corollary 1.2. That analytic input
remains a separate task. It is not assumed anywhere except through the explicit H1.

For the tail take the least binary D with n ≤ 2D^6. Choose x maximal with
2D^2 x^4 ≤ n and take a and b in (x, 16x/15]. Put M = ab and L = DM.
Roots modulo a² and b² combine to give a root modulo M, even for a = b.
A root of 8n+1 gives two reflected hexagonal indices j and r below L,
each in a fixed residue class k modulo D. Since n ≤ 2L², failure of a
representation forces H(j) and H(r) to be at least n. In particular
7L < 8j and 7L < 8r. The integer (4L + 1 - 2(j+r))/M then lies in [0,D/2].
Modulo 2D this is (1-4k)/(ab). Additive orthogonality bounds the number
of such pairs by 4D if every pair gives a residue in this first quadrant.
-/

namespace OMA.R_oeis_a373443_R3
open Finset OMA.S_oeis_a373443

/-- Short interval estimate. Only a lower bound for the count of odd
moduli with square roots is needed. Split primes alone suffice on paper. -/
def H1 : Prop :=
  ∀ x u : ℕ, 2^30 ≤ x → u%8 = 1 → u ≤ 1024*x^6 →
    ∃ A : Finset ℕ, 16*x < A.card^2 ∧
      ∀ a ∈ A, Odd a ∧ x < a ∧ 15*a ≤ 16*x ∧ IsSquare (u : ZMod (a^2))

/-- The remaining bounded interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 2147483648 < n → n < 2^183 →
    ∃ p k : ℕ, IsPractical p ∧ n = p+k*(2*k-1)

open ZMod Finset AddChar ComplexConjugate

namespace HexFourier

variable {N : ℕ} [NeZero N]

/-- A phase in the first quadrant projects by at least one onto (1,1). -/
private lemma sector (z : ZMod N) (hz : 4 * z.val ≤ N) :
    1 ≤ (stdAddChar z).re + (stdAddChar z).im := by
  let t := 2 * Real.pi * z.val / N
  have hp : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ Real.pi / 2 := by
    have hx : 4 * (z.val : ℝ) ≤ N := by exact_mod_cast hz
    apply (div_le_iff₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hc := Real.cos_nonneg_of_mem_Icc (x := t)
    ⟨by linarith [Real.pi_pos], hu⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
  have he : stdAddChar z = Complex.exp ((t : ℂ) * Complex.I) := by
    have h := stdAddChar_coe (N := N) (z.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
    rw [h]
    unfold t
    push_cast
    congr 1
    ring
  rw [he, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq t, mul_nonneg hc hs, sq_nonneg (1 - Real.sin t - Real.cos t)]

private lemma orth (a b : ZMod N) :
    (∑ x : ZMod N, stdAddChar (x*a) * conj (stdAddChar (x*b))) =
      if a = b then (N : ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  by_cases e : a = b
  · simp [e, ZMod.card]
  · rw [if_neg e]
    simp_rw [mul_comm _ (a-b)]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (sub_ne_zero.mpr e))

private theorem mass (B : Finset (ZMod N)) :
    ∑ x : ZMod N, Complex.normSq (∑ b ∈ B, stdAddChar (x*b)) = B.card * (N : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← Complex.mul_conj, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  have inner (a : ZMod N) (ha : a ∈ B) :
      ∑ x : ZMod N, ∑ b ∈ B, stdAddChar (x*b) * conj (stdAddChar (x*a)) = N := by
    rw [sum_comm]
    simp [orth, ha]
  rw [sum_congr rfl inner]
  simp
end HexFourier

namespace HexFourier

variable {N : ℕ} [NeZero N]

/-- A complete rectangle of products in one quadrant must be small. -/
theorem rectangle (A B : Finset (ZMod N))
    (h : ∀ x ∈ A, ∀ y ∈ B, 4 * (x*y).val ≤ N) :
    A.card * B.card ≤ 2 * N := by
  by_cases hb : B.card = 0
  · simp [hb]
  have point (x) (hx : x ∈ A) :
      (B.card : ℝ) ^ 2 ≤ 2 * Complex.normSq (∑ b ∈ B, stdAddChar (x*b)) := by
    have le : (B.card : ℝ) ≤ (∑ b ∈ B, stdAddChar (x*b)).re + (∑ b ∈ B, stdAddChar (x*b)).im := by
      rw [Complex.re_sum, Complex.im_sum, ← sum_add_distrib]
      simpa using (sum_le_sum (s := B) (f := fun _ => (1 : ℝ))
        (g := fun y => (stdAddChar (x*y)).re + (stdAddChar (x*y)).im)
        (fun y hy => sector (x*y) (h x hx y hy)))
    rw [Complex.normSq_apply]
    nlinarith [sq_le_sq₀ (by positivity) ((Nat.cast_nonneg B.card).trans le) |>.mpr le,
      sq_nonneg ((∑ b ∈ B, stdAddChar (x*b)).re - (∑ b ∈ B, stdAddChar (x*b)).im)]
  have hh : (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤ 2 * ((B.card : ℝ) * N) := calc
    _ = ∑ _x ∈ A, (B.card : ℝ) ^ 2 := by simp
    _ ≤ ∑ x ∈ A, 2 * Complex.normSq (∑ b ∈ B, stdAddChar (x*b)) := sum_le_sum point
    _ ≤ ∑ x : ZMod N, 2 * Complex.normSq (∑ b ∈ B, stdAddChar (x*b)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => by
        rw [Complex.normSq_eq_norm_sq]; positivity)
    _ = _ := by rw [← Finset.mul_sum, mass]
  have he : (A.card : ℝ) * B.card ≤ 2 * N := by
    have hp : 0 < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    apply le_of_mul_le_mul_right _ hp
    linarith only [hh]
  exact_mod_cast he

end HexFourier

open Finset OMA.S_oeis_a373443
namespace HexLift

lemma hex_congr {m a b : ℕ} (h : a ≡ b [MOD m]) : a*(2*a-1) ≡ b*(2*b-1) [MOD m] := by
  have hp := h.mul (h.mul_left 2)
  have he (x : ℕ) : x*(2*x-1)+x=x*(2*x) := by
    cases x with
    | zero => simp
    | succ x =>
      rw [← Nat.mul_succ]
      congr 1
  apply Nat.ModEq.add_right_cancel h
  rw [he, he]
  exact hp

lemma extend_cover {D t : ℕ} (ht : 0 < t) (hle : t ≤ 2*D)
    (hc : ∀ m : ℕ, m < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m) :
    ∀ m : ℕ, m < 2*(D*t) → ∃ s ⊆ (D*t).divisors, ∑ d ∈ s, d = m := by
  intro m hm
  have hD : 0 < D := by omega
  have hdt : 0 < D*t := Nat.mul_pos hD ht
  obtain ⟨r, hr, er⟩ := hc (m % t) ((Nat.mod_lt _ ht).trans_le hle)
  obtain ⟨s, hs, es⟩ := hc (m / t) ((Nat.div_lt_iff_lt_mul ht).mpr (by rwa [mul_assoc]))
  have hdis : Disjoint r (s.image (fun x => t*x)) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    have hp := Nat.pos_of_mem_divisors (hs hy)
    have hm' := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    rw [er] at hm'
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right t hp)) (hm'.trans_lt (Nat.mod_lt _ ht))
  refine ⟨r ∪ (s.image (fun x => t*x)), ?_, ?_⟩
  · intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hdt.ne'⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Nat.dvd_of_mem_divisors (hr hx)).trans (Nat.dvd_mul_right _ _)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [mul_comm D]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hs hy))
  · rw [Finset.sum_union hdis, er, Finset.sum_image, ← Finset.mul_sum, es]
    · exact Nat.mod_add_div m t
    · exact fun _ _ _ _ he => Nat.mul_left_cancel ht he

lemma binary_cover (e : ℕ) :
    ∀ m : ℕ, m < 2*2^e → ∃ s ⊆ (2^e : ℕ).divisors, ∑ d ∈ s, d = m := by
  induction e with
  | zero =>
    intro m hm
    norm_num at hm
    interval_cases m
    · exact ⟨∅, empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ e ih =>
    rw [pow_succ]
    have h : 0 < (2:ℕ)^e := by positivity
    exact extend_cover (by decide) (by omega) ih

lemma hex_add (k t : ℕ) (ht : 0 < t) :
    (k+t)*(2*(k+t)-1) = k*(2*k-1) + t*(4*k+2*t-1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2*(k+1+t)-1 = 2*k+2*t+1 by omega,
        show 2*(k+1)-1 = 2*k+1 by omega,
        show 4*(k+1)+2*t-1 = 4*k+2*t+3 by omega]
    ring

/-- Choose a residue at a power of two by lifting a single binary digit. -/
lemma hex_root (n e : ℕ) :
    ∃ k : ℕ, k < 2^e ∧ k*(2*k-1) ≡ n [MOD 2^e] := by
  induction e with
  | zero => exact ⟨0, by decide, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ e ih =>
    obtain ⟨k,hk,he⟩ := ih
    let t := 2^e
    have ht : 0 < t := by unfold t; positivity
    rw [pow_succ]
    change k < t at hk
    change k*(2*k-1) ≡ n [MOD t] at he
    have h : ∃ j : ℕ, j < 2 ∧ k*(2*k-1) + t*j ≡ n [MOD t*2] := by
      have hc : k*(2*k-1) + t*((n/t + k*(2*k-1)/t)%2) ≡ n [MOD t*2] := by
        have hbase : k*(2*k-1) + t*(n/t + k*(2*k-1)/t) =
            n + t*2*(k*(2*k-1)/t) := by
          have hmod : k*(2*k-1)%t = n%t := he
          have hx := Nat.mod_add_div (k*(2*k-1)) t
          have hn := Nat.mod_add_div n t
          rw [mul_add, mul_assoc t 2, mul_left_comm t 2, two_mul (t*_)]
          omega
        refine ((Nat.mod_modEq _ 2).mul_left' t |>.add_left _).trans ?_
        rw [hbase]
        simp [Nat.ModEq]
      exact ⟨_, Nat.mod_lt _ (by decide : 0 < 2), hc⟩
    obtain ⟨j,hj,hh⟩ := h
    interval_cases j
    · refine ⟨k, by change k < t*2; omega, ?_⟩
      simpa using hh
    · refine ⟨k+t, by change k+t < t*2; omega, ?_⟩
      rw [hex_add k t ht]
      have ho : 4*k+2*t-1 ≡ 1 [MOD 2] := by
        unfold Nat.ModEq
        omega
      exact ((ho.mul_left' t).add_left _).trans hh

lemma hex_poly (x : ℕ) : x*(2*x-1)+x=2*x^2 := by
  rcases x with _|x
  · rfl
  · have h : 2*x.succ-1=2*x+1 := by omega
    rw [h]
    ring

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

namespace WBox
open Finset OMA.S_oeis_a373443

/-- Reflect across the axis of the hexagonal polynomial. The reflected
root is allowed to equal the original, including for zero discriminant. -/
lemma reflect_pair {n M : ℕ} (mo : Odd M) (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ x y : ℕ, x*(2*x-1) ≡ n [MOD M] ∧ y*(2*y-1) ≡ n [MOD M] ∧
      2*(x+y) ≡ 1 [MOD M] := by
  let _ : NeZero M := ⟨mo.pos.ne'⟩
  obtain ⟨x,hx⟩ := odd_root n M mo sq
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr mo)).isUnit
  obtain ⟨u,hu⟩ := h2
  let y := ((↑u⁻¹ : ZMod M)-x).val
  have sum : 2*((x : ZMod M)+y)=1 := by
    unfold y
    rw [ZMod.natCast_zmod_val,add_sub_cancel,←hu,Units.mul_inv]
  refine ⟨x,y,hx,?_,(ZMod.natCast_eq_natCast_iff _ _ M).mp (by push_cast;exact sum)⟩
  have ex := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly x)
  have ey := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly y)
  push_cast at ex ey
  rw [←Nat.cast_mul,(ZMod.natCast_eq_natCast_iff _ _ M).mpr hx] at ex
  apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
  push_cast
  linear_combination ey - ex + ((y : ZMod M)-x)*sum

end WBox
end HexLift

namespace HexLift

/-- Partition the prime powers of lcm a b using Mathlib's factorizationLCM
lemmas. The Chinese remainder theorem then applies to the squares of the
two coprime factors, whose product is divisible by a*b. -/
theorem merge_roots {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h1 : IsSquare (8*(n : ZMod (a^2))+1)) (h2 : IsSquare (8*(n : ZMod (b^2))+1)) :
    IsSquare (8*(n : ZMod (a*b))+1) := by
  have down {m l : ℕ} (h : m ∣ l) (sq : IsSquare (8*(n : ZMod l)+1)) :
      IsSquare (8*(n : ZMod m)+1) := by
    simpa only [map_add, map_mul, map_ofNat, map_natCast, map_one] using
      sq.map (ZMod.castHom h (ZMod m))
  let u := Nat.factorizationLCMLeft a b
  let v := Nat.factorizationLCMRight a b
  have hu : u ∣ a := Nat.factorizationLCMLeft_dvd_left a b
  have hv : v ∣ b := Nat.factorizationLCMRight_dvd_right a b
  have cop : u.Coprime v := Nat.coprime_factorizationLCMLeft_factorizationLCMRight a b
  have eq : u*v = Nat.lcm a b :=
    Nat.factorizationLCMLeft_mul_factorizationLCMRight ha.ne' hb.ne'
  have div : a*b ∣ u^2*v^2 := by
    rw [← mul_pow, eq, sq]
    exact Nat.mul_dvd_mul (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_right a b)
  obtain ⟨x, hx⟩ := down (pow_dvd_pow_of_dvd hu 2) h1
  obtain ⟨y, hy⟩ := down (pow_dvd_pow_of_dvd hv 2) h2
  have pair : IsSquare (8*(n : ZMod (u^2) × ZMod (v^2))+1) := by
    refine ⟨(x,y), ?_⟩
    exact Prod.ext hx hy
  apply down div
  simpa only [map_add, map_mul, map_ofNat, map_natCast, map_one] using
    pair.map (ZMod.chineseRemainder ((cop.pow_left 2).pow_right 2)).symm

end HexLift

namespace HexLift

open Finset OMA.S_oeis_a373443

lemma upper_index {n j L : ℕ}
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (lp : 0<L) (mu : ∀ m : ℕ, m < 2*L → ∃ s ⊆ L.divisors, ∑ d ∈ s, d = m)
    (low : 49*L^2 ≤ 32*n) (high : n ≤ 2*L^2)
    (eq : j*(2*j-1) ≡ n [MOD L]) : 7*L < 8*j := by
  by_contra! bad
  have pos : 0 < n := by nlinarith only [low, Nat.mul_pos lp lp]
  have hlt : j*(2*j-1) < n := by
    by_cases hj : j = 0
    · simpa [hj] using pos
    linarith only [Nat.pow_le_pow_left bad 2, hex_poly j, low, Nat.pos_of_ne_zero hj]
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' hlt.le).mp eq
  have tp : 0<t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt hlt)
  have small : t ≤ 2*L := by
    apply Nat.le_of_mul_le_mul_left _ lp
    have : L*t ≤ n := by omega
    linarith
  have hc := extend_cover tp small mu
  exact fail ⟨L*t,j,⟨by positivity, fun m hm => hc m (by omega)⟩,by omega⟩

lemma upper_short {D M n k : ℕ} (hd : ∃ j : ℕ, D=2^j)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) (x : ZMod (2*D))
    (hk : k*(2*k-1) ≡ n [MOD D]) (mo : Odd M) (ml : 3≤M)
    (mu : ∀ m : ℕ, m < 2*(D*M) → ∃ s ⊆ (D*M).divisors, ∑ d ∈ s, d = m)
    (low : 49*(D*M)^2 ≤ 32*n) (high : n ≤ 2*(D*M)^2)
    (sq : IsSquare (8*(n : ZMod M)+1)) (inv : (M : ZMod (2*D))*x=1) :
    ∃ u : ℕ, 2*u≤D ∧ (u : ZMod (2*D))=(-(4*(k:ZMod (2*D))-1))*x := by
  obtain ⟨a,b,ha,hb,hs⟩ := WBox.reflect_pair mo sq
  have co : D.Coprime M := by
    obtain ⟨e,rfl⟩ := hd
    exact (Nat.coprime_two_left.mpr mo).pow_left e
  have dpos : 0 < D := by obtain ⟨e, rfl⟩ := hd; positivity
  have lift (z : ℕ) (hz : z*(2*z-1) ≡ n [MOD M]) :
      ∃ j : ℕ, j ≡ k [MOD D] ∧ j ≡ z [MOD M] ∧ j<D*M ∧ 7*(D*M)<8*j := by
    obtain ⟨i,ik,iz⟩ := Nat.chineseRemainder co k z
    have hi := Nat.mod_modEq i (D*M)
    have jk := (hi.of_dvd (dvd_mul_right D M)).trans ik
    have jz := (hi.of_dvd (dvd_mul_left M D)).trans iz
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(hex_congr jk).trans hk,(hex_congr jz).trans hz⟩
    exact ⟨_,jk,jz,Nat.mod_lt _ (Nat.mul_pos dpos mo.pos),upper_index fail (Nat.mul_pos dpos mo.pos) mu low high eq⟩
  obtain ⟨j,jk,jx,lj,uj⟩ := lift a ha
  obtain ⟨r,rk,ry,lr,ur⟩ := lift b hb
  have sum := ((jx.add ry).mul_left 2).trans hs
  have shift : 1 ≡ 4*(D*M)+1 [MOD M] := by
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp only [Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right (dvd_mul_left M D) 4)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : 2*(j+r) ≤ 4*(D*M)+1)).mp (sum.trans shift)
  have eq : M*u+2*(j+r)=4*(D*M)+1 := by omega
  refine ⟨u, ?_, ?_⟩
  · by_contra! h
    have le := Nat.mul_le_mul_left M (show D+1 ≤ 2*u from h)
    linarith only [le,uj,ur,eq,ml]
  · have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((jk.add rk).mul_left' 2)
    have h2 := congrArg (Nat.cast : ℕ → ZMod (2*D)) eq
    have h3 : (2 : ZMod (2*D))*D = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_self (2*D))
    push_cast at h1 h2
    linear_combination x*h2 - x*h1 + 2*M*x*h3 - (u:ZMod (2*D))*inv

end HexLift

open Finset OMA.S_oeis_a373443
namespace HexLift

variable {D : ℕ}

private lemma upper_cop (hd : ∃ j : ℕ, D = 2^j) {a : ℕ} (ha : Odd a) :
    Nat.Coprime a (2*D) := by
  obtain ⟨j, rfl⟩ := hd
  rw [mul_comm, ← pow_succ]
  exact (Nat.coprime_two_right.mpr ha).pow_right _

private lemma upper_invs [NeZero (2*D)] (hd : ∃ j : ℕ, D = 2^j)
    (A : Finset ℕ) (ha : ∀ a ∈ A, Odd a ∧ a ≤ 2*D) :
    Set.InjOn (fun a : ℕ => (a : ZMod (2*D))⁻¹) ↑A := by
  intro x hx y hy eq
  have h1 := (ZMod.isUnit_iff_coprime x _).mpr (upper_cop hd (ha x hx).1)
  have h2 := (ZMod.isUnit_iff_coprime y _).mpr (upper_cop hd (ha y hy).1)
  have ex := ZMod.mul_inv_of_unit _ h1
  change (x : ZMod (2*D))⁻¹ = (y : ZMod (2*D))⁻¹ at eq
  rw [eq] at ex
  have e : (x : ZMod (2*D)) = (y : ZMod (2*D)) := by
    calc
      _ = x * ((y : ZMod (2*D))⁻¹ * y) := by rw [ZMod.inv_mul_of_unit _ h2, mul_one]
      _ = _ := by rw [← mul_assoc, ex, one_mul]
  have lt (a) (h : a ∈ A) : a < 2*D := by
    obtain ⟨⟨k, hk⟩, hl⟩ := ha a h
    omega
  have hv := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt (lt x hx), ZMod.val_natCast_of_lt (lt y hy)] at hv

/-- Uniform obstruction to an exceptional integer. The two sets are independent.
The upper bound on each individual factor suffices, even if their product
is larger than twice the binary scale. -/
theorem upper_rectangular {n : ℕ} (hn : n ∈ S)
    (hd : ∃ j : ℕ, D = 2^j) (A B : Finset ℕ)
    (ha : ∀ a ∈ A, Odd a ∧ 3 ≤ a ∧ a ≤ 2*D)
    (hb : ∀ b ∈ B, Odd b ∧ 3 ≤ b ∧ b ≤ 2*D)
    (hw : ∀ a ∈ A, ∀ b ∈ B, 49*(D*(a*b))^2 ≤ 32*n ∧ n ≤ 2*(D*(a*b))^2)
    (hr : ∀ a ∈ A, ∀ b ∈ B, IsSquare (8*(n : ZMod (a*b))+1)) :
    A.card * B.card ≤ 4*D := by
  obtain ⟨e, he⟩ := hd
  have dp : 0 < D := by rw [he]; positivity
  let _ : NeZero (2*D) := ⟨by omega⟩
  obtain ⟨k, _, hk⟩ := hex_root n e
  rw [← he] at hk
  let C := -(4*(k : ZMod (2*D))-1)
  have hu : IsUnit C := by
    have ho : Odd (4*k+(2*D-1)) := Nat.odd_iff.mpr (by omega)
    have h := (ZMod.isUnit_iff_coprime _ _).mpr (upper_cop ⟨e, he⟩ ho)
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2*D), ZMod.natCast_self, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat] at h
    unfold C
    apply IsUnit.neg
    simpa [sub_eq_add_neg] using h
  let L (a : ℕ) := C * (a : ZMod (2*D))⁻¹
  let R (b : ℕ) := (b : ZMod (2*D))⁻¹
  have hL : Set.InjOn L ↑A :=
    fun x hx y hy hh => upper_invs ⟨e, he⟩ A (fun z hz => ⟨(ha z hz).1,(ha z hz).2.2⟩)
      hx hy (hu.mul_right_injective hh)
  have hR : Set.InjOn R ↑B := upper_invs ⟨e, he⟩ B (fun b h => ⟨(hb b h).1,(hb b h).2.2⟩)
  have sec : ∀ x ∈ A.image L, ∀ y ∈ B.image R, 4*(x*y).val ≤ 2*D := by
    intro x hx y hy
    obtain ⟨a, ax, rfl⟩ := mem_image.mp hx
    obtain ⟨b, by', rfl⟩ := mem_image.mp hy
    obtain ⟨oa, al, au⟩ := ha a ax
    obtain ⟨ob, bl, bu⟩ := hb b by'
    have u : b ≤ 2*(D*a) := bu.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right D (by omega)))
    have cv := extend_cover (by omega : 0 < b) u (extend_cover (by omega : 0 < a) au
      (show ∀ m : ℕ, m < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m from by
        rw [he]; exact binary_cover e))
    rw [mul_assoc D a b] at cv
    have hi : ((a*b : ℕ) : ZMod (2*D)) * ((a : ZMod (2*D))⁻¹ * (b : ZMod (2*D))⁻¹) = 1 := by
      rw [Nat.cast_mul, mul_mul_mul_comm,
        ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (upper_cop ⟨e, he⟩ oa)),
        ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (upper_cop ⟨e, he⟩ ob)), one_mul]
    obtain ⟨u, ult, ue⟩ := upper_short ⟨e, he⟩ hn.2 _ hk (oa.mul ob)
      (by nlinarith : 3 ≤ a*b) cv (hw a ax b by').1 (hw a ax b by').2 (hr a ax b by') hi
    unfold L R C
    rw [mul_assoc, ← ue, ZMod.val_natCast_of_lt (by omega)]
    omega
  have out := HexFourier.rectangle _ _ sec
  rw [card_image_of_injOn hL, card_image_of_injOn hR] at out
  omega

end HexLift

open Finset OMA.S_oeis_a373443
namespace HexLift

/-- An obstruction involving individual square roots only. -/
theorem upper_single {n D : ℕ} (hn : n ∈ S) (hd : ∃ j : ℕ, D = 2^j)
    (A : Finset ℕ) (ha : ∀ a ∈ A, Odd a ∧ 3 ≤ a ∧ a ≤ 2*D)
    (hw : ∀ a ∈ A, 49*(D*(a*a))^2 ≤ 32*n ∧ n ≤ 2*(D*(a*a))^2)
    (hr : ∀ a ∈ A, IsSquare (8*(n : ZMod (a^2))+1)) :
    A.card^2 ≤ 4*D := by
  rw [sq]
  apply upper_rectangular hn hd A A ha ha
  · intro a h b k
    rcases le_total a b with l|l
    · constructor
      · apply le_trans _ (hw b k).1
        gcongr
      · apply le_trans (hw a h).2
        gcongr
    · constructor
      · apply le_trans _ (hw a h).1
        gcongr
      · apply le_trans (hw b k).2
        gcongr
  · intro a h b k
    exact merge_roots (by have := (ha a h).2.1; omega)
      (by have := (ha b k).2.1; omega) (hr a h) (hr b k)

/-- Sufficient criterion for a practical-plus-hexagonal representation. -/
theorem upper_represent {n D : ℕ} (hn : 0 < n) (hd : ∃ j : ℕ, D = 2^j)
    (A : Finset ℕ) (ha : ∀ a ∈ A, Odd a ∧ 3 ≤ a ∧ a ≤ 2*D)
    (hw : ∀ a ∈ A, 49*(D*(a*a))^2 ≤ 32*n ∧ n ≤ 2*(D*(a*a))^2)
    (hr : ∀ a ∈ A, IsSquare (8*(n : ZMod (a^2))+1))
    (hc : 4*D < A.card^2) :
    ∃ p k : ℕ, IsPractical p ∧ n = p+k*(2*k-1) := by
  by_contra h
  exact hc.not_ge (upper_single ⟨hn, h⟩ hd A ha hw hr)

end HexLift

namespace HexLift

/-- Choose a power of two and the endpoint of a short interval of factors. -/
lemma choose_scales {n : ℕ} (hn : 2^183 ≤ n) :
    ∃ D x : ℕ, (∃ j : ℕ, D = 2^j) ∧ 2^30 ≤ x ∧ x ≤ D ∧ D ≤ 4*x ∧
        8*n+1 ≤ 1024*x^6 ∧ 2*D^2*x^4 ≤ n ∧ n < 2*D^2*(x+1)^4 := by
  have existsD : ∃ j : ℕ, n ≤ 2*(2^j)^6 := by
    refine ⟨n, ?_⟩
    have h0 := Nat.lt_two_pow_self (n := n)
    have h1 : 2^n ≤ (2^n : ℕ)^6 := Nat.le_self_pow (by decide) _
    omega
  let j := Nat.find existsD
  let D : ℕ := 2^j
  have hd : n ≤ 2*D^6 := Nat.find_spec existsD
  have hj : 0 < j := by
    by_contra! h
    have eq : D = 1 := by unfold D; rw [show j = 0 by omega, pow_zero]
    rw [eq] at hd
    norm_num at hd hn
    omega
  have low : 2*D^6 < 64*n := by
    have hl : n > 2*(2^(j-1))^6 := lt_of_not_ge (Nat.find_min existsD (show j-1 < j by omega))
    have eq : D = 2^(j-1)*2 := by
      unfold D
      rw [← pow_succ, Nat.sub_add_cancel hj]
    rw [eq]
    linarith
  have dp : 0 < D := by unfold D; positivity
  have existsX : ∃ z : ℕ, n < 2*D^2*z^4 := by
    refine ⟨n+1, ?_⟩
    have h : n+1 ≤ (n+1)^4 := Nat.le_self_pow (by decide) _
    have := Nat.le_mul_of_pos_left ((n+1)^4) (show 0 < 2*D^2 by positivity)
    omega
  have spec := Nat.find_spec existsX
  obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find existsX ≠ 0 from by intro h; simp [h] at spec)
  rw [hx, Nat.succ_eq_add_one] at spec
  have lower : 2*D^2*x^4 ≤ n := le_of_not_gt
    (Nat.find_min existsX (show x < Nat.find existsX by omega))
  have du : D < 3*(x+1) := by
    by_contra! h
    have h1 : (3*(x+1))^4 ≤ D^4 := by gcongr
    have h2 := Nat.mul_le_mul_left (2*D^2) h1
    have h3 : 0 ≤ D^2*(x+1)^4 := Nat.zero_le _
    nlinarith only [h2, low, spec, h3]
  have xu : x ≤ D := by
    by_contra! h
    have h1 : D^4 < x^4 := by gcongr
    have h2 := Nat.mul_lt_mul_of_pos_left h1 (show 0 < 2*D^2 by positivity)
    linarith
  have xl : 2^30 ≤ x := by
    by_contra! h
    have u : x+1 ≤ 2^30 := h
    have dl : D ≤ 2^31 := by
      by_cases h' : j ≤ 31
      · exact Nat.pow_le_pow_right (by decide) h'
      · have : 2^32 ≤ D := Nat.pow_le_pow_right (by decide) (show 32 ≤ j by omega)
        omega
    have h1 : 2*D^2*(x+1)^4 ≤ 2*(2^31)^2*(2^30)^4 := by gcongr
    norm_num at h1 hn
    omega
  refine ⟨D, x, ⟨j,rfl⟩, xl, xu, by omega, ?_, lower, spec⟩
  have h1 : 2*D^2*(x+1)^4 ≤ 2*(3*(x+1))^2*(x+1)^4 := by gcongr
  have h2 : (4*(x+1))^6 ≤ (5*x)^6 := by exact Nat.pow_le_pow_left (by omega) _
  linarith only [spec, h1, h2, show 0 ≤ x^6 from Nat.zero_le _]

end HexLift

namespace HexLift

theorem large (h₁ : H1) {n : ℕ} (hn : 2^183 ≤ n) :
    ∃ p k : ℕ, IsPractical p ∧ n = p+k*(2*k-1) := by
  obtain ⟨D, x, hd, xl, xu, du, bound, lo, hi⟩ := choose_scales hn
  obtain ⟨A, card, good⟩ := h₁ x (8*n+1) xl (by omega) bound
  refine upper_represent (by omega) hd A ?_ ?_ ?_ (by omega)
  · intro a ha
    obtain ⟨oa, la, ua, _⟩ := good a ha
    exact ⟨oa, by omega, by omega⟩
  · intro a ha
    obtain ⟨-, la, ua, -⟩ := good a ha
    constructor
    · have mul := Nat.mul_le_mul_left (D^2) (Nat.pow_le_pow_left ua 4)
      linarith only [lo, mul, show 0 ≤ D^2*x^4 from Nat.zero_le _]
    · have h : x+1 ≤ a := la
      calc
        _ ≤ 2*D^2*(x+1)^4 := hi.le
        _ ≤ 2*D^2*a^4 := by gcongr
        _ = 2*(D*(a*a))^2 := by ring
  · intro a ha
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (good a ha).2.2.2

theorem finite (h₁ : H1) : S.Finite := by
  refine (Set.finite_lt_nat (2^183)).subset ?_
  intro n hn
  exact lt_of_not_ge fun h => hn.2 (large h₁ h)

end HexLift

/-!
Finite certificate for Somu and Tran's practical plus hexagonal problem (OEIS A373443).
This uses the binary divisor cover and lifting lemmas in @MonMothma1ABY's R2,
including the multiplier argument credited there to Ali Romman.
-/

namespace GPCert
open HexLift OMA.S_oeis_a373443

set_option maxHeartbeats 4000000 in
theorem small (n : ℕ) (l : 1332329 < n) (r : n ≤ 2147483648) :
    ∃ a j : ℕ, IsPractical a ∧ n = a + j*(2*j-1) := by
  /- A bit at position t certifies that D*t is practical. For a binary D, extend
  by b up to 2D, or by 2 and then b/2 up to 4D. Extend once more by any positive
  c up to 2Db. For each b, a geometric sum sets the bits b, 2b, ..., f*b. -/
  let masks (D u q : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun j M =>
      let b := if j < 2*D then j+1 else 2*(j+1-D)
      let f := min (2*D*b) (u/b)
      M ||| ((((1 <<< (b*f))-1) / ((1 <<< b)-1)) <<< b)) q

  /- For n=H(k)+D*v, choosing the index k+iD subtracts exactly
  i*(4k+2iD-1) from v. Check a whole interval of v with shifted copies
  of the same geometric mask. The upper endpoint rounds outwards. -/
  let one (D lo u q k len : Nat) : Bool :=
    let M := masks D u q
    let a := k*(2*k-1)/D
    let st := (lo + D - 1 - k*(2*k-1))/D
    let en := u+1-a
    let U := Nat.rec (motive := fun _ => Nat) 0 (fun i m =>
        m ||| (M <<< (i*(4*k+2*i*D-1)))) len
    let R := ((1 <<< en) - (1 <<< st))
    U &&& R == R

  /- Run the check on successive values of k, allowing independent blocks. -/
  let covering (D lo u q k₀ count len : Nat) : Bool :=
    Nat.rec (motive := fun _ => Bool) true (fun j ok =>
       ok && one D lo u q (j+k₀) len) count

  have geom_aux (b : ℕ) (hb : 0 < b) (f : ℕ) :
      ∃ w : ℕ, (2^b-1)*w+1 = 2^(b*f) ∧
        ∀ t : ℕ, w.testBit t = true → ∃ i < f, t = b*i := by
    have hpow : (1:ℕ) < 2^b := one_lt_pow₀ (by decide) hb.ne'
    induction f with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ f ih =>
      obtain ⟨w, hw, bits⟩ := ih
      refine ⟨2^b*w+1, ?_, ?_⟩
      · rw [Nat.mul_succ, Nat.mul_succ b f, pow_add, ← hw]
        have H := Nat.sub_add_cancel (show (1:ℕ) ≤ 2^b by omega)
        calc
          _ = ((2^b-1)*w)*(2^b) + ((2^b-1)+1) := by ring
          _ = _ := by rw [H]; ring
      · intro t h
        rw [Nat.testBit_two_pow_mul_add w hpow] at h
        split at h
        · exact ⟨0, Nat.zero_lt_succ _, by simpa using Nat.testBit_one_eq_true_iff_self_eq_zero.mp h⟩
        · obtain ⟨i, hi, he⟩ := bits (t-b) h
          exact ⟨i+1, by omega, by rw [Nat.mul_succ]; omega⟩

  have geom {b f t : ℕ} (hb : 0 < b)
      (h : ((((1 <<< (b*f))-1) / ((1 <<< b)-1)) <<< b).testBit t = true) :
      ∃ c : ℕ, 0 < c ∧ c ≤ f ∧ t = b*c := by
    obtain ⟨w, hw, bits⟩ := geom_aux b hb f
    have hpow : (1:ℕ) < 2^b := one_lt_pow₀ (by decide) hb.ne'
    have hm : (2^(b*f)-1 : ℕ) = (2^b-1)*w := by omega
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft, hm, Nat.mul_div_cancel_left _ (by omega),
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨i, hi, he⟩ := bits _ h.2
    exact ⟨i+1, by omega, by omega, by rw [Nat.mul_succ]; omega⟩

  have mask_ok {D u q t : ℕ} (hd : ∃ e : ℕ, D = 2^e)
      (hq : q ≤ 5*D) (h : (masks D u q).testBit t = true) : IsPractical (D*t) := by
    induction q with
    | zero => simp [masks] at h
    | succ j ih =>
      unfold masks at h
      dsimp only at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih (by omega) h
      · let b := if j < 2*D then j+1 else 2*(j+1-D)
        have bp : 0 < b := by unfold b; split <;> omega
        obtain ⟨c, hc, he, te⟩ := geom bp h
        have hc' : c ≤ 2*(D*b) := by
          rw [← mul_assoc]
          exact le_trans he (min_le_left _ _)
        rw [te, ← mul_assoc]
        have cover : ∀ m : ℕ, m < 2*(D*b) →
            ∃ s ⊆ (D*b).divisors, ∑ d ∈ s, d = m := by
          obtain ⟨e,rfl⟩ := hd
          unfold b
          split
          · exact extend_cover (Nat.succ_pos j) (by omega) (binary_cover e)
          · rw [← mul_assoc (2^e) 2 (j+1-2^e)]
            refine extend_cover (by omega) ?_ (extend_cover (show 0 < (2:ℕ) by decide) ?_ (binary_cover e))
            · omega
            · have : 0 < (2:ℕ)^e := by positivity
              omega
        have hp := extend_cover hc hc' cover
        have dp : 0 < D := by obtain ⟨e,rfl⟩ := hd; positivity
        exact ⟨by positivity, fun m hm => hp m (hm.trans_le (Nat.le_mul_of_pos_left _ (by decide)))⟩

  have union_bit {M : ℕ} {s : ℕ → ℕ} {l i : ℕ}
      (h : (Nat.rec (motive := fun _ => ℕ) 0
        (fun j v => v ||| (M <<< s j)) l).testBit i = true) :
      ∃ j, s j ≤ i ∧ M.testBit (i-s j) = true := by
    induction l with
    | zero => simp at h
    | succ l ih =>
      dsimp only at h
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h
      exact h.elim ih (fun hl => ⟨l, hl⟩)

  have run_ok (P : ℕ → Bool) (n : ℕ)
      (h : Nat.rec (motive := fun _ => Bool) true (fun j b => b && P j) n = true) :
      ∀ j < n, P j = true := by
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only at h
      rw [Bool.and_eq_true] at h
      intro j hj
      rcases eq_or_lt_of_le (show j ≤ n by omega) with rfl | l
      · exact h.2
      · exact ih h.1 _ l

  have range_bit {lo hi i : ℕ} (hl : lo ≤ i) (hh : i < hi) :
      ((1 <<< hi) - (1 <<< lo) : ℕ).testBit i = true := by
    have hi' : (2:ℕ)^lo ≤ 2^i := Nat.pow_le_pow_right (by decide) hl
    have hh' : (2:ℕ)^i ≤ 2^hi := Nat.pow_le_pow_right (by decide) hh.le
    have pos : (0:ℕ) < 2^lo := by positivity
    have lt : (2:ℕ)^lo-1 < 2^i := by omega
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
    have := Nat.testBit_two_pow_sub_succ (lt.trans_le hh') i
    rw [Nat.sub_add_cancel (by omega : (1:ℕ) ≤ 2^lo), Nat.testBit_lt_two_pow lt] at this
    simpa [hh] using this

  have valid {D lo u q len : ℕ}
      (hd : ∃ e : ℕ, D = 2^e) (hq : q ≤ 5*D) (hl : 2*D*D ≤ lo)
      (cert : ∀ k < D, one D lo u q k len = true)
      (n : ℕ) (l : lo ≤ n) (r : n ≤ u*D) :
      ∃ a j : ℕ, IsPractical a ∧ n = a + j*(2*j-1) := by
    have dp : 0 < D := by obtain ⟨e,rfl⟩ := hd; positivity
    obtain ⟨k, hk, congr⟩ : ∃ k < D, k*(2*k-1) ≡ n [MOD D] := by
      obtain ⟨e,rfl⟩ := hd
      exact hex_root n e
    let a := k*(2*k-1)/D
    have ha : a ≤ 2*D := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul (show k ≤ D by omega) (show 2*k-1 ≤ 2*D by omega)

    have l' := (Nat.le_div_iff_mul_le dp).mpr (hl.trans l)
    have u' : n/D ≤ u := Nat.div_le_of_le_mul (by rwa [mul_comm])
    let v := n/D-a
    have nv : n = k*(2*k-1)+D*v := by
      change k*(2*k-1)%D = n%D at congr
      have hm := Nat.mod_add_div (k*(2*k-1)) D
      rw [congr] at hm
      have : D*(n/D) = D*a + D*v := by rw [← mul_add, Nat.add_sub_of_le (ha.trans l')]
      have h := Nat.mod_add_div n D
      rw [this] at h
      unfold a at h
      omega
    have low : (lo + D - 1 - k*(2*k-1))/D ≤ v := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul dp).mpr
      rw [Nat.succ_mul v D, mul_comm v D]
      omega
    have br := range_bit low
      (show v < u+1-a by unfold v; omega)
    have cov := cert k hk
    simp only [one, beq_iff_eq] at cov
    have eq := congrArg (fun y : ℕ => y.testBit v) cov
    rw [Nat.testBit_and] at eq
    rw [br, Bool.and_true] at eq
    obtain ⟨i, hi, bit⟩ := union_bit
      (s := fun i => i*(4*k+2*i*D-1)) eq
    have prac := mask_ok hd hq bit
    refine ⟨_, k+i*D, prac, ?_⟩
    by_cases it : i = 0
    · simpa [it,add_comm] using nv
    · rw [hex_add k (i*D) (by positivity), nv]
      have vv := congrArg (fun y : ℕ => D*y) (Nat.sub_add_cancel hi)
      rw [mul_add] at vv
      rw [← vv]
      rw [← mul_assoc 2 i D]
      ring

  /- Check each strip of t consecutive indices separately to limit peak allocation. -/
  have tiles {D lo u q len t : ℕ} (tp : 0<t) (dt : t ∣ D)
      (h : ∀ i < D/t, covering D lo u q (i*t) t len = true) :
      ∀ k < D, one D lo u q k len = true := by
    intro k hk
    have hi : k/t < D/t := by
      rw [Nat.div_lt_iff_lt_mul tp, Nat.div_mul_cancel dt]
      exact hk
    have step := run_ok (fun j => one D lo u q (j+(k/t)*t) len)
      t (h (k/t) hi) (k%t) (Nat.mod_lt _ tp)
    rwa [mul_comm (k/t) t, Nat.mod_add_div] at step

  have verified {D lo u q len : ℕ} (h : covering D lo u q 0 D len = true) :
      ∀ k < D, one D lo u q k len = true := by
    exact run_ok (fun j => one D lo u q (j+0) len) D h
  by_cases h : n ≤ 8388608
  · exact valid (D := 32) (lo := 1332330) (u := 262144) (q := 160) (len := 54)
      ⟨5,rfl⟩ (by decide) (by decide)
      (verified (D := 32) (lo := 1332330) (u := 262144) (q := 160) (len := 54)
        (by dsimp only [covering, one, masks]; decide +kernel)) n l h
  by_cases g : n ≤ 33554432
  · exact valid (D := 64) (lo := 8388608) (u := 524288) (q := 128) (len := 38)
      ⟨6,rfl⟩ (by decide) (by decide)
      (verified (D := 64) (lo := 8388608) (u := 524288) (q := 128) (len := 38)
        (by dsimp only [covering, one, masks]; decide +kernel)) n (by omega) g
  by_cases h₃ : n ≤ 134217728
  · exact valid (D := 256) (lo := 33554432) (u := 524288) (q := 512) (len := 19)
      ⟨8,rfl⟩ (by decide) (by decide)
      (verified (D := 256) (lo := 33554432) (u := 524288) (q := 512) (len := 19)
        (by dsimp only [covering, one, masks]; decide +kernel)) n (by omega) h₃

  by_cases h₄ : n ≤ 536870912
  · refine valid (D := 256) (lo := 134217728) (u := 2097152) (q := 512) (len := 31)
        ⟨8,rfl⟩ (by decide) (by decide)
        (tiles (D := 256) (lo := 134217728) (u := 2097152) (q := 512) (len := 31)
          (t := 32) (by decide) (by decide) ?_) n (by omega) h₄
    intro i hi
    change i < 8 at hi
    interval_cases i <;> dsimp only [covering, one, masks] <;> decide +kernel
  refine valid (D := 1024) (lo := 536870912) (u := 2097152) (q := 512) (len := 22)
      ⟨10,rfl⟩ (by decide) (by decide)
      (tiles (D := 1024) (lo := 536870912) (u := 2097152) (q := 512) (len := 22)
        (t := 32) (by decide) (by decide) ?_) n (by omega) r
  intro i hi
  change i < 32 at hi
  interval_cases i <;> dsimp only [covering, one, masks] <;> decide +kernel

end GPCert

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f83680965bc414ea52fa780727be5b1e9997d06/proofs/oeis-a373443.R1.H1.lean (via LTS Wiki)
-- Credit: @Blueteeth0711 (PR #131393), following @ehsanmok (PR #87301).
lemma last_exception : 1332329 ∈ S := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, ⟨-, hp⟩, hn⟩
  have hk : k < 817 := by
    by_contra h
    have := Nat.mul_le_mul (not_lt.1 h) (by omega : 1633 ≤ 2 * k - 1)
    omega
  have c : ∀ k < 817, let x := 1332329 - k * (2 * k - 1); let m := (x ^^^ (x - 1)) + 1
      m < x ∧ ∑ d ∈ (range (m + 1)).filter (· ∣ x), d < m := by decide +kernel
  obtain ⟨hm, hs⟩ := c k hk
  rw [show 1332329 - k * (2 * k - 1) = p by omega] at hm hs
  generalize (p ^^^ (p - 1)) + 1 = m at hm hs
  obtain ⟨s, hsub, rfl⟩ := hp _ hm
  have h : s ⊆ (range (∑ d ∈ s, d + 1)).filter (· ∣ p) := fun d hd => by
    have := single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hd
    simp only [mem_filter, mem_range]
    exact ⟨by omega, Nat.dvd_of_mem_divisors (hsub hd)⟩
  have := sum_le_sum_of_subset (f := fun d => d) h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373443.main := by
  intro h₁ h₂
  refine ⟨HexLift.finite h₁, last_exception, ?_⟩
  intro n hn
  by_contra! h
  apply hn.2
  by_cases low : n ≤ 2147483648
  · exact GPCert.small n h low
  by_cases high : 2^183 ≤ n
  · exact HexLift.large h₁ high
  exact h₂ n (by omega) (by omega)

end OMA.R_oeis_a373443_R3
