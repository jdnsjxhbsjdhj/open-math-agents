import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Source: https://oeis.org/A115257 (Zhi-Wei Sun, Formal Conjectures 115257).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/267462
-- Quadratic range and mod-two idea from @neurofoo, R1.H2.R1.H1.R1,
-- citing team note 571866. Reciprocal lifting adapted from @Alewawa,
-- R1.H1.R1, using @LDJAI's R1 lemmas. Linear splitting follows @neurofoo's
-- root_multiset. The radius argument also appears in my R1.H1.R1.H3.R1.H1 proof.

/-!
A monic reciprocal quadratic divisor has both roots of modulus < 16.
Its reverse 1+aX+bX² has even coefficients a,b with |a|<32, |b|<256.
Modulo 2^34 the reciprocal power series of 1+aX+bX² is simply the
34-term geometric sum in −aX−bX². Multiply it once by the longest
truncation of the Catalan-weighted series. A quadratic divisor at
index n forces coefficients n−1 and n of this product both to vanish.

Pack the coefficients in base 2^84, enough to multiply polynomials
of length ≤ 19456 without carries. Test consecutive coefficients for
simultaneous zero by adding their representatives before reduction.
-/
namespace CatalanQuadratic

private def N : ℕ := 19456
private abbrev M : ℕ := 17179869184
private def H : ℕ := 34359738368
private def B : ℕ := 19342813113834066795298816
private def unit (n : ℕ) := 1 <<< (84*n)
private def ones (n : ℕ) := (unit n - 1) / (B-1)
private def mask (n : ℕ) := (M-1) * ones n

private def segments : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, i, c => ((c*c/(i+1)) % M, 2*(2*i+1)*c/(i+1))
  | d+1, i, c =>
    let x := segments d i c
    let y := segments d (i+(1 <<< d)) x.2
    (x.1 + (y.1 <<< (84*(1 <<< d))), y.2)
private def raw : ℕ :=
  let x := segments 14 0 1
  let y := segments 11 16384 x.2
  let z := segments 10 18432 y.2
  x.1 + (y.1 <<< (84*16384)) + (z.1 <<< (84*18432))
private def winv (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + ((u*winv u k) &&& mask 68)
private def verify (v i j : ℕ) : Bool :=
  let u := B*((M+30-2*i)%M) + (B*B)*((M+254-2*j)%M)
  let s := (winv u 34 * v) &&& mask N
  let q := s + ((B*s) &&& mask N)
  let z := H*ones N
  ((q+(H-1)*ones N) &&& z) / unit 4 == z / unit 4

private def block (v i : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => verify v i j && block v i j

open Finset Polynomial

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem unit_eq (n : ℕ) : unit n = B^n := by
  rw [unit,Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem bp : 1 < B := by decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem pos (n : ℕ) : 0 < B^n := pow_pos (lt_trans zero_lt_one bp) _

private def pack (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, B^i * f i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem pack_succ (n : ℕ) (f : ℕ → ℕ) :
    pack (n+1) f = pack n f + B^n * f n := sum_range_succ ..

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) :
    pack n f < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ,pow_succ]
    have l := ih (fun i hi => h i (by omega))
    have e := Nat.mul_le_mul_left (B^n) (show f n+1 ≤ B from h n (by omega))
    rw [Nat.mul_add,mul_one] at e
    omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem pack_and (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < B) (hg : ∀ i < n, g i < B) :
    (pack n f &&& pack n g) = pack n (fun i => f i &&& g i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have f0 : ∀ i < n, f i < B := fun i hi => hf i (by omega)
    have g0 : ∀ i < n, g i < B := fun i hi => hg i (by omega)
    have pow : B^n = 2^(84*n) := (unit_eq n).symm.trans (by rw [unit,Nat.shiftLeft_eq,one_mul])
    rw [pack_succ,pack_succ,pack_succ,←ih f0 g0]
    rw [←Nat.mod_add_div ((pack n f + B^n*f n) &&& (pack n g + B^n*g n)) (B^n)]
    have md (u v : ℕ) : (u &&& v) % B^n = (u % B^n &&& v % B^n) := by
      rw [pow,Nat.and_mod_two_pow]
    have dv (u v : ℕ) : (u &&& v) / B^n = (u / B^n &&& v / B^n) := by
      rw [pow,Nat.and_div_two_pow]
    rw [md,dv,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (pack_lt f0),Nat.mod_eq_of_lt (pack_lt g0),
        Nat.add_mul_div_left _ _ (pos n),Nat.add_mul_div_left _ _ (pos n),
        Nat.div_eq_of_lt (pack_lt f0),Nat.div_eq_of_lt (pack_lt g0),zero_add,zero_add]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem one_pack (N : ℕ) : ones N = pack N (fun _ => 1) := by
  have h (n : ℕ) : B^n = (B-1)*pack n (fun _ => 1) + 1 := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack_succ,mul_one,pow_succ,Nat.mul_add,add_right_comm,←ih]
      rw [show B - 1 = 19342813113834066795298815 by rfl,show B = 19342813113834066795298816 by rfl]
      ring
  rw [ones,unit_eq,h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by exact Nat.sub_pos_of_lt bp)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem scale (n a : ℕ) (f : ℕ → ℕ) :
    a * pack n f = pack n (fun i => a * f i) := by
  unfold pack
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem plus (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  simp only [pack,mul_add,sum_add_distrib]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem top_digit (x : ℕ) (hx : x ≤ H) :
    ((x + (H-1)) &&& H) = H*(if x = 0 then 0 else 1) := by
  have hh : H = 2^35 := rfl
  rw [hh,Nat.and_two_pow]
  by_cases h : x = 0
  · rw [if_pos h,Nat.testBit_lt_two_pow (by omega)]
    rfl
  · rw [hh] at hx
    rw [if_neg h,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by norm_num;omega)]
    rfl

private abbrev R := ZMod M

private def dig (P : R[X]) (i : ℕ) : ℕ := (P.coeff i).val
private def enc (n : ℕ) (P : R[X]) := pack n (dig P)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem small (P : R[X]) (i : ℕ) : dig P i < M := ZMod.val_lt _
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem mlt : M < B := by decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem hlt : H < B := by decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem pack_congr (n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack n f = pack n g := sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem read_digit {n i : ℕ} (hi : i < n) (f : ℕ → ℕ) (hf : ∀ j < n, f j < B) :
    pack n f / B^i % B = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h0 := pack_lt (n := n) (f := f) (fun j hj => hf j (by omega))
    rw [pack_succ]
    by_cases h : i = n
    · subst i
      rw [Nat.add_mul_div_left _ _ (pos n), Nat.div_eq_of_lt h0, zero_add, Nat.mod_eq_of_lt (hf _ hi)]
    · obtain ⟨k,hk⟩ : ∃ k, n = i+(k+1) := ⟨n-i-1, by omega⟩
      specialize ih (by omega) (fun j hj => hf j (by omega))
      rw [show B^n = B^i*(B*B^k) by rw [hk,pow_add,pow_succ'], mul_assoc, mul_assoc,
        Nat.add_mul_div_left _ _ (pos i), Nat.add_mul_mod_self_left, ih]

private def convolution (n : ℕ) (P Q : R[X]) (k : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if k = i+j then dig P i * dig Q j else 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem conv_eq (n : ℕ) (P Q : R[X]) {k : ℕ} (hk : k < n) :
    convolution n P Q k = ∑ i ∈ range (k+1), dig P i * dig Q (k-i) := by
  unfold convolution
  rw [← sum_subset (s₁ := range (k+1)) (s₂ := range n) (range_mono hk) (f :=
    fun i => ∑ j ∈ range n, if k = i+j then dig P i * dig Q j else 0) (by
      intro i _ hi
      rw [mem_range] at hi
      apply sum_eq_zero
      intro j _
      rw [if_neg (by omega)])]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega)), if_pos (by omega)]
  intro j _ hj
  rw [if_neg (by omega)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem conv_lt {n : ℕ} (hn : n ≤ N) (P Q : R[X]) {k : ℕ} (hk : k < n) :
    convolution n P Q k < B := by
  rw [conv_eq n P Q hk]
  have b := sum_le_card_nsmul (range (k+1)) (fun i => dig P i * dig Q (k-i)) (M*M)
    (fun i _ => Nat.mul_le_mul (small P i).le (small Q _).le)
  rw [card_range, smul_eq_mul] at b
  exact (b.trans (Nat.mul_le_mul_right _ (show k+1 ≤ N by omega))).trans_lt (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem conv_val (n : ℕ) (P Q : R[X]) {k : ℕ} (hk : k < n) :
    (convolution n P Q k &&& (M-1)) = dig (P*Q) k := by
  have eq : (↑(convolution n P Q k) : R) = (P*Q).coeff k := by
    rw [conv_eq n P Q hk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [dig]
  apply (Nat.and_two_pow_sub_one_eq_mod _ 34).trans
  exact (ZMod.val_natCast M _).symm.trans (congrArg ZMod.val eq)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem conv_pack (n : ℕ) (P Q : R[X]) :
    enc n P * enc n Q ≡ pack n (convolution n P Q) [MOD B^n] := by
  unfold enc pack convolution
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply Nat.ModEq.sum
  intro i _
  conv_rhs => rw [sum_comm]
  apply Nat.ModEq.sum
  intro j _
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range]
  rw [mul_mul_mul_comm, ←pow_add]
  split
  · exact Nat.ModEq.refl _
  · rename_i h
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow B (by omega)) _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem enc_mul {n : ℕ} (hn : n ≤ N) (P Q : R[X]) :
    (enc n P * enc n Q &&& mask n) = enc n (P*Q) := by
  have hc {k : ℕ} (hk : k < n) := conv_lt hn P Q hk
  have hm : mask n = pack n (fun _ => M-1) := by simp [mask, one_pack, scale]
  have hm' : ∀ _i < n, M-1 < B := fun _ _ => by have := mlt;omega
  have l : mask n < B^n := hm ▸ pack_lt hm'
  have h : (enc n P * enc n Q &&& mask n) < B^n := Nat.and_le_right.trans_lt l
  have hmod (a b : ℕ) : (a &&& b) % B^n = (a % B^n &&& b % B^n) := by
    rw [show B = 2^84 by rfl, ← pow_mul, Nat.and_mod_two_pow]
  have he : (enc n P * enc n Q) % B^n = pack n (convolution n P Q) :=
    Eq.trans (conv_pack n P Q) (Nat.mod_eq_of_lt (pack_lt (fun _ hi => hc hi)))
  rw [← Nat.mod_eq_of_lt h,hmod,he,Nat.mod_eq_of_lt l,hm,
    pack_and n _ _ (fun _ hi => hc hi) hm']
  exact pack_congr n (fun _ hi => conv_val n P Q hi)
noncomputable section
local instance : Fact (1 < M) := ⟨by decide⟩


set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem enc_length (n m : ℕ) (P : R[X]) (hn : P.natDegree < n) (hm : n ≤ m) :
    enc n P = enc m P := by
  apply sum_subset (range_mono hm)
  intro x _ hx
  rw [mem_range] at hx
  simp [dig, coeff_eq_zero_of_natDegree_lt (p := P) (n := x) (by omega)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem enc_X : enc N X = B := by
  rw [← enc_length 2 N X (by rw [natDegree_X];decide) (by decide)]
  simp [enc, pack, sum_range_succ, dig, show (1:R).val = 1 by decide]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem enc_add_one {n : ℕ} (hn : 0 < n) {P : R[X]} (h : P.coeff 0 = 0) :
    enc n (1+P) = 1 + enc n P := by
  have hd (i : ℕ) : dig (1 + P) i = (if i = 0 then 1 else 0) + dig P i := by
    by_cases hi : i = 0
    · simp [dig, hi, h, show (1:R).val = 1 by decide]
    · simp [dig, coeff_one, hi]
  simp only [enc, pack, hd, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_range, hn, ite_true, pow_zero]

private def series (U : R[X]) : ℕ → R[X]
  | 0 => 0
  | k+1 => 1 + U*series U k

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem winv_enc {U : R[X]} (hu : U.coeff 0 = 0) (k : ℕ) :
    winv (enc 68 U) k = enc 68 (series U k) := by
  induction k with
  | zero => simp [winv,enc,series,pack,dig]
  | succ k ih =>
    rw [winv, ih, enc_mul (by decide), series, enc_add_one (by decide) (by simp [hu])]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem deg_series {U : R[X]} (hu : U.natDegree ≤ 2) (k : ℕ) :
    (series U (k+1)).natDegree ≤ 2*k := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    rw [series]
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_mul_le).trans (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem series_inv (V : R[X]) :
    (1 - 2*V)*series (2*V) 34 = 1 := by
  have ht (k : ℕ) : (1-2*V)*series (2*V) k = 1 - (2*V)^k := by
    induction k with
    | zero => simp [series]
    | succ k ih =>
      rw [series,pow_succ]
      linear_combination 2*V*ih
  have h : (2:R[X])^34 = 0 := by
    have h2 : (2:R)^34 = 0 := by
      exact_mod_cast (show ((2^34:ℕ):R) = 0 from ZMod.natCast_self M)
    simpa [map_ofNat] using congrArg (Polynomial.C : R →+* R[X]) h2
  rw [ht,mul_pow,h,zero_mul,sub_zero]

private def half (i j : ℕ) : R[X] :=
  C (15 - (i:R))*X + C (127 - (j:R))*X^2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem two_half (i j : ℕ) : 2*half i j =
    C (30 - 2*(i:R))*X + C (254 - 2*(j:R))*X^2 := by
  unfold half
  simp only [map_sub, map_mul, map_ofNat]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem two_deg (i j : ℕ) : (2*half i j).natDegree ≤ 2 := by
  rw [two_half]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_mul_le.trans
    rw [natDegree_C,natDegree_X];decide
  · exact natDegree_C_mul_X_pow_le ..

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem two_zero (i j : ℕ) : (2*half i j).coeff 0 = 0 := by
  rw [two_half]
  simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem enc_two {i j : ℕ} (hi : i < 31) (hj : j < 255) :
    enc 68 (2*half i j) =
      B*((M+30-2*i)%M) + (B*B)*((M+254-2*j)%M) := by
  have hi' : 2*i ≤ M+30 := by unfold M;omega
  have hj' : 2*j ≤ M+254 := by unfold M;omega
  have hei : (30 - 2*(i:R)).val = (M+30-2*i)%M := by
    
    rw [← ZMod.val_natCast, Nat.cast_sub hi', Nat.cast_add, ZMod.natCast_self]
    simp
  have hej : (254 - 2*(j:R)).val = (M+254-2*j)%M := by
    
    rw [← ZMod.val_natCast, Nat.cast_sub hj', Nat.cast_add, ZMod.natCast_self]
    simp
  rw [← enc_length 3 68 _ (Nat.lt_succ_of_le (two_deg i j)) (by decide), two_half]
  simp only [enc, pack, sum_range_succ, dig, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X]
  simp [hei, hej, pow_two]

private def c (i : ℕ) := (Nat.centralBinom i)^2 / (i+1)
private def table (i : ℕ) := c i % M

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem pack_append (n m : ℕ) (f : ℕ → ℕ) :
    pack (n+m) f = pack n f + pack m (fun j => f (n+j))*B^n := by
  unfold pack
  rw [sum_range_add,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem segment_eq (d i : ℕ) :
    segments d i (Nat.centralBinom i) =
      (pack (2^d) (fun k => table (i+k)), Nat.centralBinom (i+2^d)) := by
  induction d generalizing i with
  | zero =>
    simp [segments, table, c, pack, ← Nat.succ_mul_centralBinom_succ, pow_two]
  | succ d ih =>
    rw [segments]
    simp only [Nat.shiftLeft_eq,one_mul,ih,pow_mul,show (2:ℕ)^84 = B by rfl]
    rw [pow_succ, mul_two,pack_append]
    simp [add_assoc]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem raw_eq : raw = pack N table := by
  have x : segments 14 0 1 = (pack 16384 table, Nat.centralBinom 16384) := by
    simpa only [show Nat.centralBinom 0 = 1 by decide, zero_add,
      show (2:ℕ)^14 = 16384 by rfl] using segment_eq 14 0
  have y := segment_eq 11 16384
  have z := segment_eq 10 18432
  rw [show (2:ℕ)^11 = 2048 by rfl, show (16384:ℕ)+2048 = 18432 by rfl] at y
  rw [show (2:ℕ)^10 = 1024 by rfl] at z
  unfold raw
  simp only [x,y,z,Nat.shiftLeft_eq,pow_mul, show (2:ℕ)^84 = B by rfl]
  rw [show N = 18432+1024 by rfl, pack_append,
      show (18432:ℕ) = 16384+2048 by rfl, pack_append]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem pass {v i j : ℕ} (hi : i < 31) (hj : j < 255) (hv : verify v i j = true)
    (P : R[X]) (hp : v = enc N P) {n : ℕ} (hn : n < N) (hl : 4 ≤ n) :
    let T := series (2 * half i j) 34 * P
    T.coeff n ≠ 0 ∨ (X*T).coeff n ≠ 0 := by
  let T := series (2 * half i j) 34 * P
  let f (k : ℕ) := dig T k + dig (X*T) k + (H-1)
  have hf (k : ℕ) (_hk : k < N) : f k < B := by
    have h1 := small T k
    have h2 := small (X*T) k
    unfold f H B
    unfold M at *
    omega
  have hh (k : ℕ) (_hk : k < N) : H < B := hlt
  have he : (pack N f &&& pack N (fun _ => H)) / B^4 = pack N (fun _ => H) / B^4 := by
    have hs : enc 68 (series (2*half i j) 34) = enc N (series (2*half i j) 34) :=
      enc_length _ _ _ (lt_of_le_of_lt (deg_series (two_deg i j) 33) (by decide)) (by decide)
    unfold verify at hv
    dsimp only at hv
    rw [beq_iff_eq, ← enc_two hi hj, winv_enc (two_zero i j), hs, hp,
      enc_mul le_rfl, ← enc_X, enc_mul le_rfl, unit_eq, one_pack, scale, scale] at hv
    simp only [mul_one, enc, plus] at hv
    exact hv
  rw [pack_and _ _ _ hf hh] at he
  have hd := congrArg (fun w => w / B^(n-4) % B) he
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ←pow_add, Nat.add_sub_of_le hl,
      read_digit hn _ (fun k hk => Nat.and_le_right.trans_lt hlt),
      read_digit hn _ hh] at hd
  change T.coeff n ≠ 0 ∨ (X*T).coeff n ≠ 0
  by_contra! h
  have hn0 : f n = 0 + (H-1) := by simp [f, dig, h.1, h.2]
  rw [hn0, top_digit 0 (Nat.zero_le H)] at hd
  revert hd
  decide

open OeisA115257 OMA.R_OeisA115257_conjecture_R1

private def D (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (n+1), C (c i : ℤ)*X^i

private def F (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (n+1), C (c (n-i) : ℤ)*X^i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma cpos (k : ℕ) : 0 < c k := A115257Power.aN_pos true k

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma c_eq (k : ℕ) : c k * (k+1) = Nat.centralBinom k ^ 2 :=
  Nat.div_mul_cancel (A115257Power.div_dvd_sq _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma c_zero : c 0 = 1 := by decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem dcoeff (n i : ℕ) :
    (D n).coeff i = if i ≤ n then (c i : ℤ) else 0 := by
  rw [D,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma fdeg (n : ℕ) : (F n).natDegree = n :=
  A115257Lift.natDegree_revInt (fun k => (c k : ℤ)) n (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem reverse_f (n : ℕ) : (F n).reverse = D n := by
  ext i
  rw [coeff_reverse, fdeg, dcoeff]
  by_cases hi : i ≤ n
  · rw [revAt_le hi, if_pos hi]
    rw [F, A115257Lift.coeff_revInt (fun k => (c k : ℤ)), if_pos (by omega),
      Nat.sub_sub_self hi]
  · rw [revAt_eq_self_of_lt (by omega), if_neg hi, coeff_eq_zero_of_natDegree_lt (by rw [fdeg];omega)]

private def a (k : ℕ) : ℝ := c k

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma apos (k : ℕ) : 0 < a k := by
  unfold a
  exact_mod_cast cpos k

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma ratio (n : ℕ) : a (n+1) / a n < 16 := by
  have hc := Nat.succ_mul_centralBinom_succ n
  have hp := Nat.centralBinom_pos n
  have hx : Nat.centralBinom (n+1) < 4 * Nat.centralBinom n := by
    apply Nat.lt_of_mul_lt_mul_left (a := n+1)
    nlinarith
  have he : c (n+1) < 16*c n := by
    apply Nat.lt_of_mul_lt_mul_right (a := n+1)
    have hh := Nat.pow_lt_pow_left hx (by decide : (2:ℕ) ≠ 0)
    rw [mul_assoc 16,c_eq]
    nlinarith [c_eq (n+1)]
  rw [div_lt_iff₀ (apos n)]
  unfold a
  exact_mod_cast he
private def evalF (n : ℕ) (z : ℂ) := ((F n).map (algebraMap ℤ ℂ)).eval z

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma ev_succ (n : ℕ) (z : ℂ) :
    evalF (n+1) z = z * evalF n z + (a (n+1) : ℂ) := by
  have feq : F (n+1) = X * F n + C (c (n+1) : ℤ) := by
    unfold F
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  simp [evalF, feq, a]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma root_bound (n : ℕ) (z : ℂ) (hz : evalF n z = 0) : ‖z‖ < 16 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun i => a (i+1) / a i) (Finset.nonempty_range_iff.mpr (by omega))
  let R := a (j+1) / a j
  have hR : R < 16 := ratio j
  have hR0 : 0 ≤ R := (div_pos (apos _) (apos _)).le
  by_contra! hbig
  have hzR : R < ‖z‖ := hR.trans_le hbig
  let E (k : ℕ) := z^(k+1) - (z - (R:ℂ))*evalF k z - (↑(R*a k) : ℂ)
  have aux (k : ℕ) (hk : k ≤ n) : ‖E k‖ ≤ ‖z‖^(k+1) - ‖z‖ * a k := by
    induction k with
    | zero =>
      have hz0 : evalF 0 z = 1 := by simp [evalF, F, c_zero]
      have ha0 : a 0 = 1 := by simp [a, c_zero]
      simp [E, hz0, ha0]
    | succ k ih =>
      have hstep : a (k+1) ≤ R*a k := (div_le_iff₀ (apos k)).mp
        (hj k (Finset.mem_range.mpr (by omega)))
      have he : E (k+1) = z*(E k + (↑(R*a k - a (k+1)) : ℂ)) := by
        unfold E
        rw [ev_succ, pow_succ z (k+1)]
        push_cast
        ring
      rw [he, norm_mul]
      apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hstep)]
      specialize ih (by omega)
      rw [pow_succ ‖z‖ (k+1)]
      nlinarith only [mul_le_mul_of_nonneg_left ih (norm_nonneg z),
        mul_nonneg (norm_nonneg z) (mul_nonneg (sub_nonneg.mpr hzR.le) (apos k).le)]
  have he : z^(n+1) = E n + (↑(R*a n) : ℂ) := by simp [E, hz]
  have hb := norm_add_le (E n) (↑(R*a n) : ℂ)
  rw [← he, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hR0 (apos n).le)] at hb
  nlinarith only [hb, aux n le_rfl, mul_pos (sub_pos.mpr hzR) (apos n)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem reciprocal_monic (n : ℕ) : (F n).Monic :=
  A115257Lift.monic_revInt (fun k => (c k : ℤ)) n (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem reciprocal_map (n : ℕ) : (F n).map (Int.castRingHom ℚ) = (polyQ n).reverse := by
  have h : (c n : ℤ) ≠ 0 := by exact_mod_cast (cpos n).ne'
  have hc (i : ℕ) : (c i : ℚ) = (Nat.centralBinom i : ℚ)^2 / ((i:ℚ)+1) :=
    A115257Power.aN_cast true _
  simpa [F, polyQ, hc] using (A115257Lift.reverse_trunc_eq (fun k => (c k : ℤ)) n h).symm

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma reciprocal_divisor {n : ℕ} {g : ℚ[X]} (hdiv' : g ∣ polyQ n) :
    ∃ A : ℤ[X], A.Monic ∧ A ∣ F n ∧ A.natDegree = g.natDegree ∧
      A.map (algebraMap ℤ ℚ) = g.reverse * C g.reverse.leadingCoeff⁻¹ := by
  obtain ⟨f, hgf⟩ := hdiv'
  have hp0 : (polyQ n).coeff 0 = 1 := by
    simpa [Nat.centralBinom] using coeff_family true n 0
  have hg0 : g.coeff 0 ≠ 0 := by
    intro hz
    rw [hgf, mul_coeff_zero, hz, zero_mul] at hp0
    norm_num at hp0
  let F := F n
  have hFm : F.Monic := reciprocal_monic n
  have hFmap : F.map (algebraMap ℤ ℚ) = (polyQ n).reverse := reciprocal_map n
  have hdiv : g.reverse ∣ F.map (algebraMap ℤ ℚ) := by
    rw [hFmap, hgf, reverse_mul_of_domain]
    exact dvd_mul_right _ _
  have hgr0 : g.reverse ≠ 0 := fun h => hg0 (by rw [reverse_eq_zero.mp h, coeff_zero])
  have hc : g.reverse.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hgr0
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hFm hdiv
  have hAmap : A.map (algebraMap ℤ ℚ) = g.reverse * C g.reverse.leadingCoeff⁻¹ := by
    calc
      _ = (A.map (algebraMap ℤ ℚ) * C g.reverse.leadingCoeff) * C g.reverse.leadingCoeff⁻¹ := by
        rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
      _ = _ := by rw [hA]
  have hAm : A.Monic := ((IsFractionRing.injective ℤ ℚ).monic_map_iff).mpr
    (hAmap ▸ monic_mul_leadingCoeff_inv hgr0)
  have hdivMap : A.map (algebraMap ℤ ℚ) ∣ F.map (algebraMap ℤ ℚ) := by
    obtain ⟨Q, hQ⟩ := hdiv
    rw [hAmap]
    refine ⟨C g.reverse.leadingCoeff * Q, ?_⟩
    rw [← mul_assoc, mul_assoc g.reverse, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one, hQ]
  have hzero : (F %ₘ A).map (algebraMap ℤ ℚ) = 0 := by
    rw [map_modByMonic _ hAm, modByMonic_eq_zero_iff_dvd (hAm.map _)]
    exact hdivMap
  have hdvd : A ∣ F := (modByMonic_eq_zero_iff_dvd hAm).mp
    ((Polynomial.map_eq_zero_iff (IsFractionRing.injective ℤ ℚ)).mp hzero)
  have hdeg : A.natDegree = g.natDegree := by
    rw [← hAm.natDegree_map (algebraMap ℤ ℚ), hAmap,
      natDegree_mul_C (inv_ne_zero hc), reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hg0),
      Nat.sub_zero]
  exact ⟨A,hAm,hdvd,hdeg,hAmap⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma split_root {P : ℂ[X]} (hm : P.Monic) {r : ℂ} (hr : P.eval r = 0) :
    ∃ Q : ℂ[X], Q.Monic ∧ P = (X - C r) * Q ∧ P.natDegree = Q.natDegree+1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show P.IsRoot r from hr)
  have hX := monic_X_sub_C r
  have hmQ : Q.Monic := by
    have hh := congrArg Polynomial.leadingCoeff hQ
    rw [leadingCoeff_mul, hX.leadingCoeff, one_mul, hm.leadingCoeff] at hh
    exact hh.symm
  refine ⟨Q, hmQ, hQ, ?_⟩
  rw [hQ, hX.natDegree_mul hmQ, natDegree_X_sub_C, add_comm]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma coeff_bounds {n : ℕ} {A : ℤ[X]} (hm : A.Monic) (hdeg : A.natDegree = 2)
    (hd : A ∣ F n) : |A.coeff 1| < 32 ∧ |A.coeff 0| < 256 := by
  let P := A.map (algebraMap ℤ ℂ)
  have hr (z : ℂ) (hz : P.eval z = 0) : ‖z‖ < 16 := by
    obtain ⟨B,hB⟩ := hd
    apply root_bound n
    rw [evalF,hB,Polynomial.map_mul,eval_mul,hz,zero_mul]
  have hp : P.Monic := hm.map _
  have hd2 : P.natDegree = 2 := (hm.natDegree_map _).trans hdeg
  obtain ⟨r,h⟩ := Complex.exists_root (show 0 < P.degree by
    rw [degree_eq_natDegree hp.ne_zero,hd2];exact WithBot.coe_lt_coe.mpr (by decide))
  obtain ⟨Q,hq,he,h1⟩ := split_root hp h
  obtain ⟨s,hs⟩ := Complex.exists_root (show 0 < Q.degree by
    rw [degree_eq_natDegree hq.ne_zero];exact WithBot.coe_lt_coe.mpr (show 0 < Q.natDegree by omega))
  obtain ⟨W,hw,he',h2⟩ := split_root hq hs
  have hsr : ‖s‖ < 16 := hr s (by rw [he,eval_mul,show Q.eval s = 0 from hs,mul_zero])
  have hrr := hr r h
  rw [he',eq_one_of_monic_natDegree_zero hw (by omega),mul_one] at he
  have ha : (A.coeff 1 : ℂ) = -(r+s) := by
    have hc := congrArg (fun f : ℂ[X] => f.coeff 1) he
    simp [P, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at hc
    linear_combination hc
  have hb : (A.coeff 0 : ℂ) = r*s := by
    have hc := congrArg (fun f : ℂ[X] => f.coeff 0) he
    simpa [P,mul_coeff_zero] using hc
  have ha' : |(A.coeff 1 : ℝ)| < 32 := by
    rw [← Complex.norm_intCast, ha, norm_neg]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hb' : |(A.coeff 0 : ℝ)| < 256 := by
    rw [← Complex.norm_intCast, hb, norm_mul]
    nlinarith [norm_nonneg r, norm_nonneg s]
  exact ⟨by exact_mod_cast ha', by exact_mod_cast hb'⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma dmod (n : ℕ) : (D n).map (Int.castRingHom (ZMod 2)) = 1 := by
  ext i
  rw [coeff_map, dcoeff, coeff_one]
  split_ifs with hi hi hi
  · subst i;simp [c_zero]
  · cases i with
    | zero => contradiction
    | succ k =>
      have hh : c (k+1) = Nat.centralBinom (k+1) * catalan (k+1) := by
        apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k+1+1)
        rw [c_eq, mul_assoc,mul_comm (catalan _), succ_mul_catalan_eq_centralBinom, pow_two]
      simp [hh, (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.two_dvd_centralBinom_succ k)]
  · omega
  · simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma even_coeff {A W : ℤ[X]} {n : ℕ} (he : D n = A*W) (i : ℕ) (hi : 0 < i) :
    2 ∣ A.coeff i := by
  let f := Int.castRingHom (ZMod 2)
  have h : A.map f * W.map f = 1 := by rw [← Polynomial.map_mul,← he]; exact dmod n
  have hu : IsUnit (A.map f) := ⟨⟨A.map f,W.map f,h, by rw [mul_comm,h]⟩,rfl⟩
  have hc := coeff_eq_zero_of_natDegree_lt (show (A.map f).natDegree < i by
    rw [natDegree_eq_zero_of_isUnit hu];exact hi)
  rw [coeff_map] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc

private def red := Int.castRingHom R

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem code_eq : raw = enc N ((D (N-1)).map red) := by
  rw [raw_eq]
  apply pack_congr
  intro i hi
  rw [dig, coeff_map, dcoeff,if_pos (by omega)]
  simp only [table, red, Int.coe_castRingHom, Int.cast_natCast, ZMod.val_natCast]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem below {m n k : ℕ} (h : k ≤ n) (h' : k ≤ m) (W : R[X]) :
    (W * (D m).map red).coeff k = (W * (D n).map red).coeff k := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  have e := mem_antidiagonal.mp hp
  rw [coeff_map,coeff_map,dcoeff,dcoeff,if_pos (by omega),if_pos (by omega)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem reject {i j n : ℕ} (hi : i < 31) (hj : j < 255) (hv : verify raw i j = true)
    (hn : n < N) (hl : 4 ≤ n) (W : ℤ[X]) (hw : W.natDegree + 2 ≤ n)
    (he : (D n).map red = (1 - 2*half i j)*W.map red) : False := by
  let U := series (2*half i j) 34
  have hmul : U * (D n).map red = W.map red := by
    rw [he,←mul_assoc,mul_comm U,series_inv,one_mul]
  have hz (k : ℕ) (hk : n-1 ≤ k) (hk' : k ≤ n) :
      (U * (D (N-1)).map red).coeff k = 0 := by
    rw [below hk' (by omega),hmul,coeff_map,coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  have hpass := pass hi hj hv _ code_eq hn hl
  rcases hpass with h|h
  · exact h (hz n (by omega) le_rfl)
  · apply h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [coeff_X_mul]
    exact hz k (by omega) (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem index_of_coeff {A : ℤ[X]} (hm : A.Monic) (hd : A.natDegree = 2)
    (h1 : |A.coeff 1| < 32) (h0 : |A.coeff 0| < 256)
    (e1 : 2 ∣ A.reverse.coeff 1) (e2 : 2 ∣ A.reverse.coeff 2) :
    ∃ i < 31, ∃ j < 255, A.reverse.map red = 1 - 2*half i j := by
  have hc1 : A.reverse.coeff 1 = A.coeff 1 := by rw [coeff_reverse,hd,revAt_le (by decide)]
  have hc2 : A.reverse.coeff 2 = A.coeff 0 := by rw [coeff_reverse,hd,revAt_le (by decide)]
  rw [←hc1, abs_lt] at h1
  rw [←hc2, abs_lt] at h0
  obtain ⟨x,hx⟩ := e1
  obtain ⟨y,hy⟩ := e2
  let i := (x+15).toNat
  let j := (y+127).toNat
  have ei : A.reverse.coeff 1 = 2*(i:ℤ)-30 := by unfold i;omega
  have ej : A.reverse.coeff 2 = 2*(j:ℤ)-254 := by unfold j;omega
  refine ⟨i,by omega,j,by omega,?_⟩
  have he := A.reverse.as_sum_range_C_mul_X_pow' (n:=3) (by
    have := A.reverse_natDegree_le;omega)
  rw [he,two_half]
  simp only [sum_range_succ, sum_range_zero, coeff_zero_reverse, hm.leadingCoeff, ei, ej,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
  simp [red, map_ofNat]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem block_true {i j k : ℕ} (h : block raw i k = true) (hj : j < k) :
    verify raw i j = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    by_cases e : j = k
    · exact e ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem finish (cert : ∀ i < 31, block raw i 255 = true) :
    OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n _ _ hn g _ hd hdeg hdvd
  obtain ⟨A,hm,ha,hdA,_⟩ := reciprocal_divisor hdvd
  rw [hd] at hdA
  obtain ⟨h1,h0⟩ := coeff_bounds hm hdA ha
  obtain ⟨W,hW⟩ := ha
  have hwm : W.Monic := hm.of_mul_monic_left (hW ▸ reciprocal_monic n)
  have hwd : W.reverse.natDegree + 2 ≤ n := by
    have h := congrArg Polynomial.natDegree hW
    rw [fdeg, hm.natDegree_mul hwm, hdA] at h
    have := W.reverse_natDegree_le
    omega
  have he : D n = A.reverse*W.reverse := by
    rw [←reverse_f, hW, reverse_mul_of_domain]
  obtain ⟨i,hi,j,hj,eq⟩ := index_of_coeff hm hdA h1 h0 (even_coeff he 1 (by decide))
    (even_coeff he 2 (by decide))
  have hl : 4 ≤ n := by
    have hdn : (polyQ n).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      simpa [show ¬i ≤ n by omega] using coeff_family true n i
    omega
  exact reject hi hj (block_true (cert i hi) hj) hn hl W.reverse hwd
    (by rw [he, Polynomial.map_mul,eq])
set_option maxRecDepth 6000 in
end
end CatalanQuadratic

open CatalanQuadratic in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R1.H1 := by
  apply finish
  intro i hi
  interval_cases i <;> as_aux_lemma => decide +kernel
