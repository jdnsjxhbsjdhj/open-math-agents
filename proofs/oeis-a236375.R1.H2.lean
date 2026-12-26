import OMAReductions.R_oeis_a236375_R1

/-!
Proof of `oeis-a236375.R1.H2`: for every `100 ≤ M < 1000`, there exists `m > M` with
`Even (Nat.totient m)`, `(2^(m - 1) * Nat.totient m - 1) % 4 = 3`, and
`(2^(m - 1) * Nat.totient m - 1).Prime`.

Witness: `m = 1035 = 3^2 * 5 * 23`, for which `Nat.totient 1035 = 528 = 33 * 2^4` and
`N = 2^1034 * 528 - 1 = 33 * 2^1038 - 1`.

Primality of `N` is certified via a Lucas-Lehmer-Riesel (N + 1) test in the quadratic ring
`Q p = ZMod p[√35]`:
1. `β = A + B√35 = (6 + √35)^33` satisfies `A^2 - 35 * B^2 = 1`, so `β * conj β = 1` and
   `β + conj β = 2 * A`.
2. Iterating `u ↦ (u^2 + N - 2) % N` for `1036` steps from `2 * A` yields `0`, verified by
   `decide +kernel`, so for every prime `p ∣ N` we get `β^(2^1036) + conj (β^(2^1036)) = 0`
   in `Q p`, hence `β^(2^1037) = -1` and `β^(2^1038) = 1`.
3. Since `N % 2 = 1`, `N % 5 = 1`, `N % 7 = 4`, every prime `p ∣ N` satisfies `p ∉ {2, 5, 7}`.
   The Frobenius endomorphism `u ↦ u^p` in `Q p` sends `β` to `β` or `conj β`, giving
   `β^(p - 1) = 1` or `β^(p + 1) = 1`. By `pow_gcd_eq_one`, `2^1038 ∣ (p - 1)` or
   `2^1038 ∣ (p + 1)`, so `p ≥ 2^1038 - 1 > √N`, forcing `N.Prime`.
-/

namespace OeisA236375H2

private abbrev D : ℕ := 35
private def N0 : ℕ := 33 * 2 ^ 1038 - 1
private def A0 : ℕ := 162694278906600197802013149598818246
private def B0 : ℕ := 27500352407580221019808905649203073

private structure Q (p : ℕ) where
  re : ZMod p
  im : ZMod p
  deriving DecidableEq

namespace Q

variable {p : ℕ}

private lemma ext {u v : Q p} (h1 : u.re = v.re) (h2 : u.im = v.im) : u = v := by
  cases u; cases v; simp_all

private instance : Zero (Q p) := ⟨⟨0, 0⟩⟩
private instance : One (Q p) := ⟨⟨1, 0⟩⟩
private instance : Add (Q p) := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
private instance : Neg (Q p) := ⟨fun u => ⟨-u.re, -u.im⟩⟩
private instance : Sub (Q p) := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
private instance : Mul (Q p) :=
  ⟨fun u v => ⟨u.re * v.re + (D : ZMod p) * u.im * v.im, u.re * v.im + u.im * v.re⟩⟩
private instance : NatCast (Q p) := ⟨fun n => ⟨(n : ZMod p), 0⟩⟩
private instance : IntCast (Q p) := ⟨fun z => ⟨(z : ZMod p), 0⟩⟩

@[simp] private lemma zero_re : (0 : Q p).re = 0 := rfl
@[simp] private lemma zero_im : (0 : Q p).im = 0 := rfl
@[simp] private lemma one_re : (1 : Q p).re = 1 := rfl
@[simp] private lemma one_im : (1 : Q p).im = 0 := rfl
@[simp] private lemma add_re (u v : Q p) : (u + v).re = u.re + v.re := rfl
@[simp] private lemma add_im (u v : Q p) : (u + v).im = u.im + v.im := rfl
@[simp] private lemma neg_re (u : Q p) : (-u).re = -u.re := rfl
@[simp] private lemma neg_im (u : Q p) : (-u).im = -u.im := rfl
@[simp] private lemma sub_re (u v : Q p) : (u - v).re = u.re - v.re := rfl
@[simp] private lemma sub_im (u v : Q p) : (u - v).im = u.im - v.im := rfl
@[simp] private lemma mul_re (u v : Q p) :
    (u * v).re = u.re * v.re + (D : ZMod p) * u.im * v.im := rfl
@[simp] private lemma mul_im (u v : Q p) :
    (u * v).im = u.re * v.im + u.im * v.re := rfl
@[simp] private lemma natCast_re (n : ℕ) : (n : Q p).re = (n : ZMod p) := rfl
@[simp] private lemma natCast_im (n : ℕ) : (n : Q p).im = 0 := rfl
@[simp] private lemma intCast_re (z : ℤ) : (z : Q p).re = (z : ZMod p) := rfl
@[simp] private lemma intCast_im (z : ℤ) : (z : Q p).im = 0 := rfl

private instance : CommRing (Q p) where
  add_assoc a b c := by apply Q.ext <;> simp <;> ring
  zero_add a := by apply Q.ext <;> simp
  add_zero a := by apply Q.ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply Q.ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply Q.ext <;> simp
  sub_eq_add_neg a b := by apply Q.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Q.ext <;> simp <;> ring
  one_mul a := by apply Q.ext <;> simp
  mul_one a := by apply Q.ext <;> simp
  left_distrib a b c := by apply Q.ext <;> simp <;> ring
  right_distrib a b c := by apply Q.ext <;> simp <;> ring
  zero_mul a := by apply Q.ext <;> simp
  mul_zero a := by apply Q.ext <;> simp
  mul_comm a b := by apply Q.ext <;> simp <;> ring
  natCast_zero := by apply Q.ext <;> simp
  natCast_succ n := by apply Q.ext <;> simp
  intCast_ofNat n := by apply Q.ext <;> simp
  intCast_negSucc n := by apply Q.ext <;> simp [Int.cast_negSucc]

private instance : CharP (Q p) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : (n : ZMod p) = 0 := congrArg Q.re h
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro h
      apply Q.ext
      · exact (ZMod.natCast_eq_zero_iff n p).mpr h
      · simp

private def conj (u : Q p) : Q p := ⟨u.re, -u.im⟩

@[simp] private lemma conj_one : conj (1 : Q p) = 1 := by apply Q.ext <;> simp [conj]

private lemma conj_mul (u v : Q p) : conj (u * v) = conj u * conj v := by
  apply Q.ext
  · simp [conj]
  · simp [conj]; ring

private lemma conj_pow (u : Q p) (k : ℕ) : conj (u ^ k) = (conj u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, conj_mul, ih]

private lemma real_pow (x : ZMod p) (k : ℕ) : (⟨x, 0⟩ : Q p) ^ k = ⟨x ^ k, 0⟩ := by
  induction k with
  | zero => apply Q.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply Q.ext <;> simp [pow_succ]

private lemma imag_pow_two_mul (y : ZMod p) (k : ℕ) :
    (⟨0, y⟩ : Q p) ^ (2 * k) = ⟨((D : ZMod p) * y ^ 2) ^ k, 0⟩ := by
  induction k with
  | zero => apply Q.ext <;> simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih, sq]
    apply Q.ext
    · simp [pow_succ]; ring
    · simp [pow_succ]

private lemma frobenius [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp7 : p ≠ 7)
    (u : Q p) : u ^ p = u ∨ u ^ p = conj u := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hsplit : u = ⟨u.re, 0⟩ + ⟨0, u.im⟩ := by apply Q.ext <;> simp
  have hfrob : u ^ p = ⟨u.re, (D : ZMod p) ^ ((p - 1) / 2) * u.im⟩ := by
    conv_lhs => rw [hsplit]
    rw [add_pow_char, real_pow, ZMod.pow_card]
    have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
    have him : (⟨0, u.im⟩ : Q p) ^ p = ⟨0, (D : ZMod p) ^ ((p - 1) / 2) * u.im⟩ := by
      conv_lhs => arg 2; rw [hp_eq]
      rw [pow_succ, imag_pow_two_mul]
      apply Q.ext
      · simp
      · simp only [mul_im, mul_zero, add_zero]
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ, ← hp_eq, ZMod.pow_card]
    rw [him]
    apply Q.ext <;> simp
  have hDne : (D : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 35 := (ZMod.natCast_eq_zero_iff 35 p).mp h0
    have hle : p ≤ 35 := Nat.le_of_dvd (by decide) hdvd
    have h57 : p = 5 ∨ p = 7 := by
      rcases hp.dvd_mul.mp (show p ∣ 5 * 7 from hdvd) with h5 | h7
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
      · right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
    rcases h57 with rfl | rfl <;> contradiction
  set s : ZMod p := (D : ZMod p) ^ ((p - 1) / 2)
  have hs2 : s ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hDne
  have hs_cases : s = 1 ∨ s = -1 := by
    have hfac : (s - 1) * (s + 1) = 0 := by linear_combination hs2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  rcases hs_cases with hs1 | hsneg
  · left
    rw [hfrob, hs1, one_mul]
  · right
    rw [hfrob, hsneg, neg_one_mul]
    rfl

end Q

private def llrStep (N : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | j + 1, u => llrStep N j ((u * u + N - 2) % N)

private lemma llr_cert : llrStep N0 1036 (2 * A0) = 0 := by
  decide +kernel

private lemma llr_invariant {p N : ℕ} (hpN : p ∣ N) (hN2 : 2 ≤ N) :
    ∀ (j u : ℕ) (x : Q p),
      x * Q.conj x = 1 →
      x + Q.conj x = (u : Q p) →
      x ^ (2 ^ j) + Q.conj (x ^ (2 ^ j)) = (llrStep N j u : Q p) := by
  intro j
  induction j with
  | zero =>
    intro u x _ htr
    simpa [llrStep] using htr
  | succ j ih =>
    intro u x hnorm htr
    have hnorm2 : x ^ 2 * Q.conj (x ^ 2) = 1 := by
      rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
    have hmod_cast : (((u * u + N - 2) % N : ℕ) : ZMod p) = (u : ZMod p) ^ 2 - 2 := by
      have hsub : ((u * u + N - 2 : ℕ) : ZMod p) = ((u * u + N : ℕ) : ZMod p) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ u * u + N)]
        simp
      have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
      have hdiv := Nat.div_add_mod (u * u + N - 2) N
      have hcast : ((u * u + N - 2 : ℕ) : ZMod p) =
          ((N * ((u * u + N - 2) / N) + (u * u + N - 2) % N : ℕ) : ZMod p) := by
        rw [hdiv]
      rw [Nat.cast_add, Nat.cast_mul, hN0, zero_mul, zero_add] at hcast
      rw [← hcast, hsub, Nat.cast_add, Nat.cast_mul, hN0, add_zero, sq]
    have htr2 : x ^ 2 + Q.conj (x ^ 2) = (((u * u + N - 2) % N : ℕ) : Q p) := by
      have hsq : (x + Q.conj x) ^ 2 = x ^ 2 + Q.conj (x ^ 2) + 2 := by
        rw [Q.conj_pow]
        have h2 : 2 * (x * Q.conj x) = 2 := by rw [hnorm, mul_one]
        linear_combination h2
      have h1 : x ^ 2 + Q.conj (x ^ 2) = (u : Q p) ^ 2 - 2 := by
        rw [htr] at hsq
        linear_combination -hsq
      rw [h1]
      have h2eq : (2 : Q p) = 1 + 1 := by norm_num
      apply Q.ext
      · simp only [Q.sub_re, sq, Q.mul_re, Q.natCast_re, Q.natCast_im, h2eq, Q.add_re, Q.one_re,
          hmod_cast]
        ring
      · simp only [Q.sub_im, sq, Q.mul_im, Q.natCast_re, Q.natCast_im, h2eq, Q.add_im, Q.one_im]
        ring
    have hres := ih ((u * u + N - 2) % N) (x ^ 2) hnorm2 htr2
    rw [show 2 ^ (j + 1) = 2 * 2 ^ j by ring, pow_mul]
    simpa [llrStep] using hres

private lemma pow_gcd_eq_one {M : Type*} [Monoid M] {u : M} {a b : ℕ}
    (ha : u ^ a = 1) (hb : u ^ b = 1) : u ^ Nat.gcd a b = 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have hdiv := Nat.div_add_mod b a
    have h1 : u ^ (a * (b / a) + b % a) = 1 := by rwa [hdiv]
    rw [pow_add, pow_mul, ha, one_pow, one_mul] at h1
    exact h1

private lemma two_pow_dvd_of_pow_neg_one {p e f m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hef : e + 1 = f) {u : Q p} (hneg : u ^ (2 ^ e) = -1) (hm : u ^ m = 1) : 2 ^ f ∣ m := by
  subst hef
  have h1 : u ^ (2 ^ (e + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hgcd : u ^ Nat.gcd m (2 ^ (e + 1)) = 1 := pow_gcd_eq_one hm h1
  have hdvd : Nat.gcd m (2 ^ (e + 1)) ∣ 2 ^ (e + 1) := Nat.gcd_dvd_right _ _
  obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  by_cases hj : j ≤ e
  · exfalso
    have hdiv : 2 ^ j ∣ 2 ^ e := Nat.pow_dvd_pow 2 hj
    obtain ⟨q, hq⟩ := hdiv
    have hone : u ^ (2 ^ e) = 1 := by
      rw [hq, pow_mul, ← hjeq, hgcd, one_pow]
    rw [hone] at hneg
    have hre : (1 : ZMod p) = -1 := congrArg Q.re hneg
    have h20 : (2 : ZMod p) = 0 := by linear_combination hre
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have hp : p.Prime := Fact.out
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  · have hje : j = e + 1 := by omega
    rw [← hje, ← hjeq]
    exact Nat.gcd_dvd_left _ _

private lemma N0_mod : N0 % 2 = 1 ∧ N0 % 4 = 3 ∧ N0 % 5 = 1 ∧ N0 % 7 = 4 := by
  decide +kernel

private lemma A0_B0_pell : A0 ^ 2 = D * B0 ^ 2 + 1 := by
  decide +kernel

private lemma two_pow_ge_35 {k : ℕ} (hk : 6 ≤ k) : 35 ≤ 2 ^ k :=
  le_trans (show 35 ≤ 2 ^ 6 by norm_num) (Nat.pow_le_pow_right Nat.zero_lt_two hk)

private lemma two_pow_1038_ge : 35 ≤ 2 ^ 1038 :=
  two_pow_ge_35 (by decide)

private lemma ge_two_of_ge_35 {T : ℕ} (hT : 35 ≤ T) : 2 ≤ 33 * T - 1 := by omega

private lemma sub_one_le_of_dvd_sub_one {T p : ℕ} (hp : 2 ≤ p) (h : T ∣ p - 1) : T - 1 ≤ p := by
  have hle := Nat.le_of_dvd (by omega) h
  omega

private lemma sub_one_le_of_dvd_add_one {T p : ℕ} (h : T ∣ p + 1) : T - 1 ≤ p := by
  have hle := Nat.le_of_dvd (by omega) h
  omega

private lemma sq_gt_33_mul {T : ℕ} (hT : 35 ≤ T) : 33 * T - 1 < (T - 1) ^ 2 := by
  zify [show 1 ≤ T by omega, show 1 ≤ 33 * T by omega]
  nlinarith

private lemma prime_of_min_dvd {n B : ℕ} (hn : 2 ≤ n) (hsqB : n < B ^ 2)
    (hge : ∀ p, p.Prime → p ∣ n → B ≤ p) : n.Prime := by
  by_contra hnp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp_ge : B ≤ n.minFac := hge _ hp (Nat.minFac_dvd n)
  have hle2 : B ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hp_ge 2
  omega

private lemma prime_dvd_N0_ge {p : ℕ} (hp : p.Prime) (hpN : p ∣ N0) : 2 ^ 1038 - 1 ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hm := N0_mod
  have hp2 : p ≠ 2 := by
    intro h
    have := Nat.mod_eq_zero_of_dvd (h ▸ hpN)
    omega
  have hp5 : p ≠ 5 := by
    intro h
    have := Nat.mod_eq_zero_of_dvd (h ▸ hpN)
    omega
  have hp7 : p ≠ 7 := by
    intro h
    have := Nat.mod_eq_zero_of_dvd (h ▸ hpN)
    omega
  have hN0_ge2 : 2 ≤ N0 := ge_two_of_ge_35 two_pow_1038_ge
  let β : Q p := ⟨(A0 : ZMod p), (B0 : ZMod p)⟩
  have hnorm : β * Q.conj β = 1 := by
    apply Q.ext
    · simp only [β, Q.conj, Q.mul_re, Q.one_re, mul_neg]
      have hcast : ((A0 ^ 2 : ℕ) : ZMod p) = ((D * B0 ^ 2 + 1 : ℕ) : ZMod p) :=
        congrArg Nat.cast A0_B0_pell
      push_cast at hcast
      linear_combination hcast
    · simp [β, Q.conj]
      ring
  have htr : β + Q.conj β = ((2 * A0 : ℕ) : Q p) := by
    apply Q.ext
    · simp only [β, Q.conj, Q.add_re, Q.natCast_re]
      push_cast
      ring
    · simp only [β, Q.conj, Q.add_im, Q.natCast_im, add_neg_cancel]
  have hzero : β ^ (2 ^ 1036) + Q.conj (β ^ (2 ^ 1036)) = 0 := by
    have hinv := llr_invariant hpN hN0_ge2 1036 (2 * A0) β hnorm htr
    rw [llr_cert, Nat.cast_zero] at hinv
    exact hinv
  have hneg : β ^ (2 ^ 1037) = -1 := by
    have hpow : β ^ (2 ^ 1037) = β ^ (2 ^ 1036) * β ^ (2 ^ 1036) := by
      have hexp : 2 ^ 1036 + 2 ^ 1036 = 2 ^ 1037 := by
        rw [show (1037 : ℕ) = 1036 + 1 by rfl, pow_succ 2 1036, mul_two]
      rw [← pow_add, hexp]
    have hprod : β ^ (2 ^ 1036) * Q.conj (β ^ (2 ^ 1036)) = 1 := by
      rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
    have hmul := congrArg (fun z => β ^ (2 ^ 1036) * z) hzero
    rw [mul_add, hprod, mul_zero] at hmul
    rw [hpow]
    exact eq_neg_of_add_eq_zero_left hmul
  rcases Q.frobenius hp2 hp5 hp7 β with hfp | hfp
  · have hpm1 : β ^ (p - 1) = 1 := by
      have hpos : 1 ≤ p := hp.one_le
      calc
        β ^ (p - 1) = β ^ (p - 1) * (β * Q.conj β) := by rw [hnorm, mul_one]
        _ = (β ^ (p - 1) * β) * Q.conj β := by ring
        _ = β ^ p * Q.conj β := by rw [← pow_succ, Nat.sub_add_cancel hpos]
        _ = β * Q.conj β := by rw [hfp]
        _ = 1 := hnorm
    exact sub_one_le_of_dvd_sub_one hp.two_le
      (two_pow_dvd_of_pow_neg_one hp2 (by decide : 1037 + 1 = 1038) hneg hpm1)
  · have hpp1 : β ^ (p + 1) = 1 := by
      rw [pow_succ, hfp, mul_comm, hnorm]
    exact sub_one_le_of_dvd_add_one
      (two_pow_dvd_of_pow_neg_one hp2 (by decide : 1037 + 1 = 1038) hneg hpp1)

private lemma N0_prime : N0.Prime :=
  prime_of_min_dvd (ge_two_of_ge_35 two_pow_1038_ge) (sq_gt_33_mul two_pow_1038_ge)
    (fun _ hp hdvd => prime_dvd_N0_ge hp hdvd)

private lemma totient_1035 : Nat.totient 1035 = 528 := by
  have h1 : (1035 : ℕ) = 3 ^ 2 * (5 * 23) := by norm_num
  rw [h1, Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) (5 * 23)),
    Nat.totient_mul (by norm_num : Nat.Coprime 5 23),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime (by norm_num : Nat.Prime 23)]
  norm_num

private lemma expr_1035_eq : 2 ^ (1035 - 1) * Nat.totient 1035 - 1 = N0 := by
  rw [totient_1035, N0]
  have h1 : 2 ^ (1035 - 1) * 528 = 33 * 2 ^ 1038 := by
    have h528 : (528 : ℕ) = 2 ^ 4 * 33 := by norm_num
    have hsub : 1035 - 1 = 1034 := by omega
    have hadd : 1034 + 4 = 1038 := by omega
    rw [hsub, h528, ← mul_assoc, ← pow_add, hadd, mul_comm]
  rw [h1]

theorem solution : OMA.R_oeis_a236375_R1.H2 := by
  intro M _ hMlt
  refine ⟨1035, by omega, ?_, ?_, ?_⟩
  · rw [totient_1035]
    exact ⟨264, rfl⟩
  · rw [expr_1035_eq]
    exact N0_mod.2.1
  · rw [expr_1035_eq]
    exact N0_prime

end OeisA236375H2

theorem OMA.solution : OMA.R_oeis_a236375_R1.H2 :=
  OeisA236375H2.solution
