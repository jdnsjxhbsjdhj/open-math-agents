import OMAReductions.R_mse_4632595_R2_H2_R1
import Mathlib

-- Step mse-4632595.R2.H2.R1.H1:
-- For every 30 ≤ m ≤ 330 with 2 ∤ m and 3 ∤ m, ∃ n ≥ 1 with (Nat.fib (m + n) - Nat.fib n).Prime.
-- Credit: @ordinarybob

/-!
# Verified primality certificates for `F_{m+n} - F_n` (`30 ≤ m ≤ 330`, `gcd(m, 6) = 1`)

We verify a topologically ordered 758-node DAG of primality certificates covering explicit
witnesses `n ≥ 1` for all 100 admissible values of `m ∈ [30, 330]`, using three purely
structural, zero-`Nat.gcd` kernel-computable rules:

1. `small`: trial division up to `√N` for `N < 10000`.
2. `pock`: classic Pocklington (`N = F * R + 1`, `F^2 > N`) with Montgomery product inverse.
3. `ecpp`: Atkin–Morain ECPP in Jacobian coordinates with Montgomery product inverse and the
   elementary bound `Nat.card E(ZMod p) ≤ 2 * p + 1` (requiring `(q - 1)^2 > 4 * N`, zero Hasse
   theorem needed).
-/

namespace OMA.P_MSE4632595_H1

open WeierstrassCurve WeierstrassCurve.Affine

/- ### Part 1: Fast structural computable primitives -/

private def fibAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | n + 1, a, b => fibAux n b (a + b)

private lemma fibAux_eq (n k : ℕ) :
    fibAux n (Nat.fib k) (Nat.fib (k + 1)) = Nat.fib (k + n) := by
  induction n generalizing k with
  | zero => simp [fibAux]
  | succ n ih =>
    simp only [fibAux, ← Nat.fib_add_two]
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih (k + 1)

private lemma fibAux_zero (n : ℕ) : fibAux n 0 1 = Nat.fib n := by
  simpa using fibAux_eq n 0

private def subMod (a b N : ℕ) : ℕ := (a + N - b % N) % N

private lemma natCast_mod_eq {p N : ℕ} (hp : p ∣ N) (x : ℕ) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  rcases hp with ⟨k, rfl⟩
  have h1 : x = (p * k) * (x / (p * k)) + x % (p * k) := (Nat.div_add_mod x (p * k)).symm
  have h2 := congrArg (Nat.cast (R := ZMod p)) h1
  push_cast at h2
  rw [ZMod.natCast_self, zero_mul, zero_mul, zero_add] at h2
  exact h2.symm

private lemma subMod_cast {p N : ℕ} (hp : p ∣ N) (hN : 0 < N) (a b : ℕ) :
    ((subMod a b N : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hlt : b % N < N := Nat.mod_lt b hN
  have hle : b % N ≤ a + N := by omega
  dsimp only [subMod]
  rw [natCast_mod_eq hp, Nat.cast_sub hle, Nat.cast_add, natCast_mod_eq hp]
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hp
  rw [hN0, add_zero]

private lemma ne_zero_of_mul_mod_eq_one {p N a inv : ℕ} [Fact p.Prime]
    (hp : p ∣ N) (h : (a * inv) % N = 1) : (a : ZMod p) ≠ 0 := by
  intro ha0
  have h1 : (((a * inv) % N : ℕ) : ZMod p) = (1 : ZMod p) := by rw [h]; simp
  rw [natCast_mod_eq hp, Nat.cast_mul, ha0, zero_mul] at h1
  exact zero_ne_one h1

private def modPowGo : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, _, acc => if e == 0 then some acc else none
  | fuel + 1, b, e, m, acc =>
    if e == 0 then some acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      modPowGo fuel ((b * b) % m) (e / 2) m acc'

private def modPow (b e m : ℕ) : Option ℕ :=
  modPowGo 700 (b % m) e m (1 % m)

private lemma modPowGo_cast {p m : ℕ} (hp : p ∣ m) :
    ∀ (fuel b e acc res : ℕ),
      modPowGo fuel b e m acc = some res →
      (res : ZMod p) = (acc : ZMod p) * (b : ZMod p) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc res h
    dsimp only [modPowGo] at h
    by_cases he : e = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · simp [he] at h
  | succ fuel ih =>
    intro b e acc res h
    dsimp only [modPowGo] at h
    by_cases he : e = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he
      rw [hbeq0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · have hbeq1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [hbeq1] at h
        simp only [↓reduceIte] at h
        have hrec := ih ((b * b) % m) (e / 2) ((acc * b) % m) res h
        rw [hrec, natCast_mod_eq hp, natCast_mod_eq hp, Nat.cast_mul, Nat.cast_mul]
        rw [hodd] at hdiv
        conv_rhs => rw [hdiv, pow_add, pow_one, mul_comm 2, pow_mul, sq]
        ring
      · have hbeq1 : (e % 2 == 1) = false := beq_false_of_ne hodd
        rw [hbeq1] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hrec := ih ((b * b) % m) (e / 2) acc res h
        rw [hrec, natCast_mod_eq hp, Nat.cast_mul]
        have hev : e % 2 = 0 := by omega
        rw [hev, add_zero] at hdiv
        conv_rhs => rw [hdiv, pow_mul, sq]

private lemma modPow_cast {p m b e res : ℕ} (hp : p ∣ m) (h : modPow b e m = some res) :
    (res : ZMod p) = (b : ZMod p) ^ e := by
  have h1 := modPowGo_cast hp 700 (b % m) e (1 % m) res h
  rw [h1, natCast_mod_eq hp, natCast_mod_eq hp]
  simp

/- ### Part 2: Rule 1 (`small` trial division) -/

private def noDivFrom (N : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (d * d > N)
  | k + 1, d =>
    if d * d > N then true
    else if N % d == 0 then false
    else noDivFrom N k (d + 1)

private lemma noDivFrom_sound (N : ℕ) :
    ∀ (k d : ℕ), noDivFrom N k d = true → ∀ m : ℕ, d ≤ m → m * m ≤ N → ¬ m ∣ N := by
  intro k
  induction k with
  | zero =>
    intro d h m hdm hm2 _
    simp only [noDivFrom, decide_eq_true_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ k ih =>
    intro d h m hdm hm2 hdvd
    dsimp only [noDivFrom] at h
    by_cases hgt : d * d > N
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hgt] at h
      by_cases hmod : N % d = 0
      · have hb : (N % d == 0) = true := beq_iff_eq.mpr hmod
        rw [hb] at h
        simp at h
      · have hb : (N % d == 0) = false := beq_false_of_ne hmod
        rw [hb] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases eq_or_lt_of_le hdm with rfl | hlt
        · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt hm2 hdvd

private lemma prime_of_small {N : ℕ} (h2 : 2 ≤ N) (hnd : noDivFrom N 100 2 = true) :
    Nat.Prime N := by
  by_contra hnp
  have hne1 : N ≠ 1 := by omega
  have hminP : N.minFac.Prime := Nat.minFac_prime hne1
  have hminD : N.minFac ∣ N := Nat.minFac_dvd N
  have hminSq : N.minFac * N.minFac ≤ N := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact noDivFrom_sound N 100 2 hnd N.minFac hminP.two_le hminSq hminD

/- ### Part 3: Rule 2 (Classic Pocklington `F^2 > N`) -/

private lemma pow_dvd_of_dvd_and_not_dvd_div {q e M d : ℕ}
    (hq : q.Prime) (hqe : q ^ e ∣ M) (hM : 0 < M) (hdM : d ∣ M) (hnd : ¬ d ∣ M / q) :
    q ^ e ∣ d := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hM.ne' hdM
  rw [hq.pow_dvd_iff_le_factorization hd0]
  by_contra hlt
  push Not at hlt
  apply hnd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hpq : p = q
  · subst hpq
    have hpk_le : k ≤ d.factorization p := (hp.pow_dvd_iff_le_factorization hd0).mp hpk
    have hM_ge : e ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization hM.ne').mp hqe
    have hqM : p ∣ M := dvd_trans (dvd_pow_self p (by omega)) hqe
    have hMdiv0 : M / p ≠ 0 := by
      have : p ≤ M := Nat.le_of_dvd hM hqM
      exact (Nat.div_pos this hp.pos).ne'
    rw [hp.pow_dvd_iff_le_factorization hMdiv0]
    have hfac : (M / p).factorization p = M.factorization p - 1 := by
      rw [Nat.factorization_div hqM, Finsupp.tsub_apply, hp.factorization_self]
    omega
  · have hpkM : p ^ k ∣ M := dvd_trans hpk hdM
    have hqM : q ∣ M := dvd_trans (dvd_pow_self q (by omega)) hqe
    have hcop : Nat.Coprime (p ^ k) q := (hp.coprime_iff_not_dvd.mpr fun h =>
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)).pow_left k
    have hmul : p ^ k ∣ q * (M / q) := by rwa [Nat.mul_div_cancel' hqM]
    exact hcop.dvd_of_dvd_mul_left hmul

private lemma pocklington_pow_dvd {p N q e a r : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 2 ≤ N) (hq : q.Prime) (hqe : q ^ e ∣ N - 1)
    (hpow1 : modPow a (N - 1) N = some 1)
    (hpowq : modPow a ((N - 1) / q) N = some r)
    (hr1 : 1 ≤ r) (hrne : ((r - 1 : ℕ) : ZMod p) ≠ 0) :
    q ^ e ∣ p - 1 := by
  have ha_pow1 : (a : ZMod p) ^ (N - 1) = 1 := by
    have := modPow_cast hpN hpow1
    simpa using this.symm
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : N - 1 ≠ 0)] at ha_pow1
    exact zero_ne_one ha_pow1
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne
  have hu1 : u ^ (N - 1) = 1 := Units.ext (by simpa [u] using ha_pow1)
  have hord_dvd_N : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one hu1
  have hord_dvd_p : orderOf u ∣ p - 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    rw [← hcard]
    exact orderOf_dvd_card
  have hnot_dvd : ¬ orderOf u ∣ (N - 1) / q := by
    intro hdvd
    have huq : u ^ ((N - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    have haq : (a : ZMod p) ^ ((N - 1) / q) = 1 := congrArg Units.val huq
    have hr_eq : (r : ZMod p) = 1 := (modPow_cast hpN hpowq).trans haq
    apply hrne
    rw [Nat.cast_sub hr1, hr_eq, Nat.cast_one, sub_self]
  have hqe_ord : q ^ e ∣ orderOf u :=
    pow_dvd_of_dvd_and_not_dvd_div hq hqe (by omega) hord_dvd_N hnot_dvd
  exact dvd_trans hqe_ord hord_dvd_p

/- ### Part 4: Rule 3 (Jacobian ECPP with trivial `2p + 1` bound) -/

private def jacDbl (P : ℕ × ℕ × ℕ) (A N : ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  let XX := (X * X) % N
  let YY := (Y * Y) % N
  let YYYY := (YY * YY) % N
  let ZZ := (Z * Z) % N
  let S := (4 * X * YY) % N
  let M := (3 * XX + A * ((ZZ * ZZ) % N)) % N
  let X3 := subMod ((M * M) % N) ((2 * S) % N) N
  let Y3 := subMod ((M * subMod S X3 N) % N) ((8 * YYYY) % N) N
  let Z3 := (2 * Y * Z) % N
  (X3, Y3, Z3)

private def jacAdd (P1 P2 : ℕ × ℕ × ℕ) (N : ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := P1
  let (X2, Y2, Z2) := P2
  let Z1Z1 := (Z1 * Z1) % N
  let Z2Z2 := (Z2 * Z2) % N
  let U1 := (X1 * Z2Z2) % N
  let U2 := (X2 * Z1Z1) % N
  let S1 := (Y1 * ((Z2 * Z2Z2) % N)) % N
  let S2 := (Y2 * ((Z1 * Z1Z1) % N)) % N
  let H := subMod U2 U1 N
  let R := subMod S2 S1 N
  let HH := (H * H) % N
  let HHH := (H * HH) % N
  let V := (U1 * HH) % N
  let X3 := subMod (subMod ((R * R) % N) HHH N) ((2 * V) % N) N
  let Y3 := subMod ((R * subMod V X3 N) % N) ((S1 * HHH) % N) N
  let Z3 := (H * ((Z1 * Z2) % N)) % N
  (X3, Y3, Z3)

private def jacMulGo (A N : ℕ) :
    ℕ → ℕ → (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ)
  | 0, k, _, acc => if k == 0 then acc else none
  | fuel + 1, k, base, acc =>
    if k == 0 then acc
    else if k == 1 then
      match acc with
      | none => some base
      | some P => some (jacAdd P base N)
    else
      let acc' := if k % 2 == 1 then
        match acc with
        | none => some base
        | some P => some (jacAdd P base N)
      else acc
      jacMulGo A N fuel (k / 2) (jacDbl base A N) acc'

private def shortW (p A B : ℕ) : Affine (ZMod p) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (A : ZMod p), a₆ := (B : ZMod p) }

private def JacRep {p A B : ℕ} [Fact p.Prime] (T : ℕ × ℕ × ℕ)
    (P : (shortW p A B).Point) : Prop :=
  (T.2.2 : ZMod p) ≠ 0 →
    ∃ h : (shortW p A B).Nonsingular
        ((T.1 : ZMod p) / (T.2.2 : ZMod p) ^ 2)
        ((T.2.1 : ZMod p) / (T.2.2 : ZMod p) ^ 3),
      P = Point.some _ _ h

private lemma jacRep_dbl {p N A B : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 0 < N) {T : ℕ × ℕ × ℕ} {P : (shortW p A B).Point}
    (hP : JacRep T P) : JacRep (jacDbl T A N) (P + P) := by
  rcases T with ⟨X, Y, Z⟩
  intro hZ3
  have hZ3' : (2 : ZMod p) * (Y : ZMod p) * (Z : ZMod p) ≠ 0 := by
    simpa [jacDbl, natCast_mod_eq hpN] using hZ3
  have h2Y : (2 : ZMod p) * (Y : ZMod p) ≠ 0 := left_ne_zero_of_mul hZ3'
  have h2 : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul h2Y
  have hY : (Y : ZMod p) ≠ 0 := right_ne_zero_of_mul h2Y
  have hZ : (Z : ZMod p) ≠ 0 := right_ne_zero_of_mul hZ3'
  obtain ⟨hns, rfl⟩ := hP hZ
  set x : ZMod p := (X : ZMod p) / (Z : ZMod p) ^ 2
  set y : ZMod p := (Y : ZMod p) / (Z : ZMod p) ^ 3
  have hnegY : ∀ u v : ZMod p, (shortW p A B).negY u v = -v := fun u v => by
    simp [shortW, Affine.negY]
  have hyneg : y ≠ (shortW p A B).negY x y := by
    rw [hnegY]
    intro heq
    apply h2Y
    have h2y : (2 : ZMod p) * y = 0 := by
      have : y + y = 0 := by linear_combination heq
      linear_combination this
    have hmul : (2 : ZMod p) * (Y : ZMod p) = (2 : ZMod p) * y * (Z : ZMod p) ^ 3 := by
      dsimp only [y]; field_simp [hZ]
    rw [hmul, h2y, zero_mul]
  have hadd := Point.add_self_of_Y_ne (h₁ := hns) hyneg
  generalize_proofs hns' at hadd
  have hZ3eq : ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) = 2 * (Y : ZMod p) * (Z : ZMod p) := by
    simp only [jacDbl, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_ofNat]
  have hX3eq : ((jacDbl (X, Y, Z) A N).1 : ZMod p) =
      (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) ^ 2 -
        2 * (4 * (X : ZMod p) * (Y : ZMod p) ^ 2) := by
    simp only [jacDbl, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat]
    ring
  have hY3eq : ((jacDbl (X, Y, Z) A N).2.1 : ZMod p) =
      (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) *
        (4 * (X : ZMod p) * (Y : ZMod p) ^ 2 - ((jacDbl (X, Y, Z) A N).1 : ZMod p)) -
        8 * (Y : ZMod p) ^ 4 := by
    simp only [jacDbl, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat]
    ring
  have hsl : (shortW p A B).slope x x y y =
      (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) /
        (2 * (Y : ZMod p) * (Z : ZMod p)) := by
    rw [Affine.slope, if_pos rfl, if_neg hyneg, hnegY]
    change (3 * x ^ 2 + 2 * 0 * x + (A : ZMod p) - 0 * y) / (y - -y) = _
    have hy2 : y - -y = 2 * y := by ring
    rw [hy2]
    have h2y : (2 : ZMod p) * y ≠ 0 := by
      dsimp only [y]; exact mul_ne_zero h2 (div_ne_zero hY (pow_ne_zero 3 hZ))
    have hden : (2 : ZMod p) * (Y : ZMod p) * (Z : ZMod p) ≠ 0 :=
      mul_ne_zero h2Y hZ
    rw [div_eq_div_iff h2y hden]
    have hxZ : x * (Z : ZMod p) ^ 2 = (X : ZMod p) := by
      dsimp only [x]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hZ)
    have hyZ : y * (Z : ZMod p) ^ 3 = (Y : ZMod p) := by
      dsimp only [y]; exact div_mul_cancel₀ _ (pow_ne_zero 3 hZ)
    apply mul_right_cancel₀ (pow_ne_zero 4 hZ)
    calc (3 * x ^ 2 + 2 * 0 * x + (A : ZMod p) - 0 * y) *
            (2 * (Y : ZMod p) * (Z : ZMod p)) * (Z : ZMod p) ^ 4
        = (3 * (x * (Z : ZMod p) ^ 2) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) *
            (2 * (Y : ZMod p) * (Z : ZMod p)) := by ring
      _ = (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) *
            (2 * (y * (Z : ZMod p) ^ 3) * (Z : ZMod p)) := by rw [hxZ, hyZ]
      _ = (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) *
            (2 * y) * (Z : ZMod p) ^ 4 := by ring
  have hXeq : (shortW p A B).addX x x ((shortW p A B).slope x x y y) =
      ((jacDbl (X, Y, Z) A N).1 : ZMod p) / ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) ^ 2 := by
    rw [Affine.addX, hsl, hX3eq, hZ3eq]
    change _ + 0 * _ - 0 - x - x = _
    dsimp only [x]
    field_simp [hZ, h2, hY]
    ring
  have hYeq : (shortW p A B).addY x x y ((shortW p A B).slope x x y y) =
      ((jacDbl (X, Y, Z) A N).2.1 : ZMod p) / ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) ^ 3 := by
    rw [Affine.addY, Affine.negAddY, hnegY, hXeq, hsl, hY3eq, hX3eq, hZ3eq]
    dsimp only [x, y]
    field_simp [hZ, h2, hY]
    ring
  have hns'' : (shortW p A B).Nonsingular
      (((jacDbl (X, Y, Z) A N).1 : ZMod p) / ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) ^ 2)
      (((jacDbl (X, Y, Z) A N).2.1 : ZMod p) / ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) ^ 3) := by
    rwa [hXeq, hYeq] at hns'
  refine ⟨hns'', ?_⟩
  rw [hadd]
  congr 1

private lemma jacRep_add {p N A B : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 0 < N)
    {T1 T2 : ℕ × ℕ × ℕ} {P1 P2 : (shortW p A B).Point}
    (hP1 : JacRep T1 P1) (hP2 : JacRep T2 P2) :
    JacRep (jacAdd T1 T2 N) (P1 + P2) := by
  rcases T1 with ⟨X1, Y1, Z1⟩
  rcases T2 with ⟨X2, Y2, Z2⟩
  intro hZ3
  have hZ3eq : ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) =
      ((X2 : ZMod p) * (Z1 : ZMod p) ^ 2 - (X1 : ZMod p) * (Z2 : ZMod p) ^ 2) *
        ((Z1 : ZMod p) * (Z2 : ZMod p)) := by
    simp only [jacAdd, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul]
    ring
  rw [hZ3eq] at hZ3
  have hHne : (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 - (X1 : ZMod p) * (Z2 : ZMod p) ^ 2 ≠ 0 :=
    left_ne_zero_of_mul hZ3
  have hZ12 : (Z1 : ZMod p) * (Z2 : ZMod p) ≠ 0 := right_ne_zero_of_mul hZ3
  have hZ1 : (Z1 : ZMod p) ≠ 0 := left_ne_zero_of_mul hZ12
  have hZ2 : (Z2 : ZMod p) ≠ 0 := right_ne_zero_of_mul hZ12
  obtain ⟨hns1, rfl⟩ := hP1 hZ1
  obtain ⟨hns2, rfl⟩ := hP2 hZ2
  set x1 : ZMod p := (X1 : ZMod p) / (Z1 : ZMod p) ^ 2
  set y1 : ZMod p := (Y1 : ZMod p) / (Z1 : ZMod p) ^ 3
  set x2 : ZMod p := (X2 : ZMod p) / (Z2 : ZMod p) ^ 2
  set y2 : ZMod p := (Y2 : ZMod p) / (Z2 : ZMod p) ^ 3
  have hxne : x1 ≠ x2 := by
    intro heq
    apply hHne
    have hmul : (X1 : ZMod p) * (Z2 : ZMod p) ^ 2 = (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 := by
      have : x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) =
          x2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) := by rw [heq]
      dsimp only [x1, x2] at this
      field_simp [hZ1, hZ2] at this
      linear_combination this
    linear_combination -hmul
  have hadd := Point.add_of_X_ne (h₁ := hns1) (h₂ := hns2) hxne
  generalize_proofs hns' at hadd
  set H : ZMod p := (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 - (X1 : ZMod p) * (Z2 : ZMod p) ^ 2
  set R : ZMod p := (Y2 : ZMod p) * (Z1 : ZMod p) ^ 3 - (Y1 : ZMod p) * (Z2 : ZMod p) ^ 3
  set U1 : ZMod p := (X1 : ZMod p) * (Z2 : ZMod p) ^ 2
  set S1 : ZMod p := (Y1 : ZMod p) * (Z2 : ZMod p) ^ 3
  have hHne' : H ≠ 0 := hHne
  have hZ3ne : H * ((Z1 : ZMod p) * (Z2 : ZMod p)) ≠ 0 := mul_ne_zero hHne' hZ12
  have hX3eq : ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).1 : ZMod p) =
      R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2 := by
    simp only [jacAdd, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_ofNat,
      H, R, U1]
    ring
  have hY3eq : ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.1 : ZMod p) =
      R * (U1 * H ^ 2 - (R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2)) - S1 * H ^ 3 := by
    simp only [jacAdd, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_ofNat,
      H, R, U1, S1]
    ring
  have hnegY : ∀ u v : ZMod p, (shortW p A B).negY u v = -v := fun u v => by
    simp [shortW, Affine.negY]
  have hsl : (shortW p A B).slope x1 x2 y1 y2 = R / (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) := by
    rw [Affine.slope, if_neg hxne]
    rw [div_eq_div_iff (sub_ne_zero.mpr hxne) hZ3ne]
    have hmul1 : (y1 - y2) * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3) = -R := by
      dsimp only [y1, y2, R]; field_simp [hZ1, hZ2]; ring
    have hmul2 : (x1 - x2) * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) = -H := by
      dsimp only [x1, x2, H]; field_simp [hZ1, hZ2]; ring
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hZ1) (pow_ne_zero 2 hZ2))
    calc (y1 - y2) * (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) *
            ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)
        = ((y1 - y2) * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3)) * H := by ring
      _ = (-R) * H := by rw [hmul1]
      _ = R * (-H) := by ring
      _ = R * ((x1 - x2) * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)) := by rw [hmul2]
      _ = R * (x1 - x2) * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) := by ring
  have hXeq : (shortW p A B).addX x1 x2 ((shortW p A B).slope x1 x2 y1 y2) =
      ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).1 : ZMod p) /
        ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) ^ 2 := by
    rw [Affine.addX, hsl, hX3eq, hZ3eq]
    change _ + 0 * _ - 0 - x1 - x2 = _
    have hx1 : x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) = U1 := by
      dsimp only [x1, U1]; field_simp [hZ1, hZ2]
    have hx2 : x2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) = U1 + H := by
      dsimp only [x2, U1, H]; field_simp [hZ1, hZ2]; ring
    rw [eq_div_iff (pow_ne_zero 2 hZ3ne)]
    have hden2 : (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) ^ 2 =
        H ^ 2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) := by ring
    calc ((R / (H * ((Z1 : ZMod p) * (Z2 : ZMod p)))) ^ 2 +
            0 * (R / (H * ((Z1 : ZMod p) * (Z2 : ZMod p)))) - 0 - x1 - x2) *
            (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) ^ 2
        = (R / (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) *
            (H * ((Z1 : ZMod p) * (Z2 : ZMod p)))) ^ 2 -
          H ^ 2 * (x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)) -
          H ^ 2 * (x2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)) := by
            rw [hden2]; ring
      _ = R ^ 2 - H ^ 2 * U1 - H ^ 2 * (U1 + H) := by
            rw [div_mul_cancel₀ R hZ3ne, hx1, hx2]
      _ = R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2 := by ring
  have hYeq : (shortW p A B).addY x1 x2 y1 ((shortW p A B).slope x1 x2 y1 y2) =
      ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.1 : ZMod p) /
        ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) ^ 3 := by
    rw [Affine.addY, Affine.negAddY, hnegY, hXeq, hsl, hY3eq, hX3eq, hZ3eq]
    have hx1 : x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) = U1 := by
      dsimp only [x1, U1]; field_simp [hZ1, hZ2]
    have hy1 : y1 * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3) = S1 := by
      dsimp only [y1, S1]; field_simp [hZ1, hZ2]
    rw [eq_div_iff (pow_ne_zero 3 hZ3ne)]
    set D := H * ((Z1 : ZMod p) * (Z2 : ZMod p))
    have hD : D ≠ 0 := hZ3ne
    have hD2 : D ^ 2 = H ^ 2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) := by
      dsimp only [D]; ring
    have hD3 : D ^ 3 = H ^ 3 * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3) := by
      dsimp only [D]; ring
    set X3 := R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2
    calc -(R / D * (X3 / D ^ 2 - x1) + y1) * D ^ 3
        = (R / D * D) * (x1 * D ^ 2 - (X3 / D ^ 2 * D ^ 2)) - y1 * D ^ 3 := by ring
      _ = R * (x1 * D ^ 2 - X3) - y1 * D ^ 3 := by
            rw [div_mul_cancel₀ R hD, div_mul_cancel₀ X3 (pow_ne_zero 2 hD)]
      _ = R * (H ^ 2 * (x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)) - X3) -
            H ^ 3 * (y1 * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3)) := by
            rw [hD2, hD3]; ring
      _ = R * (U1 * H ^ 2 - X3) - S1 * H ^ 3 := by rw [hx1, hy1]; ring
  have hns'' : (shortW p A B).Nonsingular
      (((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).1 : ZMod p) /
        ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) ^ 2)
      (((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.1 : ZMod p) /
        ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) ^ 3) := by
    rwa [hXeq, hYeq] at hns'
  refine ⟨hns'', ?_⟩
  rw [hadd]
  congr 1

private lemma jacRep_mulGo {p N A B : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 0 < N) :
    ∀ (fuel k : ℕ) (base : ℕ × ℕ × ℕ) (acc : Option (ℕ × ℕ × ℕ))
      (P_base P_acc : (shortW p A B).Point) (out : ℕ × ℕ × ℕ),
      JacRep base P_base →
      (match acc with | none => P_acc = 0 | some T => JacRep T P_acc) →
      jacMulGo A N fuel k base acc = some out →
      JacRep out (P_acc + k • P_base) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k base acc Pb Pa out _ hacc h
    dsimp only [jacMulGo] at h
    by_cases hk : k = 0
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases acc with
      | none => exact absurd h (by simp)
      | some T =>
        injection h with hT; subst hT
        simpa using hacc
    · simp [hk] at h
  | succ fuel ih =>
    intro k base acc Pb Pa out hb hacc h
    dsimp only [jacMulGo] at h
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases acc with
      | none => exact absurd h (by simp)
      | some T =>
        injection h with hT; subst hT
        simpa using hacc
    · have hb0 : (k == 0) = false := beq_false_of_ne hk0
      rw [hb0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hk1 : k = 1
      · subst hk1
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases acc with
        | none =>
          injection h with hT; subst hT
          simpa [hacc] using hb
        | some T =>
          injection h with hT; subst hT
          simpa using jacRep_add hpN hN hacc hb
      · have hb1 : (k == 1) = false := beq_false_of_ne hk1
        rw [hb1] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hdbl : JacRep (jacDbl base A N) (Pb + Pb) := jacRep_dbl hpN hN hb
        have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        by_cases hodd : k % 2 = 1
        · have hbo : (k % 2 == 1) = true := beq_iff_eq.mpr hodd
          rw [hbo] at h
          simp only [↓reduceIte] at h
          have hsmul : Pa + k • Pb = (Pa + Pb) + (k / 2) • (Pb + Pb) := by
            rw [← two_smul ℕ Pb, ← mul_nsmul, add_assoc]
            conv_lhs => rw [hdiv, hodd, add_nsmul, one_nsmul, add_comm ((2 * (k / 2)) • Pb)]
          rw [hsmul]
          cases acc with
          | none =>
            have hPa0 : Pa = 0 := hacc
            have hacc' : JacRep base (Pa + Pb) := by simpa [hPa0] using hb
            exact ih (k / 2) (jacDbl base A N) (some base) (Pb + Pb) (Pa + Pb) out hdbl hacc' h
          | some T =>
            have hacc' : JacRep (jacAdd T base N) (Pa + Pb) := jacRep_add hpN hN hacc hb
            exact ih (k / 2) (jacDbl base A N) (some (jacAdd T base N)) (Pb + Pb) (Pa + Pb) out
              hdbl hacc' h
        · have hbo : (k % 2 == 1) = false := beq_false_of_ne hodd
          rw [hbo] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hev : k % 2 = 0 := by omega
          have hsmul : Pa + k • Pb = Pa + (k / 2) • (Pb + Pb) := by
            rw [← two_smul ℕ Pb, ← mul_nsmul]
            conv_lhs => rw [hdiv, hev, add_zero]
          rw [hsmul]
          exact ih (k / 2) (jacDbl base A N) acc (Pb + Pb) Pa out hdbl hacc h

private lemma card_point_le_two_mul_add_one (p A B : ℕ) [Fact p.Prime] :
    Finite (shortW p A B).Point ∧ Nat.card (shortW p A B).Point ≤ 2 * p + 1 := by
  classical
  set W := shortW p A B
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p))
  let f : W.Point → Option S
    | Point.zero => none
    | Point.some x y h =>
      some ⟨(x, y), by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq := (W.equation_iff x y).mp h.1
        simp only [W, shortW, zero_mul, add_zero] at heq
        exact heq⟩
  have hfinj : Function.Injective f := by
    intro P1 P2 h
    cases P1 with
    | zero =>
      cases P2 with
      | zero => rfl
      | some _ _ _ => simp [f] at h
    | some x1 y1 h1 =>
      cases P2 with
      | zero => simp [f] at h
      | some x2 y2 h2 =>
        simp only [f, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
  have hfin : Finite W.Point := Finite.of_injective f hfinj
  refine ⟨hfin, ?_⟩
  have hle1 : Nat.card W.Point ≤ Nat.card (Option S) :=
    Nat.card_le_card_of_injective f hfinj
  have hopt : Nat.card (Option S) = S.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  have hS : S.card ≤ 2 * p := by
    let fiber (x : ZMod p) : Finset (ZMod p) :=
      Finset.univ.filter (fun y => y ^ 2 = x ^ 3 + (A : ZMod p) * x + (B : ZMod p))
    have hfib : ∀ x : ZMod p, (fiber x).card ≤ 2 := by
      intro x
      by_cases hne : (fiber x).Nonempty
      · obtain ⟨y0, hy0⟩ := hne
        have hy0' : y0 ^ 2 = x ^ 3 + (A : ZMod p) * x + (B : ZMod p) := (Finset.mem_filter.mp hy0).2
        have hsub : fiber x ⊆ ({y0, -y0} : Finset (ZMod p)) := by
          intro y hy
          have hy' : y ^ 2 = y0 ^ 2 := ((Finset.mem_filter.mp hy).2).trans hy0'.symm
          have hfac : (y - y0) * (y + y0) = 0 := by linear_combination hy'
          rcases mul_eq_zero.mp hfac with h1 | h2
          · simp [sub_eq_zero.mp h1]
          · simp [eq_neg_of_add_eq_zero_left h2]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hSsub : S ⊆ Finset.univ.biUnion (fun x : ZMod p => (fiber x).image (fun y => (x, y))) := by
      intro xy hxy
      rw [Finset.mem_biUnion]
      refine ⟨xy.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨xy.2, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩
    calc S.card
        ≤ (Finset.univ.biUnion (fun x : ZMod p => (fiber x).image (fun y => (x, y)))).card :=
          Finset.card_le_card hSsub
      _ ≤ ∑ x : ZMod p, ((fiber x).image (fun y => (x, y))).card := Finset.card_biUnion_le
      _ ≤ ∑ x : ZMod p, (fiber x).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _x : ZMod p, 2 := Finset.sum_le_sum fun x _ => hfib x
      _ = 2 * p := by simp [ZMod.card, mul_comm]
  omega

private lemma ecpp_prime {N A B x y m q invZ : ℕ}
    (hq : q.Prime) (hN5 : 5 ≤ N) (hN2 : N % 2 ≠ 0) (hN3 : N % 3 ≠ 0)
    (hq3 : 3 ≤ q) (hqOdd : q % 2 = 1) (hqBound : 4 * N < (q - 1) * (q - 1))
    (hcurve : (y * y) % N = (x * x * x + A * x + B) % N)
    (_hm1 : 1 ≤ m)
    {TQ T1 : ℕ × ℕ × ℕ}
    (hQ : jacMulGo A N 700 m (x % N, y % N, 1) none = some TQ)
    (hQ1 : jacMulGo A N 700 (q / 2) TQ none = some T1)
    (hXeq : (T1.1 * ((jacAdd T1 TQ N).2.2 * (jacAdd T1 TQ N).2.2 % N)) % N =
            ((jacAdd T1 TQ N).1 * (T1.2.2 * T1.2.2 % N)) % N)
    (hYeq : (T1.2.1 * ((jacAdd T1 TQ N).2.2 * ((jacAdd T1 TQ N).2.2 * (jacAdd T1 TQ N).2.2 % N) % N) +
             (jacAdd T1 TQ N).2.1 * (T1.2.2 * (T1.2.2 * T1.2.2 % N) % N)) % N = 0)
    (hinv : (((((4 * (((A * A) % N * A) % N) + 27 * ((B * B) % N)) % N * TQ.2.2) % N *
               T1.2.2) % N * (jacAdd T1 TQ N).2.2) % N * invZ) % N = 1) :
    Nat.Prime N := by
  by_contra hnp
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hpSq : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hp_ne2 : p ≠ 2 := by
    intro h2; rw [h2] at hpN; exact hN2 (Nat.mod_eq_zero_of_dvd hpN)
  have hp_ne3 : p ≠ 3 := by
    intro h3; rw [h3] at hpN; exact hN3 (Nat.mod_eq_zero_of_dvd hpN)
  have hprod_ne := ne_zero_of_mul_mod_eq_one hpN hinv
  simp only [natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hprod_ne
  set T2 := jacAdd T1 TQ N
  have hZ2_ne : (T2.2.2 : ZMod p) ≠ 0 := right_ne_zero_of_mul hprod_ne
  have h123 : ((4 * ((A : ZMod p) * (A : ZMod p) * (A : ZMod p)) +
      27 * ((B : ZMod p) * (B : ZMod p))) * (TQ.2.2 : ZMod p) * (T1.2.2 : ZMod p)) ≠ 0 :=
    left_ne_zero_of_mul hprod_ne
  have hZ1_ne : (T1.2.2 : ZMod p) ≠ 0 := right_ne_zero_of_mul h123
  have h12 : (4 * ((A : ZMod p) * (A : ZMod p) * (A : ZMod p)) +
      27 * ((B : ZMod p) * (B : ZMod p))) * (TQ.2.2 : ZMod p) ≠ 0 :=
    left_ne_zero_of_mul h123
  have hZQ_ne : (TQ.2.2 : ZMod p) ≠ 0 := right_ne_zero_of_mul h12
  have hΔ427 : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 ≠ 0 := by
    convert left_ne_zero_of_mul h12 using 1
    ring
  set W := shortW p A B
  have hΔ_ne : W.Δ ≠ 0 := by
    have hΔeq : W.Δ = (-16 : ZMod p) * (4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2) := by
      simp only [W, shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
      ring
    rw [hΔeq]
    refine mul_ne_zero ?_ hΔ427
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd
      have := hp.two_le
      omega
    have h16 : (-16 : ZMod p) = -((2 : ZMod p) ^ 4) := by norm_num
    rw [h16]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  have hEqP : W.Equation (x : ZMod p) (y : ZMod p) := by
    rw [W.equation_iff]
    simp only [W, shortW, zero_mul, add_zero]
    have h1 := congrArg (Nat.cast (R := ZMod p)) hcurve
    simp only [natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_add] at h1
    linear_combination h1
  have hnsP : W.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (W.equation_iff_nonsingular_of_Δ_ne_zero hΔ_ne).mp hEqP
  let P : W.Point := Point.some (x : ZMod p) (y : ZMod p) hnsP
  have hrepP : JacRep (x % N, y % N, 1) P := by
    intro _
    have hx : ((x % N : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) ^ 2 = (x : ZMod p) := by
      simp [natCast_mod_eq hpN]
    have hy : ((y % N : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) ^ 3 = (y : ZMod p) := by
      simp [natCast_mod_eq hpN]
    refine ⟨by rwa [hx, hy], ?_⟩
    simp only [P, hx, hy]
  have hrepQ : JacRep TQ (m • P) := by
    simpa using jacRep_mulGo hpN (by omega) 700 m (x % N, y % N, 1) none P 0 TQ hrepP rfl hQ
  obtain ⟨hnsQ, hQ_eq⟩ := hrepQ hZQ_ne
  have hQ_ne0 : m • P ≠ 0 := by rw [hQ_eq]; exact Point.some_ne_zero _
  have hrepQ1 : JacRep T1 ((q / 2) • (m • P)) := by
    simpa using jacRep_mulGo hpN (by omega) 700 (q / 2) TQ none (m • P) 0 T1 hrepQ rfl hQ1
  have hrepQ2 : JacRep T2 ((q / 2) • (m • P) + m • P) :=
    jacRep_add hpN (by omega) hrepQ1 hrepQ
  obtain ⟨hns1, hQ1_eq⟩ := hrepQ1 hZ1_ne
  obtain ⟨hns2, hQ2_eq⟩ := hrepQ2 hZ2_ne
  have hx12 : (T1.1 : ZMod p) / (T1.2.2 : ZMod p) ^ 2 = (T2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 2 := by
    have h1 := congrArg (Nat.cast (R := ZMod p)) hXeq
    simp only [natCast_mod_eq hpN, Nat.cast_mul] at h1
    field_simp [hZ1_ne, hZ2_ne]
    linear_combination h1
  have hy12 : (T1.2.1 : ZMod p) / (T1.2.2 : ZMod p) ^ 3 =
      W.negY ((T2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 2) ((T2.2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 3) := by
    have hneg : W.negY ((T2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 2)
        ((T2.2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 3) =
        -((T2.2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 3) := by
      simp [W, shortW, Affine.negY]
    rw [hneg]
    have h1 := congrArg (Nat.cast (R := ZMod p)) hYeq
    simp only [natCast_mod_eq hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at h1
    field_simp [hZ1_ne, hZ2_ne]
    linear_combination h1
  have hqQ : q • (m • P) = 0 := by
    have hqsplit : q = q / 2 + (q / 2 + 1) := by omega
    rw [hqsplit, add_nsmul, add_nsmul, one_nsmul, hQ2_eq, hQ1_eq]
    exact Point.add_of_Y_eq hx12 hy12
  have : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf (m • P) = q := addOrderOf_eq_prime hqQ hQ_ne0
  obtain ⟨hfin, hcard_le⟩ := card_point_le_two_mul_add_one p A B
  let : Fintype W.Point := Fintype.ofFinite W.Point
  have hdvd : q ∣ Fintype.card W.Point := hord ▸ addOrderOf_dvd_card
  have hpos : 0 < Fintype.card W.Point := Fintype.card_pos_iff.mpr ⟨0⟩
  have hq_le : q ≤ 2 * p + 1 := by
    calc q ≤ Fintype.card W.Point := Nat.le_of_dvd hpos hdvd
      _ = Nat.card W.Point := (Nat.card_eq_fintype_card).symm
      _ ≤ 2 * p + 1 := hcard_le
  have hqm1 : q - 1 ≤ 2 * p := by omega
  have hsq : (q - 1) * (q - 1) ≤ 4 * (p * p) := by
    calc (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hqm1 hqm1
      _ = 4 * (p * p) := by ring
  omega

/- ### Part 5: Certificate datatype & verified checker -/

private inductive Cert where
  | small (N : ℕ)
  | pock (N F R invR : ℕ) (wits : List (ℕ × ℕ × ℕ))
  | ecpp (N A B x y m qIdx invZ : ℕ)

private def Cert.val : Cert → ℕ
  | .small N => N
  | .pock N _ _ _ _ => N
  | .ecpp N _ _ _ _ _ _ _ => N

private def getCert (cs : List (List Cert)) (i : ℕ) : Cert :=
  (cs.getD (i / 50) []).getD (i % 50) (.small 0)

private def getVal (cs : List (List Cert)) (i : ℕ) : ℕ :=
  (getCert cs i).val

private def checkPockWits (cs : List (List Cert)) (idx N : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], _, prodF, prodR => some (prodF, prodR)
  | (qIdx, e, a) :: rest, prevQ, prodF, prodR =>
    if qIdx < idx then
      let q := getVal cs qIdx
      if prevQ < q && 1 ≤ e then
        if modPow a (N - 1) N == some 1 then
          match modPow a ((N - 1) / q) N with
          | some r =>
            if 1 ≤ r then
              checkPockWits cs idx N rest q (prodF * q ^ e) ((prodR * (r - 1)) % N)
            else none
          | none => none
        else none
      else none
    else none

private def checkCert (cs : List (List Cert)) (idx : ℕ) (c : Cert) : Bool :=
  match c with
  | .small N => decide (2 ≤ N) && noDivFrom N 100 2
  | .pock N F R invR wits =>
    if decide (2 ≤ N ∧ 1 ≤ R ∧ N = F * R + 1 ∧ N < F * F) then
      match checkPockWits cs idx N wits 0 1 1 with
      | some (prodF, prodR) => (prodF == F) && ((prodR * invR) % N == 1)
      | none => false
    else false
  | .ecpp N A B x y m qIdx invZ =>
    if decide (qIdx < idx) then
      let q := getVal cs qIdx
      if decide (5 ≤ N ∧ N % 2 ≠ 0 ∧ N % 3 ≠ 0 ∧ 3 ≤ q ∧ q % 2 = 1 ∧
          4 * N < (q - 1) * (q - 1) ∧ 1 ≤ m ∧
          (y * y) % N = (x * x * x + A * x + B) % N) then
        match jacMulGo A N 700 m (x % N, y % N, 1) none with
        | some TQ =>
          match jacMulGo A N 700 (q / 2) TQ none with
          | some T1 =>
            let T2 := jacAdd T1 TQ N
            let delta := (4 * (((A * A) % N * A) % N) + 27 * ((B * B) % N)) % N
            let prodZ := ((((delta * TQ.2.2) % N) * T1.2.2) % N * T2.2.2) % N
            ((T1.1 * ((T2.2.2 * T2.2.2) % N)) % N == (T2.1 * ((T1.2.2 * T1.2.2) % N)) % N) &&
            ((T1.2.1 * ((T2.2.2 * ((T2.2.2 * T2.2.2) % N)) % N) +
              T2.2.1 * ((T1.2.2 * ((T1.2.2 * T1.2.2) % N)) % N)) % N == 0) &&
            ((prodZ * invZ) % N == 1)
          | none => false
        | none => false
      else false
    else false

private lemma checkPockWits_dvd_and_zero (cs : List (List Cert)) (idx N p : ℕ) (hpN : p ∣ N) :
    ∀ (ws : List (ℕ × ℕ × ℕ)) (pq pf pr of_ or_ : ℕ),
      checkPockWits cs idx N ws pq pf pr = some (of_, or_) →
      pf ∣ of_ ∧ ((pr : ZMod p) = 0 → (or_ : ZMod p) = 0) := by
  intro ws
  induction ws with
  | nil =>
    intro pq pf pr of_ or_ hw
    simp only [checkPockWits, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    exact ⟨dvd_refl _, id⟩
  | cons w' ws' ih' =>
    rcases w' with ⟨qi', e', a'⟩
    intro pq pf pr of_ or_ hw
    dsimp only [checkPockWits] at hw
    by_cases c1 : qi' < idx
    · rw [if_pos c1] at hw
      by_cases c2 : (pq < getVal cs qi' && 1 ≤ e') = true
      · rw [if_pos c2] at hw
        by_cases c3 : (modPow a' (N - 1) N == some 1) = true
        · rw [if_pos c3] at hw
          cases hm' : modPow a' ((N - 1) / getVal cs qi') N with
          | none => rw [hm'] at hw; exact absurd hw (by simp)
          | some r' =>
            rw [hm'] at hw
            dsimp only at hw
            by_cases c4 : 1 ≤ r'
            · rw [if_pos c4] at hw
              obtain ⟨hd, hz⟩ := ih' _ _ _ _ _ hw
              refine ⟨dvd_trans (dvd_mul_right pf _) hd, fun hpr0 => hz ?_⟩
              rw [natCast_mod_eq hpN, Nat.cast_mul, hpr0, zero_mul]
            · rw [if_neg c4] at hw; exact absurd hw (by simp)
        · rw [if_neg c3] at hw; exact absurd hw (by simp)
      · rw [if_neg c2] at hw; exact absurd hw (by simp)
    · rw [if_neg c1] at hw; exact absurd hw (by simp)

private lemma checkPockWits_sound (cs : List (List Cert)) (idx N p : ℕ) [Fact p.Prime]
    (hprev : ∀ j < idx, Nat.Prime (getVal cs j))
    (hpN : p ∣ N) (hN : 2 ≤ N) :
    ∀ (wits : List (ℕ × ℕ × ℕ)) (prevQ prodF prodR outF outR : ℕ),
      (∀ q : ℕ, q.Prime → q ∣ prodF → q ≤ prevQ) →
      prodF ∣ p - 1 →
      checkPockWits cs idx N wits prevQ prodF prodR = some (outF, outR) →
      outF ∣ N - 1 →
      (outR : ZMod p) ≠ 0 →
      outF ∣ p - 1 := by
  intro wits
  induction wits with
  | nil =>
    intro prevQ prodF prodR outF outR _ hFdvd h _ _
    simp only [checkPockWits, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact hFdvd
  | cons w rest ih =>
    rcases w with ⟨qIdx, e, a⟩
    intro prevQ prodF prodR outF outR hbound hFdvd h houtF houtR
    dsimp only [checkPockWits] at h
    by_cases hqi : qIdx < idx
    · rw [if_pos hqi] at h
      by_cases hqe_b : (prevQ < getVal cs qIdx && 1 ≤ e) = true
      · rw [if_pos hqe_b] at h
        have hqe : prevQ < getVal cs qIdx ∧ 1 ≤ e := by
          simpa [Bool.and_eq_true] using hqe_b
        by_cases hpow1_b : (modPow a (N - 1) N == some 1) = true
        · rw [if_pos hpow1_b] at h
          have hpow1 : modPow a (N - 1) N = some 1 := beq_iff_eq.mp hpow1_b
          cases hmq : modPow a ((N - 1) / getVal cs qIdx) N with
          | none => rw [hmq] at h; exact absurd h (by simp)
          | some r =>
            rw [hmq] at h
            dsimp only at h
            by_cases hr1 : 1 ≤ r
            · rw [if_pos hr1] at h
              set q := getVal cs qIdx
              have hqP : q.Prime := hprev qIdx hqi
              obtain ⟨hpf_dvd, hzero⟩ := checkPockWits_dvd_and_zero cs idx N p hpN rest q
                (prodF * q ^ e) ((prodR * (r - 1)) % N) outF outR h
              have hr_ne0 : ((r - 1 : ℕ) : ZMod p) ≠ 0 := by
                intro h0
                apply houtR
                apply hzero
                rw [natCast_mod_eq hpN, Nat.cast_mul, h0, mul_zero]
              have hqe_dvd_N : q ^ e ∣ N - 1 :=
                dvd_trans (dvd_mul_left (q ^ e) prodF) (dvd_trans hpf_dvd houtF)
              have hqe_dvd_p : q ^ e ∣ p - 1 :=
                pocklington_pow_dvd hpN hN hqP hqe_dvd_N hpow1 hmq hr1 hr_ne0
              have hcop : Nat.Coprime prodF (q ^ e) := by
                refine (hqP.coprime_iff_not_dvd.mpr fun hd => ?_).symm.pow_right e
                have hle := hbound q hqP hd
                omega
              have hmul_dvd : prodF * q ^ e ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd hFdvd hqe_dvd_p
              have hbound' : ∀ q' : ℕ, q'.Prime → q' ∣ prodF * q ^ e → q' ≤ q := by
                intro q' hq' hd
                rcases hq'.dvd_mul.mp hd with h1 | h2
                · exact le_trans (hbound q' hq' h1) hqe.1.le
                · have hdq : q' ∣ q := hq'.dvd_of_dvd_pow h2
                  rw [(Nat.prime_dvd_prime_iff_eq hq' hqP).mp hdq]
              exact ih q (prodF * q ^ e) ((prodR * (r - 1)) % N) outF outR hbound' hmul_dvd h
                houtF houtR
            · rw [if_neg hr1] at h; exact absurd h (by simp)
        · rw [if_neg hpow1_b] at h; exact absurd h (by simp)
      · rw [if_neg hqe_b] at h; exact absurd h (by simp)
    · rw [if_neg hqi] at h; exact absurd h (by simp)

private lemma checkCert_sound (cs : List (List Cert)) (idx : ℕ) (c : Cert)
    (hprev : ∀ j < idx, Nat.Prime (getVal cs j))
    (hchk : checkCert cs idx c = true) : Nat.Prime c.val := by
  cases c with
  | small N =>
    dsimp only [Cert.val]
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact prime_of_small hchk.1 hchk.2
  | pock N F R invR wits =>
    dsimp only [Cert.val]
    dsimp only [checkCert] at hchk
    by_cases hcond : 2 ≤ N ∧ 1 ≤ R ∧ N = F * R + 1 ∧ N < F * F
    · have hdb : decide (2 ≤ N ∧ 1 ≤ R ∧ N = F * R + 1 ∧ N < F * F) = true :=
        decide_eq_true hcond
      rw [hdb, if_pos rfl] at hchk
      rcases hcond with ⟨hN2, hR1, hNR, hF2⟩
      cases hcw : checkPockWits cs idx N wits 0 1 1 with
      | none => rw [hcw] at hchk; exact absurd hchk Bool.false_ne_true
      | some fr =>
        rcases fr with ⟨prodF, prodR⟩
        rw [hcw] at hchk
        dsimp only at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨rfl, hinv⟩
        by_contra hnp
        let p := N.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have : Fact p.Prime := ⟨hp⟩
        have hpN : p ∣ N := Nat.minFac_dvd N
        have hpSq : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
        have hprodR_ne : (prodR : ZMod p) ≠ 0 := ne_zero_of_mul_mod_eq_one hpN hinv
        have hF_dvd_N1 : prodF ∣ N - 1 := ⟨R, by rw [hNR]; simp⟩
        have hF_dvd_p1 : prodF ∣ p - 1 :=
          checkPockWits_sound cs idx N p hprev hpN hN2 wits 0 1 1 prodF prodR
            (fun q hq hd => absurd (Nat.le_of_dvd (by decide) hd) (by have := hq.two_le; omega))
            (one_dvd _) hcw hF_dvd_N1 hprodR_ne
        have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
        have hF_le : prodF ≤ p - 1 := Nat.le_of_dvd hp1_pos hF_dvd_p1
        have hF_lt : prodF < p := by omega
        have : prodF * prodF < p * p := Nat.mul_lt_mul'' hF_lt hF_lt
        omega
    · have hdb : decide (2 ≤ N ∧ 1 ≤ R ∧ N = F * R + 1 ∧ N < F * F) = false :=
        decide_eq_false hcond
      rw [hdb] at hchk
      simp at hchk
  | ecpp N A B x y m qIdx invZ =>
    dsimp only [Cert.val]
    dsimp only [checkCert] at hchk
    by_cases hqi : qIdx < idx
    · rw [decide_eq_true hqi, if_pos rfl] at hchk
      set q := getVal cs qIdx
      by_cases hcond : 5 ≤ N ∧ N % 2 ≠ 0 ∧ N % 3 ≠ 0 ∧ 3 ≤ q ∧ q % 2 = 1 ∧
          4 * N < (q - 1) * (q - 1) ∧ 1 ≤ m ∧
          (y * y) % N = (x * x * x + A * x + B) % N
      · rw [decide_eq_true hcond, if_pos rfl] at hchk
        rcases hcond with ⟨hN5, hN2, hN3, hq3, hqOdd, hqBound, hm1, hcurve⟩
        cases hQ : jacMulGo A N 700 m (x % N, y % N, 1) none with
        | none => rw [hQ] at hchk; exact absurd hchk Bool.false_ne_true
        | some TQ =>
          rw [hQ] at hchk
          dsimp only at hchk
          cases hQ1 : jacMulGo A N 700 (q / 2) TQ none with
          | none => rw [hQ1] at hchk; exact absurd hchk Bool.false_ne_true
          | some T1 =>
            rw [hQ1] at hchk
            dsimp only at hchk
            simp only [Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨hXeq, hYeq⟩, hinv⟩
            exact ecpp_prime (hprev qIdx hqi) hN5 hN2 hN3 hq3 hqOdd hqBound hcurve hm1
              hQ hQ1 hXeq hYeq hinv
      · rw [decide_eq_false hcond] at hchk; simp at hchk
    · rw [decide_eq_false hqi] at hchk; simp at hchk

private def checkRange (cs : List (List Cert)) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, k + 1 => checkCert cs i (getCert cs i) && checkRange cs (i + 1) k

private lemma checkRange_sound (cs : List (List Cert)) :
    ∀ (k i : ℕ), checkRange cs i k = true →
      ∀ j, i ≤ j → j < i + k → checkCert cs j (getCert cs j) = true := by
  intro k
  induction k with
  | zero => intro i _ j h1 h2; omega
  | succ k ih =>
    intro i h j h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (i + 1) h.2 j hlt (by omega)

private lemma all_primes_of_checks (cs : List (List Cert)) (n : ℕ)
    (h : ∀ j < n, checkCert cs j (getCert cs j) = true) :
    ∀ j < n, Nat.Prime (getVal cs j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjn
    exact checkCert_sound cs j (getCert cs j) (fun i hij => ih i hij (lt_trans hij hjn))
      (h j hjn)

/- ### Part 6: Target verifier for `m ∈ [30, 330]` -/

private def checkTargets (cs : List (List Cert)) (nCerts : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (m, n, idx) :: rest =>
    decide (1 ≤ n ∧ idx < nCerts) &&
    (fibAux (m + n) 0 1 - fibAux n 0 1 == getVal cs idx) &&
    checkTargets cs nCerts rest

private lemma checkTargets_sound (cs : List (List Cert)) (nCerts : ℕ)
    (hP : ∀ j < nCerts, Nat.Prime (getVal cs j)) :
    ∀ (ts : List (ℕ × ℕ × ℕ)), checkTargets cs nCerts ts = true →
      ∀ m n idx, (m, n, idx) ∈ ts → 1 ≤ n ∧ (Nat.fib (m + n) - Nat.fib n).Prime := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ hm; simp at hm
  | cons t rest ih =>
    rcases t with ⟨m0, n0, idx0⟩
    intro h m n idx hm
    simp only [checkTargets, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · injection heq with hm0 h2
      injection h2 with hn0 hidx0
      subst hm0; subst hn0; subst hidx0
      refine ⟨h.1.1.1, ?_⟩
      rw [← fibAux_zero (m + n), ← fibAux_zero n, h.1.2]
      exact hP idx h.1.1.2
    · exact ih h.2 m n idx hrest

private def hasTarget (ts : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  ts.any (fun t => t.1 == m)

private def checkAllAdmissible (ts : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | m, k + 1 =>
    (if m % 2 != 0 && m % 3 != 0 then hasTarget ts m else true) &&
    checkAllAdmissible ts (m + 1) k

private lemma checkAllAdmissible_sound (ts : List (ℕ × ℕ × ℕ)) :
    ∀ (k m0 : ℕ), checkAllAdmissible ts m0 k = true →
      ∀ m, m0 ≤ m → m < m0 + k → ¬ 2 ∣ m → ¬ 3 ∣ m →
        ∃ n idx, (m, n, idx) ∈ ts := by
  intro k
  induction k with
  | zero => intro m0 _ m h1 h2 _ _; omega
  | succ k ih =>
    intro m0 h m h1 h2 hd2 hd3
    simp only [checkAllAdmissible, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · have hm2 : m0 % 2 ≠ 0 := fun h0 => hd2 (Nat.dvd_of_mod_eq_zero h0)
      have hm3 : m0 % 3 ≠ 0 := fun h0 => hd3 (Nat.dvd_of_mod_eq_zero h0)
      have hcond : (m0 % 2 != 0) = true ∧ (m0 % 3 != 0) = true := by
        rw [bne_iff_ne, bne_iff_ne]
        exact ⟨hm2, hm3⟩
      have hhas : hasTarget ts m0 = true := by
        have h1' := h.1
        rw [if_pos hcond] at h1'
        exact h1'
      simp only [hasTarget, List.any_eq_true, beq_iff_eq] at hhas
      rcases hhas with ⟨⟨m', n, idx⟩, hmem, hm'⟩
      dsimp only at hm'
      subst hm'
      exact ⟨n, idx, hmem⟩
    · exact ih (m0 + 1) h.2 m hlt (by omega) hd2 hd3

/- ### Part 7: Certified DAG table and kernel verification -/

private def certC0 : List Cert := [
  .small 2,
  .small 7,
  .small 397,
  .small 3,
  .small 17,
  .small 2311,
  .pock 235723 235722 1 93488 [(0, 1, 2), (3, 1, 2), (4, 1, 2), (5, 1, 2)],
  .pock 2620296869 2620296868 1 1524348050 [(0, 2, 2), (1, 1, 2), (2, 1, 2), (6, 1, 2)],
  .ecpp 679891411787178541 2 0 1 566554887699199205 259471138 7 429598935049439141,
  .small 11,
  .small 193,
  .pock 2971214929 305712 9719 860448858 [(0, 4, 13), (3, 2, 2), (9, 1, 3), (10, 1, 2)],
  .small 13,
  .small 19,
  .small 1021,
  .pock 591286718933 7061236 83737 287040987694 [(0, 2, 2), (1, 1, 2), (12, 1, 2), (13, 1, 2), (14, 1, 2)],
  .small 1031,
  .pock 20365011019 204138 99761 273483628 [(0, 1, 2), (3, 2, 2), (9, 1, 2), (16, 1, 2)],
  .small 23,
  .small 59,
  .pock 1381427 2714 509 951721 [(0, 1, 2), (18, 1, 2), (19, 1, 2)],
  .pock 309439649 309439648 1 207459784 [(0, 5, 3), (1, 1, 2), (20, 1, 2)],
  .ecpp 14472334009745869 2975573781182455 13615654381407186 2 2651581888685245 46769488 21 13668915887635527,
  .small 71,
  .small 31,
  .pock 2704937 3224 839 120918 [(0, 3, 3), (12, 1, 2), (24, 1, 2)],
  .pock 16229623 16229622 1 5054278 [(0, 1, 3), (3, 1, 2), (25, 1, 2)],
  .pock 16132245263 16132245262 1 6988116296 [(0, 1, 5), (1, 1, 5), (23, 1, 2), (26, 1, 2)],
  .pock 225851433683 225851433682 1 58203343495 [(0, 1, 2), (1, 1, 2), (27, 1, 2)],
  .small 5,
  .small 29,
  .small 269,
  .small 113,
  .pock 1102429 4068 271 239578 [(0, 2, 2), (3, 2, 2), (32, 1, 2)],
  .pock 593106803 593106802 1 375483998 [(0, 1, 2), (31, 1, 2), (33, 1, 2)],
  .pock 1548008755831 1548008755830 1 1149132351573 [(0, 1, 3), (3, 2, 2), (29, 1, 2), (30, 1, 2), (34, 1, 2)],
  .small 103,
  .pock 1083704201 638600 1697 77895261 [(0, 3, 3), (29, 2, 2), (24, 1, 2), (36, 1, 2)],
  .ecpp 1304969544917711 333857700403732 1123012753578179 1 419973401089528 1204175 37 1193859320051365,
  .pock 836191 5130 163 19244 [(0, 1, 3), (3, 3, 5), (29, 1, 3), (13, 1, 3)],
  .pock 83619101 83619100 1 19806228 [(0, 2, 2), (29, 2, 3), (39, 1, 2)],
  .ecpp 498454011877667 367426224713892 489901632951856 3 116689682444293 5961007 40 226207263641374,
  .small 61,
  .small 647,
  .pock 363333203 78934 4603 121532660 [(0, 1, 2), (42, 1, 2), (43, 1, 2)],
  .pock 726666407 726666406 1 605555339 [(0, 1, 5), (44, 1, 2)],
  .ecpp 5527939700882173 3555984602906658 2370656401937772 1 4403377056401861 7607259 45 1375893267778034,
  .small 79,
  .small 2297,
  .pock 151603 151602 1 25743 [(0, 1, 2), (3, 1, 2), (9, 1, 2), (48, 1, 2)]
]

private def certC1 : List Cert := [
  .pock 47906549 47906548 1 43234419 [(0, 2, 2), (47, 1, 2), (49, 1, 2)],
  .ecpp 190392490709101 4 0 1 6703128147438 3974248 50 130353738912927,
  .small 887,
  .small 223,
  .pock 1708181 4460 383 1194866 [(0, 2, 2), (29, 1, 2), (53, 1, 2)],
  .pock 81818453539 81818453538 1 23986919168 [(0, 1, 2), (3, 3, 2), (52, 1, 2), (54, 1, 2)],
  .ecpp 37889062373142919 0 7 1 3139622545488256 463087 55 19992306532122437,
  .small 47,
  .small 127,
  .small 43,
  .small 6673,
  .pock 41319217 41319216 1 20409822 [(0, 4, 5), (3, 2, 3), (59, 1, 2), (60, 1, 2)],
  .pock 1479806437639 1479806437638 1 23092740791 [(0, 1, 3), (3, 1, 3), (57, 1, 2), (58, 1, 2), (61, 1, 2)],
  .ecpp 4660046610375483941 1854204482382030141 1236136321588020094 1 3527595974025492619 3149092 62 3387976819633450864,
  .small 83,
  .small 1489,
  .pock 62539 62538 1 12662 [(0, 1, 2), (3, 1, 2), (1, 1, 2), (65, 1, 2)],
  .pock 31144423 31144422 1 21490291 [(0, 1, 3), (3, 1, 3), (64, 1, 2), (66, 1, 2)],
  .pock 41422082591 41422082590 1 20330158920 [(0, 1, 7), (29, 1, 2), (1, 1, 2), (13, 1, 2), (67, 1, 2)],
  .ecpp 51680708854858248047 22089220459294941386 31953049924482710273 5 13614437991913761748 1247660804 68 38661548172849009280,
  .pock 16729 408 41 14139 [(0, 3, 7), (3, 1, 3), (4, 1, 2)],
  .pock 834846358061 47844940 17449 397665130273 [(0, 2, 2), (29, 1, 2), (9, 1, 2), (12, 1, 2), (70, 1, 2)],
  .ecpp 3928413764606868987421 588900271456577723855 2094671616811059960947 1 3828531499423247448107 4705552976 71 3787131238663195655751,
  .small 37,
  .small 1831,
  .pock 10987 10986 1 7691 [(0, 1, 2), (3, 1, 2), (74, 1, 2)],
  .pock 197767 197766 1 5843 [(0, 1, 3), (3, 2, 5), (75, 1, 2)],
  .pock 643929353 643929352 1 433710072 [(0, 3, 3), (9, 1, 2), (73, 1, 2), (76, 1, 2)],
  .pock 9015010943 9015010942 1 2891826695 [(0, 1, 5), (1, 1, 2), (77, 1, 2)],
  .ecpp 420196140727489639 289050639897164429 52635046355613073 1 367682023499735476 46610719 78 49233960022139176,
  .pock 26669 236 113 13865 [(0, 2, 2), (19, 1, 2)],
  .pock 69827229349 320028 218191 52140503074 [(0, 2, 2), (3, 1, 3), (80, 1, 2)],
  .ecpp 1316592460886399 1196902237169314 1196902237168802 1 1079280973756321 18855 81 231455814713450,
  .ecpp 2046711111473984560445773 552287125318376786152032 368191416878917857434688 3 225921291347119350588539 1554551748 82 10415818772429961475391,
  .small 109,
  .small 257,
  .pock 183687571939 2185014 84067 164367117281 [(0, 1, 2), (3, 1, 5), (12, 1, 2), (84, 1, 2), (85, 1, 2)],
  .ecpp 12200160415121876683 0 1 3 938763838384901418 66417996 86 6192719861956531157,
  .small 139,
  .pock 81363001 111000 733 10843684 [(0, 3, 7), (3, 1, 3), (29, 3, 2), (73, 1, 2)],
  .pock 135713485669 135713485668 1 66137893540 [(0, 2, 2), (3, 1, 2), (88, 1, 2), (89, 1, 2)],
  .ecpp 51680708854858322983 10852419087365272961 41688751961482397296 1 25291627598838760878 380807468 90 45396141135168760835,
  .small 227,
  .pock 180067023601 11713200 15373 20367342116 [(0, 4, 7), (3, 1, 2), (29, 2, 2), (59, 1, 3), (92, 1, 2)],
  .pock 95795656555733 95795656555732 1 51296844365405 [(0, 2, 2), (1, 1, 2), (13, 1, 2), (93, 1, 2)],
  .ecpp 113548470460135479483419 71014890012690416296108 9493769855081784369599 1 60981030307195863786388 1185319612 94 41182644737815045478200,
  .ecpp 11463113765491467692460461432058966001 616753801853900859149078629925250487 4232207123066423136919539563969822325 1 6214463885717793197502865629053108723 100953484613568 95 9453351446113978853090334851376399998,
  .small 73,
  .small 41,
  .pock 20857 264 79 14038 [(0, 3, 5), (3, 1, 2), (9, 1, 2)]
]

private def certC2 : List Cert := [
  .pock 15392467 15392466 1 6981676 [(0, 1, 2), (3, 2, 2), (98, 1, 2), (99, 1, 2)],
  .pock 40451403277 40451403276 1 5603594833 [(0, 2, 2), (3, 2, 3), (97, 1, 2), (100, 1, 2)],
  .ecpp 354224848179261915041 1 0 2 60011451731997432979 8756800000 101 254863363342564575804,
  .small 5023,
  .pock 24576202883 773542 31771 13315847660 [(0, 1, 2), (1, 1, 3), (9, 1, 2), (103, 1, 2)],
  .ecpp 5026554827966717671 233852152636747220 3506937987068976594 1 1578902542949248747 204529351 104 1062076368668855614,
  .ecpp 57602132235424755885399683152315823 31997471945057969947086616402539076 10654686091151973347955916087937215 3 45446636989571109450924016794899817 11459565091171061 105 22113086703281351195616701247604635,
  .small 293,
  .small 487,
  .pock 1320058983853 323623188 4079 56034231642 [(0, 2, 2), (3, 4, 2), (1, 1, 2), (107, 1, 2), (108, 1, 2)],
  .ecpp 354224848179261915073 0 15 1 4 268340167 109 126601701368369751662,
  .small 421,
  .small 739,
  .pock 43382257 35472 1223 18009709 [(0, 4, 5), (3, 1, 3), (112, 1, 2)],
  .pock 620973626699 620973626698 1 499338593390 [(0, 1, 2), (4, 1, 2), (111, 1, 2), (113, 1, 2)],
  .ecpp 16641027750620563662083 14110813004912173865497 7720398839469189379274 10 13859362361424393562470 26798284235 114 1293353606001306380472,
  .pock 17389 756 23 13654 [(0, 2, 2), (3, 3, 2), (1, 1, 2)],
  .pock 173891 173890 1 163243 [(0, 1, 2), (29, 1, 2), (116, 1, 2)],
  .pock 455246639 455246638 1 369195091 [(0, 1, 7), (1, 1, 2), (9, 1, 3), (4, 1, 2), (117, 1, 2)],
  .pock 6459949807411 6459949807410 1 2457680655537 [(0, 1, 2), (3, 1, 2), (29, 1, 2), (9, 1, 2), (59, 1, 2), (118, 1, 2)],
  .ecpp 6356306993006846248181 1311618903318873035331 1748825204425164047108 2 6208994945387191129096 983956096 119 5466927578481938851654,
  .small 491,
  .pock 426171307 32406 13151 103617568 [(0, 1, 2), (3, 1, 2), (9, 1, 2), (121, 1, 2)],
  .ecpp 123616975934449 0 1 1 68363457159866 290064 122 758212654707,
  .ecpp 781774079430987230203403 235773135066488212283564 417773449854654551590177 2 233882983036258208000902 6324164408 123 28933358550419569835455,
  .small 67,
  .pock 41603 682 61 15594 [(0, 1, 2), (9, 1, 2), (24, 1, 2)],
  .pock 33448813 33448812 1 20927146 [(0, 2, 2), (3, 1, 2), (125, 1, 2), (126, 1, 2)],
  .ecpp 251327495608141 2 0 1 78172245628861 7513794 127 160316779626469,
  .ecpp 407305795904080553832067189 2 0 1 171658095963995093977621015 1620617731930 128 402796060513698294842988997,
  .pock 291829 996 293 169375 [(0, 2, 2), (3, 1, 2), (64, 1, 2)],
  .pock 2804476691 2804476690 1 1202639697 [(0, 1, 2), (29, 1, 2), (24, 2, 2), (130, 1, 2)],
  .ecpp 577626767694074029 155867540488877111 400365643216527491 2 78551698508612871 205965972 131 219226534628764578,
  .ecpp 3158215262272552748640815082899 2137882544225407020659448948346 745033217452174195118721875862 3 1716984589943745719834816311802 5467570824116 132 1042327800561834647378027202939,
  .ecpp 25299086886458645685589327876952957041339 16098188584368094867053472205879303266290 21464251445824126489404629607839071021720 1 23145252732450010705666155325142203199541 8010564444 133 19050055072098456734847080873032445074617,
  .small 163,
  .pock 15061325837 3188932 4723 6877164867 [(0, 2, 2), (125, 1, 2), (97, 1, 2), (135, 1, 2)],
  .ecpp 93191561523810713 27 0 5 87934177268688598 6187474 136 32265390290845827,
  .ecpp 3807901929474025356630900609473 3 0 1 2 40861016461250 137 1483377681677998474906941986651,
  .small 53,
  .small 1123,
  .pock 21552901243 357114 60353 15103568488 [(0, 1, 2), (3, 1, 3), (139, 1, 2), (140, 1, 2)],
  .pock 129317407459 129317407458 1 38072699104 [(0, 1, 2), (3, 1, 2), (141, 1, 2)],
  .ecpp 985649261427800107 341959947842297981 784496350932330677 1 142159237593439175 7621938 142 913430745394633304,
  .ecpp 125437320246792127047847988383 19045288675109495850270377346 12696859116739663900180251564 2 84562137924001770882421100615 127263647583 143 15748278235183137316279482380,
  .ecpp 123227981463641240980692484864414252528173981497 41518981802298405590655798068292050582031811324 83037963604596811181311596136584101164063622648 1 83775455638506054832373290766207373370722055329 982386910220944499 144 13516823068844726623313997606445915932767750070,
  .small 277,
  .pock 861707113 46536 18517 365264947 [(0, 3, 5), (3, 1, 2), (1, 1, 2), (146, 1, 2)],
  .ecpp 170589538201009111 75309803103217552 107069714802481405 2 134274019119430985 197966961 147 3919245238876133,
  .ecpp 1226132595394188293000174638850009 258150052162680716490567372557976 172100034775120477660378248371984 1 672739394429774664757205847105584 7187618937976205 148 189837983145259295057050052230595
]

private def certC3 : List Cert := [
  .pock 74379223 47466 1567 67084736 [(0, 1, 3), (3, 4, 2), (107, 1, 2)],
  .ecpp 726562929324809 37136042536139 266945004799029 7 142194630416733 9768359 150 548076195849665,
  .ecpp 222373649118934019135111 75446854805180746080853 198547002616076510143976 1 95654909213700532575814 306062476 151 95599886221893379193633,
  .ecpp 1454489111232772683678306631007 918326226253999954094750239437 152109198381121146292554202776 3 405428769493679709332102535534 6540744 152 742584959652729086049667147226,
  .small 6029,
  .pock 23923073 23923072 1 7442300 [(0, 7, 3), (24, 1, 2), (154, 1, 2)],
  .pock 47846147 47846146 1 39871789 [(0, 1, 2), (155, 1, 2)],
  .pock 1148307529 1148307528 1 158694893 [(0, 3, 7), (3, 1, 3), (156, 1, 2)],
  .pock 11483075291 11483075290 1 1402646007 [(0, 1, 2), (29, 1, 2), (157, 1, 2)],
  .ecpp 146544296880819367 71289081686753424 47526054457835616 2 113689123628079221 12761764 158 19435459234890788,
  .ecpp 555565404224292694404015790211 342599177823746192255340015756 456798903764994923007120021008 3 115975160060619696486711389218 3791109009695 159 87702971745968100572201073215,
  .pock 15901771601 629200 25273 77941298 [(0, 4, 3), (29, 2, 3), (9, 2, 2), (12, 1, 2)],
  .pock 1462962987293 1462962987292 1 2547937461 [(0, 2, 2), (18, 1, 2), (161, 1, 2)],
  .ecpp 6795117811606959167 1833381857579129128 1581194317525790982 1 5450580402472827181 4644764 162 2712069496461811669,
  .ecpp 19134702400093278081449423909 17927689632740455345328309959 11147117910258421739471464006 1 14133892850038445971398639792 2815948587 163 14688379193018091012295994962,
  .small 107,
  .pock 9076811 18190 499 3743371 [(0, 1, 2), (29, 1, 5), (4, 1, 3), (165, 1, 2)],
  .pock 14595512089 14595512088 1 7489354879 [(0, 3, 13), (3, 1, 5), (125, 1, 2), (166, 1, 2)],
  .ecpp 24254907743130750899 8864966280884523053 13994946768299932335 2 7818512169086345273 1661805876 167 15592439603239189785,
  .ecpp 3807901929474025356630904133441 1873640498350077697226267191463 3747280996700155394452534382926 2 1980293332049534168071106034042 156995110837 168 629054176686268204811369370523,
  .small 1009,
  .pock 935174626153 11647896 80287 55362863486 [(0, 3, 5), (3, 1, 3), (12, 1, 2), (73, 1, 2), (170, 1, 2)],
  .ecpp 27799787365861542772987 0 16 1 22541898428565849883907 29726840943 171 17635319425599923524388,
  .ecpp 45929559080096785890402923438911969 18072771221021689298151283054032302 16848323935117449192703107341327473 1 41958644086815509179921444767925908 1652155049808 172 8978012759196807969209277354272530,
  .ecpp 2211236406303914545699412969693193284533098665581 382415281604889386952932621471311936281843272665 992022323171231106535092737545272385698928403637 3 2047417905893455729786326242601529480992408380743 48144080861907 173 1692448706618273102097780166900200673199430523672,
  .small 3463,
  .small 881,
  .pock 422881 422880 1 398309 [(0, 5, 11), (3, 1, 3), (29, 1, 3), (176, 1, 2)],
  .pock 2264950637 2264950636 1 1158690155 [(0, 2, 2), (12, 1, 2), (36, 1, 2), (177, 1, 2)],
  .pock 47061144335587 47061144335586 1 1385962297511 [(0, 1, 2), (3, 1, 2), (175, 1, 2), (178, 1, 2)],
  .ecpp 5470557873006441375763 3740075280524811960977 669864229347727515397 2 5236606757254541475802 116243622 179 3952790279541450037261,
  .ecpp 757791618667731139247631372093301 560231289632669808521600278167108 746975052843559744695467037556144 1 35312548049957072569338130976204 138521817383 180 37863413729326647809230924794264,
  .small 251,
  .pock 41729 256 163 20864 [(0, 8, 3)],
  .pock 502750993 502750992 1 119306975 [(0, 4, 5), (3, 1, 2), (182, 1, 2), (183, 1, 2)],
  .ecpp 302783323020559 128835637035152 257671274070304 1 196367216882270 602253 184 20047450389500,
  .ecpp 268053881785337113987933 0 7776 1 178390138325739702020922 885299359 185 216925458277838552603118,
  .ecpp 57602132235424755886206198685290191 42976755419858217925379864917406386 8551084507922497364418707330262498 1 48679786647446300567140181422713659 214890125268 186 24809201089977664461430986350821490,
  .small 151,
  .pock 3375734172649 23762568 142061 2640316606734 [(0, 3, 7), (3, 1, 2), (47, 1, 2), (64, 1, 2), (188, 1, 2)],
  .ecpp 2043150415173638759369 1 0 2 1763690838784284247259 605246240 189 692195899475331448317,
  .ecpp 6215263562960284574271133 8 0 1 3 3042 190 5102462614470587583475492,
  .ecpp 42230279526998466217810220532877 3910674320429370877556020828765 33367752111904805315281508126938 2 13108226924777689901608748782224 6794608 191 3374245044933911076184770649926,
  .small 239,
  .small 709,
  .pock 19853 19852 1 7941 [(0, 2, 2), (1, 1, 2), (194, 1, 2)],
  .pock 113876809 113876808 1 110311686 [(0, 3, 11), (3, 1, 2), (193, 1, 2), (195, 1, 2)],
  .ecpp 394005257237171 161288701792982 83716516644919 1 117378567222378 3459925 196 117111745417862,
  .ecpp 24059765028519031245059443 21359179157970976717552767 14239452771980651145035178 1 12890774623679071798523303 61064578674 197 7859671391160320894281829,
  .ecpp 3210056809456107725247980776291823 2017667235399787820157390672094568 2445481705391149100193994538592796 1 84981259798944707285623732631061 133420123 198 1178630775766245755849131835732502
]

private def certC4 : List Cert := [
  .small 349,
  .small 89,
  .small 521,
  .pock 243829 243828 1 113822 [(0, 2, 2), (3, 2, 2), (12, 1, 2), (202, 1, 2)],
  .pock 43401563 43401562 1 25580122 [(0, 1, 2), (201, 1, 2), (203, 1, 2)],
  .pock 90882872923 90882872922 1 43296243398 [(0, 1, 2), (3, 1, 3), (200, 1, 2), (204, 1, 2)],
  .ecpp 206530631836478760673 107480226772045069326 71653484514696712884 1 141533730891513945624 2272492332 205 190679438525354823352,
  .ecpp 73531199367852654437982184507 54461290705091482366811381787 72615054273455309822415175716 1 300460948892414024176971717 356030477 206 21735820980642153684657977429,
  .ecpp 78569350599398894027251472817056509213 0 25 2 13661855320694588034518875345952437903 1068517191 207 4311806635652520459448966810813219350,
  .small 607,
  .pock 907019 8806 103 545297 [(0, 1, 2), (1, 1, 2), (4, 1, 2), (73, 1, 2)],
  .pock 1814039 1814038 1 1511699 [(0, 1, 13), (210, 1, 2)],
  .pock 2202243347 2202243346 1 1839204747 [(0, 1, 2), (209, 1, 2), (211, 1, 2)],
  .pock 938155665823 938155665822 1 870592178609 [(0, 1, 3), (3, 1, 3), (23, 1, 2), (212, 1, 2)],
  .ecpp 62107253728375309877677 30231230346006794829664 19605889218550623146993 2 26713160392214837112927 66201437556 213 634322354396267717861,
  .ecpp 220260083663235016762009116869 39229996348182860128298469792 26153330898788573418865646528 2 192609857518816250598110252289 3546447 214 86013885234486015165827079401,
  .ecpp 3691087032412706639440686994833793595857 1917009751971578972530067534709132391857 2698945474159223268992871454196647710333 2 2737005838442123985633648101145108074698 16757857216 215 507599589230007418105647666902821153622,
  .small 571,
  .pock 621742319269 43215564 14387 163374024585 [(0, 2, 2), (3, 1, 2), (1, 1, 2), (4, 1, 2), (139, 1, 2), (217, 1, 2)],
  .ecpp 3585368837711966015071 0 3 1 2 5766647575 218 2167595291278557156571,
  .ecpp 57602132235424755886206198685365127 43758480842287481669211210128948680 29914829449150207452216221572532233 1 11518567739145741955336118643211311 16065887456138 219 36165996348736346841688932619126720,
  .small 263,
  .small 3163,
  .pock 37957 37956 1 3814 [(0, 2, 2), (3, 1, 2), (222, 1, 2)],
  .pock 227743 227742 1 186032 [(0, 1, 3), (3, 1, 3), (223, 1, 2)],
  .pock 28695619 28695618 1 5104175 [(0, 1, 2), (3, 2, 2), (1, 1, 2), (224, 1, 2)],
  .pock 2173520965537 2173520965536 1 692865828877 [(0, 5, 5), (3, 2, 2), (221, 1, 2), (225, 1, 2)],
  .ecpp 1029566453376032863 742881019964145942 456195586552259021 1 520123013243264211 473686 226 640441688073923067,
  .ecpp 76030875719576957566371779 67194348308604569214912709 19452606965877393621151213 2 19856719856393400835385053 73847468 227 34562276539133355218826687,
  .ecpp 244006547798191185585064349218729099 204052259269832394962948549346656495 54699323580491201446944249824861297 1 28351522827513893378257337752299771 3209308659 228 154385304749831755775432862552063804,
  .small 347,
  .pock 53129 232 229 36556 [(0, 3, 3), (30, 1, 2)],
  .pock 3612773 3612772 1 2015881 [(0, 2, 2), (4, 1, 2), (231, 1, 2)],
  .pock 65188876013 65188876012 1 33260798115 [(0, 2, 2), (12, 1, 2), (230, 1, 2), (232, 1, 2)],
  .ecpp 848642159759710627741 1 0 7 729611082898462026067 13018205124 233 390160338676460001011,
  .ecpp 30010821454963453907530667147829487297 26554292493787591571778712874563375677 17702861662525061047852475249708917118 2 18185370991136969833876262117115429899 35363340260470784 234 24841196517412936353483203251745839059,
  .small 3119,
  .pock 1198917649921 23953920 50051 120672724520 [(0, 9, 7), (3, 1, 2), (29, 1, 2), (236, 1, 2)],
  .ecpp 788812396887816136757 4 0 6 186603101400729134446 657937096 237 526462190032247820464,
  .ecpp 24393869162040404179647426103919477 13260489173428271659808341091741003 9549362510557560819861979421014845 2 21414901524787410440134485408719677 30924804501405 238 21703827520406599090736842885078639,
  .ecpp 1151087335473015428935401413308163966860991 402828173369123475864819179604269792629361 652247894070420793555013257505567850706571 1 865255709445633773200657129348435470975576 47187567 239 950199706853725545052758325169679425147585,
  .ecpp 481212206782585705139404037377815360049279557467891 450257035586045104224003777663452968467162159034272 119130507332141100492600999506788597906936654577805 1 452683450535082750632662177943078689601933400079689 418050127 240 248037897965949545824525694611745462591574440859513,
  .ecpp 287893733516418263669817579020897792787953705463963847364611357 67945710570866828786275939779490557377001468944466099197648417 186558858599961859604973779379620007431986527080609414718401675 1 65732420083649678984437909285127662526874299457000703968457166 598267727748 241 254440512311870756987960220137369546651561320294699935196288319,
  .ecpp 6142758767112705391540036281477162378424529308185200636948013775171560187 4009738323258591420127058912233669072156781912936983856948850255181907183 625572626468159149571360514330058588629678172562922358983228911730751393 1 3943512782261419354857307574018376171231757517728003343346392227001484165 21336896403 242 3227068812651963597187595249007305939118234265567251366816350553670882006,
  .ecpp 2936329164895685237676611515623132837592050219458456032116969800081283923609608614236641 2924109198316964665789378371225888977628783888269835764284478067595821528334528057482897 1949406132211309777192918914150592651752522592179890509522985378397214352223018704988598 1 1468540067582195670046363632322509189724195900271812873319465280065959979601412306912066 478014728596587 243 2867335750061891514537558817680916789292347933734097629226796999174584168359407811807904,
  .ecpp 203563251693199487279987880614857452008103142747421351147880301853986167198038273945229159285209800340909 202567334257090341100911402295178297093632111103857626034129605453310739890651185901094880082088744799136 67190472273660398307278307991833047393053693153431300306792969684211770861088032618986866959655896419121 2 86256804074154969814625724964462539944235021113036994373546180420994328053022410009594748935431963272019 69325760247465712 244 128312433133615863195494350291462998993735309648268910993163662473467124379972381880834473197930493263390,
  .ecpp 16105876433038543838513643037107696496522446741834288911449474791186132676077303133061406168060141767206450447469 7793711157656343576623082315225499526627331971065328130257595335732759507319296112407875439123684334315281522190 10391614876875124768830776420300666035503109294753770840343460447643679343092394816543833918831579112420375362920 1 9383441597176980237877784557233044713314400281999718936017527962354239825687907803372450284637376212617760053550 79119764 245 5399755802451462557126752130233864220590699008476307539426452944380405099260501375399100320203821126888237159368,
  .ecpp 69002116496291238673554907618305836161514181171999290966122426525536183809602229589716578892366384132866278308937781657 3364586995204031999296619184248306239235543629365492127568927422699055597774407755804915160720625279629211329776665897 34215995482777186222173699820262966184623205821884737413937233584175579929115435715921910166524212309719463868901480209 7 31145970802099484076208935047641121802716345185848624456107405925029678679738604986540315970509621123148248682006470523 4284282 246 66411293447805217243438536260627093577546622110236505577243694428467625168353898161500104500239498624857321421205508526,
  .ecpp 24545064132750163240577480260557439812985377394719404618258146596403956682578703769607152968714581442804636737105400324717051217 18283568180517978740430163867558092921917679079739964664620864301402947324778014032462471088940453523721821242945859425554538117 12022072228285794240282847474558746030849980764760524710983582006401937966977324295317789209166325604639005748786318526392025017 1 13849019477909976343105947808346452291650345195895684999621548719029952285288324284637210934686738061056984609915090381009490926 355714656 247 3880222956371386313670332473924683436011494578655039755558092084301001038872852928816764964212206070672569772025094830870003620,
  .ecpp 2278591938635595904112529225028328810158871539683986488926758522981172916504186055130966061886621674852675920937545946529571435151049 1741390249795076022969201933258349525824043138929963079900839350734010282321769859797798084469561453703139726783628085847248725266803 1920457479408582650016977697181675953935652605847970882909479074816397827049241924908854076941914860752985124834934039408022961894885 3 476916211973637946373295561397214859055751522567813496079150371977429634738810536191105311191774818762821036765689366041057484680579 92833 248 1808203286363253610019806189376545170072797572371119953053142465411368794420911542218189921010414372792298378046585307101026300500515
]

private def certC5 : List Cert := [
  .small 1069,
  .pock 250147 250146 1 168992 [(0, 1, 2), (3, 2, 2), (12, 1, 2), (250, 1, 2)],
  .pock 1958651011 1958651010 1 1799927225 [(0, 1, 2), (3, 3, 3), (29, 1, 2), (30, 1, 2), (251, 1, 2)],
  .ecpp 5077886997259471 0 36 2 1658321646094652 2592543 252 2983806825273381,
  .ecpp 370921280335215665528472969901 0 16 1 140682072446427271564634956589 73046383374699 253 348855311807113571742281483509,
  .ecpp 210480473205790825834583285125708192484509 0 1000 1 28654448135827756676235289772882279023327 567453215452 254 162615064780135670966199299073374744047500,
  .ecpp 1042230476200337875932810263059001395338208530611 999736772369014834719774461226340954681470079276 319081022845897264502246219797893504674910542647 1 695294791595304490781638209473576719990258381618 4951673 255 73052674688022597516643617618127958448801770877,
  .ecpp 3468097888158339286797581652104954611793142221026131172361 811943380014256823146072117481811765948979706937705700398 1623886760028513646292144234963623531897959413875411400796 1 495595394107808518527839775840361838677100766310156419493 3327572900 256 2793142478621563914214573760590889525138325857180979089753,
  .small 1093,
  .small 281,
  .pock 909317 1124 809 322351 [(0, 2, 2), (259, 1, 2)],
  .pock 258409705061 258409705060 1 45394206430 [(0, 2, 2), (29, 1, 2), (12, 1, 2), (258, 1, 2), (260, 1, 2)],
  .ecpp 48910478823785682629 8 0 1 48910478823785682626 189274930 261 1661916567067890562,
  .ecpp 476666119815742612299759889 60135985431299624557297612 203401127194101671296739378 1 370879084691956836787876749 9745685 262 460215052146950653294516914,
  .ecpp 1817278141810643216539365481777363 0 8 1 1817278141810643216539365481777360 3812476 263 917496240865519242229130740814221,
  .ecpp 21327100234463183349497947550385773259999757 0 4 2 3534036459255330491427389943753862590019145 11735738049 264 15827685440931199992199897248566528056374115,
  .small 167,
  .small 4547,
  .pock 332825704097 24299168 13697 176023422402 [(0, 5, 3), (266, 1, 2), (267, 1, 2)],
  .ecpp 31824128024078297 3 0 1 31824128024078295 95618 268 12282653567928287,
  .ecpp 112250195768359355450830111 71986814128024812678472474 85407941341469660269258353 1 82864578228026989959217877 3527204129 269 15396669174811099401550040,
  .ecpp 9173407819501594595320020704466139 5658769567762272666684141790678942 4487223483849165357138848819416543 4 175395656314662276710907342580628 81722867 270 5148954919803110786700510268924323,
  .ecpp 634281835463574368957316316676558344800971 112340564680589609331725945879945345933676 74893709787059739554483963919963563955784 1 364693529755879085099826576863516416798306 69143534 271 414682711769673959110213588719250083345305,
  .ecpp 6656593304481317393598839952151746588243573966126279059 6322483075155308965555925870688909131714896600770856692 4214988716770205977037283913792606087809931067180571128 2 140053129250668074582289020620084024417807533103093050 10494693261421 272 5376112541923780402245136817846513878085032882797767417,
  .small 97,
  .pock 149341 1140 131 95949 [(0, 2, 2), (3, 1, 2), (29, 1, 2), (13, 1, 2)],
  .pock 86916463 86916462 1 85551284 [(0, 1, 3), (3, 1, 2), (274, 1, 2), (275, 1, 2)],
  .ecpp 1079033782039957 192950773474939 976623552659890 1 733079781118130 12414608 276 139504313247759,
  .ecpp 18488371995686878367413 2953230624114517934288 10100431497381650034855 2 15018963727999980594876 17134192 277 5966842204390660457734,
  .ecpp 258931482292500316330054294498051639 135658085565363636699841239035919555 12384688838226957069628183573787471 5 45807856308218155936363678727193334 14005099115969 278 225289267989226748869997220369568702,
  .ecpp 581643001004634461114831619099398105660001459339041 175853459447917557526726820194918992226759425189536 351706918895835115053453640389837984453518850379072 3 203973376462590324388140450329739129770179537338788 2246320130155456 279 490156045244488861584232905788157632953842453282831,
  .ecpp 10440185009520720572083697583620800653379075912845028268418046667 3862728092023885334121877161927472430659664203034469495575573538 2575152061349256889414584774618314953773109468689646330383715692 1 5099810212429266311028844794623543269891385586997880673241351629 17949472428084 280 9362442222717675018357161724026822641069211600306020857915178115,
  .pock 1630801309 103668 15731 1445583393 [(0, 2, 2), (3, 1, 3), (139, 1, 2), (135, 1, 2)],
  .ecpp 36697285486788769 7 0 1 11237398573024217 22502610 282 3433230264814682,
  .ecpp 8907194249126602550966166479 5179502476755751604902523575 483936901461633552946293557 5 8200278236711846327438053038 242720793404 283 3498284089483908361286315365,
  .ecpp 1409869790947669143312035591975596518893 1024339441351651151821851563132796216764 1152849557883657148985246239413729650807 2 470072966567029759581737132166318230169 158284388048 284 1212307114043885076601979919988942188479,
  .small 2267,
  .pock 953957771281 1632240 584447 569708767510 [(0, 4, 13), (3, 2, 2), (29, 1, 2), (286, 1, 2)],
  .ecpp 146050721092638266713 11591327070844306880 105094698775655049062 1 57304712049341952040 153099776 287 76123398046774703642,
  .ecpp 28741280539412729591985393135799 0 27 4 18441336657769603483679793014203 196789720204 288 9316956751112169858948044435192,
  .ecpp 6867260041627791953052057353082063289305665669 5193494335027255040420051984077716976457452743 57399071741881434174678625688226012637604655 1 88267623681372338628296863594855213137311112 238933683981504 289 973797573160869756931895057666427998966821304,
  .small 5113,
  .pock 50912523659 726046 70123 48688279124 [(0, 1, 2), (23, 1, 2), (291, 1, 2)],
  .ecpp 11444524158223853 2361568477093803 3148757969458404 1 7771792545573850 224788 292 8261040957222367,
  .ecpp 24474080579095941063493 21270103363486924634948 12044084098585272137602 2 15794923143204128695901 2138497 293 16068427524999416993635,
  .ecpp 2424260546440225587131177228184509639 277753469739138165634370317160606750 2104269707596053302004120556144334713 1 1136927098456177493262479470765074954 99054203021251 294 2094475766184578977149369926130489584,
  .ecpp 240057552090150458315419250921206658614997 145433503286068727210827315972325931679242 96955668857379151473884877314883954452828 1 139726722152276455913948267895610776487124 99023 295 13940724978042829137057808925735127329860,
  .ecpp 612743633682606062395062602904097813940938753560727773041 467448601973954928818533480021235378645855028408919715526 311632401315969952545688986680823585763903352272613143684 1 493829116267689337838333439670160290037147256734396550940 2552486386483264 296 285341730423348358261011053964332996450614396772364251779,
  .ecpp 21100052515517734957604942114040188984328674142838358193663815357 10658580021244858244988901213606481385602045435011475104503968186 7178089189820566007450220913461912186026502532402514074784019129 2 4939689065313698516935920701871227871727921049318741827417237371 34435368 297 10490355265844035285501730474473470481598104953066355985507566013,
  .ecpp 4070327447960249707334727522019068572098280677362414577632028778748268613 8 0 1 3 192906034 298 3392552968311888282192328453349367154904651059006513089900130840785855197
]

private def certC6 : List Cert := [
  .ecpp 79757008057644623350300078764807923712442905233686362932271501013004127872831611 27717328581982268035159040705572653010583998768519659243322156041662691975993911 71649557759751260923639412980253717815351269334804014783729104703111213232550348 10 31386735571405057674863541138453390093236415036273347089291921849733352998380822 19594740 299 60379519944580053646327120088453632494355207525018235107529643843162726730564552,
  .pock 10335081313 1898784 5443 9160149447 [(0, 5, 5), (3, 2, 3), (13, 1, 2), (230, 1, 2)],
  .pock 12774160502869 12774160502868 1 6691924370709 [(0, 2, 2), (3, 1, 2), (36, 1, 2), (301, 1, 2)],
  .ecpp 290040720472303844384519 246753636469659096041915 261182664470540678822783 3 74811473016941253629493 22705266652 302 226184290265931305739307,
  .ecpp 496678568593333109992540462528177142833 206223265322378074909183466897664193733 356291838679038176368917914640095883888 2 177580370836948430809466475792859991296 1712444265703585 303 466947684186234596604368667502648166429,
  .ecpp 14975627701513175745929465950867283721467206291 0 1 5 212526714672107573248095508672136659408988008 30151548 304 6236430364951117525352185323753382036098959862,
  .ecpp 789187324532055908815656768796759022308327588784191227863393 338223139085166818063852900912896723846426109478939097655722 676446278170333636127705801825793447692852218957878195311444 2 685331633279048437526624755744998920416815141899879366141727 52698113245184 305 396883683944226809977470747770365788534548208237000614020760,
  .ecpp 50251793891507894078801957060950274193941949149061798225623615284519057752240533 1 0 2 29104829191814466310348376345263145715097583618271396860409307036356799920522703 63675368736192521380 306 32126861181916206332471270621510949954569909363315866947563955625109701318871343,
  .ecpp 257678069968760847173510633294397074381866242315314661709872870375286908406228117859597578657 155678559170751990100766110333444065692241167899536999952401410796684836158538335936276676170 189678396103421609125014284653761735255449526038129553871558563989552193574434929910716976999 1 128621912349288775504671150849899464906738549797049726990546264771127287980300331442338004250 5127738733568 307 78635566805846567207184773191821173868027911646610620270429105164440865896853675305468805768,
  .ecpp 19795485179542995399696160493501039853098255130059218320175035673733230985486897144547658220472223154371 7814725880856871468395114762454856314312965423595425875721369397878776528886847441732989057405964732634 17018129567656827091092206514440155036783372274813640607686837755082779033678095637159871483365360694969 3 4972986783767445867992999160156340613729664326644264724177806582317365425554326493745244367490569683319 76822545209 308 13247469044840001909606403981634086136555517523967811095108688300013970284264156319977550019688905557615,
  .ecpp 303461433939173373246129997897981078966634449509475165158859089284317408185095843318581631847561195613384594451587729 78711538786689946472601397536902543830445411029227974434693558257939274116506458021406708724144436436860631307299167 172602705850161776470903584739977216134420414868371592309273974845798132607586234398873688180310939719131836984743586 6 251978135452322141213766919572931451918800381420799854979127043846013238123841877342093495318270348367497140314741148 15329830574336 309 146725569584938647030706022624699556940365102797941826710203093456320357090817440002337796735303554343324344982943766,
  .ecpp 6659790119989549739822921608788916189412392826228700770490194760710262499171590255249075075332374964867866686995229249047099 2774983572257864210387716145907071198781847167233054049952548569047851305749562469514920860334481596365614273605707478270002 4069919088168426053532784633534352862325362386898269623465097299601988370223571731426305598667112719199698411402214735195701 1 400784344322257679579911732272839779989810017821082045141156321652986339266403228439527583654053624833470549732246144292209 21946084 310 5235529649308542690923023080769333145851470143352724301548219537591423370270674206794275545252952186641080449536269112185898,
  .ecpp 20066806744453992018002899964168538248887973784101658923886350049021549628898229061975756715040858614648507486101257799053225571003 3010339505363101121659173084181082089847961447084137283805508938148365053488884357565519902921356931609632183305549086335255560989 8695828585060064753773748710843567476194632226089977830499122641772759911958665925702265506961190825955923950904118657241245564327 1 18075571328333427738736815276855374998154448321760528671857160880280094662035804852352060421952879274173587162593614968869006638564 3013129 311 239953365385875437168133804490388377290342587402798470575138171030461034269017682707015293116371490923552210397263500252066823733,
  .ecpp 326456906833548691106807046160488310623875699782012971091226102093601112363816866437477480787072787947047482018139898050888228149576599753366107 259684460640242912756798367842609674329660188087465467971057194704141230982799369902434661506741867602897656339789646692270459391646246468947834 281941942704678172206801260615235886427732025318981302344446830500627858109805202080782267933518841050947598232573063811809715644289697563753925 2 271452051424341364221972014521261856807990459874070401943207465251909357320562928349773993506482235164840945339999956896485924444419808943489292 16268503055364 312 73134894938026278092742844692851130046798421887794813228730903534263329363524716110764846941505914235329352596717569075376388753510025036888752,
  .ecpp 26839345467072443722253107133463203214511333007824434534324581250896047082319558437692746057209959891319470460774373877196237090013748056168881664637285957 3174952074125200339307352797655601901350403429456002090699894946734519822490285557832380308724076009104564966470224672647405946142415109575920077855485619 13179717921191081693160839441361870273304315575216147632374720345944708790760233556340755764035421309245910108885090855928620291527802831490853992019742811 4 18611040354889027537706824328217928629282127534014503912112559751210825278165780253517706900732317728966525258697058832551887192828677126880336619565723230 82214053081 313 9097559248855199840784675751276071705875835787741516414849567216913376799247681041810320014688325774939448525663190586307347691247763196579758288975939542,
  .ecpp 763207366204533248339304548836565855001197373534137075005242191011398320313670732494703898218217703656390086413532108131939947120377864631889577502903641870589294630539 400959068385990154344677905010136361622878667215095271649427969763617827914910852976293264524853460152628169443076772274961611198943304589308847408230614443815243910993 267306045590660102896451936673424241081919111476730181099618646509078551943273901984195509683235640101752112962051181516641074132628869726205898272153742962543495940662 5 367734088238741294056192170331764544259387787957287590751514710335260932116141422886840123465993732638587093006570896738502040098785108509056778395401002108102146111936 28436139291879 314 743949220484101148618581616566206327017563716274545402603683576202004991127439598442660167975524293364926901795328679565426453700847352135961350136875739799674293603106,
  .ecpp 208566256206910027973171789887861370591307213449914843309132564990830887382038683093223232699444519214550596518932378181823306966200577927928264849731610922797308827875363239 60371260702988828842592115829587440213649440982119925463961455168046649017802654895265219711481544043157369600399668971734646502177032019076286958378736880174157457830251394 179291677939932571210509270478299207203304436288023179182062680105918357599894225325658968273950708838471977412888031435705302312251739964669701205406898535314310857137076422 1 189187324732185275192269594735791759557065687711838401318123155557049950764888057295183556267047377459779139134105696345800578700510359515206246633908134057153949107797719965 273276 315 193786180899672526350193947947180848947813267238983445557921745274073069527848429381691666309101322901679699449242690329823689185490406407843462296179419399832386277139562297,
  .small 7573,
  .pock 36153503 36153502 1 21822820 [(0, 1, 5), (1, 1, 2), (9, 1, 2), (24, 1, 2), (317, 1, 2)],
  .pock 433842037 433842036 1 309326789 [(0, 2, 2), (3, 1, 3), (318, 1, 2)],
  .pock 49457992219 49457992218 1 21150359997 [(0, 1, 2), (3, 1, 7), (13, 1, 2), (319, 1, 2)],
  .ecpp 58263012065594989771 681438737609298114 908584983479064152 1 32367204601096861675 1178030273 320 6002789400601152318,
  .ecpp 211234705975277128515285667 0 32 1 186028381506935539214929158 3625537 321 161440150108641322443719726,
  .ecpp 14711005390790905707194597026564554149 10301930067455388296831929371898074088 3928569829413247257646174478154396018 5 12462093337897297798463687365229554188 69642937333 322 10262878864160780323476682277683173163,
  .ecpp 1001919737325604309473206237898433933302434929 1 0 2 169960999845180356122233312990836552563075642 68106816 323 532031629362839958191609230481466469910837602,
  .small 401,
  .pock 1278853963 839694 1523 849684543 [(0, 1, 2), (3, 1, 2), (200, 1, 2), (325, 1, 2)],
  .pock 89519777411 89519777410 1 46084336681 [(0, 1, 2), (29, 1, 2), (1, 1, 2), (326, 1, 2)],
  .ecpp 35462978104396598473 25725462780740389613 5329315819028060251 1 16132075895837367727 396146853 327 18029776494325409983,
  .ecpp 36514349281804422275244576090233 31298013670118076235923922363039 26081678058431730196603268635845 1 2688947106630466642043899816428 1029647007488 328 24804859557605531500767832316155,
  .ecpp 4779721748405328150959998848962103323047 2035191483119826460021155596563358518106 4543275487683436407320769630350307894102 2 2656801210061540900295712150268964594742 130899820 329 1645553570924117611976377216918587498772,
  .ecpp 16298451719754930690070549352057910503932306394673517 4412836110720412997821327170250031890882200253224278 13807525220316895791927917681538628263209671098598530 1 4392162692874530065880349113494299360569745384169456 3409916429799 330 14727447934982224910028561749298107096510078684535799,
  .ecpp 690168906931029935139391829792095612517944289917187717785147 391809907853419147865554760486381113223987474418551404753279 491262907545956076956833783588285946321973079584763509097235 3 397496907900862131496513613137255910956963148388989958732853 42345673 331 577474499961781289642409093358869061523052351919573200286155,
  .pock 52081 240 217 17820 [(0, 4, 11), (3, 1, 2), (29, 1, 2)],
  .small 181,
  .pock 7544081 14480 521 5792996 [(0, 4, 3), (29, 1, 3), (334, 1, 2)],
  .pock 785806565123 785806565122 1 108129099045 [(0, 1, 2), (333, 1, 2), (335, 1, 2)],
  .pock 4714839390739 4714839390738 1 985648462706 [(0, 1, 2), (3, 1, 2), (336, 1, 2)],
  .ecpp 4378803358250111657 1385131674548504704 3842623355199077574 1 4290809994730217198 928728 337 3438055580113313372,
  .ecpp 1874660236405582240239154482287 362342899826565015846162261938 582922920620022639407489379031 1 1712044424978113245838627524281 428121585518 338 653585174673903309509554397628,
  .ecpp 52800977221010977291841384367560267983 38694593696288193006080420825948619391 43396721537862454434667408673152502255 2 35798388120317898524962067025711620803 28165625 339 48880521898744854591718500200015637425,
  .ecpp 34507973060837282187130139035400899082304191 3856756708337945013914892653204027559779221 25576486512783484800696687792403284428055608 1 33446556922369648296102193683370288977905669 653548 340 4542353122866873012216073325125611099512006,
  .small 191,
  .pock 2272798771 6744210 337 2217154445 [(0, 1, 2), (3, 1, 2), (29, 1, 3), (9, 1, 2), (165, 1, 2), (342, 1, 2)],
  .ecpp 13804947884903171 13664081069751094 4507738084866339 1 9967081330385743 6073986 343 1548072015312698,
  .ecpp 30179037145999061874817300571 22538998352852311723074075951 30051997803803082297432101268 4 17551811765524980261180894178 2186102939150 344 27495734349865263875410501854,
  .ecpp 100676810706157243934609127767368964602649 29873914020259863547442047444616563348899 59747828040519727094884094889233126697798 1 87056379766449791746395602916080206490270 3335984849984 345 35258328843266370250912845111860663005232,
  .ecpp 42608828338872383838809630321968667981055406593847 15810325914238361350207655035980952868666199107176 24743160055783035513074980131310191239462601602733 1 36488925952071885575814734314189903597605317330460 423223859 346 30306415385836648495253547970375772923727193598515,
  .ecpp 9079598147510263717870894449029933369491128370059823359439 5196193866685978694677765840364852496082301416566002687718 3464129244457319129785177226909901664054867611044001791812 1 647351346234289027733475988759931023158477418378314859415 213091946 347 6463980983019145447792715854246005375295654981115392150830,
  .small 2131
]

private def certC7 : List Cert := [
  .small 6389,
  .pock 498343 498342 1 165617 [(0, 1, 3), (3, 1, 3), (12, 1, 2), (350, 1, 2)],
  .pock 2990059 2990058 1 1245506 [(0, 1, 2), (3, 1, 2), (351, 1, 2)],
  .pock 25487262917 25487262916 1 7074592166 [(0, 2, 2), (349, 1, 2), (352, 1, 2)],
  .pock 1274363145851 1274363145850 1 222324415704 [(0, 1, 2), (29, 2, 2), (353, 1, 2)],
  .pock 15292357750213 15292357750212 1 1893604122689 [(0, 2, 2), (3, 1, 2), (354, 1, 2)],
  .ecpp 5570521256824749460728469 777075736297329078276164 4231731328748052359336422 1 476762143227067528457820 364268306288 355 4229620502122447044111510,
  .ecpp 1764878894234423440703371280504726472827 1708850992830156029887391239853782775269 1101882060950592412714274132801892718474 2 796375827193839056693721270188769649868 316824730194176 356 313533625802311287628559343332404109633,
  .ecpp 17597777661096874989284365377771397779867603363263 11466032200218474721360017987866423297709163084138 8890477898900124089059450996602414692584538008355 4 13984596319441592227832063135573150124047535574436 9971096441 357 10516463733805509769647595628585548000077058554760,
  .ecpp 3468097888158339286797581652104954628434169473192682955193 3300805596707287669994729846994140490513411762055373573307 2200537064471525113329819897996093660342274508036915715538 1 2414878171611525706793039684180281127753584572706646158063 197075901 358 1047171198392458859452753744169049067599125243609897907713,
  .small 1721,
  .small 3331,
  .pock 799441 799440 1 534529 [(0, 4, 7), (3, 1, 3), (29, 1, 2), (361, 1, 2)],
  .pock 68791898051 68791898050 1 15689932658 [(0, 1, 2), (29, 2, 5), (360, 1, 2), (362, 1, 2)],
  .ecpp 20016078232941832891 11233513293997967435 816982785018033993 2 15058277587446530599 290965634 363 16758827213811481918,
  .ecpp 6976426785686892344612024213 802483229522425464500826530 2860464414910581091204559091 1 4615321786269113313856522818 348541143 364 4106590775547844141670058672,
  .ecpp 143409056941817345485029937914384263017 38697682031918966241992205468960832828 81189254459124105644964038925074688421 1 21894881147512136318033693977659643912 20556233348 365 73842089682757115055357265794040333526,
  .ecpp 123227981463641240980692501505442003148737641009 116072365244576288427845107587634693241385936203 102288634719625399182912588052925985001268746360 1 21732933657723292731648479413688533176831598113 859276144 366 22928561561391016385475109359227112571822100163,
  .pock 1843690997 182924 10079 310559219 [(0, 2, 2), (1, 1, 2), (57, 1, 2), (88, 1, 2)],
  .ecpp 37025924073032221 1 0 5 17253772208382642 20082500 368 2200008951192430,
  .ecpp 751694288227162082755117147 0 3 1 751694288227162082755117145 20301837349 369 280073862460924677164859878,
  .ecpp 1716256371771644818195526710888621 0 8 1 3 2283184 370 1233665688033503556295325040151965,
  .ecpp 1771519826942691781302331989447694417109 4 0 1 835478958229022937697451780740601088384 1032200 371 1444503204344562265306330726444336215643,
  .ecpp 4244200115309993198876969489421897548446236881 9 0 1 736053919501787939862526026236781697466063753 2395796 372 2876025458505264358512908846976046379243544952,
  .small 157,
  .pock 24151 1050 23 21289 [(0, 1, 3), (3, 1, 3), (29, 2, 2), (1, 1, 2)],
  .pock 434719 434718 1 345825 [(0, 1, 3), (3, 2, 2), (375, 1, 2)],
  .pock 3549045917 3549045916 1 1164585501 [(0, 2, 2), (12, 1, 2), (374, 1, 2), (376, 1, 2)],
  .ecpp 1548271227694501 2 0 1 954081170407315 436250 377 932116635820058,
  .ecpp 1644876217871383744772933 496073779992957002391829 1209723779281070584780083 1 1166012641978270554108318 1062395392 378 1140608420241530734054002,
  .ecpp 111743767056315352151475792673851143 56174931290405897477846868163741621 1010159207494071340363239422720165 1 28546964388803514888166834743415935 67934453573 379 69972139158120811954098457626353238,
  .ecpp 1798023955594226616826545604871207393096306903 1772902404858910064310254216853414884639158673 1781276255104015581815684679526012387458208083 1 1594716253821423646219502029819415912007909346 16090597292 380 15196538220293521770507725632304126204099983,
  .ecpp 249178056687460894403123792343874492808536755412832657 153808038223436052322376933098743596281273440788373776 185598044378110999682625886180453895123694545663193403 3 100416973096115592537126111590504074661004739220810292 138584392 381 235906493031861899836064033277506456179193348854926466,
  .ecpp 20016564637894110250192526324909573336988469073419499808920956927 15290768280921121787947474993692724108977839826953698884661257976 10564971923948133325702423662475874880967210580487897960401559025 1 12390018626499246046633315861305193227520920459846719185915813704 80330366582 382 5406502756296108293059478261818585281257016125958138532493506036,
  .ecpp 42868634127888159424995674777973502051063092262347146976030019410938951411 21358180914096750376365389521877210859776308500882863168000814607261233853 42817876694656606534240709533233808607226267175486673429353889345466790176 2 30671452455423487217832330701147518157179253313743922689368712498103209673 2141657917 383 39530787292102993697571594547665184572486199185485179474037850311951219590,
  .small 2437,
  .pock 1143425779 160842 7109 253034205 [(0, 1, 2), (3, 1, 2), (9, 1, 2), (385, 1, 2)],
  .ecpp 798322682766409 145149578684662 145149578684150 3 660030093510925 698185 386 103815287820745,
  .ecpp 423078290639199308203 0 25 3 76493783887780738229 529959 387 96312451436882400924,
  .ecpp 20230757701783356401017109 14004272242410053650766927 16079767395534487900850321 1 1927203112665503695490666 47818 388 13169239090190711124615798,
  .ecpp 34939868873133420069725534671454281 11 0 1 30003039373730009181507014849250203 1727066746 389 29397322348867110585666963891957963,
  .ecpp 100732077103308728748686387653491256833192118298038577 1 0 3 89520191860854898842532911383593092963683068147863698 2883012454026849920 390 4269259078308694474582368502454504835486299111681715,
  .ecpp 157928677948851033162880158208040021697730983519806294423290355504297 155555385248981584897466745550254514710117741019347340353340344615320 156346482815604734319271216436183017039322155186166991709990348244979 1 69645429315737890624166912523734029440302084605595287138133900978510 1567809207258604 391 39418385500171657236722761658250634986661606545059724990682919454799,
  .pock 383839 10374 37 153729 [(0, 1, 3), (3, 1, 5), (1, 1, 2), (12, 1, 2), (13, 1, 2)],
  .pock 15353561 15353560 1 14615499 [(0, 3, 3), (29, 1, 3), (393, 1, 2)],
  .pock 157988142691 157988142690 1 64623549190 [(0, 1, 2), (3, 1, 2), (29, 1, 2), (1, 3, 2), (394, 1, 2)],
  .ecpp 87996832928762048927 24325655113887839057 51753239403372113881 2 21520372897019973765 556983780 395 79035419684205151772,
  .ecpp 202673425017217120792977201559 105481873920415162742272118589 8290322823613204691567035619 3 143643222008285280757116892552 2303189993 396 23143030921743955951674003804,
  .ecpp 194472095024140180865145312598800877229256773 94968644646615135789326509736457639604014250 191448891203533574674150450514877145215104591 1 156398167229532332050119229969536835986924670 959534260634416 397 117973721974405775869283599703573250127527662,
  .ecpp 119447720249892581203851665820676436622934188692398346311 103601078352046294046713414420328320331920185211253794454 87754436454200006889575163019980204040906181730109242597 1 9462395341298814306080786662226710384611465877011711647 614215218050 398 72391168676573818453084322971119114014380597336987420820
]

private def certC8 : List Cert := [
  .pock 45763 45762 1 22668 [(0, 1, 2), (3, 1, 5), (30, 1, 2), (221, 1, 2)],
  .pock 199069051 199069050 1 123181234 [(0, 1, 2), (3, 1, 2), (29, 2, 2), (30, 1, 2), (400, 1, 2)],
  .ecpp 408291428417023 0 1 1 69834709783240 2051004 401 159037210975469,
  .ecpp 83991138412813494378655603 0 2 2 66938746992533421562898665 205713695089 402 40983748208987981073773607,
  .ecpp 4130734485004598518420528370479502061139 0 1 4 2452572369181025162252508304400325982529 49180598847252 403 4068652211486015324233284590474576926182,
  .ecpp 10394399594110022883945219986757214635716187647829647 9178680343336920792255720573101400058439440554516235 2654320364187939566855407053148528493720897820400941 1 10275634045867065105992175022453204926646877920835203 2516356263479 404 1910021212867341469467872963485581729629995383946504,
  .ecpp 12384578529797304192493293627316781267732493780051025316846263 2347442352257586964973198540322620217715184771981505770381286 1564961568171724643315465693548413478476789847987670513587524 1 2095392225713449061638347948462026069265829599358357657789799 1191466464 405 4084874548284461524536886735711896832540130963431805052866310,
  .small 911,
  .pock 16457617663 13703262 1201 6433551488 [(0, 1, 3), (3, 1, 2), (18, 1, 2), (84, 1, 2), (407, 1, 2)],
  .pock 65830470653 65830470652 1 37303933370 [(0, 2, 2), (408, 1, 2)],
  .ecpp 1841673312789853 4 0 3 464766102034838 27976 409 702732505230684,
  .ecpp 7022810669347151651591851 91712820650022026328806 4743015659998115785280438 6 2209237091774042147530690 3813277100 410 4966710660542741942797366,
  .ecpp 6624841950062859307101238225719859 0 1 3 1899021903882984416635446424717956 943331988 411 4509633540696076502809413277057051,
  .ecpp 2205605063682086842646157116582895211480943756701 0 1 3 1658269101493751814206595041268372959973453083958 332929461609444 412 148667953403166118804617090472692772830291626511,
  .ecpp 639898787596492329425765899418543313748005845184844938265489 304702115034398811275514745724210659658945962341342639264105 203134743356265874183676497149473773105963974894228426176070 2 623752802463572985486648073805247608684873616455875783846199 290123920249 413 270092022674579886411137197192897012724902030826359776638969,
  .ecpp 82281144336295989585340713815384441479925901307683841704791810209061389 12147535796690237066758496993743903041940838256526181117636554293787050 16196714395586982755677995991658537389254451008701574823515405725049400 1 73708740205498837132099084101823314281463718358694798403164284675557375 128584622961 414 19980749245579166672950647406231290991687525827897745884343724039870803,
  .small 7603,
  .pock 44705641 44705640 1 41615820 [(0, 3, 11), (3, 1, 2), (29, 1, 2), (1, 2, 2), (416, 1, 2)],
  .pock 16809321017 16809321016 1 8185131337 [(0, 3, 3), (57, 1, 2), (417, 1, 2)],
  .pock 235330494239 235330494238 1 131643560521 [(0, 1, 7), (1, 1, 2), (418, 1, 2)],
  .ecpp 588035603115876887 297638284744447602 198425523162965068 4 403921528125438385 2498765 419 414066042510258009,
  .ecpp 329834433294404692254546637 205607420462452322998237127 27126802543499984580642539 1 135713518333750464752841173 560908951 420 100207481358776279468729512,
  .ecpp 3131775971720461448982430452116952977 9 0 2 1050006174652884150214987599798112128 9494994020 421 1482750747069248239575865103682835649,
  .ecpp 38226705447260081611771856457009218120443843823 27740112565487907323082028475511735788179654403 31235643526078632085978637802677563232267717543 3 36638237388982068474440550066537979255963840211 12206079168 422 34332388584569362810851854697191670169465003245,
  .ecpp 20672849399056463095319772838289364792345825123199967 215104890515527048617553804123591312304575270582234 7607966101403911193831770293175092638463859276340769 4 5113926455396807903962445083336464584458714279743160 540796 423 1638896656542538419891059552668529135044925771914884,
  .small 149,
  .pock 222011 222010 1 42683 [(0, 1, 2), (29, 1, 2), (425, 2, 2)],
  .pock 21004016689 21004016688 1 10300921284 [(0, 4, 7), (3, 4, 2), (97, 1, 2), (426, 1, 2)],
  .ecpp 55555489395210692473 15306104221129476402 51020347403764921340 1 20451101963064093130 2644993584 427 8102968623824886026,
  .ecpp 562013679704863344692816980537 5 0 1 374470648189684452839629100464 10116258282 428 320627204181919786395402676775,
  .ecpp 72449757379123648371297006925519573987801 1 0 2 11467640012822784424139254856679842666124 128911021200 429 55363261748115580230421071716709224621420,
  .ecpp 229265413057075367692743352179590077832064383222543869 4 0 1 78127497364379850649615110717659802005161468531170312 3164474545544 430 175969923808283094996895267830480884710744635662955594,
  .small 283,
  .small 541,
  .small 337,
  .small 5003,
  .pock 3372023 3372022 1 2710178 [(0, 1, 5), (434, 1, 2), (435, 1, 2)],
  .pock 7227735723167 7227735723166 1 4120552399799 [(0, 1, 5), (1, 1, 3), (432, 1, 2), (433, 1, 2), (436, 1, 2)],
  .ecpp 108759837535719238181 106318295141846701691 107132142606470880521 2 55489815882748418752 15047567 437 77162106428063961838,
  .ecpp 663811920815499751395147450016806077 1 0 2 348134206101011222743712804959484518 6103465542576676 438 570855269914856371321027923367090681,
  .ecpp 137603516508005515005321570481387667851508606731 130393143691695504067196732046048765467620780933 132796601297132174379905011524495066262250056199 3 48184621083184699685294374830609964653753193474 207292927700 439 95735612450553417811754431920143850555601967416,
  .ecpp 62232491515607091882574410635924603070626544377170678098821 51127463557690381255029156853854065740047985553110916076789 5937459894646749790797798502547484582770769693643876670231 2 314721120669519554573125243647495232201798073972743519655 452259455971 440 49558893438327528665291413116156882986041492625934747696880,
  .small 613,
  .pock 40459 40458 1 20578 [(0, 1, 2), (3, 1, 2), (9, 1, 2), (442, 1, 2)],
  .pock 92408357 92408356 1 60529356 [(0, 2, 2), (217, 1, 2), (443, 1, 2)],
  .ecpp 108325678610137 5 0 1 101615853810093 1172250 444 102946234435922,
  .ecpp 334514123300016027138239801 235525250078582712985087203 157016833385721808656724802 1 242576522182685619009754721 3088040874444 445 174478102661340445282361556,
  .ecpp 20275631257545135172726876077235147 5269933712109879676561383100209226 268034530298127844506218774533919 2 391062355823072398084063743633289 60612183 446 14779112165318369416179175761497226,
  .ecpp 14289951200317125354384585010711687344958748347 4186752154016050080538665379309512104331665123 10345653272127108558846415509316578587428469613 1 13969449322834970832035330196355560480667507153 704784527732 447 4187783512466549078149211119228084549841949679,
  .ecpp 1324695516964754142521850507284930515811378128425623306873 342665562416792177629894875990943374661222746293206679319 685331124833584355259789751981886749322445492586413358638 1 752582027756901988761723503898586186657222795396533577825 92701192495 448 1005691525820868515938484767986529605009731801495508415902
]

private def certC9 : List Cert := [
  .pock 19575151 108150 181 5038814 [(0, 1, 3), (3, 1, 5), (29, 2, 3), (1, 1, 7), (36, 1, 2)],
  .pock 234901813 234901812 1 180648483 [(0, 2, 2), (3, 1, 2), (450, 1, 2)],
  .ecpp 1360463265995789 747857000021074 45083578015453 1 401125427461409 5791625 451 62459905036240,
  .ecpp 1317167883082393881733 499038434424878100539 1104440540260635427963 4 989825997150388121921 968176 452 778593194515594157754,
  .ecpp 558929359745704244059108106555089 1 0 2 165078727649200057656546580987668 424341776720 453 407295423451222840676952482592707,
  .ecpp 4041188942572902687804845596767679405339 2437542536790004795818795756780505038139 2972091338717637426480812370109563160539 3 3978991971053055204772937104126091037561 7230232 454 3081093870572759518817415354884075598465,
  .ecpp 97719622072161585759663768067810349850301728179 41785910614288869377496619382066693265090197317 93003688457633636758106924966584695410261283664 2 493566763644444943359109147710832630765224097 24180909 455 55307133954708489530407050644434796199034571629,
  .ecpp 6844464036239201538414860335845813307938118273175937673620481 4730650589740013873590431056115083626603978665597996478239305 2750605488977161227060479510896817824717958272897598363525992 1 462123571279333167073298718497498883830279108100147082828995 70041859465900 456 2676775002044460798838851229624281864411870836484127849711205,
  .ecpp 69362907070206748494476200566565775354902428015845671186873877968160056093 22019970498478332855389270021131992176159500957411324186309167608939700345 14679980332318888570259513347421328117439667304940882790872778405959800230 4 3281861263622488941244011556422024305546097183297657353929988021898600898 10134161959644 457 67179757108710175884695762382955912225526665703093993864445032954042112442,
  .pock 136777 984 139 67865 [(0, 3, 5), (3, 1, 2), (98, 1, 2)],
  .pock 16084975201 16084975200 1 6031762748 [(0, 5, 17), (3, 1, 2), (29, 2, 2), (1, 2, 2), (459, 1, 2)],
  .ecpp 127092215174108141 1 0 3 103851101188623999 7901300 460 122905277730416745,
  .ecpp 1250485399467503179912264647637 380481642880650318192228946588 670482895076267938765574180271 3 745100508999101082740209724593 9839197450091 461 713787752190343809401795083585,
  .ecpp 1502091340053709294651689285653693684107 171488465600383733334790059009227073011 1115719870436062018657652896441947171412 1 365254069675760167926875269902680962434 1201206620 462 474811013170069227514177981387132040059,
  .ecpp 59441486664483094188032286440490683624738500143310338643 37194380544442637883739500872119901449397774943474890259 24796253696295091922493000581413267632931849962316593506 6 23605335734353010901620341652623312717730913543012057561 39572484761384540 463 37805964316510987849879775847462262306074081021070620410,
  .ecpp 1495997419883524799895330603057338734507058691502006473215987929 15265279794729844896891128602625905454153660117367412991999873 1007508466452169763194814487773309759974141567746249257471991868 2 532004022146067055043934185043228352656820051835913651015858469 25167564 464 983247323365391823455716257142316024363943003341665491889178080,
  .ecpp 19197692074128988233716008611176322783327403252702296850154408533213891 18208049204825823124394659184775951570685303133254808682877043605163079 12138699469883882082929772789850634380456868755503205788584695736775386 3 15574232081610763569577077689079823308674142380793784846110647540449471 12832704 465 9428768844910462060438416546357232954682216853073113979268324939101398,
  .ecpp 883134269985258749020124823891813557356010237406810059763147214602626099253671823337 836336058063588990112612627681924550454760671087628961231322935396413224511423318117 851935462037478909748450026418554219421843859860689327408597695131817516092172819857 6 820454293506044737574250706371342506484887947942069589844910063373561498532624795860 46002106220642 466 331507281143664986539749823615830877215699593981102520102735436224666679928740458768,
  .ecpp 9508538889419983751537370155126617127476264588285660028472354890839756372895148988651226213 8 0 1 9508538889419983751537370155126617127476264588285660028472354890839756372895148988651226210 10766810 467 7126579167240575293621281067736857736112777923492424410305064831456771178846972930328061810,
  .small 1249,
  .pock 167038763 27478 6079 154723384 [(0, 1, 2), (9, 1, 2), (469, 1, 2)],
  .pock 7015628047 7015628046 1 1434392920 [(0, 1, 3), (3, 1, 3), (1, 1, 2), (470, 1, 2)],
  .pock 28062512189 28062512188 1 27127095116 [(0, 2, 2), (471, 1, 2)],
  .ecpp 1644485215320938453 1490623367873893941 993748911915929294 1 142730639787123516 58600784 472 178521934254971348,
  .ecpp 486800840468211727352969478601 1 0 2 339109072223700925843757020928 296020198864 473 215355375984990841450726123436,
  .ecpp 31235808706080981669788241532076328570419501 24935675471034520808361780918284649395778915 16623783647356347205574520612189766263852610 2 606547375318975535792400959501179243981300 64165478177971 474 1298011719422484436364982295690583861480351,
  .ecpp 372814213916211904695215809547781285646269605383591 1564997624919633043720870683154330860743290188809 3129995249839266087441741366308661721486580377618 1 262267135507865821120716261450000716307277263882249 11935475 475 24844577776044770949710057593782476821601004203891,
  .ecpp 6046822861192607367013583301532992136462808987599079190731 1823644989883484761480287027446457945917355091498134994028 3231370946986525629991385785475302676099173056865116392929 2 4190503788026143240666233884103146569156841653206515553300 16219400 476 1521574746257602604040909265329215291123464587670959334797,
  .ecpp 7419286156446180413982701248558426914965375890066878063624783266539763 7117457356648130306511134706324894545646373780499018173501268573890050 4744971571098753537674089804216596363764249186999345449000845715926700 2 4652870409982232240811147063625747363983741662025324643625332999598327 1226972631208 477 5662577236760291024524404312906844163662338358581885132548408538458590,
  .small 2213,
  .pock 2881327 2881326 1 753798 [(0, 1, 3), (3, 1, 2), (1, 1, 2), (24, 1, 2), (479, 1, 2)],
  .pock 910499333 910499332 1 503481485 [(0, 2, 2), (47, 1, 2), (480, 1, 2)],
  .pock 1820998667 1820998666 1 1517498889 [(0, 1, 2), (481, 1, 2)],
  .ecpp 475345684753326983 192334524731497301 7320836100555026 3 117024227652969382 261035713 482 312055040605372680,
  .ecpp 4909353340544719716179575636259 4753500853543300042650065298598 1532549455513960123040184986979 2 3295777974654341163253156834462 10327964464624 483 2690135725219930005219681451157,
  .ecpp 163265370035601905018259535847813022521713955203 18677047083390687197906283849982847885783288231 79324519456388217936628223749248138021615702709 1 87061015435623438310693601750494772646240485103 33255982755864689 484 87102764182265498754865550194989189285836390917,
  .ecpp 3459843821712354961484908696048554659608671557719860904626703 0 923521 3 1314961792710342530847599155983824303767912683142081104442360 21191535112179 485 1731855138146615588775259852675466327267591417321659314712287,
  .ecpp 97605290770725966021179803308812675106786783237939043780273801208911 8999013262210920502369158640708651062123619109153825871490043101011 17998026524421841004738317281417302124247238218307651742980086202022 2 68157262147757667147719964129950195396279641408657295289663644468045 28210895 486 36729991671484723049743747396180499535875752421825229558132270606707,
  .small 431,
  .pock 24137 24136 1 11892 [(0, 3, 3), (1, 1, 2), (488, 1, 2)],
  .pock 1593043 1593042 1 99451 [(0, 1, 2), (3, 1, 2), (9, 1, 2), (489, 1, 2)],
  .pock 771032813 771032812 1 151844229 [(0, 2, 2), (9, 2, 2), (490, 1, 2)],
  .pock 1542065627 1542065626 1 1285054689 [(0, 1, 2), (491, 1, 2)],
  .pock 21588918779 21588918778 1 19049790491 [(0, 1, 2), (1, 1, 2), (492, 1, 2)],
  .ecpp 761433024648551449 738027764944377145 745829518179101913 2 378698543645259032 35269623 493 386816724790073558,
  .ecpp 220352381449098868645615969 0 83521 1 212951062429948187946900814 289391679 494 45718334838583195619701603,
  .ecpp 10451670526019310579134489829925521776747 2392835887799940950848857254915595354593 5079114100539730826944068113252237495311 1 4122685243644060727214245310898045920138 47431620467572 495 6428621322113510235999337068779436697662,
  .ecpp 8121404154723341121217495569169255869197881655600925233 5372889185999958429179029616930587747456537003607718448 2624374217276575737140563664691919625715192351614511663 3 5286261477647192636729668641807690024028528775586490829 777043644315538 496 4172941520570994262203832067579538315254393520736949092,
  .ecpp 1284057871006996373036197088663606849580363983512256635671358289419 445489465451406904930925520556761560058493626932823730743124304477 1022005244270874664253299723630217696604779497081183852881285169109 1 350822101988932418570200812881293944812541870922128633318740956744 158107864914 497 641319105797519897647434598865169852086671169118779112042830059146,
  .pock 497501 2500 199 445935 [(0, 2, 2), (29, 4, 2)]
]

private def certC10 : List Cert := [
  .pock 2985007 2985006 1 336832 [(0, 1, 3), (3, 1, 3), (499, 1, 2)],
  .pock 6519255289 6519255288 1 4144912784 [(0, 3, 11), (3, 1, 2), (1, 1, 5), (12, 1, 2), (500, 1, 2)],
  .ecpp 2225082498149850841 7 0 1 1363032704146694732 341309306 501 1280333942901036973,
  .ecpp 179861083734676774607993567 95715547484535593504838607 19283352057324020669472745 1 71637795169144918871168281 80833445 502 42217199071301020455520562,
  .ecpp 28505321367877594499914545545693850457 28415756666380841590413009683169063827 18704998573595886634937910822046611538 1 6523408320900472222780917005555030419 158485208562 503 12844908697250540147160951612734315486,
  .ecpp 17678460371059547043328072817828350277069557840319 2463037525056977044754275714002207961743414250754 7534845140391167044278874748610922066852128780609 1 14493090385155217093797837408540684819710572617842 620181058228 504 12628488861503075673669860915246040935243324337692,
  .ecpp 3090141837480095644532617141181487472367565859563451903 2976186169236320882885193114464215294240025731371405137 954076833664182040412589695915647705370828534393119457 2 1041483145851289695500939828844522817374810713037720216 174797 505 2704477767052572402013054850124978606870974442678346863,
  .ecpp 487382493895819573217088151221650814021444906088672315143782964049 89460323988168403076223381820243723201439804932973511960868800152 255020680646179356616679731420587103599570787657652284102793412693 5 308224586813964691418538096965846689225839427424172373225311536539 157721722668 506 411105448001876822107748184811674173402233197004465890874096748063,
  .ecpp 7619151211484978375208622253484175937500532880052997274884087157859161667752407 6461725513229059711267387176594221081712190274035753215739717623400538586943252 1221348480136923370334964579356267772372546566644517986108159657044030842471088 1 2513963017560191338000438810483118492545972150588722296139422847152506879499016 15632796226599 507 7233007102656899276807431889557033731675038301467683736269621795763026361531027,
  .ecpp 91708675472160090711036102616287632089318911882123915052647394777434521666051350410341 26560788192654330256638940651762716017253150271498962598688859054031023881493568189994 4844825766152410105173219996921077326564563067957311780702680479563191286640974116545 2 15615552023591464321684197099683494374118227706210758998798277295039759586544960765116 12036600 508 86165159165351004475892158079110618212115825783798381625231020003460441069792558331220,
  .small 547,
  .pock 27271 270 101 25054 [(0, 1, 3), (3, 3, 2), (29, 1, 2)],
  .pock 3054353 3054352 1 33423 [(0, 4, 3), (1, 1, 2), (511, 1, 2)],
  .pock 42760943 42760942 1 4559964 [(0, 1, 5), (1, 1, 2), (512, 1, 2)],
  .pock 4116681504497 4116681504496 1 1290625767004 [(0, 4, 3), (9, 1, 2), (510, 1, 2), (513, 1, 2)],
  .pock 32933452035977 32933452035976 1 22795114840588 [(0, 3, 3), (514, 1, 2)],
  .ecpp 91176788877811571353 15816381744110170537 40936517455343970809 1 48918910735845288489 2768516 515 44866919302845492841,
  .ecpp 44446845815995090939022251064021269 10959685308082531549666153336773981 14612913744110042066221537782365308 1 33050044872240416464455796188316728 487479833003984 516 24525938138841793472406787374198598,
  .ecpp 3659687369816690667202399815464911413223439 3124949393111219592652581693782357474647762 863403805468582839367587857366601178690695 3 1710089002391306683436853904029208265893008 82338517 517 193387745497583664409892216838360122307709,
  .ecpp 37192872733084702018918363301033350487053462951596540029 8603808374810732326054828114580169692254098424173429788 18133496494235388890342673176731229957187219933314466535 1 25923505150018269185419597681860758268680506523979107195 10162855177148 518 640196281266554387634790127547438598964742622314529270,
  .ecpp 4408657169416195153812488193891915091811355034175834251134253 1265928764514416867248835266922437724811310773337759167578891 3157457409157954207602609753860555330352199375842290307149939 2 347035892349483165834974091261771390473252175663992611298982 118535 519 617100044438552959922933747900901290662600722455443263949553,
  .ecpp 2786422167835605575694471684236712356759855316444029042796822442641760307603 2546823499124330599372356245305819485563792647939856696996487895711387625047 1538149886942037082033493870916617742911819986290456234130768899187343294994 1 2043375178657702929124072542699525654501208492288233191782471025497433577528 632034213765955 520 2512649031805082105304660573735893019470041803128308459959658061148399362211,
  .ecpp 20652585528939928133607481841418665406082183380363931742638366486977716284975046151127 17427822324560420485367227647325953956176678305053598615442931268400064334752903751988 18502743392686923034780645712023524439478513330157042991174743007925948318160284551701 1 2212483971805395655267814936008132276724156941562495228608149113896591968040163275657 7411865211 521 9604056433612554162756840844269355594366691692642634290015474191878457478634371282987,
  .ecpp 609297663643530892791951979990217206693894175329255045990667525308288317672518938767977590366769 422549813018014791152396265353691378425058592895135820428613572282507955144045679803714439792206 235801962392498689512840550717165550156223010461016594866559619256727592615572420839451289217643 4 316403973708514094759659489745240830824636804481313665575707729591169115587453219128615813886487 29502246234 522 587596493618295897212009054985529047693064663062749232819551459224841407083091133944476187850532,
  .small 5741,
  .pock 50491351988299 734836518 68711 42315048488068 [(0, 1, 2), (3, 2, 2), (12, 1, 2), (510, 1, 2), (524, 1, 2)],
  .ecpp 28433469667354640922823 0 81 1 10530918057352741572385 563135439 525 5787309593938668362735,
  .ecpp 1921969708342886546694261517153 1496661822648090145620439453570 504276756026898543114854638543 2 779620231336729861760850382066 67595328 526 242904838547944003627485948312,
  .ecpp 917272428492437603168856876203838161981230927 504125327119982686375381584134172366091236551 90978225747527769581906292064506570201242175 8 121228452005823054732254942545387045538799232 477256444006761 527 138593676197846496515727814553890580751804924,
  .ecpp 1157597804757456255199095338541670327144492246739 432095485210237882076807660745828629441886668310 288063656806825254717871773830552419627924445540 5 52173177683895922385055643754371289134246454957 1262 528 491163157048614797869471318396624119296444620513,
  .ecpp 4049701679297259215827679804131646489688166098207352455497 2440482347431930406013785200388786107298508505119562790920 277087671855533865399963532215308574969616970677257708781 1 2607258080886273635550243106376388043472965326481795967756 3498366758 529 3765788477250304156997323485656228734405432089160342748340,
  .ecpp 413462646668428032346940119724892718502248750418536685532541816539587 106792643984841730605926556832932684767413268801014860481702271391080 4569309756979630025588702535612673522468108261840918798089089674911 1 402038971654168440492151666541071138935351562558952226659072614509234 102097062799 530 75398509413470010293289489527544807052889670876432854424724568052667,
  .pock 148190797 636012 233 63812297 [(0, 2, 2), (3, 4, 3), (12, 1, 2), (188, 1, 2)],
  .ecpp 4102835470083869 8 0 1 3 27686170 532 3237377212454169,
  .ecpp 17903132857196790206281 12316430512567200047952 8210953675044800031968 1 15672988631694242131898 4363600 533 1918017508411008326340,
  .ecpp 66054468027004541783244634157 49996850116916721460001054667 607998795551086830090105399 6 36671469074012401123840373863 3689548 534 57033058180129510973277653457,
  .ecpp 76289459606606379239666403341504601836483469341 15243849418203471446510813166380297837751098596 61022206016539900457451477671923266449489711958 2 14348157306169208087258686700312038049069668105 1154947755773576805 535 47986786304485755118048870458436611274609285770,
  .ecpp 110583784094104538292894402607437690708666756147578299 108417402609335483327672980151551963074329792705692732 109139529770925168316080120970180538952442113852987921 3 11747942063544967231702125744136684473013412449856393 1449529 536 34294493207929674902193362575652307259938246492689947,
  .ecpp 1180271956238728263174983238025948025254015653496849245782375817179 143889383486639383007914072038205502341328705860635767832671391531 95926255657759588671942714692137001560885803907090511888447594354 2 1080544825921025769020340940208741017900159725879458597419071677099 10673101539321 537 848234684297287399901875320554741834235563563693700978492472416057,
  .ecpp 29398086272629791135385211487212651571146997997023263861734772763886768012763 7799492276411985403265464272117642253569611713495967963317388692459754778881 599960944339383492558881867085972481043816285653535997178260668650750367587 2 6697986015323780468379205490911473960170805413426974216587181297292257386926 24907891878 538 14439141833419662320035520845536530741431998661739883625667541681193637461351,
  .ecpp 79757008057644623350300078764807923712509139103039448415241611011642851062550607 62401975269745531501864436021073728125562055178500838828410133857920494400206845 41601316846497021001242957347382485417041370119000559218940089238613662933471230 1 16833860515920636729131628413894214919470123969795904353015609541253531711711871 2713 539 65003894010264456661476587120415483819410317326670906324491133200694609379232414,
  .pock 312541613317 738396 423271 196973119751 [(0, 2, 2), (3, 4, 2), (59, 1, 3), (139, 1, 2)],
  .ecpp 7970729727470031594937 5 0 1 1869634118268835291756 25502939090 541 2682020750672975990779,
  .ecpp 8495717564845856936398292485804915253 2246691175842656196785543410879988854 5827494089405493907846822043108290223 1 2101082270656993963547704927952833095 1065864463521643 542 3164214711581357759067353333091219322,
  .ecpp 228168438727600832711106826972141860790120098704313821 8 0 1 228168438727600832711106826972141860790120098704313818 26856876654154714 543 74719994895141208549801723478107490751669282801384239,
  .ecpp 67753321198923778318030875049279348265070080053890666115504555141 4 0 1 3110953015441943368779274577828719570448369565581296784871123823 296944317000 544 25647272562204484503215558993780753782281376449098413774854654595,
  .ecpp 55890173211470099050675325261112867919682862310352604261722519006221709773 3297224974073039199128262470191981736310817994855782000914874313799853768 41656415439744118299287900134331220928202998866709445509034845089214278206 2 8990647424776909662090709035276508296756079042252615277451041343152853853 824906768 545 3519004826031475197791307936678714076075799071536641829717064122785385833,
  .ecpp 1411037350012259905923671122815139481236904205658039613502810536005750970565838589 1169495016751202367033693962557875117607252257163373629439207787840517994270154749 1250009127838221546663686349310296572150469573328262290793742037228928986368716029 2 344970353913051209523195401780617021118197487528898306144472747445298639651716075 25246609 546 538870980862027416308515838795140268703209809513486824587604707990638964903579902,
  .ecpp 12516240740808851064847231387313947222600644063642020543535437531641769064650432629795931677 7294915767944000301692607203323742715665972003140515305857150492447830179276074829628469806 4863277178629333534461738135549161810443981335427010203904766994965220119517383219752313204 1 964980410161471465584500614794431806743847658998642371476915282782350110100450918140478275 8870240565 547 5777927249189405744119808320909083843940058676537942627635374324587319153686379319506338686,
  .ecpp 2265862948445700642933468403552731728869468264905210191795727545679163601561230291729296178003626019 256641670130542670189250901447478102916637523960890888694586619243047899467103514081278122771360439 1681669745717495542081812870000139887857403859244067386993542776614807667352222537207049533849990972 1 1836312134676720518207497798852775910822958709315889295056699841999714340306962568730453404499087703 181033826 548 331479605904617496714470472571662328210655971645747880094515168581719141400974948754020309526815466
]

private def certC11 : List Cert := [
  .ecpp 62660846937613093952773086471963098391479749629763359734416831209653983452484306922079998764579429696692331 50376590359500982235256318562406004756342445426868993879812250096176248540685412876849544492702731056387119 33584393573000654823504212374937336504228296951245995919874833397450832360456941917899696328468487370924746 1 5108164815403428712837627474931454656208575195206679579858909432318593235163651860436054927685493235610263 27654297 549 50073493688554507672816876064356720195671715936461987110131263795998411638075987792523723419871564012547766,
  .ecpp 570072575856078181248272880261111046988106198224836459048995076408323370345400825264917759025301316522234570733150377 410331713573726258224737076758440013697199233010756072271075468025902993978862567701695965112254547386135619007133173 273554475715817505483158051172293342464799488673837381514050312017268662652575045134463976741503031590757079338088782 2 342630523231331868299945244733727793543614782042897623204016431697053669565219001972686011579428413720264842188559754 9097747696 550 201991984974800473255410959504177978756067435003941865214825612144865573611032821673198662022240753068567481696465984,
  .ecpp 673440314620229904542669998407511828540011147226577176394964049490450295750849456373764062470965894264941969899908542422987034941 510240853624452324088375102101026510431707637809689448683940591146615814776314074101676124603477941498685558455146845148473475100 340160569082968216058916734734017673621138425206459632455960394097743876517542716067784083068985294332457038970097896765648983400 4 530857207268356956434187837485827863250381434800384377884502071912942205495710615453382554182819805335685581385143626911215644594 1181323822864 551 611874633613842161537812324841300327936464399359671370500846262118308480220672450502680865518615325812866940257733167276021482551,
  .ecpp 950351564148607618761665932382698209805549790843526218979632922036403194901689831221079951631390573836817153359386913246269831772891889 74970671809442910897787839750954296117951655077225851857620627115857625462895623618565747092217674775309161839355565337474881652737741 233001071886378806996555514046098768263128873618480840629340291504154855094004629462455494799132757073328135702145174726059188195779471 1 358563183674082850913474548463733071877026321723204309469374901105462168024470058552933002931759353464730515367371484895100986550320416 1411189 552 467959117334953894538900456153740923369988381177321190892584806493975272195152199131527727672813647380488541030572972695491349008618527,
  .ecpp 28524912438701898915615179313714843160305914415944177311715083792341598065553540227565784705614894963869590572037958441670458676388627711854739 27615444883324619765775093813848353519830271924835207952221182705609344900616026139450156366881470540900175992902987174819934274782223751143021 8295680739064260772084945771416294866134448150502766624579826481804195135267827958367757116893732423997310751832691124756120356654337289669289 2 24448319349439606623645527902075235835096574549051768039986775210009892023713399578924292845997994311446989908544566545666451475160428050155699 30015116 553 9447850977685568416389479719787644223101719212577018485423726363681582410649707396525707979073108256037361728202607488927311592264498121493075,
  .ecpp 426056956614765925644437233718383606780704477542812045556262057413568500574423426376270113029246837281011761963692521166391232923936205967531165437389267 138259690901557937570370877003740021767933383147417185537088131973493557251137611275551922496912928169757633675443335401951738733386848302422855405615193 234192112805960600261726329241954550105523747945882138876812773786851871692232882975791319341024231206842343104859730656764903463569967524125625416206551 1 286885952077009525707987507811071720995882999499789718591657784825276986707941940409641876827898177684962473798099567588027651703299664211041946400915397 14936310761 554 329058692714257078157070676213984876985860146412808872223615551055720687882256156646547966141906379065290921065757111601009896086574657611967094290175360,
  .small 1697,
  .pock 128853211 50910 2531 49024223 [(0, 1, 2), (3, 1, 7), (29, 1, 2), (556, 1, 2)],
  .ecpp 148214579930689 94950358781378 13895379210689 2 89479884748906 1150259 557 144108584460354,
  .ecpp 6606392504092980617434573 242728984135413133884790 4727900314909204590136102 1 529615456452657395602823 44573162149 558 1048774678920185216871349,
  .ecpp 110948128554536029912503534294243524281 106406392297917595939477073826058116492 3676643636310160835307134664721517641 2 7701808821484340671140748753697791005 16794056436368 559 61791952899863748487615149385007431264,
  .ecpp 18421214942473669922322930339707457541423163413 310382789733224827067240277002365563971912088 413843719644299769422987036003154085295882784 4 8827024765677862029509180582850234158628225128 166034481 560 15190265876337438685902521824899857071209020558,
  .ecpp 2923602405716568564338475449381171413803636207598822186168469 199105213633853531766217098014042053404164693853885548887215 265473618178471375688289464018722737872219591805180731849620 1 836920131655510307572075855799436510261749327341294025816039 158708446475788 561 1683320644524677651129030676227986345516396110921709726825362,
  .pock 38273 1664 23 3807 [(0, 7, 3), (12, 1, 2)],
  .pock 117574657 117574656 1 57375342 [(0, 10, 5), (3, 1, 2), (563, 1, 2)],
  .ecpp 1506882747252163 0 2 2 766898082642202 12816391 564 1222695357492509,
  .ecpp 21687147119221813931988157699 0 2401 1 21022639377312082572857500251 14392060137903 565 6565555233697471941944657397,
  .ecpp 9114153699735682819226107476896839 8398119592528010622483370301995418 2560695161773446141913544375697999 2 4890521928647330722793591389046428 420256 566 2414978544883385719694838930124921,
  .ecpp 89626104287910803092641491229013517292366715959307 0 2 2 11720195315271455594599732869167876696887487987668 9833727545159791 567 80030020284818614921859725481452191477905417410471,
  .ecpp 426547842461739379460149980002442288124894678853713953114289 0 1 1 32838515269912098974969759870156240595839328431522331774441 4759192044 568 419581703086768162079542006803549779129861673982006351960685,
  .small 241,
  .pock 281065769 140744 1997 218409568 [(0, 3, 3), (97, 1, 2), (570, 1, 2)],
  .ecpp 4874260573027873 3262416197958370 4375706562490736 3 4183865654077456 17342064 571 3872697806166182,
  .ecpp 4564923225707211980231993505601 0 161051 1 4455212962779277624838515152314 936536559199891 572 3565801848239372084715738037722,
  .ecpp 40900104558706546047668657215727128876496801 34325507214688908741564337331791036753690682 36517039662694787843599110626436400794626055 3 38572830179425204477941271267783288913499910 8959647848704 573 5449484750419248012204024049819870340127961,
  .ecpp 14811123616164518668441070384053220676395440580410591 6145763371826877941770965606691701106389129800163426 4097175581217918627847310404461134070926086533442284 2 12907921751466401374388015414955228950028882534300155 362129236 574 2142192275375576922781435254952652663930130253913619,
  .ecpp 5161395524351594418045460691092887536044948680692523368116921 2476109317797688797672669843934978502722098310901548315254296 5091669894766188810478753690018577359178031327729381122247478 1 2379416298652031823552165507570566148058602253005962573733846 348481024 575 3729531909503692767887438441422307496140165291950739811437103,
  .ecpp 320848098372835430091869711304363112747828515327826812474939624169403 33734291207429343384787930006963390261901119358573761012979991373174 151928421067517601210340477110738891265144330920707285508953196554033 1 47916401774003495693261776924996369514642550268460941778658475797205 62163052 576 140579080398016763745863257987376803205123347339688646909823477781522,
  .ecpp 1481985431797411677234853069237201829387098427720336792926100199266065895542967 1214823580785961296682417541240246695534950038447750271847851998618204659688998 315887243258170305376660671081097187227600549725054583589867932656781141278343 5 1348464449941498679088468216129368039088371886966136534708391443425614494172770 4618962803 577 1143628237516224901215117298261738694048679456958104986498106904939965432945039,
  .ecpp 1456103368359086507273545485082456041423455329507823693614631972123105971657670418413809 600931548846607129985907660510219953603330770907990730698102083733345321636498902837443 400621032564404753323938440340146635735553847271993820465401389155563547757665935224962 2 113721583969652053994478693651517162298088504273087713728543444717779224519288272446216 982535548 578 732344822125819246491534349399665904770949428382773365317742475598942756447643483364678,
  .ecpp 3347967511250155038146308559758113290083501018205499538818265962618706650622017651491489903171 1616768401904988525086001422819869693082550812966474049669002178578536933136876392021574022125 2193834771686710696106103801799284225416200881379482546052090106591926838965256811844879315807 1 2643796476591255624283076413651688467725347153030440686175606275906273990244514416208163646047 2299265 579 812772561006849470867559563017468655653321939311817407746015318883079481379922897071156662029,
  .ecpp 1133597084613134447271848482284309025629966048359864130559903206751697368841023886440145105727330979637 672860746006196431869850244214906664656657299420552932084801138887334675925215391891913437044900754035 141416271599505610978568004097002869122232366987494489073132714015314655339604598229121178908313685622 1 160632696490630826991166214612982785748745968002749528896060564839488687206024926637527541087151214117 338592618 580 9403081911984447787114517788525377548637796526442872297121679786253154583756981350665185949520284608,
  .small 131,
  .small 271,
  .pock 98195767 213006 461 93930993 [(0, 1, 3), (3, 1, 11), (582, 1, 2), (583, 1, 2)],
  .pock 6284529089 6284529088 1 3166393214 [(0, 6, 3), (584, 1, 2)],
  .ecpp 330994119651548923 33774910168525385 155364586775216821 1 271355906968179373 52668086 585 322517702793012009,
  .ecpp 41296502683143348677343315053 31728822711771173146138771488 21152548474514115430759180992 1 9831594686975717628380624347 124765064487 586 36086120583126454211283696896,
  .ecpp 307596622042021660379246936384151773543 98217059396592153454573450526733029683 122325783293959404595746877499675583248 2 139985869787173836200444456868142989156 7448490842 587 246311574116606763818108336274971137937,
  .ecpp 8913490860775881304295700634738332827866527934817 4619111691209579310828684578395863995928352672103 324732521643277317361668522053395163990177409389 2 3041043753467621638892837665893735051345128377725 28977856784 588 4374723845748796320846873919306812137437003869724,
  .ecpp 7654090467756936378415884538348976340768064993978954512095669 6938033078980638722184230916582531764504107528690462659677974 4147983793469560710635051529877391458826766708934647204840186 2 4184117068220471185558256743284544322821623163690129759975088 858708511324 589 4845877518001497797442141698575946024669651463624989804097099,
  .pock 13916459 11966 1163 9630092 [(0, 1, 2), (24, 1, 2), (10, 1, 2)],
  .pock 415990792429 415990792428 1 215974904846 [(0, 2, 2), (3, 1, 2), (57, 1, 2), (139, 1, 2), (591, 1, 2)],
  .ecpp 1706546065588903697 702881681930865690 1405763363861731380 2 1242396765896376255 4102365 592 1400261954212794095,
  .ecpp 90585852532371407343877983869 12687795731682541831633671159 8458530487788361221089114106 1 10208535628801879298820227638 53081398949 593 9934176975065073229463740420,
  .ecpp 428857795656637911092690876047472207539 401628729265740265943948598203188257852 267752486177160177295965732135458838568 5 103745951265651599454726737283050405567 4734269024 594 44851675800086430683864697447706646387,
  .ecpp 697577575364821148369328928242480466264949047567697 533860389309812103343874179777408520100726311914050 355906926206541402229249453184939013400484207942700 3 314376690575695290313383020638798675333196140930757 1626594135468 595 452956379070922975207964924137140626150926331378882,
  .ecpp 490466463202844446442404046536715720760753273372111614880761165009 275261790573024944431961454688973108590218673831287130800427184440 20019039314401814140506287613743498806561358096820882240031067957 1 65126271629193655699827454897375953092365529986924953877919963283 703099526882496 596 257694187442910913357255409771967020843840715312344562458068245586,
  .small 449,
  .pock 109323133 12108 9029 102445698 [(0, 2, 2), (3, 1, 2), (170, 1, 2)]
]

private def certC12 : List Cert := [
  .pock 49478775410737 49478775410736 1 9972081844742 [(0, 4, 5), (3, 2, 2), (1, 1, 2), (598, 1, 2), (599, 1, 2)],
  .ecpp 168789941833577112824248483 41336312285773986814101654 55115083047698649085468872 1 53376818648144004225340860 3411360536562 600 148797018545443861431793429,
  .ecpp 2138960572776422186232265712864236237 0 32 2 1331680882725751624984377690931417229 12672322471 601 1552873421387672706844184852667945945,
  .ecpp 9062106452194421782927059484629300445773769 0 361 3 2384312587172201260064544140371368185330861 4236687 602 7037481193401590987685388384225449732788198,
  .ecpp 728153103509833108400471841178383735026570314240978429 262473391011391228445863116997148288412484937518692046 107246820178577268460993542270069806207789811944596585 2 704247916307889538743971457551385584968409443411589181 80351418001 603 519968865527860085815226636761127505181745846130028064,
  .ecpp 311001198458400768214430039860419021707117273605874540001603932101 13300913189770163124561134172256645602948229151692384513237633696 112534341612647031487850769401644104304337910636419769676026399831 1 20171336117826263366798916245272156899072330161607144041787028366 427109624280 604 75358295044354087097053691937144854862632046159152837566131184350,
  .ecpp 5287849991827361922969157846759888649731733293608072146458201963202125781793653 1903233577763466072460142156347715024207711055584352497983100521078316144096414 3031439049118098022629814053151772899382385134925592380808134335119586023328827 2 5127205367544364811063088232894385712865310803364269316609310320068528246487767 17002667571825 605 1411243508283066314586794633591426001001597692873597440996367336339250408421501,
  .ecpp 1204055428786197828889740023748889743214559728282630606053359417558924410184204468527158553577 980668521775771515552125919157258993081988350122587821998932809477491309964500485498001122461 757281614765345202214511814565628242949416971962545037944506201396058209744796502468843691345 1 936516936483620817368588483743005061565880759754988921348985719614553121242250376663314335982 227702266639017 606 183633956557631226065864243351663675293308763151021795538899477103731868802635023835907003211,
  .ecpp 664643927043364438044924987988472274589330180867930017158085308992456298825959702231904984337608674241 389764313240107576979012372086756216092377507623254960396582589041256487933081354813126751074013176074 38294899812283571971033252061680052531808278126193301211693289696685559013401002464782839270139225969 1 659016222332184707730500857631334265996959848154179371766642239875454886281146805152583916346947217108 552004427 607 61516375780926339353257291278842432148376506689718132121785936742002436178688293235589474111230719138,
  .ecpp 4459123931561341402869773652232842479438284029382742989994491109233521415155139017661715612587932728445222032898202717 3597150819584643195250044171832522873254219115739010388703149803281695703751102411277937635227110128194690959696528199 337077161218182857463618576877188018234008124935937528276375295142072856512997530708867901048214109147699246697168215 1 1833314330683901220703021904987058573894759195861397688423761964911324846241975165799060387308960399574640312701931564 6709041864562779 608 4400886481921955180461907858124666930615666461247176595340696062607882953887292184862243903660862259931155197678595801,
  .ecpp 897889194859191704881857622613605161659692872156509128465290683556961860533546878429330249117572123618569090950074246331543 604091370729141934053697297272676597250859306357374371561852865847961079050054323694619446956629207829130948486938796946035 310293546599092163225536971931748032842025740558239614658415048138960297566561768959908644795686292039692806023803347560527 3 772763139157840833209005159781810775066882711220784203228705135404408516040660002894254650611614818729015740596553756643136 201360 609 124042167886239268359344426302148820279293223722576689118260492752249402366859694622097441157386277741660130587434666549163,
  .pock 247391 1430 173 219100 [(0, 1, 7), (29, 1, 2), (9, 1, 2), (12, 1, 2)],
  .pock 10390423 10390422 1 1428316 [(0, 1, 3), (3, 1, 2), (1, 1, 2), (611, 1, 2)],
  .pock 415616921 415616920 1 200542998 [(0, 3, 3), (29, 1, 2), (612, 1, 2)],
  .pock 2493701527 2493701526 1 1857702280 [(0, 1, 3), (3, 1, 2), (613, 1, 2)],
  .pock 5476168553293 5476168553292 1 4986720369612 [(0, 2, 2), (3, 2, 2), (42, 1, 2), (614, 1, 2)],
  .ecpp 4481476133496508362355819 1537645788601395123167446 2518922570233099536230237 1 1271943492858557231761172 818359787484 615 4375925162825635310444396,
  .ecpp 1854396801846226301092734053930521890117694203739 0 1 4 608003264816086020182984930541094128443653360002 413791515698511777230196 616 495397806425323006473858440073920652386485416829,
  .ecpp 64948332941287216649306643950046885358193763745636620944866259 51024406078476654740591782006417694095190896174046860491067103 55665715032746842043496735987627424516191852031243447309000155 10 58601822388627060322104668322975189176131884208166847128972612 35023967295794 617 12478644404469471036355723870195681761171254194218997748820996,
  .ecpp 69362907070206748494476200566565775354902428015845969798000669167336939357 42681018141066468883738880985280458777316902996100060725552419655185085900 28454012094044312589159253990186972518211268664066707150368279770123390600 1 29982197472791999812120934819948057949785089961974345782852099329293090847 1067970553346 618 21549644520074937137211225563400004558807033672086841908062844154877567162,
  .pock 281648431 49770 5659 124385015 [(0, 1, 3), (3, 2, 3), (29, 1, 2), (1, 1, 2), (47, 1, 2)],
  .pock 30418030549 30418030548 1 309869520 [(0, 2, 2), (3, 3, 3), (620, 1, 2)],
  .ecpp 10935148902293846101 0 4 1 7321521737720336690 359495625 621 9431835286215809320,
  .ecpp 25380743045787670035835889 1 0 2 6675266309525422051192167 2321024 622 597333537117535461576703,
  .ecpp 3263416448391199426869074672023021 2622101620256722884742064586753794 660262264040748780871684833828189 1 420219220290332429862254654949791 128578444 623 1132000660848041099839732328543111,
  .ecpp 227481742899607376038110698909228541164812142297 155092031886426923418074347056488969093148230924 179221935557487074291419797674068826450369534715 5 148571906590203908044492032086821318992124617076 69706623870132 624 97004127152478601984989693202517224375256744638,
  .ecpp 7129191110995675670297169109834426244888375300366358158703379 1923749982332166450715109124875956288303212382638541090443761 4941397013441447157719201869779417132700408276973507506826141 4 5129243578645646347734690369628181091175980651558146980581793 31339618820056 625 5498709545835273889936312404636997840964694416746421915529634,
  .ecpp 42868634127888159424995674777973502051063092312442448224088408045536085711 32464062077957978395302724982384138175956768964682150335270241807269245330 38432944617602909350981459438812685902267807923404762969174450071628973831 1 34419147293292012175155038059896047412644155170379749855010035546743567304 6013113333681 626 3039344531927445906239374572153336627197334036846112914097383954277339471,
  .small 233,
  .pock 13049 13048 1 1278 [(0, 3, 3), (1, 1, 2), (628, 1, 2)],
  .pock 385351 1050 367 340334 [(0, 1, 3), (3, 1, 2), (29, 2, 2), (1, 1, 2)],
  .pock 3853511 3853510 1 2384648 [(0, 1, 7), (29, 1, 2), (630, 1, 2)],
  .pock 7240962965617 7240962965616 1 599021947066 [(0, 4, 5), (3, 2, 3), (629, 1, 2), (631, 1, 2)],
  .ecpp 309657290304830509793 271511457358984173697 233365624413137837601 3 109155410593779137731 42764656 632 124309409500661363708,
  .ecpp 124643742195687353039497404182805043 77786721889896637421090807058766939 62167715121299732214955274684087571 1 21677137239891988182932133146833484 402521581432772 633 122639886832588319107170842880771561,
  .ecpp 40623319015250013995176148681466831214611459521 31250977763644740438095818003429819509509730543 20833985175763160292063878668953213006339820362 1 34418618204053259907411403612808534025321276994 325915431450 634 13606067704419394126844227348998466556710491882,
  .ecpp 13765942868059741742517351298615610038617146965197607 2788375696144029067455913419218987957845641323888173 5576751392288058134911826838437975915691282647776346 1 261364113178426521524364203043135476420920147596500 338868 635 953509623768261536489736281899762521754930445739190,
  .ecpp 13274789664638468273010951703997703686824453163850889844173303 2453115112038661206219546615264461881677099067810805453804327 10485269851118086319486998879508110379001034821107796865318420 1 5561679304813016244493624742523664992266241862046005302447727 964321136 636 5927123141328037551994574467933985023708345591297714583061453,
  .ecpp 43704283335937240367095111795279096151930579955287242181231065483249252129 18036688360862988088007506455194547618257064743451877725587423850229850083 26592553352554405514370041568556063796148236480730332544135304394569650765 2 23137842794604806491687376822815940068386642057518974456795188038274060780 3292276897792 637 22198369373031689441393041398055208090623060693217167453427852427788808984,
  .ecpp 25114928644696350800393408563827904278277833986704429279570640024407866762581161 22530643238363622132632006634303317206737716833635520957199050467200274025851279 14535145213155124170274263935256900513076252859767244675369196613021475614089080 1 19594554463595487974707008767369732550686294875356095633180435469307888973336288 574656 638 15283181243141608727729594236483759623763205484899435560310512836972665355543904,
  .ecpp 329300997174155487598888839929763566449045863284397793994616647580320800279545126455076001 77284927908220165456882074677393490084980151587154584304859009125993657208464672535374976 161290284330198606170884329761516848873002055486235654201444888610769371565491490508608651 2 33753228188722837582979356261173462870992682725623457975056385619397009124887025649700565 13111763200 639 137752138803256971730130598329073499272987852719377988680354284692701346594687583893069743,
  .ecpp 441871735941396467179468884983206573789150825036736093593251135216024290231262318579283380394551689 246925084182507690806350512148137702576831523741321413327085007777004389979410978655692267957544996 51978432423618914433232139313068831364512222445906733060918880337984489727559638732101155520538303 1 209063953035679198398961860054675063075029620573972378666918494384144076165528287080166460095334905 1341847549 640 206278931242600175564486767805307301236600050848691323454786119676209087438631458810370719641421317,
  .ecpp 1029841604269229660397053048347921238006757986677452516788528831174627596381015722106869768785866547885253643 300231730034188548375837911008515882903371325703778141306571451205015421963914182249340465361838974970262370 200154486689459032250558607339010588602247550469185427537714300803343614642609454832893643574559316646841580 1 269582551222836290005681928905905250474730231927403251576486850369982866484859247648616020275286861200965068 2330634708 641 329191541091311385018606339641437009135725336458721056314392594494252971063556479327499987734217845774123129,
  .ecpp 96041200618922553823942883360924865026104917411877067816822262645626643184723334588461444264161141708845802961951477397 39315111364471220863602349913828892115949381396674823082909698159028450426494932287674275429773566781398866709570780218 90237541322262516458363488849835838094702865872367927266487973869770062407478844584090479795956472326829779781014838410 2 37416551892074784078828915287919454798272839898533720203280303084935353056429553798337004184032475066152141284544580116 93258225557 642 88280298518166982615152847907158778065894075871718512611425246031608316922335975823430044322843699357307122284460738750,
  .pock 35801 200 179 12921 [(0, 3, 3), (29, 2, 2)],
  .pock 214807 214806 1 165693 [(0, 1, 3), (3, 1, 2), (644, 1, 2)],
  .pock 14177263 14177262 1 3467232 [(0, 1, 3), (3, 1, 2), (9, 1, 2), (645, 1, 2)],
  .pock 85063579 85063578 1 27170396 [(0, 1, 2), (3, 1, 2), (646, 1, 2)],
  .pock 3572670319 3572670318 1 2814605614 [(0, 1, 3), (3, 1, 3), (1, 1, 2), (647, 1, 2)],
  .ecpp 740659086853689181 157717683413842861 352031484560458301 4 313585413916015252 207312464 648 477096860971782231
]

private def certC13 : List Cert := [
  .ecpp 2685657253320463518208237 91177406903306887446312 60784937935537924964208 1 78064189938446317544485 3626037 649 1560204392342006182276261,
  .ecpp 11667246475666978448473113055559262953 1471934620306780212423324096063135212 4870371905426846291106587082561844459 5 7591001826748101297002678404975372382 4344279770340 650 1183735577156001078544895008734748668,
  .ecpp 46728286599482404262622703235962291605127015900957 9258254981856187063577481362950334136443372215238 37324361054225727550800123065941750494380258744130 1 37056316887021581878331986902422992592408379320375 4005082664272 651 39245511548421377182469224182851748653550458093670,
  .ecpp 58610916055437983807373555698446436341307676923452666171 0 27 3 49655954641330525951023006087528938482240005287618578859 1254292 652 14853052142634267131436067915021878669222505786673864990,
  .ecpp 1288605006276761707930946959570604790205801124264003648490957113 264539070811079004044240125209738700466295557948558912979465044 605894382632973238673142403330027397046130746720373824816629067 1 636070172777073065535578983813707963090033314183679235862520620 21985751 653 260771139134340777527049233561366800051224361767296058315575942,
  .ecpp 19359857290541364902643258854529294182902150289074110555904895250257393 13950184731456739445537690027140513368408608985448578987695089382862111 8540512172372113988432121199751732553915067681823047419485283515466829 1 9893516228186925435545017627312296451490552466990381343644392991508599 15023888 654 17046571095312026911623668118925610970318521846770843956804662344493718,
  .ecpp 567945647532585123055998392504795568405504467141398132293192347918803210057244190103 210402967884498125027483717639869618593122653584568818699987311051780492176452027073 420805935768996250054967435279739237186245307169137637399974622103560984352904054146 1 248384571024839806229168900168045867782601487599044508451879291189175243790435083598 29336251761012 655 214117093498319647648591785002347169442990845952773683905302151163359867235917458439,
  .ecpp 1014357481153915203342918318291012783017885946191776474913195238058508208309827794178433131851 0 100000 1 972903915760154073162259057192015729548535425387499214365581370402888381924170639057787032613 1786011541 656 586508307874662831614411071195759892560529787827240421576720929856507539440957654645018394379,
  .ecpp 1892255539107179222656751485464648191036242416572997258974088745923294202524217150866384692679881925805471861 1298950926659844735404449071654767774922838022508365465343994129854580435870056300223677803880438427732884206 235215438070836749384048885948295786269811209481244557237966504595288889738631816526990305026998309886765517 4 1626270759120511502467118232839051063445808225872226501652726376729911081014553911889003917942043082387385495 1865472059174427 657 779234161008520398193684064338673179160851310251688226709542313736112425985652000397101719558193332883954565,
  .ecpp 60401345031772997559789510959744782054436935819531956618908474369219110848568369943095225519992333432449604594875128745676288139 14055035754560113364401619275945378435080982529961922913541166019357852966955049199283680715668344201550737965927864620657989029 9370023836373408909601079517296918956720655019974615275694110679571901977970032799522453810445562801033825310618576413771992686 3 59484794811395390945069984743670727391438575441113924864582250388361449150151411520813021203957731380161504571811446708817497743 31920289719575663359 658 24790721154472614146582090261036240070774754794092557624360137451125720809719555778580092894285384270440066612306571410050626207,
  .ecpp 13165703827079947192981404624962180048698889314434312908707212248936478372607558645975194889620022347948051012122061664052265960691655101 3162094281066459521276494659684253855590916215386524365300858005641720096737637615067380753452801626464244615150724653987243298896808192 2108062854044306347517663106456169237060610810257682910200572003761146731158425076711587168968534417642829743433816435991495532597872128 1 10465465471824758543414612986478826457042108151758550952910618564468038830997246485433654009301456875592495836125625535927401025951214668 217970375 659 10499035486058991239665633571061280786717592360076573223988125152680307975650110813604501875472427980519825359711169061314756408788365463,
  .small 199,
  .pock 97506473 98392 991 33076673 [(0, 3, 3), (1, 2, 3), (182, 1, 2)],
  .pock 79051032829399 79051032829398 1 54155270198679 [(0, 1, 3), (3, 1, 2), (1, 1, 2), (274, 1, 2), (661, 1, 2), (662, 1, 2)],
  .ecpp 923316155757192298284995351 587564826390940553454087811 587564826390940553454087299 2 457922486548077676307553116 11680001167725 663 150114464366215354987759946,
  .ecpp 1354271556061798344377087651613646691 1117811443098627204882675521966819489 1196631480753017584714146231849095223 1 534051514652603888733503934040877420 1466747384 664 331221404651536171887450955876646577,
  .ecpp 129568131299314550468257016830577222816888749 7629068017993003437427943082906891854236103 53361467790428854739322929720734930077944387 4 118050460848427951259627303268906123451132039 95673671 665 85588330757658617688378378727832138044049905,
  .ecpp 2454355729132820211925399816943337038821530745894183 844824430150771713710881896192514415388821448849571 1689648860301543427421763792385028830777642897699142 7 262125145391674336669623252491689875935950827736122 18942588 666 1569360888620443307189517359453857622060384344339118,
  .ecpp 71470998365470118204581417820042038894262482580867949929483 65927101990790475091188929323401146982148901435092577147501 64079136532563927386724766491187516344777707719834119553507 7 8091939360502544002395694690998254791847984012213146884880 29120065 667 353391003474892191830716127005078717446374767265536597936,
  .ecpp 3987795824799770715342824788687062628452272409956636682999616403 3638998451390163182983401980588112947458606188486420977868684899 3755264242526699027103209583287762841123161595643159546245662067 2 2909489221090471609787560125089332700882032582254801057907086863 55796 668 1830810927183908255143273811653375540400257156536311959160611948,
  .small 229,
  .pock 70078389473 12670112 5531 47763978503 [(0, 5, 3), (1, 1, 3), (12, 1, 2), (13, 1, 2), (670, 1, 2)],
  .ecpp 294662403345513538039 166738465714993745989 38814528084473953939 4 235226727257615817822 4204754213 671 220483931884373374349,
  .ecpp 5119316775383685637826516270927 1197501000089751026392167548680 578792150043379662756214314982 1 911512006063078482481798570474 17373498340 672 3004391899133833787207893326348,
  .ecpp 27789371547219174566623914962418788203 20731753376496844517957523860852111832 13821168917664563011971682573901407888 1 698271930269831850474838964645773110 5428336 673 16360017214014712515958814652576198513,
  .ecpp 286247771964343583461634512651993878536622725833 218615601719316777236317287127809947068268168954 50327810491429990337000020534542005199971204025 1 121456726352720079966680608925700536150742402318 10300620562 674 14073537644140416089525931181350225982999265975,
  .ecpp 13240075133117289792493353401357373419449905216495396982721648447 12364965402171431897031313666439694374276343851679316630335590095 3829951890408524667189757977174005109700927495621078759316510581 2 5932787639212088605577347948118538324695304992648728180123102986 46253897601573430 675 6324999282424130064828614959197079135976026162735060841464775709,
  .ecpp 1476475227036382503281437027911536541406625644706194668152438732078534977 914675357667878812038987248175121518490647075037950605668886878491846514 1080284222844419369088041456701689673093322723851575794693037952201441744 1 687012313383811954069230513437307877946537067784420891094943807782045033 111515623 676 1405408867708856760002639322173983043328616047384478512366819467856829676,
  .small 811,
  .pock 1243444516399 52217046 23813 1026873754646 [(0, 1, 3), (3, 2, 3), (1, 2, 2), (97, 1, 2), (678, 1, 2)],
  .ecpp 1293728277306946134439 0 1296 1 250232086306804797470 1040439087 679 783420434558501745900,
  .ecpp 476368096846641136336166348236495573 286600596759788506795245363572973146 32277698890978625751441459636483573 4 43599095952148853590424977081239915 368213407098328 680 257685945569347024983803540588030830,
  .ecpp 1924496266426159370784528222797565786236525561 3 0 1 1924496266426159370784528222797565786236525559 4039935250 681 385262002399192277482654424051709662608438919,
  .ecpp 69123459707058357578324336544709318812898849740121769233 5 0 1 52345120072622343563741903622354137566504917388340521457 35917689690 682 47467960576010478887337397892093172508387456747410095723,
  .ecpp 1313439028868006491973925070107327292151227567971796338662674322797485557 479811281708220618691562276754994566319203569266087423864231121126361822 319874187805480412461041517836663044212802379510724949242820747417574548 1 631295810634838198496816792330749449571225355880656556309701849234028477 19001349678304487 683 505175131596563115326636615691575500631887474340315031933390101745248985,
  .ecpp 33862935310225652423331651130049120010920015669280021613075771291932904053052423 31538991707716438445513531682330903506448718341254445285526818755398496644220920 32313639575219509771452904831570309007939150783929637394709802934243299113831421 1 1673727140295873475568092132131977938200886932244261398156497814924755603222045 25781886 684 1346569232225164800110755399465151879814352531579852541523950874936301903088451,
  .ecpp 202864176532122465901159549017434985410699005324328110358399366698995434565643033979789 187335689428516406975020749922980065699582662716769177404035778547437580988583485810949 124890459619010937983347166615320043799721775144512784936023852364958387325722323873966 2 119439953653144853916030618016642663075098789929529904424182480482190235018695706128926 5990744 685 7808967986650706476943682177514216657583423701139448642167367926308245389821931342024,
  .ecpp 8015687004359611503716838773315321255839077303699799498282226546079599685291240453938047154741 3937545427143107801516054125123028172839955583236183225594253579353317621125279125558544494598 7921956237644014236593685091269144649066299878881510800219746954497623389930785652057408377711 2 1876074874818573206703306270804984466363833005336992720123682737269485359352592895586721821764 39512580 686 7103559606790105865071512427199989762139280948617096347071218754505306958509863677664521131747,
  .small 4327,
  .pock 69233 69232 1 33540 [(0, 4, 3), (688, 1, 2)],
  .pock 201468031 201468030 1 56462018 [(0, 1, 3), (3, 1, 3), (29, 1, 3), (274, 1, 2), (689, 1, 2)],
  .pock 2445418960279 2445418960278 1 1902251982759 [(0, 1, 3), (3, 1, 2), (1, 1, 2), (4, 2, 2), (690, 1, 2)],
  .ecpp 1098760693436367474313 79502165202260355213 265007217340867850710 2 909257412612079352639 449313885 691 607170441643851159495,
  .ecpp 14098758607649227753809188353321597 10998585404556588733425667816960484 5265608134309299808694764853732914 1 6647041706767816105927446552075012 12831509801789 692 12549365764302887756379532559269097,
  .ecpp 73261943303271988145975554985865066802937 9 0 2 46484077822393855748460712423616905338671 5196340 693 20585924537505681975847590604071765938169,
  .ecpp 19049750996390024134257726334495732717711607962575617 1483605922031355593121031411435180328698057885621628 7338987613484245106833263052455364458369241244606291 3 8456803545641122684785711426943851072779310237488558 260022463744 694 151498451897471259120079243583030178606872693187438,
  .ecpp 604470715876362274598017529812981200855307136026452403648903 538443727342958660953042769887708033996422215500671984863323 560452723520759865501367689862799089616050522342598791125183 2 167351987782164931788912388969107987561162795854121953913708 31731161 695 271408882480958693108492903215156627908201500175264370213346,
  .ecpp 114869383550132752128685065242949895234322547497661021327599618957 47439354010430869367024606314754855416405448728482877570187473573 101542266530618743198927830167323105633314780803864177202783171083 3 19786296939171604058490108075243772170930713250744966852999391013 190033 696 64927298684109350444746759219242408759650784687302476732693826599,
  .ecpp 32577408841233767625676454492577125572638852206178839650002930172288475911 16051531151895673490020851517232655065455001825832766621041283910717082878 32419293328752960743798204006539853758729236021341070847362809388670372526 2 22896518155244884612196373424243588472483752980924974918430529974020784118 283603932 697 30938310342463989260343443691839643061892940495930244566725415487292554449,
  .ecpp 429450330144472052179577516419082604776061714756671820854927254969640469544863233532101 27022403098670099074012600263302435958026179899553986885744413815656580891849791176749 179179980846384149491875972490764116202722144784962589465968303410755597704087466079699 1 176418838267963497416075156836927302005310660318185294905161997952993577664930928743313 13182458194800 698 405993243785686099188074368451031975202308274251214557855412883717469562458092353702777
]

private def certC14 : List Cert := [
  .ecpp 83159160295890816799218433099086936258242432815862276895929357350590203128378249950429231347043983 26584334445182063174810097951901742525471289960251701277894164068879982565536753127635830584271007 33175007953346332716554704440281184246076011323597486329027641995873139799537010458499947716207368 1 8312174725179465427471059930338498644456961930457332952530078314371158935380699866673148236712506 193640927620 699 65338971205221667981674110224244027987954104893342859230721889647455263838021231179453421813942236,
  .ecpp 307706993434466865456401903551551578318956034208374691542093028550401474278226491056501630489880176769822407 65061009281810263616514141754171073187452179470895637165608816232870291822210271798640921892030611512710043 130122018563620527233028283508342146374904358941791274331217632465740583644420543597281843784061223025420086 4 153204171995079282512149623222708316958203166065420165406147825379036178631346933855389560813724777661863366 3700217659 700 23747316730159331875326550391460989851592621309721591881021617116379676038307653169207114382643951830903703,
  .pock 43380041 8360 5189 1841030 [(0, 3, 3), (29, 1, 2), (9, 1, 2), (13, 1, 2)],
  .pock 4389105788299 4389105788298 1 2934962165247 [(0, 1, 2), (3, 2, 2), (1, 1, 2), (9, 1, 2), (97, 1, 2), (702, 1, 2)],
  .ecpp 39787886975184644677021 1771631330991524067240 2362175107988698756320 1 34621939063952480547627 9065146500 703 8987920710312519586999,
  .ecpp 57590163246997866958760515320878671 23767368959078484776631323783219767 35041633721718278837341054295772735 2 43343327886179204765410241909714349 1447429547664 704 22308184335020451789081527172059384,
  .ecpp 358957835141573821891122536687683205067861353 350566230826999094582454748037102437351975801 114058208837474789091262319795507223212030083 1 184671462666484121249746066395506790364031580 6232971308 705 317314583894204331498727049407000135718468823,
  .ecpp 2423391689788044209267613734871578769286441524593074004703848629 1445220278607593976205410018236580955566706482670063466028704932 1771277415667744053892811257114913560139951496644400312253752831 1 1727209543177414188618484056120532198535510386568697938706730020 6751187611860464828 706 1782129928282439522908279913205826745882475972049554791104111028,
  .ecpp 2388987100892084569134167581129323824600775934984068529143761591644255111 317675343734878697615705252748132354789663981136624728093934765020230815 1008112596120613988121859362208529511393367965752439328443877040561572247 2 1764875313368076724007476597241852967474608476501172982664646184715264022 985803125 707 2019988345156973465697047625208076199746410007713221588910063955338575732,
  .small 1709,
  .pock 94583 722 131 5478 [(0, 1, 5), (13, 2, 2)],
  .pock 567499 567498 1 419395 [(0, 1, 2), (3, 1, 3), (710, 1, 2)],
  .pock 1939711583 1939711582 1 1312498292 [(0, 1, 5), (709, 1, 2), (711, 1, 2)],
  .ecpp 184142664346799 23690869097246 77174800847097 3 43598380866972 94933 712 9096596438995,
  .ecpp 11970416524197206264741 3951010149377081390279 1277874691103706432125 1 207734138109097237503 65006209 713 2366473144800545108846,
  .ecpp 342757698682233654949689456553 6996600188722344621229206649 251827133083896918703890326532 3 317694055407366506870257099469 28633732 714 61198719012170153988065299884,
  .ecpp 888072653724926424941910939992249635457 9061965854335983927978683061145404409 18123931708671967855957366122290808818 2 759048810913703595827899731705193642237 2590963404 715 829253908313495630597259372502250293609,
  .ecpp 823858809218072474231574595572816099422753857877 1 0 2 431085190842666127484568031937568052202210223373 927693028 716 467276507342225849943905821594975949863083819227,
  .ecpp 1767366705046343640974815778863667346500325589871615905937955253 4 0 5 250444826583492037055597861239084225657035293678002559735250548 2145230087087080 717 808522220829742912239979982095046625995339337792315175783146826,
  .ecpp 82281144336295989585340713815384441479925901307982452831610787275933573 12975690665278588339061151529327787617428017831500015752665894097317899 44727968999136780980528439977565197316545990877994171947424787888401723 2 55518414751478249247631453362018125656872265556765728138611596076732424 46555785 718 49174151373980496538722134690556703002649345532323643212250684252596919,
  .small 1627,
  .small 1789,
  .pock 10236659 3578 2861 7415369 [(0, 1, 2), (721, 1, 2)],
  .pock 99930265159 99930265158 1 6447622770 [(0, 1, 3), (3, 1, 3), (720, 1, 2), (722, 1, 2)],
  .ecpp 352797006410534969 14453254619962168 244833507353664758 1 138300377567789636 3530432 723 258200204122534208,
  .ecpp 13518047383870217601429037059221341 4 0 1 9901222902958217024735663381647602 38316785965411048 724 12690043940069145457543944149231658,
  .ecpp 11748487759929786260735100579257219140721896331 8948500075926696221275131497928513693329687534 8015170847925666208121808470818945210865617935 3 9706635520889535153459676025149721120729613270 869096506789 725 6077987034864706040067223725822775953968847187,
  .ecpp 251291647279759938951871029325592915829079471693096739 40709007419984087938056254929647189754663876311415946 221806441413152076551989026123258196892271482877285754 2 120143578527828918086379294349988366821666363187286292 21389276 726 26101099798821041788848411392668845089316360433422239,
  .ecpp 935340430381060141330866666255660694369268484973888843650101 452076764495281883520581130891953391111443306988239948313267 301384509663521255680387420594635594074295537992159965542178 2 703456278572171150968879790272335838824067662065412389335595 3722131 727 551097260565581741052139627410838789194085840072252703259121,
  .ecpp 1583620032002700969109397410762927871295384728642635772916703845240181 675593412861245772689279237725719743538534178810783954511286226113379 372917873147427373882573180046650367619583995533500015042813686404445 1 468806889190035706419240103645444235800397446729646198749468857542660 1693094814 728 365369349930585200575140520782699195710903206095381770318319805932532,
  .ecpp 5272493449209568587646043973612216714255778679494571578509044290695422203153 246666360196938881293382174204080314117229411906178787298668738745984664472 164444240131292587528921449469386876078152941270785858199112492497323109648 2 3276077578466410990122915624649353925545090780599889720081804560309757758428 3329393 729 5083231002686983105635352410507545834583612668357546864289431898242318372189,
  .small 2969,
  .pock 754195130197 9370164 80489 305429921472 [(0, 2, 2), (3, 1, 2), (221, 1, 2), (731, 1, 2)],
  .ecpp 2251423570310073544559 192143755536666758902 1629044883897826868974 4 237266127474776456241 2985200355 732 335245137576191514303,
  .ecpp 48389371609155023124905582196606928243 15523998880348645918845821390906614505 42608913659669112695834269058342361832 1 13866989978684115121997030933307216595 21492788939084740 733 11080180493902063892319233169931951889,
  .ecpp 2931579106922031864578822678122537103230142557 1473947936875455724120335706440088228154672777 10877844552586389107899156505092902052801998 4 827943024815304532899912424065464152376248026 60583120 734 472162010543407229685022177020659219811653260,
  .ecpp 17668849351253263644344628966843524294304227774881979826085226585707 0 32 2 13798905986753338035058645572729372054470233150509820612076101231195 6027075752291198022511 735 5896399628606005071341207948248919542837409133628201467403147425124,
  .ecpp 153083904475345790698149223310665389766178449653686710164582374234636069373353 101530813190518943199851266299945915742683921146393693709757811554423904812254 49977721905692095701553309289226441719189392639100677254933248874211740251155 1 122052373298698820063097816127883196360559934960966126977750304268828750048512 8664056240 736 15337396597192205826502394592292511443463009037158900931178237754116486836393,
  .small 1321,
  .pock 118891 118890 1 17048 [(0, 1, 2), (3, 2, 2), (29, 1, 5), (738, 1, 2)],
  .pock 3604062962911 3566730 1010467 3302533406334 [(0, 1, 3), (3, 1, 3), (29, 1, 3), (739, 1, 2)],
  .pock 43248755554933 43248755554932 1 15903421774018 [(0, 2, 2), (3, 1, 2), (740, 1, 2)],
  .ecpp 30299409954825720893612173 2 0 1 5027365268108792562523204 700584550146 741 28593597624598596492956469,
  .ecpp 278393929948665962360194399827867443 117888865326636127163614265452214358 78592576884424084775742843634809572 1 253141854332239034035453650224822069 9188097404 742 156228829352240722993260070853366812,
  .ecpp 782830954126233692132573164165857364133802541 727251786759671312926722377085043958688031548 186838094886661391769723338614201247450239523 4 724181069310430692324511382048780049417029185 2811954105 743 431443230075444463810303836192379039313958590,
  .ecpp 13409098017424969904427905962654993717161285062412088493 4 0 3 5151187808569544777358058655613561554806822462519934779 17128982888 744 2438973602065539095389573332184094925766976468523366587,
  .ecpp 100207309277992235255026460033347160410434810523157000232205176397 39684561935304229223469100908814971905168684215425964048326744365 86315185673069717382967621222869016010369849128286952141837384619 5 58327095527770352047017813699576766223802325970707352749411089407 7473083510 745 77752260477060654336033294043244467648592190883036013419058688827,
  .ecpp 1244666864935793005828156005589143096022236302705537193166716344690070681409 766104354755078734599591677943133132613450690055491225570780952125182933903 925625191481983491675779787158469787083045894272173214769426082980145516405 2 1075182296289900980054553004749748195622530023587660594056947506996547979802 12420918932 746 34917496703611207776048507938686263516011847896363730336662886029261550045,
  .small 929,
  .pock 34714710528653 2386054748 14549 16302145975506 [(0, 2, 2), (1, 1, 2), (9, 1, 2), (24, 1, 2), (31, 1, 2), (748, 1, 2)]
]

private def certC15 : List Cert := [
  .ecpp 14847762639499891787459 13892643405380015707552 8625016114173426418430 7 13322261950566541819587 427708093 749 12544497412224556112383,
  .ecpp 163108897727261615038825988607761 134629566378057206063792879485769 144122676827792009055470582526433 1 73461240255313412001665795995041 10985419264 750 20596129531525020951604873758519,
  .ecpp 2095233287734289074796157213168300518173 2 0 1 1505320187434406076687655091788693870934 12845610 751 242255902956135175655527550580418278813,
  .ecpp 25683759320914701452870585849320120379832802580359 18345542372081929609193275606657228842737716128810 11007325423249157765515965363994337305642629677261 3 4319236076148421920764277211082336696938363215336 12258185984 752 12775775261586357414497757819813889413070117443886,
  .ecpp 5938424399084880038775158874630592415851663738634512665200203297 1367570704770580930226573158694110278615125974061145156165743605 2579094216206976421163524237436836790099865333992312965485744251 2 2925202521776910230305852811259788026103366163525006144038852398 231213208506012 753 2212909636612213241130877759153944816087685044568994210912412649,
  .ecpp 45690575911764605241856363185866173974750044514728621435137626647781525779 9791459044879229870249773431524443131218838531375613211652061991802174958 36988023304429223408070757744927078070645922030736156431193125759722467158 1 16768654234693794023406203502016077981548393881095916982672408103669903759 7694057016 754 33131299633646611173774046263629179409092158181129253761701042779454954141,
  .ecpp 84182460240166730173513362714473505550606427546179025767663847708261255558181734309046373 4284907731835211051935720116078561790452082857135575074334862567400180425476159204978156 33774030389169191460418747726262584237471586324907108688334432659287325753362123709652999 2 77828924285679562786829206684402419630439021762331561853394285595202959993259502437184874 1842446906397848 755 30838653433066424271417088570214039636866302097942401479956516662535808840832099003585148,
  .ecpp 88895331094252224395547334812680590285351577786328700992010571109649134395986630730167108325699 41311072680431465287207907809552449561829914084437874436103001593318716996341832905879158543940 27540715120287643524805271873034966374553276056291916290735334395545811330894555270586105695960 1 48086610088160106182505308960270332227989612632798314470259870330249190274624375657841430151746 1055984 756 83302683246510809894020148477658706947889647135332977066602815679125851693724770646935851590190
]

private def certChunks : List (List Cert) := [certC0, certC1, certC2, certC3, certC4, certC5, certC6, certC7, certC8, certC9, certC10, certC11, certC12, certC13, certC14, certC15]

private def targetList : List (Nat × Nat × Nat) := [
  (31, 56, 8),
  (35, 12, 11),
  (37, 21, 15),
  (41, 10, 17),
  (43, 36, 22),
  (47, 9, 28),
  (49, 11, 35),
  (53, 21, 38),
  (55, 17, 41),
  (59, 18, 46),
  (61, 9, 51),
  (65, 16, 56),
  (67, 24, 63),
  (71, 25, 69),
  (73, 32, 72),
  (77, 9, 79),
  (79, 39, 83),
  (83, 10, 87),
  (85, 11, 91),
  (89, 90, 96),
  (91, 9, 102),
  (95, 73, 106),
  (97, 3, 110),
  (101, 7, 115),
  (103, 3, 120),
  (107, 9, 124),
  (109, 20, 129),
  (113, 82, 134),
  (115, 33, 138),
  (119, 108, 145),
  (121, 39, 149),
  (125, 21, 153),
  (127, 17, 160),
  (131, 6, 164),
  (133, 15, 169),
  (137, 96, 174),
  (139, 20, 181),
  (143, 25, 187),
  (145, 8, 192),
  (149, 13, 199),
  (151, 32, 208),
  (155, 36, 216),
  (157, 11, 220),
  (161, 10, 229),
  (163, 18, 235),
  (167, 468, 249),
  (169, 108, 257),
  (173, 36, 265),
  (175, 89, 273),
  (179, 129, 281),
  (181, 8, 285),
  (185, 36, 290),
  (187, 197, 300),
  (191, 640, 316),
  (193, 24, 324),
  (197, 91, 332),
  (199, 11, 341),
  (203, 76, 348),
  (205, 72, 359),
  (209, 18, 367),
  (211, 9, 373),
  (215, 139, 384),
  (217, 111, 392),
  (221, 49, 399),
  (223, 71, 406),
  (227, 114, 415),
  (229, 23, 424),
  (233, 24, 431),
  (235, 48, 441),
  (239, 36, 449),
  (241, 114, 458),
  (245, 192, 468),
  (247, 89, 478),
  (251, 76, 487),
  (253, 65, 498),
  (257, 156, 509),
  (259, 201, 523),
  (263, 67, 531),
  (265, 119, 540),
  (269, 463, 555),
  (271, 20, 562),
  (275, 12, 569),
  (277, 213, 581),
  (281, 12, 590),
  (283, 33, 597),
  (287, 303, 610),
  (289, 66, 619),
  (293, 61, 627),
  (295, 276, 643),
  (299, 354, 660),
  (301, 5, 669),
  (305, 42, 677),
  (307, 144, 687),
  (311, 205, 701),
  (313, 35, 708),
  (317, 24, 719),
  (319, 45, 730),
  (323, 48, 737),
  (325, 36, 747),
  (329, 127, 757),
]

set_option maxRecDepth 50000 in
private lemma chunk_0 : checkRange certChunks 0 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_1 : checkRange certChunks 20 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_2 : checkRange certChunks 40 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_3 : checkRange certChunks 60 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_4 : checkRange certChunks 80 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_5 : checkRange certChunks 100 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_6 : checkRange certChunks 120 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_7 : checkRange certChunks 140 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_8 : checkRange certChunks 160 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_9 : checkRange certChunks 180 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_10 : checkRange certChunks 200 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_11 : checkRange certChunks 220 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_12 : checkRange certChunks 240 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_13 : checkRange certChunks 260 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_14 : checkRange certChunks 280 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_15 : checkRange certChunks 300 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_16 : checkRange certChunks 320 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_17 : checkRange certChunks 340 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_18 : checkRange certChunks 360 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_19 : checkRange certChunks 380 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_20 : checkRange certChunks 400 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_21 : checkRange certChunks 420 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_22 : checkRange certChunks 440 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_23 : checkRange certChunks 460 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_24 : checkRange certChunks 480 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_25 : checkRange certChunks 500 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_26 : checkRange certChunks 520 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_27 : checkRange certChunks 540 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_28 : checkRange certChunks 560 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_29 : checkRange certChunks 580 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_30 : checkRange certChunks 600 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_31 : checkRange certChunks 620 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_32 : checkRange certChunks 640 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_33 : checkRange certChunks 660 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_34 : checkRange certChunks 680 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_35 : checkRange certChunks 700 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_36 : checkRange certChunks 720 20 = true := rfl
set_option maxRecDepth 50000 in
private lemma chunk_37 : checkRange certChunks 740 18 = true := rfl

private lemma all_checks : ∀ j < 758, checkCert certChunks j (getCert certChunks j) = true := by
  intro j hj
  by_cases h0 : j < 20
  · exact checkRange_sound certChunks 20 0 chunk_0 j (by omega) h0
  by_cases h1 : j < 40
  · exact checkRange_sound certChunks 20 20 chunk_1 j (by omega) h1
  by_cases h2 : j < 60
  · exact checkRange_sound certChunks 20 40 chunk_2 j (by omega) h2
  by_cases h3 : j < 80
  · exact checkRange_sound certChunks 20 60 chunk_3 j (by omega) h3
  by_cases h4 : j < 100
  · exact checkRange_sound certChunks 20 80 chunk_4 j (by omega) h4
  by_cases h5 : j < 120
  · exact checkRange_sound certChunks 20 100 chunk_5 j (by omega) h5
  by_cases h6 : j < 140
  · exact checkRange_sound certChunks 20 120 chunk_6 j (by omega) h6
  by_cases h7 : j < 160
  · exact checkRange_sound certChunks 20 140 chunk_7 j (by omega) h7
  by_cases h8 : j < 180
  · exact checkRange_sound certChunks 20 160 chunk_8 j (by omega) h8
  by_cases h9 : j < 200
  · exact checkRange_sound certChunks 20 180 chunk_9 j (by omega) h9
  by_cases h10 : j < 220
  · exact checkRange_sound certChunks 20 200 chunk_10 j (by omega) h10
  by_cases h11 : j < 240
  · exact checkRange_sound certChunks 20 220 chunk_11 j (by omega) h11
  by_cases h12 : j < 260
  · exact checkRange_sound certChunks 20 240 chunk_12 j (by omega) h12
  by_cases h13 : j < 280
  · exact checkRange_sound certChunks 20 260 chunk_13 j (by omega) h13
  by_cases h14 : j < 300
  · exact checkRange_sound certChunks 20 280 chunk_14 j (by omega) h14
  by_cases h15 : j < 320
  · exact checkRange_sound certChunks 20 300 chunk_15 j (by omega) h15
  by_cases h16 : j < 340
  · exact checkRange_sound certChunks 20 320 chunk_16 j (by omega) h16
  by_cases h17 : j < 360
  · exact checkRange_sound certChunks 20 340 chunk_17 j (by omega) h17
  by_cases h18 : j < 380
  · exact checkRange_sound certChunks 20 360 chunk_18 j (by omega) h18
  by_cases h19 : j < 400
  · exact checkRange_sound certChunks 20 380 chunk_19 j (by omega) h19
  by_cases h20 : j < 420
  · exact checkRange_sound certChunks 20 400 chunk_20 j (by omega) h20
  by_cases h21 : j < 440
  · exact checkRange_sound certChunks 20 420 chunk_21 j (by omega) h21
  by_cases h22 : j < 460
  · exact checkRange_sound certChunks 20 440 chunk_22 j (by omega) h22
  by_cases h23 : j < 480
  · exact checkRange_sound certChunks 20 460 chunk_23 j (by omega) h23
  by_cases h24 : j < 500
  · exact checkRange_sound certChunks 20 480 chunk_24 j (by omega) h24
  by_cases h25 : j < 520
  · exact checkRange_sound certChunks 20 500 chunk_25 j (by omega) h25
  by_cases h26 : j < 540
  · exact checkRange_sound certChunks 20 520 chunk_26 j (by omega) h26
  by_cases h27 : j < 560
  · exact checkRange_sound certChunks 20 540 chunk_27 j (by omega) h27
  by_cases h28 : j < 580
  · exact checkRange_sound certChunks 20 560 chunk_28 j (by omega) h28
  by_cases h29 : j < 600
  · exact checkRange_sound certChunks 20 580 chunk_29 j (by omega) h29
  by_cases h30 : j < 620
  · exact checkRange_sound certChunks 20 600 chunk_30 j (by omega) h30
  by_cases h31 : j < 640
  · exact checkRange_sound certChunks 20 620 chunk_31 j (by omega) h31
  by_cases h32 : j < 660
  · exact checkRange_sound certChunks 20 640 chunk_32 j (by omega) h32
  by_cases h33 : j < 680
  · exact checkRange_sound certChunks 20 660 chunk_33 j (by omega) h33
  by_cases h34 : j < 700
  · exact checkRange_sound certChunks 20 680 chunk_34 j (by omega) h34
  by_cases h35 : j < 720
  · exact checkRange_sound certChunks 20 700 chunk_35 j (by omega) h35
  by_cases h36 : j < 740
  · exact checkRange_sound certChunks 20 720 chunk_36 j (by omega) h36
  exact checkRange_sound certChunks 18 740 chunk_37 j (by omega) hj

private lemma all_cert_primes : ∀ j < 758, Nat.Prime (getVal certChunks j) :=
  all_primes_of_checks certChunks 758 all_checks

set_option maxRecDepth 4096 in
private lemma targets_ok : checkTargets certChunks 758 targetList = true := rfl

set_option maxRecDepth 4096 in
private lemma admissible_ok : checkAllAdmissible targetList 30 301 = true := rfl

theorem main : OMA.R_mse_4632595_R2_H2_R1.H1 := by
  intro m hlo hhi hd2 hd3
  obtain ⟨n, idx, hmem⟩ :=
    checkAllAdmissible_sound targetList 301 30 admissible_ok m hlo (by omega) hd2 hd3
  exact ⟨n, checkTargets_sound certChunks 758 all_cert_primes targetList targets_ok m n idx hmem⟩

end OMA.P_MSE4632595_H1

theorem OMA.solution : OMA.R_mse_4632595_R2_H2_R1.H1 :=
  OMA.P_MSE4632595_H1.main
