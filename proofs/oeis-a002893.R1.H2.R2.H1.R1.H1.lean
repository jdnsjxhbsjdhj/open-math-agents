import OMAReductions.R_oeis_a002893_R1_H2_R2_H1_R1

-- Step oeis-a002893.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a002893.R1.H2.R2.H1.R1
-- Credit: @seionwon
-- Lucas (X+2)^p lifting idea inspired by merged Barrucand sieve proofs on main.

open Polynomial

namespace A002893Proof

private inductive Step where
  | lucasP (p D : ℕ) (sirs birs : List (List ℕ))
  | qNoRoot (q : ℕ)
  | qNoFac (q D : ℕ)

private inductive Cert where
  | skipEven
  | skipPrimePow (p r : ℕ)
  | skipPow2Plus1 (r : ℕ)
  | qIrred (q : ℕ)
  | steps (ss : List Step)

private def B : ℕ := 4294967296

private def powB : ℕ → ℕ
  | 0 => 1
  | k + 1 => powB k * B

private def powModNatGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with | true => (acc * b) % m | false => acc
      powModNatGo m fuel ((b * b) % m) (e / 2) acc'

private def powModNat (b e m : ℕ) : ℕ := powModNatGo m 12 (b % m) e (1 % m)

private def isPrimeGo (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    match Nat.ble p (d * d - 1) with
    | true => true
    | false =>
      match Nat.beq (p % d) 0 with
      | true => false
      | false => isPrimeGo p fuel (d + 1)

private def isPrimeSmall (p : ℕ) : Bool :=
  match Nat.ble p 1 || Nat.ble 901 p with
  | true => false
  | false => isPrimeGo p 30 2

private def modPackedGo (p mtail : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, a => a
  | steps + 1, pk, psh, a =>
    let ak := a / pk
    let aLo := a % pk
    let c := ak % p
    let a' := match Nat.beq c 0 with
      | true => aLo
      | false => aLo + (p - c) * mtail * psh
    modPackedGo p mtail steps (pk / B) (psh / B) a'

private def cleanLanesGo (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, pi, a, acc =>
    let c := (a % B) % p
    cleanLanesGo p n (pi * B) (a / B) (acc + c * pi)

private def modPacked (p dm mtail pkStart pshStart a : ℕ) : ℕ :=
  let r := modPackedGo p mtail (dm - 1) pkStart pshStart a
  cleanLanesGo p dm 1 r 0

private def mulModPacked (p dm mtail pkStart pshStart a b : ℕ) : ℕ :=
  modPacked p dm mtail pkStart pshStart (a * b)

private def powModPackedGo (p dm mtail pkStart pshStart : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with
        | true => mulModPacked p dm mtail pkStart pshStart acc b
        | false => acc
      match Nat.beq (e / 2) 0 with
      | true => acc'
      | false =>
        powModPackedGo p dm mtail pkStart pshStart fuel
          (mulModPacked p dm mtail pkStart pshStart b b) (e / 2) acc'

private def powModPacked (p dm mtail pkStart pshStart base exp : ℕ) : ℕ :=
  powModPackedGo p dm mtail pkStart pshStart 10 base exp 1

private def topLaneGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n + 1, k, pk, a =>
    match Nat.beq (a / pk) 0 with
    | true => topLaneGo n (k - 1) (pk / B) a
    | false => k

private def scaleLanesGo (p c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, pi, a, acc =>
    let v := ((a % B) * c) % p
    scaleLanesGo p c n (pi * B) (a / B) (acc + v * pi)

private def modGeneralPacked (p maxDeg pkMax a b : ℕ) : ℕ :=
  match Nat.beq b 0 with
  | true => a
  | false =>
    let db := topLaneGo (maxDeg + 1) maxDeg pkMax b
    let da := topLaneGo (maxDeg + 1) maxDeg pkMax a
    match Nat.ble da db with
    | true =>
      match Nat.beq da db with
      | false => a
      | true =>
        let pdb := powB db
        let lb := b / pdb
        let inv := powModNat lb (p - 2) p
        let btail := scaleLanesGo p inv db 1 b 0
        let r := modPackedGo p btail 1 pdb 1 a
        cleanLanesGo p db 1 r 0
    | false =>
      let pdb := powB db
      let pda := powB da
      let psh := powB (da - db)
      let lb := b / pdb
      let inv := powModNat lb (p - 2) p
      let btail := scaleLanesGo p inv db 1 b 0
      let r := modPackedGo p btail (da + 1 - db) pda psh a
      cleanLanesGo p db 1 r 0

private def gcdPacked (p maxDeg pkMax : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b =>
    match Nat.beq b 0 with
    | true => a
    | false => gcdPacked p maxDeg pkMax fuel b (modGeneralPacked p maxDeg pkMax a b)

private def subXPacked (p a : ℕ) : ℕ :=
  let c1 := (a / B) % B
  let aNo1 := a - c1 * B
  let c1' := (c1 + p - 1) % p
  aNo1 + c1' * B

private def prodDiffGo (p dm mtail pkStart pshStart : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | d + 1, xp, acc =>
    let xp' := powModPacked p dm mtail pkStart pshStart xp p
    let diff := subXPacked p xp'
    let acc' := mulModPacked p dm mtail pkStart pshStart acc diff
    prodDiffGo p dm mtail pkStart pshStart d xp' acc'

private def checkNoFactorPacked (p dlim dm hFull mtail : ℕ) : Bool :=
  match Nat.beq dlim 0 with
  | true => true
  | false =>
    match Nat.ble 2 dm && Nat.ble dm 180 with
    | false => false
    | true =>
      let pkDm := powB dm
      let pshStart := powB (dm - 2)
      let pkStart := pkDm * pshStart
      let pr := prodDiffGo p dm mtail pkStart pshStart dlim B 1
      let g := gcdPacked p dm pkDm (dm + 2) hFull pr
      match Nat.beq g 0 with
      | true => false
      | false => Nat.beq (g / B) 0

private def packTailGo (p : ℕ) : ℕ → List ℕ → ℕ → Option ℕ
  | _, [], acc => some acc
  | pi, c :: cs, acc =>
    match Nat.ble p c with
    | true => none
    | false => packTailGo p (pi * B) cs (acc + c * pi)

private def packMonic (p : ℕ) (tail : List ℕ) : Option (ℕ × ℕ × ℕ) :=
  match packTailGo p 1 tail 0 with
  | none => none
  | some mtail =>
    let dm := tail.length
    some (dm, mtail + powB dm, mtail)

private def hModPGo (n p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, k, ck, acc =>
    let acc' := acc * B + ck
    let inv := powModNat (k + 1) (p - 2) p
    let inv3 := (((inv * inv) % p) * inv) % p
    let num := ((((n - k) * (n - k)) % p) * ((2 * (2 * k + 1)) % p)) % p
    let ck' := (((ck * num) % p) * inv3) % p
    hModPGo n p rem (k + 1) ck' acc'

private def hModP (n p : ℕ) : ℕ :=
  hModPGo n p (n + 1) 0 1 0

private def invModP2 (x p : ℕ) : ℕ :=
  powModNatGo (p * p) 20 (x % (p * p)) (p * (p - 1) - 1) (1 % (p * p))

private def chooseModP2Go (n p p2 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | rem + 1, j, c =>
    let inv := invModP2 (j + 1) p
    let c' := (((c * ((n - j) % p2)) % p2) * inv) % p2
    chooseModP2Go n p p2 rem (j + 1) c'

private def hNeg2LowGo (n p p2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | rem + 1, j, c1, c2, acc =>
    let pw := powModNatGo p2 11 (p2 - 2) (n - j) (1 % p2)
    let term := (((((c1 * c1) % p2) * c2) % p2) * pw) % p2
    let acc' := (acc + term) % p2
    let inv := invModP2 (j + 1) p
    let c1' := (((c1 * ((n - j) % p2)) % p2) * inv) % p2
    let c2' := (((c2 * ((2 * (2 * j + 1)) % p2)) % p2) * inv) % p2
    hNeg2LowGo n p p2 rem (j + 1) c1' c2' acc'

private def hNeg2HighGo (n p r p2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | rem + 1, j, d1, d2, acc =>
    let pw := powModNatGo p2 11 (p2 - 2) (r - j) (1 % p2)
    let term := (((((d1 * d1) % p2) * d2) % p2) * pw) % p2
    let acc' := (acc + term) % p2
    let inv := invModP2 (p + j + 1) p
    let d1' := (((d1 * ((r - j) % p2)) % p2) * inv) % p2
    let d2' := (((d2 * ((2 * (2 * (p + j) + 1)) % p2)) % p2) * inv) % p2
    hNeg2HighGo n p r p2 rem (j + 1) d1' d2' acc'

private def hNeg2ModP2 (n p : ℕ) : ℕ :=
  let r := n - p
  let p2 := p * p
  let s1 := hNeg2LowGo n p p2 (r + 1) 0 1 1 0
  let d10 := chooseModP2Go n p p2 r 0 1
  let s2 := hNeg2HighGo n p r p2 (r + 1) 0 d10 (2 % p2) 0
  (s1 + s2) % p2

private def mulClean (p degSum a b : ℕ) : ℕ :=
  cleanLanesGo p (degSum + 1) 1 (a * b) 0

private def checkFactors (p D : ℕ) (isSmall : Bool) : List (List ℕ) → Option (ℕ × ℕ)
  | [] => some (0, 1)
  | tail :: rest =>
    match checkFactors p D isSmall rest with
    | none => none
    | some (degRest, prodRest) =>
      match packMonic p tail with
      | none => none
      | some (dm, hFull, mtail) =>
        match Nat.ble dm 0 || Nat.ble 181 (dm + degRest) with
        | true => none
        | false =>
          let okDeg := match isSmall with
            | true => Nat.ble dm D
            | false => Nat.ble (D + 1) dm
          let dlim := match isSmall with
            | true => dm / 2
            | false => match Nat.ble D (dm / 2) with | true => D | false => dm / 2
          match okDeg && checkNoFactorPacked p dlim dm hFull mtail with
          | false => none
          | true => some (dm + degRest, mulClean p (dm + degRest) hFull prodRest)

private def subsetMask : List (List ℕ) → ℕ
  | [] => 1
  | t :: ts =>
    let m := subsetMask ts
    m ||| (m <<< t.length)

private def evalPackedGo (q x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, a, xp, acc =>
    let c := a % B
    evalPackedGo q x n (a / B) ((xp * x) % q) ((acc + c * xp) % q)

private def checkNoRootGo (q len poly : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, x =>
    match Nat.beq (evalPackedGo q x len poly 1 0) 0 with
    | true => false
    | false => checkNoRootGo q len poly rem (x + 1)

private def checkStep (n : ℕ) (mask : ℕ) : Step → Option ℕ
  | Step.qNoRoot q =>
    match Nat.beq mask 2 && isPrimeSmall q && Nat.ble (2 * n + 1) q with
    | false => none
    | true =>
      let f := hModP n q
      match checkNoRootGo q (n + 1) f q 0 with
      | false => none
      | true => some 0
  | Step.qNoFac q D =>
    match isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 180 &&
          Nat.beq (mask >>> (D + 1)) 0 with
    | false => none
    | true =>
      let f := hModP n q
      let mtail := f % powB n
      match checkNoFactorPacked q D n f mtail with
      | false => none
      | true => some 0
  | Step.lucasP p D sirs birs =>
    let r := n - p
    match isPrimeSmall p && Nat.ble 3 p && Nat.ble (p + 1) n && Nat.ble (2 * n + 1) (3 * p) &&
          Nat.ble 1 r && Nat.ble r 180 && !(Nat.beq (hNeg2ModP2 n p) 0) with
    | false => none
    | true =>
      match checkFactors p D true sirs with
      | none => none
      | some (degS, prodS) =>
        match checkFactors p D false birs with
        | none => none
        | some (degB, prodB) =>
          match Nat.beq (degS + degB) r with
          | false => none
          | true =>
            let prodAll := mulClean p r prodS prodB
            let target := hModP r p
            match Nat.beq prodAll target with
            | false => none
            | true =>
              let okBig := match birs with
                | [] => true
                | _ :: _ => Nat.ble r D || Nat.beq (mask >>> (D + 1)) 0
              match okBig with
              | false => none
              | true =>
                let sm := subsetMask sirs
                some (mask &&& sm &&& ((1 <<< (r + 1)) - 1))

private def checkStepsGo (n : ℕ) : ℕ → List Step → Bool
  | mask, [] => Nat.beq mask 0
  | mask, s :: ss =>
    match checkStep n mask s with
    | none => false
    | some mask' => checkStepsGo n mask' ss

private def checkCert (n : ℕ) : Cert → Bool
  | Cert.skipEven => Nat.beq (n % 2) 0
  | Cert.skipPrimePow p r => isPrimeSmall p && Nat.beq n (p ^ (r + 1))
  | Cert.skipPow2Plus1 r => Nat.beq n (2 ^ r + 1)
  | Cert.qIrred q =>
    match isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 180 with
    | false => false
    | true =>
      let f := hModP n q
      let mtail := f % powB n
      checkNoFactorPacked q (n / 2) n f mtail
  | Cert.steps ss =>
    let initMask := (1 <<< (n / 2 + 1)) - 2
    checkStepsGo n initMask ss

private def checkAllGo : ℕ → List Cert → Bool
  | _, [] => true
  | k, c :: cs => checkCert k c && checkAllGo (k + 1) cs

/-! ### Part 1: Basic number theory helpers -/

private lemma powB_eq (k : ℕ) : powB k = B ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powB, pow_succ, ih]

private lemma B_pos : 0 < B := by decide
private lemma B_gt_900 : 900 < B := by decide
private lemma nat_beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; simp
private lemma nat_le_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle; push Not at hle; exact absurd (Nat.ble_eq_true_of_le hle) (by rw [h]; decide)

private lemma powModNatGo_cast (m : ℕ) :
    ∀ fuel b e acc, e < 2 ^ fuel →
    ((powModNatGo m fuel b e acc : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
      intro b e acc he
      have he0 : e = 0 := by omega
      subst he0
      simp [powModNatGo]
  | succ fuel ih =>
      intro b e acc he
      unfold powModNatGo
      cases h0 : Nat.beq e 0
      · have hhalf : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        rw [ih _ _ _ hhalf]
        have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        cases h1 : Nat.beq (e % 2) 1
        · have hmod : e % 2 = 0 := by
            have := Nat.ne_of_beq_eq_false h1
            omega
          simp only [Nat.cast_mul, ZMod.natCast_mod]
          conv_rhs => rw [hdiv, hmod, add_zero, mul_comm 2, pow_mul, sq]
          rw [mul_pow]
        · have hmod : e % 2 = 1 := Nat.eq_of_beq_eq_true h1
          simp only [Nat.cast_mul, ZMod.natCast_mod]
          conv_rhs => rw [hdiv, hmod, pow_add, pow_one, mul_comm 2, pow_mul, sq]
          rw [mul_pow]; ring
      · have he0 : e = 0 := Nat.eq_of_beq_eq_true h0
        subst he0
        simp

private lemma powModNat_inv {p b : ℕ} (hp : p.Prime) (hp900 : p ≤ 900)
    (hb : (b : ZMod p) ≠ 0) :
    ((powModNat b (p - 2) p : ℕ) : ZMod p) * (b : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast := powModNatGo_cast p 12 (b % p) (p - 2) (1 % p) (by omega)
  unfold powModNat
  rw [hcast]
  simp only [ZMod.natCast_mod, Nat.cast_one, one_mul]
  have hp2 : 2 ≤ p := hp.two_le
  calc
    (b : ZMod p) ^ (p - 2) * (b : ZMod p) = (b : ZMod p) ^ (p - 2 + 1) := by rw [pow_succ]
    _ = (b : ZMod p) ^ (p - 1) := by congr 1; omega
    _ = 1 := ZMod.pow_card_sub_one_eq_one hb

private lemma isPrimeGo_sound (p : ℕ) :
    ∀ fuel d, 2 ≤ d → isPrimeGo p fuel d = true →
    ∀ q, d ≤ q → q < d + fuel → q * q ≤ p → ¬ q ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ _ q h1 h2; omega
  | succ fuel ih =>
      intro d hd hgo q hq1 hq2 hqsq
      unfold isPrimeGo at hgo
      cases hle : Nat.ble p (d * d - 1)
      · rw [hle] at hgo
        cases hmod : Nat.beq (p % d) 0
        · rw [hmod] at hgo
          have hnd : ¬ d ∣ p := by
            intro hdvd
            have := Nat.dvd_iff_mod_eq_zero.mp hdvd
            have ht := nat_beq_of_eq this
            rw [hmod] at ht; exact Bool.false_ne_true ht
          rcases eq_or_lt_of_le hq1 with rfl | hlt
          · exact hnd
          · exact ih (d + 1) (by omega) hgo q (by omega) (by omega) hqsq
        · rw [hmod] at hgo; simp at hgo
      · have hp_lt : p ≤ d * d - 1 := Nat.le_of_ble_eq_true hle
        have hdd : d * d ≤ q * q := Nat.mul_le_mul hq1 hq1
        have : 1 ≤ d * d := by nlinarith
        omega

private lemma isPrimeSmall_sound {p : ℕ} (h : isPrimeSmall p = true) :
    p.Prime ∧ p ≤ 900 := by
  unfold isPrimeSmall at h
  cases hb : Nat.ble p 1 || Nat.ble 901 p
  · rw [hb] at h
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hb
    have hp2 : 2 ≤ p := nat_le_of_ble_false h1
    have hp900 : p ≤ 900 := by have := nat_le_of_ble_false h2; omega
    refine ⟨?_, hp900⟩
    by_contra hnp
    have hmf_p : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hmf_sq : p.minFac * p.minFac ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : p.minFac < 32 := by nlinarith
    exact isPrimeGo_sound p 30 2 (by omega) h p.minFac hmf_p.two_le (by omega) hmf_sq hmf_dvd
  · rw [hb] at h; simp at h

/-! ### Part 2: Zero-borrow packed polynomial algebra -/

private noncomputable def toPoly (p : ℕ) : ℕ → ℕ → Polynomial (ZMod p)
  | 0, _ => 0
  | k + 1, n => C ((n % B : ℕ) : ZMod p) + X * toPoly p k (n / B)

private def lanesLe (M : ℕ) : ℕ → ℕ → Prop
  | 0, n => n = 0
  | k + 1, n => n % B ≤ M ∧ lanesLe M k (n / B)

private lemma lanesLe_mono {M M' k n : ℕ} (hM : M ≤ M') (h : lanesLe M k n) :
    lanesLe M' k n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih => exact ⟨le_trans h.1 hM, ih h.2⟩

private lemma lanesLe_zero (M k : ℕ) : lanesLe M k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨by simp, by simpa using ih⟩

private lemma lanesLe_lt_pow {M k n : ℕ} (_hM : M < B) (h : lanesLe M k n) :
    n < B ^ k := by
  induction k generalizing n with
  | zero => simp [lanesLe] at h; simp [h]
  | succ k ih =>
      have hdiv := ih h.2
      have hmod : n % B < B := Nat.mod_lt _ B_pos
      have hdecomp := (Nat.div_add_mod n B).symm
      rw [pow_succ']
      nlinarith

private lemma lanesLe_succ {M k n : ℕ} (h : lanesLe M k n) :
    lanesLe M (k + 1) n := by
  induction k generalizing n with
  | zero => simp only [lanesLe] at h; subst h; exact lanesLe_zero M 1
  | succ k ih => exact ⟨h.1, ih h.2⟩

private lemma lanesLe_le {M k k' n : ℕ} (hk : k ≤ k') (h : lanesLe M k n) :
    lanesLe M k' n := by
  induction hk with
  | refl => exact h
  | step _ ih => exact lanesLe_succ ih

private lemma toPoly_zero (p k : ℕ) : toPoly p k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toPoly, ih]

private lemma toPoly_succ_of_lanesLe {p M k n : ℕ} (h : lanesLe M k n) :
    toPoly p (k + 1) n = toPoly p k n := by
  induction k generalizing n with
  | zero => simp only [lanesLe] at h; subst h; simp [toPoly]
  | succ k ih =>
      conv_lhs => unfold toPoly
      conv_rhs => unfold toPoly
      rw [ih h.2]

private lemma toPoly_le_of_lanesLe {p M k k' n : ℕ} (hk : k ≤ k') (h : lanesLe M k n) :
    toPoly p k' n = toPoly p k n := by
  induction hk with
  | refl => rfl
  | @step m hm ih => rw [toPoly_succ_of_lanesLe (lanesLe_le hm h), ih]

private lemma toPoly_coeff_of_ge (p : ℕ) :
    ∀ k n i, k ≤ i → (toPoly p k n).coeff i = 0 := by
  intro k
  induction k with
  | zero => intro n i _; simp [toPoly]
  | succ k ih =>
      intro n i hi
      cases i with
      | zero => omega
      | succ i' =>
          simp only [toPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
          exact ih (n / B) i' (by omega)

private lemma lanesLe_mul_B {M k n : ℕ} (h : lanesLe M k n) :
    lanesLe M (k + 1) (n * B) := by
  refine ⟨by simp, ?_⟩
  simpa [Nat.mul_div_cancel _ B_pos] using h

private lemma toPoly_mul_B (p k n : ℕ) :
    toPoly p (k + 1) (n * B) = X * toPoly p k n := by
  simp [toPoly, Nat.mul_div_cancel _ B_pos]

private lemma lanesLe_mul_powB {M k s n : ℕ} (h : lanesLe M k n) :
    lanesLe M (k + s) (n * B ^ s) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
      have : n * B ^ (s + 1) = (n * B ^ s) * B := by rw [pow_succ, mul_assoc]
      rw [this, ← add_assoc]
      exact lanesLe_mul_B ih

private lemma toPoly_mul_powB (p k s n : ℕ) :
    toPoly p (k + s) (n * B ^ s) = X ^ s * toPoly p k n := by
  induction s with
  | zero => simp
  | succ s ih =>
      have : n * B ^ (s + 1) = (n * B ^ s) * B := by rw [pow_succ, mul_assoc]
      rw [this, ← add_assoc, toPoly_mul_B, ih, pow_succ', mul_assoc]

private lemma lanesLe_add {M1 M2 k a b : ℕ} (hB : M1 + M2 < B)
    (ha : lanesLe M1 k a) (hb : lanesLe M2 k b) :
    lanesLe (M1 + M2) k (a + b) := by
  induction k generalizing a b with
  | zero => simp only [lanesLe] at ha hb ⊢; omega
  | succ k ih =>
      have ha1 := ha.1; have hb1 := hb.1
      have hsum : a % B + b % B < B := by omega
      have hdecomp : a + b = B * (a / B + b / B) + (a % B + b % B) := by
        have := Nat.div_add_mod a B; have := Nat.div_add_mod b B; linarith
      have hmod : (a + b) % B = a % B + b % B := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
      have hdiv : (a + b) / B = a / B + b / B := by
        rw [hdecomp, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hsum, add_zero]
      exact ⟨by omega, by rw [hdiv]; exact ih ha.2 hb.2⟩

private lemma toPoly_add {p M1 M2 k a b : ℕ} (hB : M1 + M2 < B)
    (ha : lanesLe M1 k a) (hb : lanesLe M2 k b) :
    toPoly p k (a + b) = toPoly p k a + toPoly p k b := by
  induction k generalizing a b with
  | zero => simp [toPoly]
  | succ k ih =>
      have ha1 := ha.1; have hb1 := hb.1
      have hsum : a % B + b % B < B := by omega
      have hdecomp : a + b = B * (a / B + b / B) + (a % B + b % B) := by
        have := Nat.div_add_mod a B; have := Nat.div_add_mod b B; linarith
      have hmod : (a + b) % B = a % B + b % B := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
      have hdiv : (a + b) / B = a / B + b / B := by
        rw [hdecomp, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hsum, add_zero]
      simp only [toPoly, hmod, hdiv, Nat.cast_add, map_add, ih ha.2 hb.2]
      ring

private lemma lanesLe_scale {M c k a : ℕ} (hB : c * M < B) (ha : lanesLe M k a) :
    lanesLe (c * M) k (c * a) := by
  induction k generalizing a with
  | zero => simp only [lanesLe] at ha ⊢; simp [ha]
  | succ k ih =>
      have hlt : c * (a % B) < B := lt_of_le_of_lt (Nat.mul_le_mul_left c ha.1) hB
      have hca : c * a = B * (c * (a / B)) + c * (a % B) := by
        have hda := Nat.div_add_mod a B
        calc c * a = c * (B * (a / B) + a % B) := by rw [hda]
          _ = B * (c * (a / B)) + c * (a % B) := by ring
      have hmod : (c * a) % B = c * (a % B) := by
        rw [hca, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hdiv : (c * a) / B = c * (a / B) := by
        rw [hca, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hlt, add_zero]
      exact ⟨by rw [hmod]; exact Nat.mul_le_mul_left c ha.1, by rw [hdiv]; exact ih ha.2⟩

private lemma toPoly_scale {p M c k a : ℕ} (hB : c * M < B) (ha : lanesLe M k a) :
    toPoly p k (c * a) = C (c : ZMod p) * toPoly p k a := by
  induction k generalizing a with
  | zero => simp [toPoly]
  | succ k ih =>
      have hlt : c * (a % B) < B := lt_of_le_of_lt (Nat.mul_le_mul_left c ha.1) hB
      have hca : c * a = B * (c * (a / B)) + c * (a % B) := by
        have hda := Nat.div_add_mod a B
        calc c * a = c * (B * (a / B) + a % B) := by rw [hda]
          _ = B * (c * (a / B)) + c * (a % B) := by ring
      have hmod : (c * a) % B = c * (a % B) := by
        rw [hca, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hdiv : (c * a) / B = c * (a / B) := by
        rw [hca, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hlt, add_zero]
      simp only [toPoly, hmod, hdiv, Nat.cast_mul, map_mul, ih ha.2]
      ring

private lemma lanesLe_and_toPoly_mul {p M1 M2 k1 k2 a b : ℕ}
    (hB : k1 * M1 * M2 < B) (ha : lanesLe M1 k1 a) (hb : lanesLe M2 k2 b) :
    lanesLe (k1 * M1 * M2) (k1 + k2) (a * b) ∧
    toPoly p (k1 + k2) (a * b) = toPoly p k1 a * toPoly p k2 b := by
  induction k1 generalizing a with
  | zero => simp only [lanesLe] at ha; subst ha; simp [lanesLe_zero, toPoly, toPoly_zero]
  | succ k1 ih =>
      have hB1 : k1 * M1 * M2 < B :=
        lt_of_le_of_lt (Nat.mul_le_mul_right M2 (Nat.mul_le_mul_right M1 (Nat.le_succ k1))) hB
      have hB0 : M1 * M2 < B := by
        have hle : 1 * M1 * M2 ≤ (k1 + 1) * M1 * M2 :=
          Nat.mul_le_mul_right M2 (Nat.mul_le_mul_right M1 (Nat.succ_pos k1))
        simpa using lt_of_le_of_lt hle hB
      have hBsum : M1 * M2 + k1 * M1 * M2 < B := by
        have : M1 * M2 + k1 * M1 * M2 = (k1 + 1) * M1 * M2 := by ring
        omega
      have hrest := ih hB1 ha.2
      have hsc : (a % B) * M2 < B := lt_of_le_of_lt (Nat.mul_le_mul_right M2 ha.1) hB0
      have h1 : lanesLe (M1 * M2) k2 ((a % B) * b) :=
        lanesLe_mono (Nat.mul_le_mul_right M2 ha.1) (lanesLe_scale hsc hb)
      have h1' : lanesLe (M1 * M2) (k1 + 1 + k2) ((a % B) * b) :=
        lanesLe_le (by omega) h1
      have h2' : lanesLe (k1 * M1 * M2) (k1 + 1 + k2) ((a / B) * b * B) := by
        have := lanesLe_mul_B hrest.1
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
      have hsplit : a * b = (a % B) * b + (a / B) * b * B := by
        have hda := Nat.div_add_mod a B
        calc a * b = (B * (a / B) + a % B) * b := by rw [hda]
          _ = (a % B) * b + (a / B) * b * B := by ring
      have hsum_eq : M1 * M2 + k1 * M1 * M2 = (k1 + 1) * M1 * M2 := by ring
      refine ⟨?_, ?_⟩
      · rw [hsplit, ← hsum_eq]; exact lanesLe_add hBsum h1' h2'
      · rw [hsplit, toPoly_add hBsum h1' h2', toPoly_le_of_lanesLe (by omega) h1, toPoly_scale hsc hb]
        have heq_idx : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
        rw [heq_idx, toPoly_mul_B, hrest.2]
        simp only [toPoly]; ring

private lemma lanesLe_split_top {M k a : ℕ} (ha : lanesLe M (k + 1) a) :
    lanesLe M k (a % B ^ k) ∧ a / B ^ k ≤ M := by
  induction k generalizing a with
  | zero =>
      simp only [pow_zero, Nat.mod_one, Nat.div_one]
      have ha0 : a / B = 0 := ha.2
      have ha_eq : a = a % B := by have := Nat.div_add_mod a B; rw [ha0, mul_zero, zero_add] at this; exact this.symm
      exact ⟨rfl, by rw [ha_eq]; exact ha.1⟩
  | succ k ih =>
      have hsub := ih ha.2
      have hmod_div : (a % B ^ (k + 1)) / B = (a / B) % B ^ k := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have hmod_mod : (a % B ^ (k + 1)) % B = a % B := by
        rw [pow_succ', Nat.mod_mul_right_mod]
      have hdiv_div : a / B ^ (k + 1) = (a / B) / B ^ k := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      exact ⟨⟨by rw [hmod_mod]; exact ha.1, by rw [hmod_div]; exact hsub.1⟩,
        by rw [hdiv_div]; exact hsub.2⟩

private lemma toPoly_split_top {p M k a : ℕ} (ha : lanesLe M (k + 1) a) :
    toPoly p (k + 1) a =
      toPoly p k (a % B ^ k) + C ((a / B ^ k : ℕ) : ZMod p) * X ^ k := by
  induction k generalizing a with
  | zero =>
      have ha0 : a / B = 0 := ha.2
      have ha_eq : a = a % B := by have := Nat.div_add_mod a B; rw [ha0, mul_zero, zero_add] at this; exact this.symm
      simp only [toPoly, pow_zero, Nat.div_one, mul_one, zero_add, mul_zero, add_zero]
      rw [← ha_eq]
  | succ k ih =>
      have hsub := ih ha.2
      have hmod_div : (a % B ^ (k + 1)) / B = (a / B) % B ^ k := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have hmod_mod : (a % B ^ (k + 1)) % B = a % B := by
        rw [pow_succ', Nat.mod_mul_right_mod]
      have hdiv_div : a / B ^ (k + 1) = (a / B) / B ^ k := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      conv_lhs => unfold toPoly
      conv_rhs => rw [toPoly]
      rw [hsub, hmod_mod, hmod_div, hdiv_div, pow_succ']; ring

/-! ### Part 3: Soundness of packed modular reduction, powers, and GCD -/

private lemma modPackedGo_sound {p dm mtail : ℕ} (hp : 2 ≤ p)
    (hmtail : lanesLe (p - 1) dm mtail) :
    ∀ steps k M a,
    dm ≤ k → steps ≤ k + 1 - dm →
    M + steps * (p * p) < B →
    lanesLe M (k + 1) a →
    let r := modPackedGo p mtail steps (B ^ k) (B ^ (k - dm)) a
    lanesLe (M + steps * (p * p)) (k + 1 - steps) r ∧
    (X ^ dm + toPoly p dm mtail) ∣
      (toPoly p (k + 1) a - toPoly p (k + 1 - steps) r) := by
  intro steps
  induction steps with
  | zero => intro k M a _ _ _ ha; simp [modPackedGo, ha]
  | succ steps ih =>
      intro k M a hdk hst hB ha
      dsimp only [modPackedGo]
      have hsplit := lanesLe_split_top ha
      have htop_eq := toPoly_split_top (p := p) ha
      set ak := a / B ^ k
      set aLo := a % B ^ k
      set c := ak % p

      set a' := match Nat.beq c 0 with
        | true => aLo
        | false => aLo + (p - c) * mtail * B ^ (k - dm)
      have ha'_spec :
          lanesLe (M + p * p) k a' ∧
          (X ^ dm + toPoly p dm mtail) ∣ (toPoly p (k + 1) a - toPoly p k a') := by
        dsimp only [a']
        cases hc0 : Nat.beq c 0
        · have hpc_le : p - c ≤ p := Nat.sub_le p c
          have hpp_lt : (p - c) * (p - 1) < B := by
            have : (p - c) * (p - 1) ≤ p * p := Nat.mul_le_mul hpc_le (Nat.sub_le p 1)
            have : p * p ≤ M + (steps + 1) * (p * p) := by nlinarith
            omega
          have hsc_l' : lanesLe (p * p) dm ((p - c) * mtail) :=
            lanesLe_mono (Nat.mul_le_mul hpc_le (Nat.sub_le p 1)) (lanesLe_scale hpp_lt hmtail)
          have hsh_l := lanesLe_mul_powB (s := k - dm) hsc_l'
          have hdm_eq : dm + (k - dm) = k := by omega
          rw [hdm_eq] at hsh_l
          have hB1 : M + p * p < B := by nlinarith
          refine ⟨lanesLe_add hB1 hsplit.1 hsh_l, ?_⟩
          rw [toPoly_add hB1 hsplit.1 hsh_l, htop_eq]
          have hsh_p : toPoly p k ((p - c) * mtail * B ^ (k - dm)) =
              X ^ (k - dm) * (C ((p - c : ℕ) : ZMod p) * toPoly p dm mtail) := by
            have h1 := toPoly_mul_powB p dm (k - dm) ((p - c) * mtail)
            rw [hdm_eq] at h1
            rw [h1, toPoly_scale hpp_lt hmtail]
          rw [hsh_p]
          have hc_lt : c < p := Nat.mod_lt _ (by omega)
          have hcast_neg : ((p - c : ℕ) : ZMod p) = -((ak : ℕ) : ZMod p) := by
            have h1 : ((p - c : ℕ) : ZMod p) + (c : ZMod p) = 0 := by
              rw [← Nat.cast_add, Nat.sub_add_cancel hc_lt.le, ZMod.natCast_self]
            have h2 : (c : ZMod p) = (ak : ZMod p) := ZMod.natCast_mod ak p
            rw [h2] at h1
            exact eq_neg_of_add_eq_zero_left h1
          rw [hcast_neg]
          refine ⟨C (ak : ZMod p) * X ^ (k - dm), ?_⟩
          have hpow : (X : Polynomial (ZMod p)) ^ k = X ^ (k - dm) * X ^ dm := by rw [← pow_add, Nat.sub_add_cancel hdk]
          rw [hpow]; simp only [map_neg]; ring
        · have hc : ak % p = 0 := Nat.eq_of_beq_eq_true hc0
          refine ⟨lanesLe_mono (by omega) hsplit.1, ?_⟩
          rw [htop_eq]
          have hak0 : (ak : ZMod p) = 0 := by rw [← ZMod.natCast_mod, hc, Nat.cast_zero]
          simp [hak0]
      cases steps with
      | zero =>
          simp only [modPackedGo, Nat.add_sub_cancel, zero_add, one_mul]
          exact ha'_spec
      | succ steps' =>
          have hdk' : dm ≤ k - 1 := by omega
          have hst' : steps' + 1 ≤ (k - 1) + 1 - dm := by omega
          have hk_eq : k - 1 + 1 = k := by omega
          have hB' : (M + p * p) + (steps' + 1) * (p * p) < B := by nlinarith
          have hM_eq : (M + p * p) + (steps' + 1) * (p * p) = M + (steps' + 1 + 1) * (p * p) := by ring
          have hlen_eq : (k - 1) + 1 - (steps' + 1) = k + 1 - (steps' + 1 + 1) := by omega
          have hpk_div : B ^ k / B = B ^ (k - 1) := by
            have hk_pos : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_pos, pow_succ]
            exact Nat.mul_div_cancel _ B_pos
          have hpsh_div : B ^ (k - dm) / B = B ^ (k - 1 - dm) := by
            have hpos : k - dm = (k - 1 - dm) + 1 := by omega
            conv_lhs => rw [hpos, pow_succ]
            exact Nat.mul_div_cancel _ B_pos
          rw [hpk_div, hpsh_div]
          have hih := ih (k - 1) (M + p * p) a' hdk' hst' hB' (by rw [hk_eq]; exact ha'_spec.1)
          rw [hM_eq, hlen_eq, hk_eq] at hih
          refine ⟨hih.1, ?_⟩
          have hsub : toPoly p (k + 1) a - toPoly p (k + 1 - (steps' + 1 + 1))
              (modPackedGo p mtail (steps' + 1) (B ^ (k - 1)) (B ^ (k - 1 - dm)) a') =
              (toPoly p (k + 1) a - toPoly p k a') +
              (toPoly p k a' - toPoly p (k + 1 - (steps' + 1 + 1))
                (modPackedGo p mtail (steps' + 1) (B ^ (k - 1)) (B ^ (k - 1 - dm)) a')) := by ring
          rw [hsub]
          exact dvd_add ha'_spec.2 hih.2

private lemma cleanLanesGo_shift (p : ℕ) :
    ∀ n pi a acc, cleanLanesGo p n pi a acc = acc + pi * cleanLanesGo p n 1 a 0 := by
  intro n
  induction n with
  | zero => intro pi a acc; simp [cleanLanesGo]
  | succ n ih =>
      intro pi a acc
      unfold cleanLanesGo
      rw [ih (pi * B) (a / B), ih (1 * B) (a / B)]; ring

private lemma cleanLanesGo_sound {p : ℕ} (hp : 1 ≤ p) (hpB : p < B) :
    ∀ n a,
    lanesLe (p - 1) n (cleanLanesGo p n 1 a 0) ∧
    toPoly p n (cleanLanesGo p n 1 a 0) = toPoly p n a := by
  intro n
  induction n with
  | zero => intro a; simp [cleanLanesGo, lanesLe, toPoly]
  | succ n ih =>
      intro a
      unfold cleanLanesGo
      rw [cleanLanesGo_shift]
      have hih := ih (a / B)
      set c := (a % B) % p
      have hc : c ≤ p - 1 := by have := Nat.mod_lt (a % B) (by omega : 0 < p); omega
      have hcB : c < B := by omega
      have h0 : 0 + c * 1 + 1 * B * cleanLanesGo p n 1 (a / B) 0 =
          c + cleanLanesGo p n 1 (a / B) 0 * B := by ring
      rw [h0]
      have hmod : (c + cleanLanesGo p n 1 (a / B) 0 * B) % B = c := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcB]
      have hdiv : (c + cleanLanesGo p n 1 (a / B) 0 * B) / B = cleanLanesGo p n 1 (a / B) 0 := by
        rw [Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hcB, zero_add]
      refine ⟨⟨by rw [hmod]; exact hc, by rw [hdiv]; exact hih.1⟩, ?_⟩
      simp only [toPoly, hmod, hdiv, hih.2, c, ZMod.natCast_mod]

private lemma scaleLanesGo_shift (p c : ℕ) :
    ∀ n pi a acc, scaleLanesGo p c n pi a acc = acc + pi * scaleLanesGo p c n 1 a 0 := by
  intro n
  induction n with
  | zero => intro pi a acc; simp [scaleLanesGo]
  | succ n ih =>
      intro pi a acc
      unfold scaleLanesGo
      rw [ih (pi * B) (a / B), ih (1 * B) (a / B)]; ring

private lemma scaleLanesGo_sound {p c : ℕ} (hp : 1 ≤ p) (hpB : p < B) :
    ∀ n a,
    lanesLe (p - 1) n (scaleLanesGo p c n 1 a 0) ∧
    toPoly p n (scaleLanesGo p c n 1 a 0) = C (c : ZMod p) * toPoly p n a := by
  intro n
  induction n with
  | zero => intro a; simp [scaleLanesGo, lanesLe, toPoly]
  | succ n ih =>
      intro a
      unfold scaleLanesGo
      rw [scaleLanesGo_shift]
      have hih := ih (a / B)
      set v := ((a % B) * c) % p
      have hv : v ≤ p - 1 := by have := Nat.mod_lt ((a % B) * c) (by omega : 0 < p); omega
      have hvB : v < B := by omega
      have h0 : 0 + v * 1 + 1 * B * scaleLanesGo p c n 1 (a / B) 0 =
          v + scaleLanesGo p c n 1 (a / B) 0 * B := by ring
      rw [h0]
      have hmod : (v + scaleLanesGo p c n 1 (a / B) 0 * B) % B = v := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvB]
      have hdiv : (v + scaleLanesGo p c n 1 (a / B) 0 * B) / B = scaleLanesGo p c n 1 (a / B) 0 := by
        rw [Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hvB, zero_add]
      refine ⟨⟨by rw [hmod]; exact hv, by rw [hdiv]; exact hih.1⟩, ?_⟩
      simp only [toPoly, hmod, hdiv, hih.2, v, ZMod.natCast_mod, Nat.cast_mul, map_mul]
      ring

private lemma mulModPacked_sound {p dm mtail a b : ℕ}
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm180 : dm ≤ 180)
    (hmtail : lanesLe (p - 1) dm mtail)
    (ha : lanesLe (p - 1) dm a) (hb : lanesLe (p - 1) dm b) :
    let r := mulModPacked p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) a b
    lanesLe (p - 1) dm r ∧
    (X ^ dm + toPoly p dm mtail) ∣ (toPoly p dm a * toPoly p dm b - toPoly p dm r) := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hBmul : dm * (p - 1) * (p - 1) < B := by
    have h1 : p - 1 ≤ 900 := by omega
    have h2 : dm * (p - 1) * (p - 1) ≤ 180 * 900 * 900 :=
      Nat.mul_le_mul (Nat.mul_le_mul hdm180 h1) h1
    have h3 : 180 * 900 * 900 < B := by decide
    omega
  have hprod := lanesLe_and_toPoly_mul (p := p) hBmul ha hb
  have hpk : B ^ dm * B ^ (dm - 2) = B ^ (2 * dm - 2) := by rw [← pow_add]; congr 1; omega
  have hsh : dm - 2 = (2 * dm - 2) - dm := by omega
  have hprod_len : lanesLe (dm * (p - 1) * (p - 1)) ((2 * dm - 2) + 1) (a * b) := by
    have hpa : a < p * B ^ (dm - 1) := by
      have hdm_s : dm = (dm - 1) + 1 := by omega
      have hs := lanesLe_split_top (by rwa [← hdm_s] : lanesLe (p - 1) ((dm - 1) + 1) a)
      have hlo := lanesLe_lt_pow (by omega : p - 1 < B) hs.1
      have hdiv := Nat.div_add_mod a (B ^ (dm - 1))
      have hm : B ^ (dm - 1) * (a / B ^ (dm - 1)) ≤ B ^ (dm - 1) * (p - 1) := Nat.mul_le_mul_left _ hs.2
      have hsum : B ^ (dm - 1) * (p - 1) + B ^ (dm - 1) = p * B ^ (dm - 1) := by
        calc B ^ (dm - 1) * (p - 1) + B ^ (dm - 1) = B ^ (dm - 1) * ((p - 1) + 1) := by ring
          _ = p * B ^ (dm - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), mul_comm]
      omega
    have hpb : b < p * B ^ (dm - 1) := by
      have hdm_s : dm = (dm - 1) + 1 := by omega
      have hs := lanesLe_split_top (by rwa [← hdm_s] : lanesLe (p - 1) ((dm - 1) + 1) b)
      have hlo := lanesLe_lt_pow (by omega : p - 1 < B) hs.1
      have hdiv := Nat.div_add_mod b (B ^ (dm - 1))
      have hm : B ^ (dm - 1) * (b / B ^ (dm - 1)) ≤ B ^ (dm - 1) * (p - 1) := Nat.mul_le_mul_left _ hs.2
      have hsum : B ^ (dm - 1) * (p - 1) + B ^ (dm - 1) = p * B ^ (dm - 1) := by
        calc B ^ (dm - 1) * (p - 1) + B ^ (dm - 1) = B ^ (dm - 1) * ((p - 1) + 1) := by ring
          _ = p * B ^ (dm - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), mul_comm]
      omega
    have hmul_lt : a * b < (p * B ^ (dm - 1)) * (p * B ^ (dm - 1)) := Nat.mul_lt_mul'' hpa hpb
    have hppB : p * p < B := by
      have : p * p ≤ 900 * 900 := by nlinarith
      have : 900 * 900 < B := by decide
      omega
    have hpow_eq : (p * B ^ (dm - 1)) * (p * B ^ (dm - 1)) = (p * p) * B ^ (2 * dm - 2) := by
      have : (dm - 1) + (dm - 1) = 2 * dm - 2 := by omega
      calc (p * B ^ (dm - 1)) * (p * B ^ (dm - 1))
          = (p * p) * (B ^ (dm - 1) * B ^ (dm - 1)) := by ring
        _ = (p * p) * B ^ ((dm - 1) + (dm - 1)) := by rw [pow_add]
        _ = (p * p) * B ^ (2 * dm - 2) := by rw [this]
    have hpow_lt : (p * p) * B ^ (2 * dm - 2) < B ^ (2 * dm - 1) := by
      have : 2 * dm - 1 = (2 * dm - 2) + 1 := by omega
      rw [this, pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hppB (pow_pos B_pos _)
    have hlt_ab : a * b < B ^ (2 * dm - 1) := lt_trans hmul_lt (hpow_eq ▸ hpow_lt)
    have h2dm : dm + dm = (2 * dm - 1) + 1 := by omega
    have hsp := lanesLe_split_top (by rw [← h2dm]; exact hprod.1 : lanesLe (dm * (p - 1) * (p - 1)) ((2 * dm - 1) + 1) (a * b))
    have hidx : (2 * dm - 2) + 1 = 2 * dm - 1 := by omega
    rw [hidx, ← Nat.mod_eq_of_lt hlt_ab]
    exact hsp.1
  have hBmod : dm * (p - 1) * (p - 1) + (dm - 1) * (p * p) < B := by
    have h1 : p - 1 ≤ 900 := by omega
    have ha1 : dm * (p - 1) * (p - 1) ≤ 180 * 900 * 900 := Nat.mul_le_mul (Nat.mul_le_mul hdm180 h1) h1
    have ha2 : (dm - 1) * (p * p) ≤ 180 * (900 * 900) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp900 hp900)
    have h3 : 180 * 900 * 900 + 180 * (900 * 900) < B := by decide
    omega
  have hmod := modPackedGo_sound hp hmtail (dm - 1) (2 * dm - 2) (dm * (p - 1) * (p - 1)) (a * b)
    (by omega) (by omega) hBmod hprod_len
  have hcl := cleanLanesGo_sound (p := p) (by omega) hpB dm
    (modPackedGo p mtail (dm - 1) (B ^ (2 * dm - 2)) (B ^ ((2 * dm - 2) - dm)) (a * b))
  have hdm_sub : (2 * dm - 2) + 1 - (dm - 1) = dm := by omega
  have hprod_poly : toPoly p ((2 * dm - 2) + 1) (a * b) = toPoly p dm a * toPoly p dm b := by
    have h2dm : dm + dm = ((2 * dm - 2) + 1) + 1 := by omega
    rw [← hprod.2, h2dm]
    exact (toPoly_succ_of_lanesLe hprod_len).symm
  dsimp only [mulModPacked, modPacked]
  rw [hpk, hsh]
  refine ⟨hcl.1, ?_⟩
  rw [hcl.2, ← hprod_poly]
  simpa [hdm_sub] using hmod.2

private lemma powModPackedGo_sound {p dm mtail : ℕ}
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm180 : dm ≤ 180)
    (hmtail : lanesLe (p - 1) dm mtail) :
    ∀ fuel b e acc, e < 2 ^ fuel →
    lanesLe (p - 1) dm b → lanesLe (p - 1) dm acc →
    let r := powModPackedGo p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) fuel b e acc
    lanesLe (p - 1) dm r ∧
    (X ^ dm + toPoly p dm mtail) ∣
      (toPoly p dm acc * (toPoly p dm b) ^ e - toPoly p dm r) := by
  intro fuel
  induction fuel with
  | zero =>
      intro b e acc he _ hacc
      have he0 : e = 0 := Nat.lt_one_iff.mp (by simpa using he)
      subst he0
      exact ⟨hacc, by simp [powModPackedGo]⟩
  | succ fuel ih =>
      intro b e acc he hb hacc
      unfold powModPackedGo
      cases h0 : Nat.beq e 0
      · set acc' := match Nat.beq (e % 2) 1 with
          | true => mulModPacked p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) acc b
          | false => acc
        have hacc'_spec :
            lanesLe (p - 1) dm acc' ∧
            (X ^ dm + toPoly p dm mtail) ∣
              (toPoly p dm acc * (toPoly p dm b) ^ (e % 2) - toPoly p dm acc') := by
          dsimp only [acc']
          cases h1 : Nat.beq (e % 2) 1
          · have hmod : e % 2 = 0 := by have := Nat.ne_of_beq_eq_false h1; omega
            simp [hmod, hacc]
          · have hmod : e % 2 = 1 := Nat.eq_of_beq_eq_true h1
            rw [hmod, pow_one]
            exact mulModPacked_sound hp hp900 hdm2 hdm180 hmtail hacc hb
        cases hhalf0 : Nat.beq (e / 2) 0
        · have hhalf_lt : e / 2 < 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
            omega
          have hsq := mulModPacked_sound hp hp900 hdm2 hdm180 hmtail hb hb
          have hih := ih _ (e / 2) acc' hhalf_lt hsq.1 hacc'_spec.1
          refine ⟨hih.1, ?_⟩
          set M := X ^ dm + toPoly p dm mtail
          set b' := mulModPacked p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) b b
          set r := powModPackedGo p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) fuel b' (e / 2) acc'
          have hpow_dvd : M ∣ ((toPoly p dm b * toPoly p dm b) ^ (e / 2) - (toPoly p dm b') ^ (e / 2)) :=
            dvd_trans hsq.2 (sub_dvd_pow_sub_pow _ _ _)
          have hdiv_eq : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
          have hpow_split : (toPoly p dm b) ^ e =
              (toPoly p dm b) ^ (e % 2) * (toPoly p dm b * toPoly p dm b) ^ (e / 2) := by
            conv_lhs => rw [hdiv_eq, pow_add, mul_comm 2, pow_mul, sq]
            ring
          have hring : ∀ (A E1 B1 A' B2 R : Polynomial (ZMod p)),
              A * (E1 * B1) - R = (A * E1 - A') * B1 + A' * (B1 - B2) + (A' * B2 - R) := fun _ _ _ _ _ _ => by ring
          have hdecomp : toPoly p dm acc * (toPoly p dm b) ^ e - toPoly p dm r =
              (toPoly p dm acc * (toPoly p dm b) ^ (e % 2) - toPoly p dm acc') *
                (toPoly p dm b * toPoly p dm b) ^ (e / 2) +
              toPoly p dm acc' * ((toPoly p dm b * toPoly p dm b) ^ (e / 2) - (toPoly p dm b') ^ (e / 2)) +
              (toPoly p dm acc' * (toPoly p dm b') ^ (e / 2) - toPoly p dm r) := by
            rw [hpow_split]
            exact hring _ _ _ _ _ _
          rw [hdecomp]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_left hacc'_spec.2 _)
            (dvd_mul_of_dvd_right hpow_dvd _)) hih.2
        · have hediv : e / 2 = 0 := Nat.eq_of_beq_eq_true hhalf0
          have he_mod : e = e % 2 := by omega
          simpa [← he_mod] using hacc'_spec
      · have he0 : e = 0 := Nat.eq_of_beq_eq_true h0
        subst he0; simp [hacc]

private lemma subXPacked_sound {p dm a : ℕ} (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm)
    (ha : lanesLe (p - 1) dm a) :
    lanesLe (p - 1) dm (subXPacked p a) ∧
    toPoly p dm (subXPacked p a) = toPoly p dm a - X := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  obtain ⟨k, rfl⟩ : ∃ k, dm = k + 2 := ⟨dm - 2, by omega⟩
  have ha0 : a % B ≤ p - 1 := ha.1
  have ha1 : (a / B) % B ≤ p - 1 := ha.2.1
  have ha2 : lanesLe (p - 1) k (a / B / B) := ha.2.2
  set c0 := a % B
  set c1 := (a / B) % B
  set hi := a / B / B
  have ha_eq : a = c0 + c1 * B + hi * B * B := by
    have h1 := Nat.div_add_mod a B
    have h2 := Nat.div_add_mod (a / B) B
    calc a = B * (a / B) + c0 := h1.symm
      _ = B * (B * hi + c1) + c0 := by rw [← h2]
      _ = c0 + c1 * B + hi * B * B := by ring
  have hc1' : (c1 + p - 1) % p ≤ p - 1 := by have := Nat.mod_lt (c1 + p - 1) (by omega : 0 < p); omega
  have hc1'B : (c1 + p - 1) % p < B := by omega
  have hc0B : c0 < B := by omega
  have hsub_eq : subXPacked p a = c0 + ((c1 + p - 1) % p) * B + hi * B * B := by
    dsimp only [subXPacked]
    have hno1 : a - c1 * B = c0 + hi * B * B := by omega
    rw [hno1]; ring
  have hmod0 : (subXPacked p a) % B = c0 := by
    rw [hsub_eq]
    have : c0 + ((c1 + p - 1) % p) * B + hi * B * B = c0 + ((c1 + p - 1) % p + hi * B) * B := by ring
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0B]
  have hdiv1 : (subXPacked p a) / B = (c1 + p - 1) % p + hi * B := by
    rw [hsub_eq]
    have : c0 + ((c1 + p - 1) % p) * B + hi * B * B = c0 + ((c1 + p - 1) % p + hi * B) * B := by ring
    rw [this, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hc0B, zero_add]
  have hmod1 : ((subXPacked p a) / B) % B = (c1 + p - 1) % p := by
    rw [hdiv1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1'B]
  have hdiv2 : (subXPacked p a) / B / B = hi := by
    rw [hdiv1, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hc1'B, zero_add]
  refine ⟨⟨by rw [hmod0]; exact ha0, by rw [hmod1]; exact hc1', by rw [hdiv2]; exact ha2⟩, ?_⟩
  simp only [toPoly, hmod0, hmod1, hdiv2]
  have hcast : (((c1 + p - 1) % p : ℕ) : ZMod p) = (c1 : ZMod p) - 1 := by
    rw [ZMod.natCast_mod]
    have hge : 1 ≤ c1 + p := by omega
    rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
  rw [hcast]
  change C (c0 : ZMod p) + X * (C ((c1 : ZMod p) - 1) + X * toPoly p k hi) =
    C (c0 : ZMod p) + X * (C (c1 : ZMod p) + X * toPoly p k hi) - X
  simp only [map_sub, map_one]; ring

private lemma prodDiffGo_sound {p dm mtail : ℕ}
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm180 : dm ≤ 180)
    (hmtail : lanesLe (p - 1) dm mtail) :
    ∀ d k xp acc,
    lanesLe (p - 1) dm xp → lanesLe (p - 1) dm acc →
    (X ^ dm + toPoly p dm mtail) ∣ (X ^ (p ^ k) - toPoly p dm xp) →
    let pr := prodDiffGo p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) d xp acc
    lanesLe (p - 1) dm pr ∧
    (X ^ dm + toPoly p dm mtail) ∣
      (toPoly p dm acc * (∏ i ∈ Finset.Icc (k + 1) (k + d), (X ^ (p ^ i) - X)) - toPoly p dm pr) := by
  intro d
  induction d with
  | zero =>
      intro k xp acc _ hacc _
      exact ⟨hacc, by simp [prodDiffGo]⟩
  | succ d ih =>
      intro k xp acc hxp hacc hxp_dvd
      unfold prodDiffGo
      set pkStart := B ^ dm * B ^ (dm - 2)
      set pshStart := B ^ (dm - 2)
      set M := X ^ dm + toPoly p dm mtail
      have h1 : lanesLe (p - 1) dm 1 := by
        cases dm with
        | zero => omega
        | succ dm' =>
            have h1B : 1 < B := by decide
            exact ⟨by rw [Nat.mod_eq_of_lt h1B]; omega, by rw [Nat.div_eq_of_lt h1B]; exact lanesLe_zero _ _⟩
      set xp' := powModPacked p dm mtail pkStart pshStart xp p
      have hpow : lanesLe (p - 1) dm xp' ∧ M ∣ ((toPoly p dm xp) ^ p - toPoly p dm xp') := by
        have hgo := powModPackedGo_sound hp hp900 hdm2 hdm180 hmtail 10 xp p 1 (by omega) hxp h1
        have hto1 : toPoly p dm 1 = 1 := by
          cases dm with
          | zero => omega
          | succ dm' =>
              have h1B : 1 < B := by decide
              simp [toPoly, Nat.mod_eq_of_lt h1B, Nat.div_eq_of_lt h1B, toPoly_zero]
        rw [hto1, one_mul] at hgo
        exact hgo
      have hxp'_dvd : M ∣ (X ^ (p ^ (k + 1)) - toPoly p dm xp') := by
        have h1' : M ∣ ((X ^ (p ^ k)) ^ p - (toPoly p dm xp) ^ p) :=
          dvd_trans hxp_dvd (sub_dvd_pow_sub_pow _ _ _)
        have h2' : ((X : Polynomial (ZMod p)) ^ (p ^ k)) ^ p = X ^ (p ^ (k + 1)) := by
          rw [← pow_mul, ← pow_succ]
        rw [h2'] at h1'
        have h3' : X ^ (p ^ (k + 1)) - toPoly p dm xp' =
            (X ^ (p ^ (k + 1)) - (toPoly p dm xp) ^ p) + ((toPoly p dm xp) ^ p - toPoly p dm xp') := by ring
        rw [h3']
        exact dvd_add h1' hpow.2
      set diff := subXPacked p xp'
      have hdiff : lanesLe (p - 1) dm diff ∧ toPoly p dm diff = toPoly p dm xp' - X :=
        subXPacked_sound hp hp900 hdm2 hpow.1
      set acc' := mulModPacked p dm mtail pkStart pshStart acc diff
      have hmul : lanesLe (p - 1) dm acc' ∧ M ∣ (toPoly p dm acc * toPoly p dm diff - toPoly p dm acc') :=
        mulModPacked_sound hp hp900 hdm2 hdm180 hmtail hacc hdiff.1
      set pr := prodDiffGo p dm mtail pkStart pshStart d xp' acc'
      have hih : lanesLe (p - 1) dm pr ∧
          M ∣ (toPoly p dm acc' * (∏ i ∈ Finset.Icc (k + 1 + 1) (k + 1 + d), ((X : Polynomial (ZMod p)) ^ (p ^ i) - X)) - toPoly p dm pr) :=
        ih (k + 1) xp' acc' hpow.1 hmul.1 hxp'_dvd
      refine ⟨hih.1, ?_⟩
      have hprod_split : ∏ i ∈ Finset.Icc (k + 1) (k + (d + 1)), ((X : Polynomial (ZMod p)) ^ (p ^ i) - X) =
          ((X : Polynomial (ZMod p)) ^ (p ^ (k + 1)) - X) *
            ∏ i ∈ Finset.Icc (k + 1 + 1) (k + 1 + d), ((X : Polynomial (ZMod p)) ^ (p ^ i) - X) := by
        have hset : Finset.Icc (k + 1) (k + (d + 1)) =
            insert (k + 1) (Finset.Icc (k + 1 + 1) (k + 1 + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hset, Finset.prod_insert]
        simp only [Finset.mem_Icc]; omega
      rw [hprod_split]
      set P : Polynomial (ZMod p) := ∏ i ∈ Finset.Icc (k + 1 + 1) (k + 1 + d), ((X : Polynomial (ZMod p)) ^ (p ^ i) - X)
      have hdiff_dvd : M ∣ ((X ^ (p ^ (k + 1)) - X) - toPoly p dm diff) := by
        rw [hdiff.2]
        have : ((X : Polynomial (ZMod p)) ^ (p ^ (k + 1)) - X) - (toPoly p dm xp' - X) = X ^ (p ^ (k + 1)) - toPoly p dm xp' := by ring
        rw [this]; exact hxp'_dvd
      have hring : ∀ (A B1 B2 C D E : Polynomial (ZMod p)),
          A * (B1 * E) - D = A * (B1 - B2) * E + (A * B2 - C) * E + (C * E - D) := fun _ _ _ _ _ _ => by ring
      have hdecomp : toPoly p dm acc * (((X : Polynomial (ZMod p)) ^ (p ^ (k + 1)) - X) * P) - toPoly p dm pr =
          toPoly p dm acc * (((X : Polynomial (ZMod p)) ^ (p ^ (k + 1)) - X) - toPoly p dm diff) * P +
          (toPoly p dm acc * toPoly p dm diff - toPoly p dm acc') * P +
          (toPoly p dm acc' * P - toPoly p dm pr) := hring _ _ _ _ _ _
      rw [hdecomp]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiff_dvd _) _)
        (dvd_mul_of_dvd_left hmul.2 _)) hih.2

private lemma topLaneGo_succ (n k pk a : ℕ) :
    topLaneGo (n + 1) k pk a =
      match Nat.beq (a / pk) 0 with
      | true => topLaneGo n (k - 1) (pk / B) a
      | false => k := rfl

private lemma topLaneGo_spec {M : ℕ} (_hM : M < B) :
    ∀ k a, lanesLe M (k + 1) a → a ≠ 0 →
    topLaneGo (k + 1) k (B ^ k) a ≤ k ∧
    a / B ^ (topLaneGo (k + 1) k (B ^ k) a) ≠ 0 ∧
    lanesLe M (topLaneGo (k + 1) k (B ^ k) a + 1) a := by
  intro k
  induction k with
  | zero =>
      intro a ha hne
      have hbeq : Nat.beq (a / B ^ 0) 0 = false := by
        simp only [pow_zero, Nat.div_one]
        cases h : Nat.beq a 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hne
      have hval : topLaneGo 1 0 (B ^ 0) a = 0 := by
        rw [topLaneGo_succ, hbeq]
      rw [hval, pow_zero, Nat.div_one]
      exact ⟨le_rfl, hne, ha⟩
  | succ k ih =>
      intro a ha hne
      cases h0 : Nat.beq (a / B ^ (k + 1)) 0
      · have hval : topLaneGo (k + 2) (k + 1) (B ^ (k + 1)) a = k + 1 := by
          rw [topLaneGo_succ, h0]
        rw [hval]
        exact ⟨le_rfl, Nat.ne_of_beq_eq_false h0, ha⟩
      · have hdiv0 : a / B ^ (k + 1) = 0 := Nat.eq_of_beq_eq_true h0
        have hlt : a < B ^ (k + 1) := Nat.lt_of_div_eq_zero (pow_pos B_pos _) hdiv0
        have hsp := lanesLe_split_top ha
        have ha' : lanesLe M (k + 1) a := by simpa [Nat.mod_eq_of_lt hlt] using hsp.1
        have hpk_div : B ^ (k + 1) / B = B ^ k := by rw [pow_succ, Nat.mul_div_cancel _ B_pos]
        have hval : topLaneGo (k + 2) (k + 1) (B ^ (k + 1)) a = topLaneGo (k + 1) k (B ^ k) a := by
          rw [topLaneGo_succ, h0, Nat.add_sub_cancel, hpk_div]
        rw [hval]
        have hres := ih a ha' hne
        exact ⟨le_trans hres.1 (Nat.le_succ k), hres.2.1, hres.2.2⟩

private lemma modGeneralPacked_sound {p maxDeg a b : ℕ}
    (hp : p.Prime) (hp900 : p ≤ 900) (hmax : maxDeg ≤ 180)
    (ha : lanesLe (p - 1) (maxDeg + 1) a) (hb : lanesLe (p - 1) (maxDeg + 1) b) :
    let r := modGeneralPacked p maxDeg (B ^ maxDeg) a b
    lanesLe (p - 1) (maxDeg + 1) r ∧
    toPoly p (maxDeg + 1) b ∣ (toPoly p (maxDeg + 1) a - toPoly p (maxDeg + 1) r) := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hp2 : 2 ≤ p := hp.two_le
  have hring1 : ∀ (x y : ZMod p) (P : Polynomial (ZMod p)),
      C x * (C y * P) = C (y * x) * P := fun _ _ _ => by simp only [map_mul]; ring
  have hring2 : ∀ (x y : ZMod p) (P Q : Polynomial (ZMod p)),
      C x * P * (C y * Q) = C (y * x) * (P * Q) := fun _ _ _ _ => by simp only [map_mul]; ring
  dsimp only
  unfold modGeneralPacked
  cases hb0 : Nat.beq b 0
  · dsimp only
    have hbne : b ≠ 0 := Nat.ne_of_beq_eq_false hb0
    have hdb := topLaneGo_spec (by omega : p - 1 < B) maxDeg b hb hbne
    set db := topLaneGo (maxDeg + 1) maxDeg (B ^ maxDeg) b
    set da := topLaneGo (maxDeg + 1) maxDeg (B ^ maxDeg) a
    have hba : a = 0 ∨ (da ≤ maxDeg ∧ a / B ^ da ≠ 0 ∧ lanesLe (p - 1) (da + 1) a) := by
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · exact Or.inr (topLaneGo_spec (by omega : p - 1 < B) maxDeg a ha ha0)
    -- Helper: b as scalar multiple of monic X^db + btail
    set lb := b / B ^ db
    set inv := powModNat lb (p - 2) p
    set btail := scaleLanesGo p inv db 1 b 0
    have hlb_le : lb ≤ p - 1 := (lanesLe_split_top hdb.2.2).2
    have hlb_pos : 0 < lb := Nat.pos_of_ne_zero hdb.2.1
    have hlb_ne : (lb : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ lb := (ZMod.natCast_eq_zero_iff lb p).mp h0
      have := Nat.le_of_dvd hlb_pos hdvd
      omega
    have hinv_mul := powModNat_inv hp hp900 hlb_ne
    have hbtail_spec := scaleLanesGo_sound (p := p) (c := inv) (by omega) hpB db b
    have hbtail_eq : toPoly p db btail = C (inv : ZMod p) * toPoly p db (b % B ^ db) := by
      rw [hbtail_spec.2]
      have hsp := lanesLe_split_top hdb.2.2
      have : ∀ k n, toPoly p k (n % B ^ k) = toPoly p k n := by
        intro k
        induction k with
        | zero => intro n; simp [toPoly]
        | succ k ih =>
            intro n
            have hm1 : (n % B ^ (k + 1)) % B = n % B := by rw [pow_succ', Nat.mod_mul_right_mod]
            have hm2 : (n % B ^ (k + 1)) / B = (n / B) % B ^ k := by rw [pow_succ', Nat.mod_mul_right_div_self]
            simp only [toPoly, hm1, hm2, ih]
      rw [this]
    have hb_assoc : toPoly p (maxDeg + 1) b =
        C (lb : ZMod p) * (X ^ db + toPoly p db btail) := by
      rw [toPoly_le_of_lanesLe (by omega : db + 1 ≤ maxDeg + 1) hdb.2.2,
        toPoly_split_top hdb.2.2, hbtail_eq]
      have h1 : C (lb : ZMod p) * (C (inv : ZMod p) * toPoly p db (b % B ^ db)) =
          C ((inv : ZMod p) * (lb : ZMod p)) * toPoly p db (b % B ^ db) := hring1 _ _ _
      rw [mul_add, h1, hinv_mul, map_one, one_mul, add_comm]
    -- Now case split on da vs db
    cases hle : Nat.ble da db
    · dsimp only -- da > db
      have hgt : db < da := by
        have : ¬ da ≤ db := by intro h; have ht := Nat.ble_eq_true_of_le h; rw [hle] at ht; exact Bool.false_ne_true ht
        omega
      have ha_spec : da ≤ maxDeg ∧ lanesLe (p - 1) (da + 1) a := by
        rcases hba with rfl | h
        · have : da = 0 := by
            have : ∀ n k pk, topLaneGo n k pk 0 = 0 := by
              intro n; induction n with
              | zero => intros; rfl
              | succ n ih => intro k pk; rw [topLaneGo_succ, Nat.zero_div]; exact ih _ _
            exact this _ _ _
          omega
        · exact ⟨h.1, h.2.2⟩
      have hBmod : (p - 1) + (da + 1 - db) * (p * p) < B := by
        have h1 : (da + 1 - db) * (p * p) ≤ 181 * (900 * 900) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp900 hp900)
        have h2 : 900 + 181 * (900 * 900) < B := by decide
        omega
      simp only [powB_eq]
      have hmod := modPackedGo_sound hp2 hbtail_spec.1 (da + 1 - db) da (p - 1) a
        (by omega) (by omega) hBmod ha_spec.2
      have hcl := cleanLanesGo_sound (p := p) (by omega) hpB db
        (modPackedGo p btail (da + 1 - db) (B ^ da) (B ^ (da - db)) a)
      have hlen_eq : da + 1 - (da + 1 - db) = db := by omega
      refine ⟨lanesLe_le (by omega : db ≤ maxDeg + 1) hcl.1, ?_⟩
      rw [toPoly_le_of_lanesLe (by omega : da + 1 ≤ maxDeg + 1) ha_spec.2,
        toPoly_le_of_lanesLe (by omega : db ≤ maxDeg + 1) hcl.1, hcl.2, hb_assoc]
      have hdiv_monic : (X ^ db + toPoly p db btail) ∣
          (toPoly p (da + 1) a - toPoly p db (modPackedGo p btail (da + 1 - db) (B ^ da) (B ^ (da - db)) a)) := by
        have hm2 := hmod.2
        rw [hlen_eq] at hm2
        exact hm2
      obtain ⟨q, hq⟩ := hdiv_monic
      refine ⟨C (inv : ZMod p) * q, ?_⟩
      rw [hq]; symm
      calc C (lb : ZMod p) * (X ^ db + toPoly p db btail) * (C (inv : ZMod p) * q)
          = C ((inv : ZMod p) * (lb : ZMod p)) * ((X ^ db + toPoly p db btail) * q) := hring2 _ _ _ _
        _ = (X ^ db + toPoly p db btail) * q := by rw [hinv_mul, map_one, one_mul]
    · dsimp only
      cases heq : Nat.beq da db
      · dsimp only; exact ⟨ha, by simp⟩
      · dsimp only
        have hda_eq : da = db := Nat.eq_of_beq_eq_true heq
        have ha_lanes : lanesLe (p - 1) (db + 1) a := by
          rcases hba with rfl | h
          · exact lanesLe_zero _ _
          · rw [← hda_eq]; exact h.2.2
        have hBmod : (p - 1) + 1 * (p * p) < B := by
          have h1 : p * p ≤ 900 * 900 := Nat.mul_le_mul hp900 hp900
          have h2 : 900 + 900 * 900 < B := by decide
          omega
        simp only [powB_eq]
        have hmod := modPackedGo_sound hp2 hbtail_spec.1 1 db (p - 1) a
          le_rfl (by omega) hBmod ha_lanes
        have hcl := cleanLanesGo_sound (p := p) (by omega) hpB db
          (modPackedGo p btail 1 (B ^ db) 1 a)
        have hpow0 : B ^ (db - db) = 1 := by simp
        rw [hpow0] at hmod
        refine ⟨lanesLe_le (by omega : db ≤ maxDeg + 1) hcl.1, ?_⟩
        rw [toPoly_le_of_lanesLe (by omega : db + 1 ≤ maxDeg + 1) ha_lanes,
          toPoly_le_of_lanesLe (by omega : db ≤ maxDeg + 1) hcl.1, hcl.2, hb_assoc]
        have hm2 := hmod.2
        simp only [Nat.add_sub_cancel] at hm2
        obtain ⟨q, hq⟩ := hm2
        refine ⟨C (inv : ZMod p) * q, ?_⟩
        rw [hq]; symm
        calc C (lb : ZMod p) * (X ^ db + toPoly p db btail) * (C (inv : ZMod p) * q)
            = C ((inv : ZMod p) * (lb : ZMod p)) * ((X ^ db + toPoly p db btail) * q) := hring2 _ _ _ _
          _ = (X ^ db + toPoly p db btail) * q := by rw [hinv_mul, map_one, one_mul]
  · dsimp only; exact ⟨ha, by simp⟩

private lemma gcdPacked_succ (p maxDeg pkMax fuel a b : ℕ) :
    gcdPacked p maxDeg pkMax (fuel + 1) a b =
      match Nat.beq b 0 with
      | true => a
      | false => gcdPacked p maxDeg pkMax fuel b (modGeneralPacked p maxDeg pkMax a b) := rfl

private lemma gcdPacked_sound {p maxDeg : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hmax : maxDeg ≤ 180) :
    ∀ fuel a b,
    lanesLe (p - 1) (maxDeg + 1) a → lanesLe (p - 1) (maxDeg + 1) b →
    gcdPacked p maxDeg (B ^ maxDeg) fuel a b ≠ 0 →
    gcdPacked p maxDeg (B ^ maxDeg) fuel a b / B = 0 →
    IsCoprime (toPoly p (maxDeg + 1) a) (toPoly p (maxDeg + 1) b) := by
  have : Fact p.Prime := ⟨hp⟩
  intro fuel
  induction fuel with
  | zero =>
      intro a b ha _ hne hdiv0
      change a ≠ 0 at hne
      change a / B = 0 at hdiv0
      have ha_lt : a < B := Nat.lt_of_div_eq_zero B_pos hdiv0
      have ha_le : a ≤ p - 1 := by simpa [Nat.mod_eq_of_lt ha_lt] using ha.1
      have ha_pos : 0 < a := Nat.pos_of_ne_zero hne
      have ha_ne : (a : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd ha_pos ((ZMod.natCast_eq_zero_iff a p).mp h0)
        omega
      have hta : toPoly p (maxDeg + 1) a = C (a : ZMod p) := by
        simp [toPoly, Nat.mod_eq_of_lt ha_lt, hdiv0, toPoly_zero]
      rw [hta]
      exact ⟨C (a : ZMod p)⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ ha_ne, map_one, zero_mul, add_zero]⟩
  | succ fuel ih =>
      intro a b ha hb hne hdiv0
      rw [gcdPacked_succ] at hne hdiv0
      cases hb0 : Nat.beq b 0
      · rw [hb0] at hne hdiv0; dsimp only at hne hdiv0
        have hmod := modGeneralPacked_sound hp hp900 hmax ha hb
        have hcop := ih b (modGeneralPacked p maxDeg (B ^ maxDeg) a b) hb hmod.1 hne hdiv0
        obtain ⟨q, hq⟩ := hmod.2
        have ha_eq : toPoly p (maxDeg + 1) a =
            toPoly p (maxDeg + 1) (modGeneralPacked p maxDeg (B ^ maxDeg) a b) +
            toPoly p (maxDeg + 1) b * q := by linear_combination hq
        rw [ha_eq]
        obtain ⟨u, v, huv⟩ := hcop
        exact ⟨v, u - v * q, by linear_combination huv⟩
      · rw [hb0] at hne hdiv0; dsimp only at hne hdiv0
        have ha_lt : a < B := Nat.lt_of_div_eq_zero B_pos hdiv0
        have ha_le : a ≤ p - 1 := by simpa [Nat.mod_eq_of_lt ha_lt] using ha.1
        have ha_pos : 0 < a := Nat.pos_of_ne_zero hne
        have ha_ne : (a : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd ha_pos ((ZMod.natCast_eq_zero_iff a p).mp h0)
          omega
        have hta : toPoly p (maxDeg + 1) a = C (a : ZMod p) := by
          simp [toPoly, Nat.mod_eq_of_lt ha_lt, hdiv0, toPoly_zero]
        rw [hta]
        exact ⟨C (a : ZMod p)⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ ha_ne, map_one, zero_mul, add_zero]⟩

/-! ### Part 4: Finite-field irreducibility & no-small-factor certificate soundness -/

private lemma irred_dvd_X_pow_sub_X {p : ℕ} [Fact p.Prime] {q : Polynomial (ZMod p)}
    (hq : Irreducible q) :
    q ∣ X ^ (p ^ q.natDegree) - X := by
  have : Fact (Irreducible q) := ⟨hq⟩
  let pb := AdjoinRoot.powerBasis hq.ne_zero
  let _ : Fintype (AdjoinRoot q) := Fintype.ofEquiv (Fin pb.dim → ZMod p) pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot q) = p ^ q.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rfl
  have hpow : pb.gen ^ (p ^ q.natDegree) = pb.gen := by
    rw [← hcard]
    exact FiniteField.pow_card pb.gen
  have hmk : AdjoinRoot.mk q (X ^ (p ^ q.natDegree) - X) = 0 := by
    rw [← AdjoinRoot.aeval_eq]
    have hgen : AdjoinRoot.root q = pb.gen := rfl
    rw [hgen]
    simp [hpow]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)

private lemma add_powB_lanes {M dm mtail : ℕ} (hM : 1 ≤ M) (hmtail : lanesLe M dm mtail) :
    lanesLe M (dm + 1) (mtail + B ^ dm) := by
  induction dm generalizing mtail with
  | zero =>
      simp only [lanesLe] at hmtail; subst hmtail
      exact ⟨by rw [zero_add, pow_zero, Nat.mod_eq_of_lt (by decide : 1 < B)]; exact hM,
        by rw [zero_add, pow_zero, Nat.div_eq_of_lt (by decide : 1 < B)]; rfl⟩
  | succ k ih =>
      have hm_mod : (mtail + B ^ (k + 1)) % B = mtail % B := by
        rw [pow_succ, Nat.add_mul_mod_self_right]
      have hm_div : (mtail + B ^ (k + 1)) / B = mtail / B + B ^ k := by
        rw [pow_succ, Nat.add_mul_div_right _ _ B_pos]
      exact ⟨by rw [hm_mod]; exact hmtail.1, by rw [hm_div]; exact ih hmtail.2⟩

private lemma add_powB_toPoly {p M dm mtail : ℕ} (hM : 1 ≤ M) (hMB : M < B)
    (hmtail : lanesLe M dm mtail) :
    toPoly p (dm + 1) (mtail + B ^ dm) = X ^ dm + toPoly p dm mtail := by
  have hlt : mtail < B ^ dm := lanesLe_lt_pow hMB hmtail
  have hlanes := add_powB_lanes hM hmtail
  have hsp := toPoly_split_top (p := p) hlanes
  have hmod : (mtail + B ^ dm) % B ^ dm = mtail := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hdiv : (mtail + B ^ dm) / B ^ dm = 1 := by
    rw [Nat.add_div_right _ (pow_pos B_pos _), Nat.div_eq_of_lt hlt, zero_add]
  rw [hmod, hdiv, Nat.cast_one, map_one, one_mul] at hsp
  rw [hsp, add_comm]

private lemma checkNoFactorPacked_sound {p dlim dm hFull mtail : ℕ}
    (hp : p.Prime) (hp900 : p ≤ 900)
    (hmtail : lanesLe (p - 1) dm mtail)
    (hfull : hFull = mtail + B ^ dm)
    (hck : checkNoFactorPacked p dlim dm hFull mtail = true) :
    ∀ q : Polynomial (ZMod p), Irreducible q → q ∣ (X ^ dm + toPoly p dm mtail) →
    dlim < q.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  intro q hq hqdvd
  have hqdeg : 1 ≤ q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hcne : q.coeff 0 ≠ 0 := by intro h; apply hq.ne_zero; rw [hqC, h, map_zero]
    exact hq.not_isUnit (by rw [hqC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcne))
  unfold checkNoFactorPacked at hck
  cases hd0 : Nat.beq dlim 0
  · rw [hd0] at hck
    cases hdm : Nat.ble 2 dm && Nat.ble dm 180
    · rw [hdm] at hck; simp at hck
    · rw [hdm] at hck
      have ⟨hd1, hd2⟩ := Bool.and_eq_true_iff.mp hdm
      have hdm2 : 2 ≤ dm := Nat.le_of_ble_eq_true hd1
      have hdm180 : dm ≤ 180 := Nat.le_of_ble_eq_true hd2
      have hp2 : 2 ≤ p := hp.two_le
      have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
      have hB_lanes : lanesLe (p - 1) dm B := by
        obtain ⟨k, rfl⟩ : ∃ k, dm = k + 2 := ⟨dm - 2, by omega⟩
        refine ⟨by simp, ?_, ?_⟩
        · rw [Nat.div_self B_pos, Nat.mod_eq_of_lt (by decide : 1 < B)]; omega
        · rw [Nat.div_self B_pos, Nat.div_eq_of_lt (by decide : 1 < B)]; exact lanesLe_zero _ _
      have h1_lanes : lanesLe (p - 1) dm 1 := by
        cases dm with
        | zero => omega
        | succ dm' =>
            exact ⟨by rw [Nat.mod_eq_of_lt (by decide : 1 < B)]; omega,
              by rw [Nat.div_eq_of_lt (by decide : 1 < B)]; exact lanesLe_zero _ _⟩
      have hB_poly : toPoly p dm B = X := by
        obtain ⟨k, rfl⟩ : ∃ k, dm = k + 2 := ⟨dm - 2, by omega⟩
        simp [toPoly, Nat.div_self B_pos, Nat.mod_eq_of_lt (by decide : 1 < B),
          Nat.div_eq_of_lt (by decide : 1 < B), toPoly_zero]
      have h1_poly : toPoly p dm 1 = 1 := by
        cases dm with
        | zero => omega
        | succ dm' =>
            simp [toPoly, Nat.mod_eq_of_lt (by decide : 1 < B),
              Nat.div_eq_of_lt (by decide : 1 < B), toPoly_zero]
      have hprod := prodDiffGo_sound hp2 hp900 hdm2 hdm180 hmtail dlim 0 B 1 hB_lanes h1_lanes
        (by rw [pow_zero, pow_one, hB_poly, sub_self]; exact dvd_zero _)
      rw [h1_poly, one_mul, zero_add] at hprod
      have hfull_lanes : lanesLe (p - 1) (dm + 1) hFull := by
        rw [hfull]; exact add_powB_lanes (by omega) hmtail
      have hfull_poly : toPoly p (dm + 1) hFull = X ^ dm + toPoly p dm mtail := by
        rw [hfull]; exact add_powB_toPoly (by omega) (by omega) hmtail
      simp only [powB_eq] at hck
      set pr := prodDiffGo p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) dlim B 1
      set g := gcdPacked p dm (B ^ dm) (dm + 2) hFull pr
      have hgne : g ≠ 0 := by
        cases h0 : Nat.beq g 0
        · exact Nat.ne_of_beq_eq_false h0
        · rw [h0] at hck; simp at hck
      have hgdiv : g / B = 0 := by
        cases h0 : Nat.beq g 0
        · rw [h0] at hck; exact Nat.eq_of_beq_eq_true hck
        · rw [h0] at hck; simp at hck
      have hcop_pr := gcdPacked_sound hp hp900 hdm180 (dm + 2) hFull pr hfull_lanes
        (lanesLe_succ hprod.1) hgne hgdiv
      rw [hfull_poly, toPoly_succ_of_lanesLe hprod.1] at hcop_pr
      have hcop_prod : IsCoprime (X ^ dm + toPoly p dm mtail)
          (∏ i ∈ Finset.Icc 1 dlim, (X ^ (p ^ i) - X)) := by
        obtain ⟨u, v, huv⟩ := hcop_pr
        obtain ⟨w, hw⟩ := hprod.2
        simp only [zero_add] at hw
        have hpr_eq : toPoly p dm pr =
            (∏ i ∈ Finset.Icc 1 dlim, (X ^ (p ^ i) - X)) - (X ^ dm + toPoly p dm mtail) * w := by
          linear_combination -hw
        rw [hpr_eq] at huv
        exact ⟨u - v * w, v, by linear_combination huv⟩
      by_contra hle
      push Not at hle
      have hmem : q.natDegree ∈ Finset.Icc 1 dlim := Finset.mem_Icc.mpr ⟨hqdeg, hle⟩
      have hcop_i : IsCoprime (X ^ dm + toPoly p dm mtail) (X ^ (p ^ q.natDegree) - X) :=
        (IsCoprime.prod_right_iff.mp hcop_prod) q.natDegree hmem
      have hcop_q : IsCoprime q (X ^ (p ^ q.natDegree) - X) := by
        obtain ⟨c, hc⟩ := hqdvd
        rw [hc] at hcop_i
        exact hcop_i.of_mul_left_left
      have hdvd_q := irred_dvd_X_pow_sub_X hq
      obtain ⟨u, v, huv⟩ := hcop_q
      obtain ⟨w, hw⟩ := hdvd_q
      rw [hw] at huv
      have hunit : IsUnit q := isUnit_iff_exists_inv.mpr ⟨u + v * w, by linear_combination huv⟩
      exact hq.not_isUnit hunit
  · have hd : dlim = 0 := Nat.eq_of_beq_eq_true hd0
    omega

private lemma irred_of_no_factor_le {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : 1 ≤ f.natDegree)
    (hno : ∀ q : Polynomial (ZMod p), Irreducible q → q ∣ f → f.natDegree / 2 < q.natDegree) :
    Irreducible f := by
  have hfne : f ≠ 0 := by intro h0; subst h0; simp at hf
  have hnu : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hfne hab
  have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hfne hab
  by_contra hneither
  push Not at hneither
  obtain ⟨hnu_a, hnu_b⟩ := hneither
  obtain ⟨qa, hqa_ir, hqa_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu_a ha0
  obtain ⟨qb, hqb_ir, hqb_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu_b hb0
  have ha_ge : f.natDegree / 2 < a.natDegree :=
    lt_of_lt_of_le (hno qa hqa_ir (dvd_trans hqa_dvd ⟨b, hab⟩)) (Polynomial.natDegree_le_of_dvd hqa_dvd ha0)
  have hb_ge : f.natDegree / 2 < b.natDegree :=
    lt_of_lt_of_le (hno qb hqb_ir (dvd_trans hqb_dvd ⟨a, by rw [mul_comm]; exact hab⟩))
      (Polynomial.natDegree_le_of_dvd hqb_dvd hb0)
  have hsum : f.natDegree = a.natDegree + b.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  omega

private lemma irred_dvd_or_isCoprime {K : Type*} [Field K] {h u : Polynomial K}
    (hh : Irreducible h) : h ∣ u ∨ IsCoprime h u := by
  classical
  set g := EuclideanDomain.gcd h u
  have hgh : g ∣ h := EuclideanDomain.gcd_dvd_left h u
  have hgu : g ∣ u := EuclideanDomain.gcd_dvd_right h u
  obtain ⟨c, hc⟩ := hgh
  rcases hh.isUnit_or_isUnit hc with hgu_unit | hc_unit
  · right
    obtain ⟨w, hw⟩ := hgu_unit.exists_right_inv
    have hbez := EuclideanDomain.gcd_eq_gcd_ab h u
    refine ⟨EuclideanDomain.gcdA h u * w, EuclideanDomain.gcdB h u * w, ?_⟩
    calc EuclideanDomain.gcdA h u * w * h + EuclideanDomain.gcdB h u * w * u
        = (h * EuclideanDomain.gcdA h u + u * EuclideanDomain.gcdB h u) * w := by ring
      _ = g * w := by rw [← hbez]
      _ = 1 := hw
  · left
    obtain ⟨w, hw⟩ := hc_unit.exists_right_inv
    have hhg : h ∣ g := ⟨w, by calc g = g * (c * w) := by rw [hw, mul_one]
      _ = g * c * w := by ring
      _ = h * w := by rw [← hc]⟩
    exact dvd_trans hhg hgu

private lemma isCoprime_of_no_factor_le {K : Type*} [Field K] {u rem : Polynomial K} {D : ℕ}
    (hu0 : u ≠ 0) (huD : u.natDegree ≤ D)
    (hrem : ∀ q : Polynomial K, Irreducible q → q ∣ rem → D < q.natDegree) :
    IsCoprime u rem := by
  classical
  set g := EuclideanDomain.gcd u rem
  have hgu : g ∣ u := EuclideanDomain.gcd_dvd_left u rem
  have hgr : g ∣ rem := EuclideanDomain.gcd_dvd_right u rem
  have hg0 : g ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at hgu; exact hu0 hgu
  by_cases hunit : IsUnit g
  · obtain ⟨w, hw⟩ := hunit.exists_right_inv
    have hbez := EuclideanDomain.gcd_eq_gcd_ab u rem
    refine ⟨EuclideanDomain.gcdA u rem * w, EuclideanDomain.gcdB u rem * w, ?_⟩
    calc EuclideanDomain.gcdA u rem * w * u + EuclideanDomain.gcdB u rem * w * rem
        = (u * EuclideanDomain.gcdA u rem + rem * EuclideanDomain.gcdB u rem) * w := by ring
      _ = g * w := by rw [← hbez]
      _ = 1 := hw
  · exfalso
    obtain ⟨q, hq_ir, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hg0
    have hq_le : q.natDegree ≤ D :=
      le_trans (Polynomial.natDegree_le_of_dvd (dvd_trans hq_dvd hgu) hu0) huD
    have hq_gt : D < q.natDegree := hrem q hq_ir (dvd_trans hq_dvd hgr)
    omega

private lemma deg_dvd_prod_irred_mask {K : Type*} [Field K] :
    ∀ {hs : List (Polynomial K)} {ts : List (List ℕ)},
    (hlen : hs.length = ts.length) →
    (∀ i (hi : i < hs.length), Irreducible (hs[i]) ∧ (hs[i]).natDegree = (ts[i]'(hlen ▸ hi)).length) →
    ∀ {u : Polynomial K}, u ∣ hs.prod →
    Nat.testBit (subsetMask ts) u.natDegree = true := by
  intro hs
  induction hs with
  | nil =>
      intro ts hlen _ u hu
      cases ts with
      | nil =>
          simp only [List.prod_nil] at hu
          have hdeg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hu)
          simp [subsetMask, hdeg]
      | cons _ _ => simp at hlen
  | cons h rest ih =>
      intro ts hlen hall u hu
      cases ts with
      | nil => simp at hlen
      | cons t ts' =>
          have hlen' : rest.length = ts'.length := by simp at hlen; exact hlen
          have hh : Irreducible h ∧ h.natDegree = t.length := hall 0 (by simp)
          have hrest : ∀ i (hi : i < rest.length),
              Irreducible (rest[i]) ∧ (rest[i]).natDegree = (ts'[i]'(hlen' ▸ hi)).length := by
            intro i hi
            exact hall (i + 1) (by simp; omega)
          simp only [List.prod_cons] at hu
          simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true]
          rcases irred_dvd_or_isCoprime hh.1 (u := u) with ⟨u', rfl⟩ | hcop
          · right
            have hne : h ≠ 0 := hh.1.ne_zero
            have hu'dvd : u' ∣ rest.prod := by
              obtain ⟨k, hk⟩ := hu
              exact ⟨k, mul_left_cancel₀ hne (by linear_combination hk)⟩
            have hprod_ne : rest.prod ≠ 0 := by
              intro h0
              have := List.prod_eq_zero_iff.mp h0
              obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp this
              exact (hrest k hk).1.ne_zero hkz
            have hu'_ne : u' ≠ 0 := by
              intro h0; subst h0; rw [zero_dvd_iff] at hu'dvd; exact hprod_ne hu'dvd
            have hdeg : (h * u').natDegree = h.natDegree + u'.natDegree :=
              Polynomial.natDegree_mul hne hu'_ne
            have hbit := ih hlen' hrest hu'dvd
            rw [hdeg, hh.2, Nat.testBit_shiftLeft]
            simp only [decide_eq_true_eq, Bool.and_eq_true]
            exact ⟨by omega, by simpa [Nat.add_sub_cancel_left] using hbit⟩
          · left
            have hudvd : u ∣ rest.prod := hcop.symm.dvd_of_dvd_mul_left hu
            exact ih hlen' hrest hudvd

/-! ### Part 5: `packMonic`, `checkFactors`, `aperyPolyZ`, `aperyModP` -/

private lemma packTailGo_cons (p pi c : ℕ) (cs : List ℕ) (acc : ℕ) :
    packTailGo p pi (c :: cs) acc =
      match Nat.ble p c with
      | true => none
      | false => packTailGo p (pi * B) cs (acc + c * pi) := rfl

private lemma packTailGo_eq_map (p : ℕ) :
    ∀ ts pi acc,
    packTailGo p pi ts acc = (packTailGo p 1 ts 0).map (fun v0 => acc + pi * v0) := by
  have hring : ∀ (a b c d e : ℕ), a + c * b + b * d * e = a + b * (0 + c * 1 + 1 * d * e) :=
    fun _ _ _ _ _ => by ring
  intro ts
  induction ts with
  | nil =>
      intro pi acc
      change some acc = Option.map (fun v0 => acc + pi * v0) (some 0)
      rw [Option.map_some]; simp
  | cons c cs ih =>
      intro pi acc
      rw [packTailGo_cons, packTailGo_cons]
      cases Nat.ble p c with
      | true => dsimp only; rw [Option.map_none]
      | false =>
          dsimp only
          rw [ih (pi * B) (acc + c * pi), ih (1 * B) (0 + c * 1)]
          cases packTailGo p 1 cs 0 with
          | none => rw [Option.map_none, Option.map_none, Option.map_none]
          | some v0 =>
              rw [Option.map_some, Option.map_some, Option.map_some]
              congr 1
              exact hring acc pi c B v0

private lemma packTailGo_lanes {p : ℕ} (hp : 1 ≤ p) (hpB : p < B) :
    ∀ ts v, packTailGo p 1 ts 0 = some v → lanesLe (p - 1) ts.length v := by
  have hring : ∀ (c b v0 : ℕ), 0 + c * 1 + 1 * b * v0 = c + v0 * b := fun _ _ _ => by ring
  intro ts
  induction ts with
  | nil =>
      intro v h
      change some 0 = some v at h
      cases h; rfl
  | cons c cs ih =>
      intro v h
      rw [packTailGo_cons] at h
      cases hle : Nat.ble p c
      · rw [hle] at h; dsimp only at h
        rw [packTailGo_eq_map] at h
        cases hcs : packTailGo p 1 cs 0 with
        | none => rw [hcs] at h; simp at h
        | some v0 =>
            rw [hcs] at h; simp only [Option.map_some, Option.some.injEq] at h
            have hclt : c < p := by
              have : ¬ p ≤ c := by intro h'; exact absurd (Nat.ble_eq_true_of_le h') (by rw [hle]; decide)
              omega
            have hcB : c < B := by omega
            have hv_eq : v = c + v0 * B := by rw [← h]; exact hring c B v0
            have hmod : v % B = c := by rw [hv_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcB]
            have hdiv : v / B = v0 := by rw [hv_eq, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hcB, zero_add]
            exact ⟨by rw [hmod]; omega, by rw [hdiv]; exact ih v0 hcs⟩
      · rw [hle] at h; simp at h



private lemma monic_natDegree_eq {p dm mtail : ℕ} [Fact p.Prime] :
    (X ^ dm + toPoly p dm mtail : Polynomial (ZMod p)).natDegree = dm := by
  have hlt : (toPoly p dm mtail).degree < (X ^ dm : Polynomial (ZMod p)).degree := by
    rw [Polynomial.degree_X_pow]
    by_cases h0 : toPoly p dm mtail = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe dm
    · rw [Polynomial.degree_eq_natDegree h0]
      have hle : (toPoly p dm mtail).natDegree < dm := by
        by_contra hge
        push Not at hge
        have hc0 := toPoly_coeff_of_ge p dm mtail (toPoly p dm mtail).natDegree hge
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 hc0
      exact_mod_cast hle
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma mulClean_sound {p d1 d2 a b : ℕ}
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hd : d1 + d2 ≤ 180)
    (ha : lanesLe (p - 1) (d1 + 1) a) (hb : lanesLe (p - 1) (d2 + 1) b) :
    lanesLe (p - 1) (d1 + d2 + 1) (mulClean p (d1 + d2) a b) ∧
    toPoly p (d1 + d2 + 1) (mulClean p (d1 + d2) a b) =
      toPoly p (d1 + 1) a * toPoly p (d2 + 1) b := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hBmul : (d1 + 1) * (p - 1) * (p - 1) < B := by
    have h1 : (d1 + 1) * (p - 1) * (p - 1) ≤ 181 * 900 * 900 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : 181 * 900 * 900 < B := by decide
    omega
  have hmul := lanesLe_and_toPoly_mul (p := p) hBmul ha hb
  have hpa : a < p * B ^ d1 := by
    have hs := lanesLe_split_top ha
    have hlo := lanesLe_lt_pow (by omega : p - 1 < B) hs.1
    have hdiv := Nat.div_add_mod a (B ^ d1)
    have hm : B ^ d1 * (a / B ^ d1) ≤ B ^ d1 * (p - 1) := Nat.mul_le_mul_left _ hs.2
    have hsum : B ^ d1 * (p - 1) + B ^ d1 = p * B ^ d1 := by
      calc B ^ d1 * (p - 1) + B ^ d1 = B ^ d1 * ((p - 1) + 1) := by ring
        _ = p * B ^ d1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), mul_comm]
    omega
  have hpb : b < p * B ^ d2 := by
    have hs := lanesLe_split_top hb
    have hlo := lanesLe_lt_pow (by omega : p - 1 < B) hs.1
    have hdiv := Nat.div_add_mod b (B ^ d2)
    have hm : B ^ d2 * (b / B ^ d2) ≤ B ^ d2 * (p - 1) := Nat.mul_le_mul_left _ hs.2
    have hsum : B ^ d2 * (p - 1) + B ^ d2 = p * B ^ d2 := by
      calc B ^ d2 * (p - 1) + B ^ d2 = B ^ d2 * ((p - 1) + 1) := by ring
        _ = p * B ^ d2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), mul_comm]
    omega
  have hlt_ab : a * b < B ^ (d1 + d2 + 1) := by
    have hmul_lt : a * b < (p * B ^ d1) * (p * B ^ d2) := Nat.mul_lt_mul'' hpa hpb
    have hppB : p * p < B := by
      have : p * p ≤ 900 * 900 := by nlinarith
      have : 900 * 900 < B := by decide
      omega
    have hpow_eq : (p * B ^ d1) * (p * B ^ d2) = (p * p) * B ^ (d1 + d2) := by
      calc (p * B ^ d1) * (p * B ^ d2) = (p * p) * (B ^ d1 * B ^ d2) := by ring
        _ = (p * p) * B ^ (d1 + d2) := by rw [pow_add]
    have hpow_lt : (p * p) * B ^ (d1 + d2) < B ^ (d1 + d2 + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hppB (pow_pos B_pos _)
    exact lt_trans hmul_lt (hpow_eq ▸ hpow_lt)
  have hcl := cleanLanesGo_sound (p := p) (by omega) hpB (d1 + d2 + 1) (a * b)
  refine ⟨hcl.1, ?_⟩
  rw [mulClean, hcl.2, ← hmul.2]
  have hsum : d1 + 1 + (d2 + 1) = (d1 + d2 + 1) + 1 := by omega
  have hsp := lanesLe_split_top (by rw [← hsum]; exact hmul.1 : lanesLe ((d1 + 1) * (p - 1) * (p - 1)) ((d1 + d2 + 1) + 1) (a * b))
  have hlen : lanesLe ((d1 + 1) * (p - 1) * (p - 1)) (d1 + d2 + 1) (a * b) := by
    simpa [Nat.mod_eq_of_lt hlt_ab] using hsp.1
  rw [hsum]
  exact (toPoly_succ_of_lanesLe hlen).symm

private lemma checkFactors_cons_small (p D : ℕ) (tail : List ℕ) (rest : List (List ℕ)) :
    checkFactors p D true (tail :: rest) =
      match checkFactors p D true rest with
      | none => none
      | some (degRest, prodRest) =>
        match packMonic p tail with
        | none => none
        | some (dm, hFull, mtail) =>
          match Nat.ble dm 0 || Nat.ble 181 (dm + degRest) with
          | true => none
          | false =>
            match Nat.ble dm D && checkNoFactorPacked p (dm / 2) dm hFull mtail with
            | false => none
            | true => some (dm + degRest, mulClean p (dm + degRest) hFull prodRest) := rfl

private lemma checkFactors_cons_big (p D : ℕ) (tail : List ℕ) (rest : List (List ℕ)) :
    checkFactors p D false (tail :: rest) =
      match checkFactors p D false rest with
      | none => none
      | some (degRest, prodRest) =>
        match packMonic p tail with
        | none => none
        | some (dm, hFull, mtail) =>
          match Nat.ble dm 0 || Nat.ble 181 (dm + degRest) with
          | true => none
          | false =>
            let dlim := match Nat.ble D (dm / 2) with | true => D | false => dm / 2
            match Nat.ble (D + 1) dm && checkNoFactorPacked p dlim dm hFull mtail with
            | false => none
            | true => some (dm + degRest, mulClean p (dm + degRest) hFull prodRest) := rfl

private lemma checkFactors_small_sound {p D : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) :
    ∀ ts degS prodS, checkFactors p D true ts = some (degS, prodS) →
    degS ≤ 180 ∧ lanesLe (p - 1) (degS + 1) prodS ∧
    ∃ hs : List (Polynomial (ZMod p)),
      ∃ hlen : hs.length = ts.length,
      (∀ i (hi : i < hs.length), Irreducible (hs[i]) ∧ (hs[i]).natDegree = (ts[i]'(hlen ▸ hi)).length) ∧
      toPoly p (degS + 1) prodS = hs.prod := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hp2 : 2 ≤ p := hp.two_le
  intro ts
  induction ts with
  | nil =>
      intro degS prodS h
      change some (0, 1) = some (degS, prodS) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_, [], ⟨rfl, by intro i hi; simp at hi, ?_⟩⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt (by decide : 1 < B)]; omega,
          by rw [Nat.div_eq_of_lt (by decide : 1 < B)]; rfl⟩
      · simp [toPoly, Nat.mod_eq_of_lt (by decide : 1 < B)]
  | cons tail rest ih =>
      intro degS prodS h
      rw [checkFactors_cons_small] at h
      cases hrest : checkFactors p D true rest with
      | none => rw [hrest] at h; simp at h
      | some rp =>
          obtain ⟨degRest, prodRest⟩ := rp
          rw [hrest] at h; dsimp only at h
          cases hpm : packMonic p tail with
          | none => rw [hpm] at h; simp at h
          | some pm =>
              obtain ⟨dm, hFull, mtail⟩ := pm
              rw [hpm] at h; dsimp only at h
              cases hbd : Nat.ble dm 0 || Nat.ble 181 (dm + degRest)
              · rw [hbd] at h; dsimp only at h
                cases hok : Nat.ble dm D && checkNoFactorPacked p (dm / 2) dm hFull mtail
                · rw [hok] at h; simp at h
                · rw [hok] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have ⟨hbd1, hbd2⟩ := Bool.or_eq_false_iff.mp hbd
                  have hdm_pos : 1 ≤ dm := nat_le_of_ble_false hbd1
                  have hdeg_le : dm + degRest ≤ 180 := by have := nat_le_of_ble_false hbd2; omega
                  have hck_true : checkNoFactorPacked p (dm / 2) dm hFull mtail = true := (Bool.and_eq_true_iff.mp hok).2
                  -- Unpack packMonic
                  unfold packMonic at hpm
                  cases hpt : packTailGo p 1 tail 0 with
                  | none => rw [hpt] at hpm; simp at hpm
                  | some mt =>
                      rw [hpt] at hpm; dsimp only at hpm
                      simp only [Option.some.injEq, Prod.mk.injEq] at hpm
                      obtain ⟨rfl, rfl, rfl⟩ := hpm
                      have hmt_lanes := packTailGo_lanes (by omega) hpB tail mt hpt
                      have hfull_eq : mt + powB tail.length = mt + B ^ tail.length := by rw [powB_eq]
                      have hfull_lanes : lanesLe (p - 1) (tail.length + 1) (mt + powB tail.length) := by
                        rw [hfull_eq]; exact add_powB_lanes (by omega) hmt_lanes
                      have hfull_poly : toPoly p (tail.length + 1) (mt + powB tail.length) =
                          X ^ tail.length + toPoly p tail.length mt := by
                        rw [hfull_eq]; exact add_powB_toPoly (by omega) (by omega) hmt_lanes
                      have hno := checkNoFactorPacked_sound hp hp900 hmt_lanes hfull_eq hck_true
                      have hdeg_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).natDegree = tail.length :=
                        monic_natDegree_eq
                      have hirr : Irreducible (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)) :=
                        irred_of_no_factor_le (by rw [hdeg_h]; exact hdm_pos) (by rw [hdeg_h]; exact hno)
                      obtain ⟨_, hpr_lanes, hs_rest, hlen_rest, hall_rest, hprod_rest⟩ := ih degRest prodRest hrest
                      have hmc := mulClean_sound hp2 hp900 hdeg_le hfull_lanes hpr_lanes
                      refine ⟨hdeg_le, hmc.1, (X ^ tail.length + toPoly p tail.length mt) :: hs_rest,
                        ⟨by simp [hlen_rest], ?_, ?_⟩⟩
                      · intro i hi
                        cases i with
                        | zero => exact ⟨hirr, hdeg_h⟩
                        | succ i' => simpa using hall_rest i' (by simp at hi; omega)
                      · rw [hmc.2, hfull_poly, hprod_rest, List.prod_cons]
              · rw [hbd] at h; simp at h

private lemma checkFactors_big_sound {p D : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) :
    ∀ ts degB prodB, checkFactors p D false ts = some (degB, prodB) →
    degB ≤ 180 ∧ lanesLe (p - 1) (degB + 1) prodB ∧
    ∀ q : Polynomial (ZMod p), Irreducible q → q ∣ toPoly p (degB + 1) prodB → D < q.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hp2 : 2 ≤ p := hp.two_le
  intro ts
  induction ts with
  | nil =>
      intro degB prodB h
      change some (0, 1) = some (degB, prodB) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_, ?_⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt (by decide : 1 < B)]; omega,
          by rw [Nat.div_eq_of_lt (by decide : 1 < B)]; rfl⟩
      · intro q hq hqdvd
        have h1 : toPoly p 1 1 = 1 := by simp [toPoly, Nat.mod_eq_of_lt (by decide : 1 < B)]
        rw [h1] at hqdvd
        exact absurd (isUnit_of_dvd_one hqdvd) hq.not_isUnit
  | cons tail rest ih =>
      intro degB prodB h
      rw [checkFactors_cons_big] at h
      cases hrest : checkFactors p D false rest with
      | none => rw [hrest] at h; simp at h
      | some rp =>
          obtain ⟨degRest, prodRest⟩ := rp
          rw [hrest] at h; dsimp only at h
          cases hpm : packMonic p tail with
          | none => rw [hpm] at h; simp at h
          | some pm =>
              obtain ⟨dm, hFull, mtail⟩ := pm
              rw [hpm] at h; dsimp only at h
              cases hbd : Nat.ble dm 0 || Nat.ble 181 (dm + degRest)
              · rw [hbd] at h; dsimp only at h
                set dlim := match Nat.ble D (dm / 2) with | true => D | false => dm / 2
                cases hok : Nat.ble (D + 1) dm && checkNoFactorPacked p dlim dm hFull mtail
                · rw [hok] at h; simp at h
                · rw [hok] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have ⟨hok1, hck_true⟩ := Bool.and_eq_true_iff.mp hok
                  have hdm_gtD : D + 1 ≤ dm := Nat.le_of_ble_eq_true hok1
                  have ⟨_, hbd2⟩ := Bool.or_eq_false_iff.mp hbd
                  have hdeg_le : dm + degRest ≤ 180 := by have := nat_le_of_ble_false hbd2; omega
                  unfold packMonic at hpm
                  cases hpt : packTailGo p 1 tail 0 with
                  | none => rw [hpt] at hpm; simp at hpm
                  | some mt =>
                      rw [hpt] at hpm; dsimp only at hpm
                      simp only [Option.some.injEq, Prod.mk.injEq] at hpm
                      obtain ⟨rfl, rfl, rfl⟩ := hpm
                      have hmt_lanes := packTailGo_lanes (by omega) hpB tail mt hpt
                      have hfull_eq : mt + powB tail.length = mt + B ^ tail.length := by rw [powB_eq]
                      have hfull_lanes : lanesLe (p - 1) (tail.length + 1) (mt + powB tail.length) := by
                        rw [hfull_eq]; exact add_powB_lanes (by omega) hmt_lanes
                      have hfull_poly : toPoly p (tail.length + 1) (mt + powB tail.length) =
                          X ^ tail.length + toPoly p tail.length mt := by
                        rw [hfull_eq]; exact add_powB_toPoly (by omega) (by omega) hmt_lanes
                      have hno := checkNoFactorPacked_sound hp hp900 hmt_lanes hfull_eq hck_true
                      have hno_D : ∀ q : Polynomial (ZMod p), Irreducible q →
                          q ∣ (X ^ tail.length + toPoly p tail.length mt) → D < q.natDegree := by
                        intro q hq hqdvd
                        dsimp only [dlim] at hno
                        cases hle_half : Nat.ble D (tail.length / 2)
                        · rw [hle_half] at hno
                          have hdeg_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).natDegree = tail.length :=
                            monic_natDegree_eq
                          have hirr := irred_of_no_factor_le (by rw [hdeg_h]; omega) (by rw [hdeg_h]; exact hno)
                          obtain ⟨c, hc⟩ := hqdvd
                          rcases hirr.isUnit_or_isUnit hc with hqu | hcu
                          · exact absurd hqu hq.not_isUnit
                          · have hdeg_eq : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).natDegree =
                                q.natDegree := by
                              rw [hc, Polynomial.natDegree_mul hq.ne_zero hcu.ne_zero,
                                Polynomial.natDegree_eq_zero_of_isUnit hcu, add_zero]
                            omega
                        · rw [hle_half] at hno; exact hno q hq hqdvd
                      obtain ⟨_, hpr_lanes, hrest_no⟩ := ih degRest prodRest hrest
                      have hmc := mulClean_sound hp2 hp900 hdeg_le hfull_lanes hpr_lanes
                      refine ⟨hdeg_le, hmc.1, ?_⟩
                      intro q hq hqdvd
                      rw [hmc.2, hfull_poly] at hqdvd
                      rcases hq.prime.dvd_or_dvd hqdvd with h1 | h2
                      · exact hno_D q hq h1
                      · exact hrest_no q hq h2
              · rw [hbd] at h; simp at h

/-! ### Part 6: `gInt`, monic reciprocal `hInt`, `hModP`, Lucas factorization, and `hNeg2ModP2` -/

private noncomputable def gInt (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (((n.choose k ^ 2 * (2 * k).choose k : ℕ) : ℤ)) * X ^ k

private noncomputable def hInt (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (((n.choose k ^ 2 * (2 * k).choose k : ℕ) : ℤ)) * X ^ (n - k)

private lemma g_eq_map (n : ℕ) :
    OMA.S_oeis_a002893.g n = (gInt n).map (Int.castRingHom ℚ) := by
  unfold OMA.S_oeis_a002893.g gInt
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

private lemma gInt_coeff (n k : ℕ) :
    (gInt n).coeff k = if k ≤ n then ((n.choose k ^ 2 * (2 * k).choose k : ℕ) : ℤ) else 0 := by
  unfold gInt
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma gInt_natDegree (n : ℕ) : (gInt n).natDegree = n := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk; rw [gInt_coeff, if_neg (by omega)]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [gInt_coeff, if_pos le_rfl]
    have hpos : 0 < n.choose n ^ 2 * (2 * n).choose n := by
      rw [Nat.choose_self]; have := Nat.choose_pos (show n ≤ 2 * n by omega); positivity
    exact_mod_cast hpos.ne'

private lemma gInt_isPrimitive (n : ℕ) : (gInt n).IsPrimitive := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have h0 := congrArg (fun P => P.coeff 0) hq
  rw [gInt_coeff, if_pos (Nat.zero_le n)] at h0
  simp only [Nat.choose_zero_right, one_pow, one_mul, Nat.cast_one, Polynomial.coeff_C_mul] at h0
  exact isUnit_iff_exists_inv.mpr ⟨q.coeff 0, h0.symm⟩

private lemma hInt_eq_sum_asc (n : ℕ) :
    hInt n = ∑ i ∈ Finset.range (n + 1),
      C (((n.choose (n - i) ^ 2 * (2 * (n - i)).choose (n - i) : ℕ) : ℤ)) * X ^ i := by
  unfold hInt
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : n - (n - i) = i := by omega
  rw [Nat.add_sub_cancel, hsub]

private lemma hInt_coeff (n i : ℕ) :
    (hInt n).coeff i =
      if i ≤ n then ((n.choose (n - i) ^ 2 * (2 * (n - i)).choose (n - i) : ℕ) : ℤ) else 0 := by
  rw [hInt_eq_sum_asc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma hInt_natDegree (n : ℕ) : (hInt n).natDegree = n := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi; rw [hInt_coeff, if_neg (by omega)]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [hInt_coeff, if_pos le_rfl, Nat.sub_self]
    simp

private lemma hInt_monic (n : ℕ) : (hInt n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hInt_natDegree, hInt_coeff, if_pos le_rfl, Nat.sub_self]
  simp

private lemma natDegree_reverse_le_self (w : Polynomial ℤ) : w.reverse.natDegree ≤ w.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hi]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hi

private lemma gInt_reverse (n : ℕ) : (gInt n).reverse = hInt n := by
  ext i
  rw [hInt_coeff]
  by_cases hi : i ≤ n
  · rw [if_pos hi, Polynomial.coeff_reverse, gInt_natDegree, Polynomial.revAt_le hi, gInt_coeff, if_pos (by omega)]
  · rw [if_neg hi]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (gInt n).reverse.natDegree ≤ (gInt n).natDegree := natDegree_reverse_le_self _
      _ = n := gInt_natDegree n
      _ < i := by omega

private lemma irred_g_of_irred_h {n : ℕ} (hn : 1 ≤ n) (hh : Irreducible (hInt n)) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  rw [g_eq_map]
  have hmap : Int.castRingHom ℚ = algebraMap ℤ ℚ := by ext; simp
  rw [hmap]
  rw [← (gInt_isPrimitive n).irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  have hgnu : ¬ IsUnit (gInt n) := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [gInt_natDegree] at this; omega
  refine ⟨hgnu, ?_⟩
  intro u v huv
  by_contra hneither
  push Not at hneither
  obtain ⟨hnu_u, hnu_v⟩ := hneither
  have hprim := gInt_isPrimitive n
  have hdeg_pos : ∀ w : Polynomial ℤ, w ∣ gInt n → ¬ IsUnit w → 1 ≤ w.natDegree := by
    intro w hwd hwnu
    by_contra h0
    have hw0 : w.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hw0] at hwd hwnu
    exact hwnu (Polynomial.isUnit_C.mpr (hprim (w.coeff 0) hwd))
  have hu_pos : 1 ≤ u.natDegree := hdeg_pos u ⟨v, huv⟩ hnu_u
  have hv_pos : 1 ≤ v.natDegree := hdeg_pos v ⟨u, by rw [mul_comm]; exact huv⟩ hnu_v
  have hc0 : u.coeff 0 * v.coeff 0 = 1 := by
    have h0 := congrArg (fun P => P.coeff 0) huv
    rw [gInt_coeff, if_pos (Nat.zero_le n), Polynomial.mul_coeff_zero] at h0
    simpa using h0.symm
  have hu0 : u.coeff 0 ≠ 0 := fun h => by rw [h, zero_mul] at hc0; exact zero_ne_one hc0
  have hv0 : v.coeff 0 ≠ 0 := fun h => by rw [h, mul_zero] at hc0; exact zero_ne_one hc0
  have hu_ne : u ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at hu0; exact hu0 rfl
  have hv_ne : v ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at hv0; exact hv0 rfl
  have hrev_mul : hInt n = u.reverse * v.reverse := by
    rw [← gInt_reverse, huv, Polynomial.reverse_mul_of_domain]
  have hrev_deg : ∀ w : Polynomial ℤ, w.coeff 0 ≠ 0 → w.reverse.natDegree = w.natDegree := by
    intro w hw0
    apply le_antisymm (natDegree_reverse_le_self w)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    exact hw0
  rcases hh.isUnit_or_isUnit hrev_mul with hru | hrv
  · have := Polynomial.natDegree_eq_zero_of_isUnit hru; rw [hrev_deg u hu0] at this; omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hrv; rw [hrev_deg v hv0] at this; omega

private lemma central_binom_succ (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have hf1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
  have hf2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have hs1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
  have hs2 : 2 * k - k = k := by omega
  have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [hs1] at hf1
  rw [h2k, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k] at hf1
  rw [hs2] at hf2
  have hfac_ne : (k + 1) * k.factorial * k.factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by omega) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac_ne)
  have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  calc (2 * (k + 1)).choose (k + 1) * (k + 1) * ((k + 1) * k.factorial * k.factorial)
      = ((2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial)) := by ring
    _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by
        have h' : (2 * (k + 1)).choose (k + 1) = ((2 * k + 1) + 1).choose (k + 1) := by rw [h2k]
        rw [h']; exact hf1
    _ = 2 * (k + 1) * ((2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial)) := by
        rw [h2k2, hf2]
    _ = 2 * (2 * k + 1) * (2 * k).choose k * ((k + 1) * k.factorial * k.factorial) := by ring

private lemma hModPGo_succ (n p rem k ck acc : ℕ) :
    hModPGo n p (rem + 1) k ck acc =
      let acc' := acc * B + ck
      let inv := powModNat (k + 1) (p - 2) p
      let inv3 := (((inv * inv) % p) * inv) % p
      let num := ((((n - k) * (n - k)) % p) * ((2 * (2 * k + 1)) % p)) % p
      let ck' := (((ck * num) % p) * inv3) % p
      hModPGo n p rem (k + 1) ck' acc' := rfl

private lemma hModPGo_shift (n p : ℕ) :
    ∀ rem k ck acc,
    hModPGo n p rem k ck acc = acc * B ^ rem + hModPGo n p rem k ck 0 := by
  intro rem
  induction rem with
  | zero => intro k ck acc; change acc = acc * 1 + 0; ring
  | succ rem ih =>
      intro k ck acc
      rw [hModPGo_succ, hModPGo_succ]; dsimp only
      rw [ih _ _ (acc * B + ck), ih _ _ (0 * B + ck)]
      rw [pow_succ']; ring

private lemma lanesLe_add_mul_powB {M c : ℕ} (hcM : c ≤ M) (hMB : M < B) :
    ∀ n a, lanesLe M n a → lanesLe M (n + 1) (c * B ^ n + a) := by
  intro n
  induction n with
  | zero =>
      intro a ha
      have ha0 : a = 0 := ha
      subst ha0
      change (c * 1 + 0) % B ≤ M ∧ (c * 1 + 0) / B = 0
      rw [mul_one, add_zero, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      exact ⟨hcM, rfl⟩
  | succ n ih =>
      intro a ha
      obtain ⟨hmod, hdiv⟩ := ha
      have hB : c * B ^ (n + 1) + a = (c * B ^ n + a / B) * B + a % B := by
        have hda := Nat.div_add_mod a B
        rw [pow_succ]; linarith
      have hm1 : (c * B ^ (n + 1) + a) % B = a % B := by
        rw [hB, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt a B_pos)]
      have hd1 : (c * B ^ (n + 1) + a) / B = c * B ^ n + a / B := by
        rw [hB, add_comm, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt (Nat.mod_lt a B_pos), zero_add]
      exact ⟨by rw [hm1]; exact hmod, by rw [hd1]; exact ih (a / B) hdiv⟩

private lemma toPoly_add_mul_powB {p M c : ℕ} (hcM : c ≤ M) (hMB : M < B) :
    ∀ n a, lanesLe M n a →
    toPoly p (n + 1) (c * B ^ n + a) = C (c : ZMod p) * X ^ n + toPoly p n a := by
  intro n
  induction n with
  | zero =>
      intro a ha
      have ha0 : a = 0 := ha
      subst ha0
      simp [toPoly, Nat.mod_eq_of_lt (show c < B by omega)]
  | succ n ih =>
      intro a ha
      obtain ⟨_, hdiv⟩ := ha
      have hB : c * B ^ (n + 1) + a = (c * B ^ n + a / B) * B + a % B := by
        have hda := Nat.div_add_mod a B
        rw [pow_succ]; linarith
      have hm1 : (c * B ^ (n + 1) + a) % B = a % B := by
        rw [hB, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt a B_pos)]
      have hd1 : (c * B ^ (n + 1) + a) / B = c * B ^ n + a / B := by
        rw [hB, add_comm, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt (Nat.mod_lt a B_pos), zero_add]
      conv_lhs => rw [toPoly]
      rw [hm1, hd1, ih (a / B) hdiv]
      conv_rhs => rw [toPoly]
      rw [mul_add, pow_succ']; ring

private lemma hModPGo_sound {n p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hnp : n < p) :
    ∀ rem k ck, k + rem ≤ n + 1 → ck < p →
    (ck : ZMod p) = ((n.choose k ^ 2 * (2 * k).choose k : ℕ) : ZMod p) →
    lanesLe (p - 1) rem (hModPGo n p rem k ck 0) ∧
    toPoly p rem (hModPGo n p rem k ck 0) =
      ∑ j ∈ Finset.range rem,
        C (((n.choose (k + j) ^ 2 * (2 * (k + j)).choose (k + j) : ℕ) : ZMod p)) * X ^ (rem - 1 - j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  intro rem
  induction rem with
  | zero => intro k ck _ _ _; change lanesLe (p - 1) 0 0 ∧ toPoly p 0 0 = _; simp [lanesLe, toPoly]
  | succ rem ih =>
      intro k ck hkr hck_lt hck_eq
      rw [hModPGo_succ]; dsimp only
      rw [hModPGo_shift]
      generalize hinv_def : powModNat (k + 1) (p - 2) p = inv
      set inv3 := (((inv * inv) % p) * inv) % p
      set num := ((((n - k) * (n - k)) % p) * ((2 * (2 * k + 1)) % p)) % p
      set ck' := (((ck * num) % p) * inv3) % p
      have hck'_lt : ck' < p := Nat.mod_lt _ hp.pos
      have hck'_eq : rem = 0 ∨
          (ck' : ZMod p) = ((n.choose (k + 1) ^ 2 * (2 * (k + 1)).choose (k + 1) : ℕ) : ZMod p) := by
        by_cases hrem0 : rem = 0
        · exact Or.inl hrem0
        · right
          have hkn : k < n := by omega
          have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
            intro h0
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (k + 1) p).mp h0)
            omega
          have hinv : (inv : ZMod p) * ((k + 1 : ℕ) : ZMod p) = 1 := by
            rw [← hinv_def]; exact powModNat_inv hp hp900 hk1_ne
          have hch1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
            Nat.choose_succ_right_eq n k
          have hch2 := central_binom_succ k
          have hcomb : (n.choose (k + 1) ^ 2 * (2 * (k + 1)).choose (k + 1)) * (k + 1) ^ 3 =
              (n.choose k ^ 2 * (2 * k).choose k) * ((n - k) ^ 2 * (2 * (2 * k + 1))) := by
            calc (n.choose (k + 1) ^ 2 * (2 * (k + 1)).choose (k + 1)) * (k + 1) ^ 3
                = (n.choose (k + 1) * (k + 1)) ^ 2 * ((2 * (k + 1)).choose (k + 1) * (k + 1)) := by ring
              _ = (n.choose k * (n - k)) ^ 2 * (2 * (2 * k + 1) * (2 * k).choose k) := by rw [hch1, hch2]
              _ = (n.choose k ^ 2 * (2 * k).choose k) * ((n - k) ^ 2 * (2 * (2 * k + 1))) := by ring
          have hcombZ : ((n.choose (k + 1) ^ 2 * (2 * (k + 1)).choose (k + 1) : ℕ) : ZMod p) *
              ((k + 1 : ℕ) : ZMod p) ^ 3 =
              ((n.choose k ^ 2 * (2 * k).choose k : ℕ) : ZMod p) *
                (((n - k : ℕ) : ZMod p) ^ 2 * ((2 * (2 * k + 1) : ℕ) : ZMod p)) := by
            have h := congrArg (Nat.cast (R := ZMod p)) hcomb
            simpa [Nat.cast_mul, Nat.cast_pow] using h
          have hringZ1 : ∀ (a b c d : ZMod p), a * (b * b * c) * (d * d * d) = a * (b ^ 2 * c) * d ^ 3 :=
            fun _ _ _ _ => by ring
          have hringZ2 : ∀ (a b c : ZMod p), a * b ^ 3 * c ^ 3 = a * (c * b) ^ 3 :=
            fun _ _ _ => by ring
          have hck'_cast : (ck' : ZMod p) =
              (ck : ZMod p) * (((n - k : ℕ) : ZMod p) ^ 2 * ((2 * (2 * k + 1) : ℕ) : ZMod p)) *
              ((inv : ZMod p) ^ 3) := by
            simp only [ck', num, inv3, ZMod.natCast_mod, Nat.cast_mul]
            exact hringZ1 _ _ _ _
          rw [hck'_cast, hck_eq, ← hcombZ]
          calc ((n.choose (k + 1) ^ 2 * (2 * (k + 1)).choose (k + 1) : ℕ) : ZMod p) *
                ((k + 1 : ℕ) : ZMod p) ^ 3 * (inv : ZMod p) ^ 3
              = ((n.choose (k + 1) ^ 2 * (2 * (k + 1)).choose (k + 1) : ℕ) : ZMod p) *
                ((inv : ZMod p) * ((k + 1 : ℕ) : ZMod p)) ^ 3 := hringZ2 _ _ _
            _ = ((n.choose (k + 1) ^ 2 * (2 * (k + 1)).choose (k + 1) : ℕ) : ZMod p) := by
                rw [hinv, one_pow, mul_one]
      have htail : lanesLe (p - 1) rem (hModPGo n p rem (k + 1) ck' 0) ∧
          toPoly p rem (hModPGo n p rem (k + 1) ck' 0) =
            ∑ j ∈ Finset.range rem,
              C (((n.choose (k + 1 + j) ^ 2 * (2 * (k + 1 + j)).choose (k + 1 + j) : ℕ) : ZMod p)) * X ^ (rem - 1 - j) := by
        rcases hck'_eq with rfl | heq
        · change lanesLe (p - 1) 0 0 ∧ toPoly p 0 0 = _; simp [lanesLe, toPoly]
        · exact ih (k + 1) ck' (by omega) hck'_lt heq
      have h0 : (0 * B + ck) * B ^ rem = ck * B ^ rem := by ring
      rw [h0]
      refine ⟨lanesLe_add_mul_powB (by omega : ck ≤ p - 1) (by omega) rem _ htail.1, ?_⟩
      rw [toPoly_add_mul_powB (by omega : ck ≤ p - 1) (by omega) rem _ htail.1, htail.2, hck_eq]
      rw [Finset.sum_range_succ', add_comm]
      simp only [add_zero, Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hidx1 : k + (j + 1) = k + 1 + j := by omega
      have hidx2 : rem - (j + 1) = rem - 1 - j := by omega
      rw [hidx1, hidx2]

private lemma hModP_eq_map {n p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hnp : n < p) :
    lanesLe (p - 1) (n + 1) (hModP n p) ∧
    toPoly p (n + 1) (hModP n p) = (hInt n).map (Int.castRingHom (ZMod p)) ∧
    hModP n p = hModP n p % B ^ n + B ^ n := by
  have h1 := hModPGo_sound (n := n) hp hp900 hnp (n + 1) 0 1 (by omega) hp.one_lt (by simp)
  have hmap : toPoly p (n + 1) (hModP n p) = (hInt n).map (Int.castRingHom (ZMod p)) := by
    rw [hModP, h1.2]
    unfold hInt
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    have hs : n + 1 - 1 - j = n - j := by omega
    rw [hs]; simp
  have htop : hModP n p / B ^ n = 1 := by
    unfold hModP
    have : Fact p.Prime := ⟨hp⟩
    have hsp := lanesLe_split_top h1.1
    have hcf := congrArg (fun P => P.coeff n) hmap
    unfold hModP at hcf
    rw [toPoly_split_top h1.1] at hcf
    simp only [Polynomial.coeff_add, toPoly_coeff_of_ge p n _ n le_rfl, zero_add,
      Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_map,
      hInt_coeff, if_pos le_rfl, Nat.sub_self, Nat.choose_zero_right, one_pow, mul_one,
      Nat.cast_one, map_one] at hcf
    have hlt_p : hModPGo n p (n + 1) 0 1 0 / B ^ n < p := by have hle := hsp.2; omega
    have hval := congrArg ZMod.val hcf
    rw [ZMod.val_natCast_of_lt hlt_p, ZMod.val_one] at hval
    exact hval
  have hfull : hModP n p = hModP n p % B ^ n + B ^ n := by
    have hdm := Nat.div_add_mod (hModP n p) (B ^ n)
    rw [htop, mul_one, add_comm] at hdm
    exact hdm.symm
  exact ⟨h1.1, hmap, hfull⟩

/-! ### Part 6b: Lucas factorization `hInt (p + r) ≡ (X + 2)^p * hInt r (mod p)` -/

private lemma lucas_choose_modEq {p a b : ℕ} (hp : p.Prime) :
    a.choose b ≡ (a % p).choose (b % p) * (a / p).choose (b / p) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private lemma hInt_lucas_mod_p {p r : ℕ} (hp : p.Prime) (h2r : 2 * r < p) :
    (hInt (p + r)).map (Int.castRingHom (ZMod p)) =
      (X + C (2 : ZMod p)) ^ p * (hInt r).map (Int.castRingHom (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hxp2 : (X + C (2 : ZMod p)) ^ p = X ^ p + C (2 : ZMod p) := by
    rw [add_pow_char, ← map_pow, ZMod.pow_card]
  rw [hxp2]
  unfold hInt
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X]
  simp only [eq_intCast, Int.cast_natCast]
  rw [add_mul, Finset.mul_sum, Finset.mul_sum]
  -- Split range (p + r + 1) into [0, r+1), [r+1, p), [p, p+r+1)!
  have hsplit1 : Finset.range (p + r + 1) = Finset.range p ∪ Finset.Ico p (p + r + 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range p) (Finset.Ico p (p + r + 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    have := Finset.mem_range.mp hk1; have := (Finset.mem_Ico.mp hk2).1; omega
  have hsplit2 : Finset.range p = Finset.range (r + 1) ∪ Finset.Ico (r + 1) p := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj2 : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) p) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    have := Finset.mem_range.mp hk1; have := (Finset.mem_Ico.mp hk2).1; omega
  rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
  have hmid_zero : ∑ k ∈ Finset.Ico (r + 1) p,
      C ((((p + r).choose k ^ 2 * (2 * k).choose k : ℕ) : ZMod p)) * X ^ (p + r - k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hklo := (Finset.mem_Ico.mp hk).1
    have hkhi := (Finset.mem_Ico.mp hk).2
    have hluc := lucas_choose_modEq (p := p) (a := p + r) (b := k) hp
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r < p), Nat.mod_eq_of_lt hkhi,
      Nat.choose_eq_zero_of_lt (by omega : r < k), zero_mul] at hluc
    have hdvd : p ∣ (p + r).choose k := Nat.modEq_zero_iff_dvd.mp hluc
    have hz : (((p + r).choose k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    simp [hz]
  rw [hmid_zero, add_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hluc := lucas_choose_modEq (p := p) (a := p + r) (b := k) hp
    have hdiv1 : (p + r) / p = 1 := by
      rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt (by omega : r < p)]
    have hdiv2 : k / p = 0 := Nat.div_eq_of_lt (by omega : k < p)
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r < p), Nat.mod_eq_of_lt (by omega : k < p),
      hdiv1, hdiv2, Nat.choose_zero_right, mul_one] at hluc
    have hch : (((p + r).choose k : ℕ) : ZMod p) = ((r.choose k : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc
    have hexp : p + r - k = p + (r - k) := by omega
    rw [hexp, pow_add]
    simp only [Nat.cast_mul, Nat.cast_pow, hch]
    ring
  · have hbij : ∑ k ∈ Finset.Ico p (p + r + 1),
        C ((((p + r).choose k ^ 2 * (2 * k).choose k : ℕ) : ZMod p)) * X ^ (p + r - k) =
      ∑ j ∈ Finset.range (r + 1),
        C ((((p + r).choose (p + j) ^ 2 * (2 * (p + j)).choose (p + j) : ℕ) : ZMod p)) * X ^ (r - j) := by
      refine Finset.sum_bij (fun k _ => k - p) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Ico] at hk1 hk2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨p + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Ico] at hk
        have hk1 : p + (k - p) = k := by omega
        have hk2 : p + r - k = r - (k - p) := by omega
        rw [hk1, hk2]
    rw [hbij]
    apply Finset.sum_congr rfl
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hluc1 := lucas_choose_modEq (p := p) (a := p + r) (b := p + j) hp
    have hd1 : (p + r) / p = 1 := by rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt (by omega : r < p)]
    have hd2 : (p + j) / p = 1 := by rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt (by omega : j < p)]
    rw [Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r < p),
      Nat.mod_eq_of_lt (by omega : j < p), hd1, hd2, Nat.choose_self, mul_one] at hluc1
    have hch1 : (((p + r).choose (p + j) : ℕ) : ZMod p) = ((r.choose j : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc1
    have hluc2 := lucas_choose_modEq (p := p) (a := 2 * (p + j)) (b := p + j) hp
    have hm2a : 2 * (p + j) % p = 2 * j := by
      have : 2 * (p + j) = 2 * j + 2 * p := by ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 * j < p)]
    have hd2a : 2 * (p + j) / p = 2 := by
      have : 2 * (p + j) = 2 * j + 2 * p := by ring
      rw [this, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega : 2 * j < p), zero_add]
    rw [hm2a, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j < p), hd2a, hd2] at hluc2
    have h2c1 : (2 : ℕ).choose 1 = 2 := by decide
    rw [h2c1] at hluc2
    have hch2 : (((2 * (p + j)).choose (p + j) : ℕ) : ZMod p) = 2 * (((2 * j).choose j : ℕ) : ZMod p) := by
      have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc2
      simpa [Nat.cast_mul, mul_comm] using h
    simp only [Nat.cast_mul, Nat.cast_pow, hch1, hch2, map_mul, map_ofNat]
    ring

/-! ### Part 6c: Babbage `(2p).choose p ≡ 2 [MOD p^2]` and `hNeg2ModP2` soundness -/

private lemma choose_two_mul_prime_mod_sq {p : ℕ} (hp : p.Prime) :
    (((2 * p).choose p : ℕ) : ZMod (p * p)) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  have hsum : ∀ i ∈ Finset.range (p + 1),
      ((p.choose i : ℕ) : ZMod (p * p)) * ((p.choose (p - i) : ℕ) : ZMod (p * p)) =
      if i = 0 ∨ i = p then 1 else 0 := by
    intro i hi
    have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h0 : i = 0
    · subst h0; simp
    by_cases hp_eq : i = p
    · subst hp_eq; simp
    rw [if_neg (by tauto)]
    have hd1 : p ∣ p.choose i := hp.dvd_choose_self h0 (by omega)
    have hd2 : p ∣ p.choose (p - i) := hp.dvd_choose_self (by omega) (by omega)
    have hsq : p * p ∣ p.choose i * p.choose (p - i) := Nat.mul_dvd_mul hd1 hd2
    have hz : ((p.choose i * p.choose (p - i) : ℕ) : ZMod (p * p)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (p * p)).mpr hsq
    simpa [Nat.cast_mul] using hz
  have hvand : (2 * p).choose p = ∑ i ∈ Finset.range (p + 1), p.choose i * p.choose (p - i) := by
    rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hvand, Nat.cast_sum]
  have hcast : ∑ i ∈ Finset.range (p + 1), ((p.choose i * p.choose (p - i) : ℕ) : ZMod (p * p)) =
      ∑ i ∈ Finset.range (p + 1), (if i = 0 ∨ i = p then (1 : ZMod (p * p)) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi; simpa [Nat.cast_mul] using hsum i hi
  rw [hcast]
  have hfilter : (Finset.range (p + 1)).filter (fun i => i = 0 ∨ i = p) = {0, p} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.sum_filter, hfilter, Finset.sum_pair hp.ne_zero.symm]
  norm_num

private lemma invModP2_mul {x p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hnd : ¬ p ∣ x) :
    ((invModP2 x p : ℕ) : ZMod (p * p)) * (x : ZMod (p * p)) = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have htot : Nat.totient (p * p) = p * (p - 1) := by
    rw [← sq, Nat.totient_prime_pow hp (by omega : 0 < 2)]; simp [pow_one]
  have htot_pos : 1 ≤ p * (p - 1) := Nat.mul_pos hp.pos (by omega)
  have hlt20 : p * (p - 1) - 1 < 2 ^ 20 := by
    have h1 : p * (p - 1) ≤ 900 * 899 := Nat.mul_le_mul hp900 (by omega)
    omega
  have hne0 : p * p ≠ 0 := by positivity
  have : NeZero (p * p) := ⟨hne0⟩
  unfold invModP2
  have hcast := powModNatGo_cast (p * p) 20 (x % (p * p)) (p * (p - 1) - 1) (1 % (p * p)) hlt20
  simp only [ZMod.natCast_mod, Nat.cast_one, one_mul] at hcast
  rw [hcast, ← pow_succ, Nat.sub_add_cancel htot_pos, ← htot]
  have hcop : Nat.Coprime x (p * p) := (hp.coprime_iff_not_dvd.mpr hnd).symm.mul_right (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hunit : IsUnit (x : ZMod (p * p)) := (ZMod.isUnit_iff_coprime x (p * p)).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  rw [← hu]
  have heul := ZMod.pow_totient u
  rw [← Units.val_pow_eq_pow_val, heul, Units.val_one]

private lemma chooseModP2Go_sound {n p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) :
    ∀ (rem j c : ℕ), j + rem < p → j + rem ≤ n →
    (c : ZMod (p * p)) = ((n.choose j : ℕ) : ZMod (p * p)) →
    ((chooseModP2Go n p (p * p) rem j c : ℕ) : ZMod (p * p)) =
      ((n.choose (j + rem) : ℕ) : ZMod (p * p)) := by
  intro rem
  induction rem with
  | zero => intro j c _ _ hc; change (c : ZMod (p * p)) = _; simpa using hc
  | succ rem ih =>
      intro j c hjr hjn hc
      change ((chooseModP2Go n p (p * p) rem (j + 1) _ : ℕ) : ZMod (p * p)) = _
      have hnd : ¬ p ∣ (j + 1) := by
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      have hinv := invModP2_mul hp hp900 hnd
      have hch : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) := Nat.choose_succ_right_eq n j
      have hchZ : ((n.choose (j + 1) : ℕ) : ZMod (p * p)) * ((j + 1 : ℕ) : ZMod (p * p)) =
          ((n.choose j : ℕ) : ZMod (p * p)) * ((n - j : ℕ) : ZMod (p * p)) := by
        have h := congrArg (Nat.cast (R := ZMod (p * p))) hch
        simpa [Nat.cast_mul] using h
      have hc' : (((((c * ((n - j) % (p * p))) % (p * p)) * invModP2 (j + 1) p) % (p * p) : ℕ) : ZMod (p * p)) =
          ((n.choose (j + 1) : ℕ) : ZMod (p * p)) := by
        simp only [ZMod.natCast_mod, Nat.cast_mul]
        rw [hc, ← hchZ, mul_assoc, mul_comm ((j + 1 : ℕ) : ZMod (p * p)), hinv, mul_one]
      have hres := ih (j + 1) _ (by omega) (by omega) hc'
      have hidx : j + 1 + rem = j + (rem + 1) := by omega
      rwa [hidx] at hres

private lemma pow_neg_two_mod_sq {p e : ℕ} (hp : p.Prime) (he : e < 2 ^ 11) :
    ((powModNatGo (p * p) 11 (p * p - 2) e (1 % (p * p)) : ℕ) : ZMod (p * p)) =
      (-2 : ZMod (p * p)) ^ e := by
  have hp2 : 4 ≤ p * p := by have := hp.two_le; nlinarith
  have h1 := powModNatGo_cast (p * p) 11 (p * p - 2) e (1 % (p * p)) he
  simp only [ZMod.natCast_mod, Nat.cast_one, one_mul] at h1
  rw [h1]
  have hneg : ((p * p - 2 : ℕ) : ZMod (p * p)) = (-2 : ZMod (p * p)) := by
    have hadd : ((p * p - 2 : ℕ) : ZMod (p * p)) + 2 = 0 := by
      have : p * p - 2 + 2 = p * p := by omega
      have h0 : ((p * p - 2 + 2 : ℕ) : ZMod (p * p)) = 0 := by rw [this]; exact ZMod.natCast_self _
      simpa using h0
    linear_combination hadd
  rw [hneg]

private lemma hNeg2LowGo_succ (n p p2 rem j c1 c2 acc : ℕ) :
    hNeg2LowGo n p p2 (rem + 1) j c1 c2 acc =
      let pw := powModNatGo p2 11 (p2 - 2) (n - j) (1 % p2)
      let term := (((((c1 * c1) % p2) * c2) % p2) * pw) % p2
      let acc' := (acc + term) % p2
      let inv := invModP2 (j + 1) p
      let c1' := (((c1 * ((n - j) % p2)) % p2) * inv) % p2
      let c2' := (((c2 * ((2 * (2 * j + 1)) % p2)) % p2) * inv) % p2
      hNeg2LowGo n p p2 rem (j + 1) c1' c2' acc' := rfl

private lemma hNeg2LowGo_sound {n p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hn500 : n < 2 ^ 11) :
    ∀ (rem j c1 c2 acc : ℕ), j + rem ≤ p → j + rem ≤ n + 1 →
    (c1 : ZMod (p * p)) = ((n.choose j : ℕ) : ZMod (p * p)) →
    (c2 : ZMod (p * p)) = (((2 * j).choose j : ℕ) : ZMod (p * p)) →
    ((hNeg2LowGo n p (p * p) rem j c1 c2 acc : ℕ) : ZMod (p * p)) =
      (acc : ZMod (p * p)) +
      ∑ i ∈ Finset.range rem,
        ((n.choose (j + i) ^ 2 * (2 * (j + i)).choose (j + i) : ℕ) : ZMod (p * p)) *
        (-2 : ZMod (p * p)) ^ (n - (j + i)) := by
  intro rem
  induction rem with
  | zero => intro j c1 c2 acc _ _ _ _; change (acc : ZMod (p * p)) = _; simp
  | succ rem ih =>
      intro j c1 c2 acc hjr hjn hc1 hc2
      rw [hNeg2LowGo_succ]; dsimp only
      generalize hpw_def : powModNatGo (p * p) 11 (p * p - 2) (n - j) (1 % (p * p)) = pw
      generalize hinv_def : invModP2 (j + 1) p = inv
      set term := (((((c1 * c1) % (p * p)) * c2) % (p * p)) * pw) % (p * p)
      set acc' := (acc + term) % (p * p)
      set c1' := (((c1 * ((n - j) % (p * p))) % (p * p)) * inv) % (p * p)
      set c2' := (((c2 * ((2 * (2 * j + 1)) % (p * p))) % (p * p)) * inv) % (p * p)
      have hpw : (pw : ZMod (p * p)) = (-2 : ZMod (p * p)) ^ (n - j) := by
        rw [← hpw_def]; exact pow_neg_two_mod_sq hp (by omega)
      have hterm : (term : ZMod (p * p)) =
          ((n.choose j ^ 2 * (2 * j).choose j : ℕ) : ZMod (p * p)) * (-2 : ZMod (p * p)) ^ (n - j) := by
        simp only [term, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, hc1, hc2, hpw]
        ring
      have htail : ((hNeg2LowGo n p (p * p) rem (j + 1) c1' c2' acc' : ℕ) : ZMod (p * p)) =
          (acc' : ZMod (p * p)) +
          ∑ i ∈ Finset.range rem,
            ((n.choose (j + 1 + i) ^ 2 * (2 * (j + 1 + i)).choose (j + 1 + i) : ℕ) : ZMod (p * p)) *
            (-2 : ZMod (p * p)) ^ (n - (j + 1 + i)) := by
        by_cases hrem0 : rem = 0
        · subst hrem0; change (acc' : ZMod (p * p)) = _; simp
        · have hnd : ¬ p ∣ (j + 1) := by intro hd; have := Nat.le_of_dvd (by omega) hd; omega
          have hinv : (inv : ZMod (p * p)) * ((j + 1 : ℕ) : ZMod (p * p)) = 1 := by
            rw [← hinv_def]; exact invModP2_mul hp hp900 hnd
          have hc1' : (c1' : ZMod (p * p)) = ((n.choose (j + 1) : ℕ) : ZMod (p * p)) := by
            have hch : ((n.choose (j + 1) : ℕ) : ZMod (p * p)) * ((j + 1 : ℕ) : ZMod (p * p)) =
                ((n.choose j : ℕ) : ZMod (p * p)) * ((n - j : ℕ) : ZMod (p * p)) := by
              have h := congrArg (Nat.cast (R := ZMod (p * p))) (Nat.choose_succ_right_eq n j)
              simpa [Nat.cast_mul] using h
            simp only [c1', ZMod.natCast_mod, Nat.cast_mul]
            rw [hc1, ← hch, mul_assoc, mul_comm ((j + 1 : ℕ) : ZMod (p * p)), hinv, mul_one]
          have hc2' : (c2' : ZMod (p * p)) = (((2 * (j + 1)).choose (j + 1) : ℕ) : ZMod (p * p)) := by
            have hch : (((2 * (j + 1)).choose (j + 1) : ℕ) : ZMod (p * p)) * ((j + 1 : ℕ) : ZMod (p * p)) =
                (2 : ZMod (p * p)) * ((2 * j + 1 : ℕ) : ZMod (p * p)) * (((2 * j).choose j : ℕ) : ZMod (p * p)) := by
              have h := congrArg (Nat.cast (R := ZMod (p * p))) (central_binom_succ j)
              simpa [Nat.cast_mul] using h
            simp only [c2', ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
            have hring : ∀ (a b d : ZMod (p * p)), a * (2 * b) * d = (2 * b * a) * d := fun _ _ _ => by ring
            rw [hc2, hring, ← hch, mul_assoc, mul_comm ((j + 1 : ℕ) : ZMod (p * p)), hinv, mul_one]
          exact ih (j + 1) c1' c2' acc' (by omega) (by omega) hc1' hc2'
      rw [htail]
      have hacc' : (acc' : ZMod (p * p)) = (acc : ZMod (p * p)) + (term : ZMod (p * p)) := by
        simp only [acc', ZMod.natCast_mod, Nat.cast_add]
      rw [hacc', hterm, Finset.sum_range_succ']
      simp only [add_zero]
      have hcongr : ∑ i ∈ Finset.range rem,
          ((n.choose (j + 1 + i) ^ 2 * (2 * (j + 1 + i)).choose (j + 1 + i) : ℕ) : ZMod (p * p)) *
            (-2 : ZMod (p * p)) ^ (n - (j + 1 + i)) =
          ∑ i ∈ Finset.range rem,
          ((n.choose (j + (i + 1)) ^ 2 * (2 * (j + (i + 1))).choose (j + (i + 1)) : ℕ) : ZMod (p * p)) *
            (-2 : ZMod (p * p)) ^ (n - (j + (i + 1))) := by
        apply Finset.sum_congr rfl
        intro i _
        have hidx : j + 1 + i = j + (i + 1) := by omega
        rw [hidx]
      rw [hcongr]; ring

private lemma hNeg2HighGo_succ (n p r p2 rem j d1 d2 acc : ℕ) :
    hNeg2HighGo n p r p2 (rem + 1) j d1 d2 acc =
      let pw := powModNatGo p2 11 (p2 - 2) (r - j) (1 % p2)
      let term := (((((d1 * d1) % p2) * d2) % p2) * pw) % p2
      let acc' := (acc + term) % p2
      let inv := invModP2 (p + j + 1) p
      let d1' := (((d1 * ((r - j) % p2)) % p2) * inv) % p2
      let d2' := (((d2 * ((2 * (2 * (p + j) + 1)) % p2)) % p2) * inv) % p2
      hNeg2HighGo n p r p2 rem (j + 1) d1' d2' acc' := rfl

private lemma hNeg2HighGo_sound {n p r : ℕ} (hp : p.Prime) (hp900 : p ≤ 900)
    (hn : n = p + r) (hrp : r < p) (hr500 : r < 2 ^ 11) :
    ∀ (rem j d1 d2 acc : ℕ), j + rem ≤ r + 1 →
    (d1 : ZMod (p * p)) = ((n.choose (p + j) : ℕ) : ZMod (p * p)) →
    (d2 : ZMod (p * p)) = (((2 * (p + j)).choose (p + j) : ℕ) : ZMod (p * p)) →
    ((hNeg2HighGo n p r (p * p) rem j d1 d2 acc : ℕ) : ZMod (p * p)) =
      (acc : ZMod (p * p)) +
      ∑ i ∈ Finset.range rem,
        ((n.choose (p + (j + i)) ^ 2 * (2 * (p + (j + i))).choose (p + (j + i)) : ℕ) : ZMod (p * p)) *
        (-2 : ZMod (p * p)) ^ (r - (j + i)) := by
  intro rem
  induction rem with
  | zero => intro j d1 d2 acc _ _ _; change (acc : ZMod (p * p)) = _; simp
  | succ rem ih =>
      intro j d1 d2 acc hjr hd1 hd2
      rw [hNeg2HighGo_succ]; dsimp only
      generalize hpw_def : powModNatGo (p * p) 11 (p * p - 2) (r - j) (1 % (p * p)) = pw
      generalize hinv_def : invModP2 (p + j + 1) p = inv
      set term := (((((d1 * d1) % (p * p)) * d2) % (p * p)) * pw) % (p * p)
      set acc' := (acc + term) % (p * p)
      set d1' := (((d1 * ((r - j) % (p * p))) % (p * p)) * inv) % (p * p)
      set d2' := (((d2 * ((2 * (2 * (p + j) + 1)) % (p * p))) % (p * p)) * inv) % (p * p)
      have hpw : (pw : ZMod (p * p)) = (-2 : ZMod (p * p)) ^ (r - j) := by
        rw [← hpw_def]; exact pow_neg_two_mod_sq hp (by omega)
      have hterm : (term : ZMod (p * p)) =
          ((n.choose (p + j) ^ 2 * (2 * (p + j)).choose (p + j) : ℕ) : ZMod (p * p)) *
          (-2 : ZMod (p * p)) ^ (r - j) := by
        simp only [term, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, hd1, hd2, hpw]
        ring
      have htail : ((hNeg2HighGo n p r (p * p) rem (j + 1) d1' d2' acc' : ℕ) : ZMod (p * p)) =
          (acc' : ZMod (p * p)) +
          ∑ i ∈ Finset.range rem,
            ((n.choose (p + (j + 1 + i)) ^ 2 * (2 * (p + (j + 1 + i))).choose (p + (j + 1 + i)) : ℕ) : ZMod (p * p)) *
            (-2 : ZMod (p * p)) ^ (r - (j + 1 + i)) := by
        by_cases hrem0 : rem = 0
        · subst hrem0; change (acc' : ZMod (p * p)) = _; simp
        · have hnd : ¬ p ∣ (p + j + 1) := by
            intro hd
            have hd' : p ∣ (j + 1) := (Nat.dvd_add_right (dvd_refl p)).mp (by rwa [add_assoc] at hd)
            have := Nat.le_of_dvd (by omega) hd'; omega
          have hinv : (inv : ZMod (p * p)) * ((p + j + 1 : ℕ) : ZMod (p * p)) = 1 := by
            rw [← hinv_def]; exact invModP2_mul hp hp900 hnd
          have hd1' : (d1' : ZMod (p * p)) = ((n.choose (p + (j + 1)) : ℕ) : ZMod (p * p)) := by
            have hsub : n - (p + j) = r - j := by omega
            have hadd : p + j + 1 = p + (j + 1) := by omega
            have hch : ((n.choose (p + (j + 1)) : ℕ) : ZMod (p * p)) * ((p + j + 1 : ℕ) : ZMod (p * p)) =
                ((n.choose (p + j) : ℕ) : ZMod (p * p)) * ((r - j : ℕ) : ZMod (p * p)) := by
              rw [← hadd, ← hsub]
              have h := congrArg (Nat.cast (R := ZMod (p * p))) (Nat.choose_succ_right_eq n (p + j))
              simpa [Nat.cast_mul] using h
            simp only [d1', ZMod.natCast_mod, Nat.cast_mul]
            rw [hd1, ← hch, mul_assoc, mul_comm ((p + j + 1 : ℕ) : ZMod (p * p)), hinv, mul_one]
          have hd2' : (d2' : ZMod (p * p)) = (((2 * (p + (j + 1))).choose (p + (j + 1)) : ℕ) : ZMod (p * p)) := by
            have hadd : p + j + 1 = p + (j + 1) := by omega
            have hch : (((2 * (p + (j + 1))).choose (p + (j + 1)) : ℕ) : ZMod (p * p)) * ((p + j + 1 : ℕ) : ZMod (p * p)) =
                (2 : ZMod (p * p)) * ((2 * (p + j) + 1 : ℕ) : ZMod (p * p)) * (((2 * (p + j)).choose (p + j) : ℕ) : ZMod (p * p)) := by
              rw [← hadd]
              have h := congrArg (Nat.cast (R := ZMod (p * p))) (central_binom_succ (p + j))
              simpa [Nat.cast_mul] using h
            simp only [d2', ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
            have hring : ∀ (a b d : ZMod (p * p)), a * (2 * b) * d = (2 * b * a) * d := fun _ _ _ => by ring
            rw [hd2, hring, ← hch, mul_assoc, mul_comm ((p + j + 1 : ℕ) : ZMod (p * p)), hinv, mul_one]
          exact ih (j + 1) d1' d2' acc' (by omega) hd1' hd2'
      rw [htail]
      have hacc' : (acc' : ZMod (p * p)) = (acc : ZMod (p * p)) + (term : ZMod (p * p)) := by
        simp only [acc', ZMod.natCast_mod, Nat.cast_add]
      rw [hacc', hterm, Finset.sum_range_succ']
      simp only [add_zero]
      have hcongr : ∑ i ∈ Finset.range rem,
          ((n.choose (p + (j + 1 + i)) ^ 2 * (2 * (p + (j + 1 + i))).choose (p + (j + 1 + i)) : ℕ) : ZMod (p * p)) *
            (-2 : ZMod (p * p)) ^ (r - (j + 1 + i)) =
          ∑ i ∈ Finset.range rem,
          ((n.choose (p + (j + (i + 1))) ^ 2 * (2 * (p + (j + (i + 1)))).choose (p + (j + (i + 1))) : ℕ) : ZMod (p * p)) *
            (-2 : ZMod (p * p)) ^ (r - (j + (i + 1))) := by
        apply Finset.sum_congr rfl
        intro i _
        have hidx : j + 1 + i = j + (i + 1) := by omega
        rw [hidx]
      rw [hcongr]; ring

private lemma hNeg2ModP2_sound {n p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900)
    (hlo : p < n) (h2r : 2 * (n - p) < p) (hne : hNeg2ModP2 n p ≠ 0) :
    ¬ (p : ℤ) ^ 2 ∣ (hInt n).eval (-2) := by
  set r := n - p
  have hn_eq : n = p + r := by omega
  have hrp : r < p := by omega
  have hn500 : n < 2 ^ 11 := by omega
  have h1 := hNeg2LowGo_sound (n := n) hp hp900 hn500 (r + 1) 0 1 1 0 (by omega) (by omega) (by simp) (by simp)
  have hd10 : ((chooseModP2Go n p (p * p) r 0 1 : ℕ) : ZMod (p * p)) = ((n.choose p : ℕ) : ZMod (p * p)) := by
    have hc := chooseModP2Go_sound (n := n) hp hp900 r 0 1 (by omega) (by omega) (by simp)
    rw [zero_add] at hc
    have hsym : n.choose r = n.choose p := by rw [← Nat.choose_symm (by omega : r ≤ n)]; congr 1; omega
    rwa [hsym] at hc
  have hd20 : ((2 % (p * p) : ℕ) : ZMod (p * p)) = (((2 * (p + 0)).choose (p + 0) : ℕ) : ZMod (p * p)) := by
    simp only [ZMod.natCast_mod, add_zero, Nat.cast_ofNat]
    exact (choose_two_mul_prime_mod_sq hp).symm
  have h2 := hNeg2HighGo_sound (n := n) (r := r) hp hp900 hn_eq hrp (by omega) (r + 1) 0 _ (2 % (p * p)) 0 (by omega) (by simpa using hd10) hd20
  have heval_cast : (((hInt n).eval (-2) : ℤ) : ZMod (p * p)) = ((hNeg2ModP2 n p : ℕ) : ZMod (p * p)) := by
    unfold hNeg2ModP2
    simp only [ZMod.natCast_mod, Nat.cast_add]
    change (((hInt n).eval (-2) : ℤ) : ZMod (p * p)) =
      ((hNeg2LowGo n p (p * p) (r + 1) 0 1 1 0 : ℕ) : ZMod (p * p)) +
      ((hNeg2HighGo n p r (p * p) (r + 1) 0 (chooseModP2Go n p (p * p) r 0 1) (2 % (p * p)) 0 : ℕ) : ZMod (p * p))
    rw [h1, h2]
    simp only [Nat.cast_zero, zero_add]
    unfold hInt
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_ofNat]
    have hsplit1 : Finset.range (n + 1) = Finset.range p ∪ Finset.Ico p (n + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range p) (Finset.Ico p (n + 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have := Finset.mem_range.mp hk1; have := (Finset.mem_Ico.mp hk2).1; omega
    have hsplit2 : Finset.range p = Finset.range (r + 1) ∪ Finset.Ico (r + 1) p := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj2 : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) p) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have := Finset.mem_range.mp hk1; have := (Finset.mem_Ico.mp hk2).1; omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
    have hmid_zero : ∑ k ∈ Finset.Ico (r + 1) p,
        ((n.choose k ^ 2 * (2 * k).choose k : ℕ) : ZMod (p * p)) * (-2 : ZMod (p * p)) ^ (n - k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hklo := (Finset.mem_Ico.mp hk).1
      have hkhi := (Finset.mem_Ico.mp hk).2
      have hluc := lucas_choose_modEq (p := p) (a := p + r) (b := k) hp
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r < p), Nat.mod_eq_of_lt hkhi,
        Nat.choose_eq_zero_of_lt (by omega : r < k), zero_mul] at hluc
      have hdvd : p ∣ n.choose k := by rw [hn_eq]; exact Nat.modEq_zero_iff_dvd.mp hluc
      have hsq : p * p ∣ n.choose k ^ 2 * (2 * k).choose k :=
        dvd_mul_of_dvd_left (by rw [sq]; exact Nat.mul_dvd_mul hdvd hdvd) _
      have hz : ((n.choose k ^ 2 * (2 * k).choose k : ℕ) : ZMod (p * p)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ (p * p)).mpr hsq
      rw [hz, zero_mul]
    rw [hmid_zero, add_zero]
    congr 1
    refine Finset.sum_bij (fun k _ => k - p) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
    · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Ico] at hk1 hk2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨p + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Ico] at hk
      have hk1 : p + (k - p) = k := by omega
      have hk2 : n - k = r - (k - p) := by omega
      rw [hk1, hk2]
  intro hdvd
  have hcast0 : (((hInt n).eval (-2) : ℤ) : ZMod (p * p)) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p * p)).mpr
    have : ((p * p : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; ring
    rwa [this]
  rw [heval_cast] at hcast0
  have hlt : hNeg2ModP2 n p < p * p := Nat.mod_lt _ (Nat.mul_pos hp.pos hp.pos)
  have hd : p * p ∣ hNeg2ModP2 n p := (ZMod.natCast_eq_zero_iff _ (p * p)).mp hcast0
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
  omega

private lemma lucas_dvd_Hr {n p : ℕ} {A B : Polynomial ℤ}
    (hp : p.Prime) (hlo : p < n) (h2r : 2 * (n - p) < p)
    (hAB : hInt n = A * B) (hA_monic : A.Monic) (hA_lt : A.natDegree < p)
    (hnsq : ¬ (p : ℤ) ^ 2 ∣ (hInt n).eval (-2)) :
    A.map (Int.castRingHom (ZMod p)) ∣ (hInt (n - p)).map (Int.castRingHom (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  set r := n - p
  have hn_eq : n = p + r := by omega
  set Am := A.map (Int.castRingHom (ZMod p))
  set Bm := B.map (Int.castRingHom (ZMod p))
  set Hm := (hInt r).map (Int.castRingHom (ZMod p))
  set L : Polynomial (ZMod p) := X + C (2 : ZMod p)
  have hprod : Am * Bm = L ^ p * Hm := by
    have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hAB
    rw [Polynomial.map_mul] at hm
    rw [← hm, hn_eq]
    exact hInt_lucas_mod_p hp h2r
  have hL_irred : Irreducible L := by
    have hdeg1 : L.natDegree = 1 := by
      change (X + C (2 : ZMod p)).natDegree = 1
      exact Polynomial.natDegree_X_add_C _
    exact Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg1; omega), hdeg1]; rfl)
  have hL_prime : Prime L := hL_irred.prime
  have hnot_both : ¬ (L ∣ Am ∧ L ∣ Bm) := by
    rintro ⟨hLA, hLB⟩
    have hsub : L = X - C (-2 : ZMod p) := by simp [L, sub_eq_add_neg]
    have hAe : Am.eval (-2 : ZMod p) = 0 := by
      rw [hsub] at hLA; exact Polynomial.dvd_iff_isRoot.mp hLA
    have hBe : Bm.eval (-2 : ZMod p) = 0 := by
      rw [hsub] at hLB; exact Polynomial.dvd_iff_isRoot.mp hLB
    have hAeZ : ((A.eval (-2) : ℤ) : ZMod p) = 0 := by
      have hev : (Int.castRingHom (ZMod p)) (A.eval (-2)) = Am.eval (-2 : ZMod p) := by
        simpa [Am, Polynomial.eval_map] using Polynomial.hom_eval₂ A (RingHom.id ℤ) (Int.castRingHom (ZMod p)) (-2 : ℤ)
      exact hev.trans hAe
    have hBeZ : ((B.eval (-2) : ℤ) : ZMod p) = 0 := by
      have hev : (Int.castRingHom (ZMod p)) (B.eval (-2)) = Bm.eval (-2 : ZMod p) := by
        simpa [Bm, Polynomial.eval_map] using Polynomial.hom_eval₂ B (RingHom.id ℤ) (Int.castRingHom (ZMod p)) (-2 : ℤ)
      exact hev.trans hBe
    have hdA : (p : ℤ) ∣ A.eval (-2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hAeZ
    have hdB : (p : ℤ) ∣ B.eval (-2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hBeZ
    apply hnsq
    rw [hAB, Polynomial.eval_mul, sq]
    exact mul_dvd_mul hdA hdB
  have hnot_LA : ¬ L ∣ Am := by
    intro hLA
    have hnot_LB : ¬ L ∣ Bm := fun hLB => hnot_both ⟨hLA, hLB⟩
    have hcop : IsCoprime L Bm := (hL_irred.coprime_iff_not_dvd).mpr hnot_LB
    have hcop_pow : IsCoprime (L ^ p) Bm := hcop.pow_left
    have hdvd_pow : L ^ p ∣ Am := hcop_pow.dvd_of_dvd_mul_right ⟨Hm, hprod⟩
    have hAm_monic : Am.Monic := hA_monic.map _
    have hAm_ne : Am ≠ 0 := hAm_monic.ne_zero
    have hAm_deg : Am.natDegree = A.natDegree := hA_monic.natDegree_map _
    have hLp_deg : (L ^ p).natDegree = p := by
      have hLm : L.Monic := Polynomial.monic_X_add_C _
      rw [hLm.natDegree_pow, show L.natDegree = 1 from Polynomial.natDegree_X_add_C _, mul_one]
    have hle := Polynomial.natDegree_le_of_dvd hdvd_pow hAm_ne
    omega
  have hcopA : IsCoprime L Am := (hL_irred.coprime_iff_not_dvd).mpr hnot_LA
  have hcop_pow : IsCoprime (L ^ p) Am := hcopA.pow_left
  exact hcop_pow.symm.dvd_of_dvd_mul_left ⟨Bm, hprod.symm⟩

private lemma natDegree_map_eq_of_lc_ne {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {u : Polynomial R} (hlc : φ u.leadingCoeff ≠ 0) :
    (u.map φ).natDegree = u.natDegree := by
  apply le_antisymm
  · exact Polynomial.natDegree_map_le
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map]
    exact hlc

private lemma evalPackedGo_succ (q x n a xp acc : ℕ) :
    evalPackedGo q x (n + 1) a xp acc =
      evalPackedGo q x n (a / B) ((xp * x) % q) ((acc + (a % B) * xp) % q) := rfl

private lemma evalPackedGo_cast (q x : ℕ) :
    ∀ k a xp acc,
    ((evalPackedGo q x k a xp acc : ℕ) : ZMod q) =
      (acc : ZMod q) + (xp : ZMod q) * (toPoly q k a).eval (x : ZMod q) := by
  intro k
  induction k with
  | zero => intro a xp acc; change (acc : ZMod q) = _; simp [toPoly]
  | succ k ih =>
      intro a xp acc
      rw [evalPackedGo_succ]
      rw [ih (a / B) ((xp * x) % q) ((acc + (a % B) * xp) % q)]
      simp only [toPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
      ring

private lemma checkNoRootGo_succ (q len poly rem x : ℕ) :
    checkNoRootGo q len poly (rem + 1) x =
      match Nat.beq (evalPackedGo q x len poly 1 0) 0 with
      | true => false
      | false => checkNoRootGo q len poly rem (x + 1) := rfl

private lemma checkNoRootGo_sound {q len poly : ℕ} (hqpos : 0 < q) (_hlen : 1 ≤ len) :
    ∀ rem x, checkNoRootGo q len poly rem x = true →
    ∀ y, x ≤ y → y < x + rem → (toPoly q len poly).eval (y : ZMod q) ≠ 0 := by
  intro rem
  induction rem with
  | zero => intro x _ y h1 h2; omega
  | succ rem ih =>
      intro x hck y hy1 hy2
      rw [checkNoRootGo_succ] at hck
      cases h0 : Nat.beq (evalPackedGo q x len poly 1 0) 0
      · rw [h0] at hck
        rcases eq_or_lt_of_le hy1 with rfl | hlt
        · intro hev
          have hcast := evalPackedGo_cast q x len poly 1 0
          rw [hev, mul_zero, add_zero, Nat.cast_zero] at hcast
          have hlt_q : evalPackedGo q x len poly 1 0 < q := by
            have hstep : ∀ k a xp acc, acc < q → evalPackedGo q x k a xp acc < q := by
              intro k
              induction k with
              | zero => intro _ _ _ ha; exact ha
              | succ k ihk => intro _ _ _ _; exact ihk _ _ _ (Nat.mod_lt _ hqpos)
            exact hstep len poly 1 0 hqpos
          have hdvd : q ∣ evalPackedGo q x len poly 1 0 := (ZMod.natCast_eq_zero_iff _ q).mp hcast
          have heq0 : evalPackedGo q x len poly 1 0 = 0 := by
            by_contra hne
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
            omega
          have ht := nat_beq_of_eq heq0; rw [h0] at ht; exact Bool.false_ne_true ht
        · exact ih (x + 1) hck y (by omega) (by omega)
      · rw [h0] at hck; simp at hck

private lemma linear_has_root {K : Type*} [Field K] {u : Polynomial K} (hdeg : u.natDegree = 1) :
    ∃ r : K, u.eval r = 0 := by
  have hu := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hdeg))
  have hlc : u.coeff 1 ≠ 0 := by
    have hne : u ≠ 0 := by intro h0; subst h0; simp at hdeg
    have := Polynomial.leadingCoeff_ne_zero.mpr hne
    rwa [Polynomial.leadingCoeff, hdeg] at this
  refine ⟨-(u.coeff 0) * (u.coeff 1)⁻¹, ?_⟩
  calc u.eval (-(u.coeff 0) * (u.coeff 1)⁻¹)
      = (C (u.coeff 1) * X + C (u.coeff 0)).eval (-(u.coeff 0) * (u.coeff 1)⁻¹) := by rw [← hu]
    _ = u.coeff 1 * (-(u.coeff 0) * (u.coeff 1)⁻¹) + u.coeff 0 := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    _ = 0 := by field_simp [hlc]; ring

private lemma testBit_two_pow_sub_one (m j : ℕ) (hj : j < m) :
    Nat.testBit (2 ^ m - 1) j = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h2m : 2 ^ m - 1 = (2 ^ (m - j) - 1) * 2 ^ j + (2 ^ j - 1) := by
    have h1 : 1 ≤ 2 ^ (m - j) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    have hmul : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hj.le]
    zify [h1, h2, Nat.one_le_pow m 2 (by decide)]
    have hmulZ : ((2 ^ (m - j) : ℕ) : ℤ) * ((2 ^ j : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) := by
      exact_mod_cast hmul
    linarith
  have hlt_rem : 2 ^ j - 1 < 2 ^ j := by have := Nat.one_le_pow j 2 (by decide); omega
  rw [h2m, mul_comm (2 ^ (m - j) - 1), Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hlt_rem, add_zero]
  have heven : 2 ∣ 2 ^ (m - j) := by
    obtain ⟨t, ht⟩ : ∃ t, m - j = t + 1 := ⟨m - j - 1, by omega⟩
    rw [ht, pow_succ']; exact dvd_mul_right 2 _
  obtain ⟨q, hq⟩ := heven
  have hqpos : 1 ≤ q := by
    have : 2 ≤ 2 ^ (m - j) := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (m - j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hodd : (2 * q - 1) % 2 = 1 := by omega
  simp [hq, hodd]

private lemma checkStep_sound {n : ℕ} {A Bpoly : Polynomial ℤ}
    (hAB : hInt n = A * Bpoly) (hA_monic : A.Monic) (hA_pos : 1 ≤ A.natDegree) (hA_le : A.natDegree ≤ n / 2)
    {mask mask' : ℕ} {s : Step}
    (hbit : Nat.testBit mask A.natDegree = true)
    (hstep : checkStep n mask s = some mask') :
    Nat.testBit mask' A.natDegree = true := by
  cases s with
  | qNoRoot q =>
      unfold checkStep at hstep; dsimp only at hstep
      cases hcond : Nat.beq mask 2 && isPrimeSmall q && Nat.ble (2 * n + 1) q
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; dsimp only at hstep
        cases hnr : checkNoRootGo q (n + 1) (hModP n q) q 0
        · rw [hnr] at hstep; simp at hstep
        · rw [hnr] at hstep; exfalso
          simp only [Bool.and_eq_true] at hcond
          rcases hcond with ⟨⟨hm2_b, hq_b⟩, hgt_b⟩
          have hm2 : mask = 2 := Nat.eq_of_beq_eq_true hm2_b
          have ⟨hq, hq900⟩ := isPrimeSmall_sound hq_b
          have : Fact q.Prime := ⟨hq⟩
          have hgt : 2 * n + 1 ≤ q := Nat.le_of_ble_eq_true hgt_b
          have hA1 : A.natDegree = 1 := by
            rw [hm2] at hbit
            by_contra hne1
            by_cases h0 : A.natDegree = 0
            · omega
            · rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
              have h4 : 4 ≤ 2 ^ A.natDegree := by
                calc 4 = 2 ^ 2 := by ring
                  _ ≤ 2 ^ A.natDegree := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.div_eq_of_lt (by omega : 2 < 2 ^ A.natDegree)] at hbit; simp at hbit
          have hAm_deg : (A.map (Int.castRingHom (ZMod q))).natDegree = 1 := by
            rw [hA_monic.natDegree_map _, hA1]
          obtain ⟨r, hr⟩ := linear_has_root hAm_deg
          have hf_ev : ((hInt n).map (Int.castRingHom (ZMod q))).eval r = 0 := by
            rw [hAB, Polynomial.map_mul, Polynomial.eval_mul, hr, zero_mul]
          have hap := hModP_eq_map (n := n) hq hq900 (by omega)
          rw [← hap.2.1] at hf_ev
          have hno := checkNoRootGo_sound hq.pos (by omega) q 0 hnr r.val (Nat.zero_le _) (by simpa using ZMod.val_lt r)
          rw [ZMod.natCast_zmod_val] at hno
          exact hno hf_ev
  | qNoFac q D =>
      unfold checkStep at hstep; dsimp only at hstep
      cases hcond : isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 180 &&
          Nat.beq (mask >>> (D + 1)) 0
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; dsimp only at hstep
        simp only [powB_eq] at hstep
        cases hnf : checkNoFactorPacked q D n (hModP n q) (hModP n q % B ^ n)
        · rw [hnf] at hstep; simp at hstep
        · rw [hnf] at hstep; exfalso
          simp only [Bool.and_eq_true] at hcond
          rcases hcond with ⟨⟨⟨⟨hq_b, hgt_b⟩, hn2_b⟩, hn180_b⟩, hshr_b⟩
          have ⟨hq, hq900⟩ := isPrimeSmall_sound hq_b
          have : Fact q.Prime := ⟨hq⟩
          have hgt : 2 * n + 1 ≤ q := Nat.le_of_ble_eq_true hgt_b
          have hshr0 : mask >>> (D + 1) = 0 := Nat.eq_of_beq_eq_true hshr_b
          have hAD : A.natDegree ≤ D := by
            by_contra hgtD; push Not at hgtD
            have htb : Nat.testBit (mask >>> (D + 1)) (A.natDegree - (D + 1)) = true := by
              rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hgtD]; exact hbit
            rw [hshr0, Nat.zero_testBit] at htb; exact absurd htb (by decide)
          have hap := hModP_eq_map (n := n) hq hq900 (by omega)
          have hsp := lanesLe_split_top hap.1
          have hno := checkNoFactorPacked_sound hq hq900 hsp.1 hap.2.2 hnf
          have hpoly_eq : X ^ n + toPoly q n (hModP n q % B ^ n) = (hInt n).map (Int.castRingHom (ZMod q)) := by
            rw [← hap.2.1]; conv_rhs => rw [hap.2.2]
            exact (add_powB_toPoly (by omega) (by have := lt_of_le_of_lt hq900 B_gt_900; omega) hsp.1).symm
          set Am := A.map (Int.castRingHom (ZMod q))
          have hAm_deg : Am.natDegree = A.natDegree := hA_monic.natDegree_map _
          have hAm_nu : ¬ IsUnit Am := by
            intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
          have hAm_ne : Am ≠ 0 := (hA_monic.map _).ne_zero
          obtain ⟨f, hf_irr, hf_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hAm_nu hAm_ne
          have hf_deg : f.natDegree ≤ D := by
            have := Polynomial.natDegree_le_of_dvd hf_dvd hAm_ne; omega
          have hf_dvd_H : f ∣ X ^ n + toPoly q n (hModP n q % B ^ n) := by
            rw [hpoly_eq, hAB, Polynomial.map_mul]; exact dvd_trans hf_dvd (dvd_mul_right _ _)
          have hlt := hno f hf_irr hf_dvd_H
          omega
  | lucasP p D sirs birs =>
      unfold checkStep at hstep; dsimp only at hstep
      set r := n - p
      cases hcond : isPrimeSmall p && Nat.ble 3 p && Nat.ble (p + 1) n && Nat.ble (2 * n + 1) (3 * p) &&
          Nat.ble 1 r && Nat.ble r 180 && !(Nat.beq (hNeg2ModP2 n p) 0)
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; dsimp only at hstep
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨hp_b, hp3_b⟩, hlo_b⟩, h3p_b⟩, hr1_b⟩, hr180_b⟩, hneg_b⟩
        have ⟨hp, hp900⟩ := isPrimeSmall_sound hp_b
        have : Fact p.Prime := ⟨hp⟩
        have hp3 : 3 ≤ p := Nat.le_of_ble_eq_true hp3_b
        have hlo : p + 1 ≤ n := Nat.le_of_ble_eq_true hlo_b
        have h3p : 2 * n + 1 ≤ 3 * p := Nat.le_of_ble_eq_true h3p_b
        have hr1 : 1 ≤ r := Nat.le_of_ble_eq_true hr1_b
        have hr180 : r ≤ 180 := Nat.le_of_ble_eq_true hr180_b
        have hneg_ne : hNeg2ModP2 n p ≠ 0 := by
          intro h0; rw [h0] at hneg_b; simp at hneg_b
        cases hS : checkFactors p D true sirs with
        | none => rw [hS] at hstep; simp at hstep
        | some sres =>
            obtain ⟨degS, prodS⟩ := sres
            rw [hS] at hstep; dsimp only at hstep
            cases hB : checkFactors p D false birs with
            | none => rw [hB] at hstep; simp at hstep
            | some bres =>
                obtain ⟨degB, prodB⟩ := bres
                rw [hB] at hstep; dsimp only at hstep
                cases hdeg : Nat.beq (degS + degB) r
                · rw [hdeg] at hstep; simp at hstep
                · rw [hdeg] at hstep; dsimp only at hstep
                  have hdeg_eq : degS + degB = r := Nat.eq_of_beq_eq_true hdeg
                  set prodAll := mulClean p r prodS prodB
                  set target := hModP r p
                  cases heq : Nat.beq prodAll target
                  · rw [heq] at hstep; simp at hstep
                  · rw [heq] at hstep; dsimp only at hstep
                    have hprod_eq : prodAll = target := Nat.eq_of_beq_eq_true heq
                    set okBig := match birs with
                      | [] => true
                      | _ :: _ => Nat.ble r D || Nat.beq (mask >>> (D + 1)) 0
                    cases hok : okBig
                    · rw [hok] at hstep; simp at hstep
                    · rw [hok] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
                      have hnsq := hNeg2ModP2_sound hp hp900 (by omega) (by omega) hneg_ne
                      have hA_lt_p : A.natDegree < p := by omega
                      have hAm_dvd : A.map (Int.castRingHom (ZMod p)) ∣ (hInt r).map (Int.castRingHom (ZMod p)) :=
                        lucas_dvd_Hr hp (by omega) (by omega) hAB hA_monic hA_lt_p hnsq
                      set Am := A.map (Int.castRingHom (ZMod p))
                      have hAm_deg : Am.natDegree = A.natDegree := hA_monic.natDegree_map _
                      have hAm_ne : Am ≠ 0 := (hA_monic.map _).ne_zero
                      have hHr_monic : ((hInt r).map (Int.castRingHom (ZMod p))).Monic := (hInt_monic r).map _
                      have hHr_deg : ((hInt r).map (Int.castRingHom (ZMod p))).natDegree = r := by
                        rw [(hInt_monic r).natDegree_map _, hInt_natDegree]
                      have hA_le_r : A.natDegree ≤ r := by
                        have := Polynomial.natDegree_le_of_dvd hAm_dvd hHr_monic.ne_zero
                        omega
                      obtain ⟨_, hprodS_lanes, hs, hhs_len, hhs_all, hprodS_poly⟩ :=
                        checkFactors_small_sound hp hp900 sirs degS prodS hS
                      obtain ⟨_, hprodB_lanes, hrem_no⟩ :=
                        checkFactors_big_sound hp hp900 birs degB prodB hB
                      have hmc := mulClean_sound hp.two_le hp900 (by omega : degS + degB ≤ 180) hprodS_lanes hprodB_lanes
                      have hap := hModP_eq_map (n := r) hp hp900 (by omega)
                      have hHr_eq : (hInt r).map (Int.castRingHom (ZMod p)) =
                          hs.prod * toPoly p (degB + 1) prodB := by
                        dsimp only [target] at hprod_eq
                        rw [← hap.2.1, ← hprod_eq]
                        dsimp only [prodAll]
                        rw [← hdeg_eq, hmc.2, hprodS_poly]
                      have hAm_dvd_hs : Am ∣ hs.prod := by
                        cases hbirs : birs with
                        | nil =>
                            rw [hbirs] at hB
                            change some (0, 1) = some (degB, prodB) at hB
                            simp only [Option.some.injEq, Prod.mk.injEq] at hB
                            obtain ⟨rfl, rfl⟩ := hB
                            have h1 : toPoly p 1 1 = 1 := by simp [toPoly, Nat.mod_eq_of_lt (by decide : 1 < B)]
                            rw [hHr_eq, h1, mul_one] at hAm_dvd
                            exact hAm_dvd
                        | cons hd tl =>
                            have hok' : (Nat.ble r D || Nat.beq (mask >>> (D + 1)) 0) = true := by
                              dsimp only [okBig] at hok; rw [hbirs] at hok; exact hok
                            have hAD : A.natDegree ≤ D := by
                              rcases Bool.or_eq_true_iff.mp hok' with h1 | h2
                              · have := Nat.le_of_ble_eq_true h1; omega
                              · have hshr0 := Nat.eq_of_beq_eq_true h2
                                by_contra hgtD; push Not at hgtD
                                have htb : Nat.testBit (mask >>> (D + 1)) (A.natDegree - (D + 1)) = true := by
                                  rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hgtD]; exact hbit
                                rw [hshr0, Nat.zero_testBit] at htb; exact absurd htb (by decide)
                            have hcop := isCoprime_of_no_factor_le hAm_ne (by rw [hAm_deg]; exact hAD) hrem_no
                            rw [hHr_eq] at hAm_dvd
                            exact hcop.dvd_of_dvd_mul_right hAm_dvd
                      have hsm_bit := deg_dvd_prod_irred_mask hhs_len hhs_all hAm_dvd_hs
                      rw [hAm_deg] at hsm_bit
                      have hcap_bit : Nat.testBit ((1 <<< (r + 1)) - 1) A.natDegree = true := by
                        rw [Nat.shiftLeft_eq, one_mul]
                        exact testBit_two_pow_sub_one (r + 1) A.natDegree (by omega)
                      rw [Nat.testBit_and, Nat.testBit_and, hbit, hsm_bit, hcap_bit]; rfl

private lemma checkStepsGo_cons (n mask : ℕ) (s : Step) (ss : List Step) :
    checkStepsGo n mask (s :: ss) =
      match checkStep n mask s with
      | none => false
      | some mask' => checkStepsGo n mask' ss := rfl

private lemma checkStepsGo_sound {n : ℕ} {A Bpoly : Polynomial ℤ}
    (hAB : hInt n = A * Bpoly) (hA_monic : A.Monic) (hA_pos : 1 ≤ A.natDegree) (hA_le : A.natDegree ≤ n / 2) :
    ∀ ss mask, Nat.testBit mask A.natDegree = true →
    checkStepsGo n mask ss = true → False := by
  intro ss
  induction ss with
  | nil =>
      intro mask hbit hck
      change Nat.beq mask 0 = true at hck
      have hm0 : mask = 0 := Nat.eq_of_beq_eq_true hck
      rw [hm0, Nat.zero_testBit] at hbit; exact absurd hbit (by decide)
  | cons s ss ih =>
      intro mask hbit hck
      rw [checkStepsGo_cons] at hck
      cases hs : checkStep n mask s with
      | none => rw [hs] at hck; simp at hck
      | some mask' =>
          rw [hs] at hck
          exact ih mask' (checkStep_sound hAB hA_monic hA_pos hA_le hbit hs) hck

private lemma hInt_irred_of_steps {n : ℕ} (hn : 2 ≤ n) (ss : List Step)
    (hck : checkStepsGo n ((1 <<< (n / 2 + 1)) - 2) ss = true) :
    Irreducible (hInt n) := by
  have hm := hInt_monic n
  have hfnu : ¬ IsUnit (hInt n) := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hInt_natDegree] at this; omega
  refine ⟨hfnu, ?_⟩
  intro u v huv
  by_contra hneither
  push Not at hneither
  obtain ⟨hnu_u, hnu_v⟩ := hneither
  have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact hm.ne_zero huv
  have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; exact hm.ne_zero huv
  have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
    have h := congrArg Polynomial.leadingCoeff huv
    rw [hm.leadingCoeff, Polynomial.leadingCoeff_mul] at h; exact h.symm
  have hu_lc_unit : IsUnit u.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨v.leadingCoeff, hlc⟩
  have hv_lc_unit : IsUnit v.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨u.leadingCoeff, by rw [mul_comm]; exact hlc⟩
  -- Normalize to monic factors A = C(u.lc) * u, B = C(u.lc) * v (since in ℤ, unit = ±1 so u.lc * u.lc = 1!)
  have hu_sq : u.leadingCoeff * u.leadingCoeff = 1 := by
    rcases Int.isUnit_iff.mp hu_lc_unit with h1 | h1 <;> rw [h1] <;> decide
  set A := C u.leadingCoeff * u
  set Bpoly := C u.leadingCoeff * v
  have hAB : hInt n = A * Bpoly := by
    dsimp only [A, Bpoly]
    calc hInt n = u * v := huv
      _ = C (u.leadingCoeff * u.leadingCoeff) * (u * v) := by rw [hu_sq, map_one, one_mul]
      _ = (C u.leadingCoeff * u) * (C u.leadingCoeff * v) := by rw [map_mul]; ring
  have hA_monic : A.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hu_sq]
  have hB_monic : Bpoly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc]
  have hA_deg : A.natDegree = u.natDegree := by
    rw [Polynomial.natDegree_C_mul (by intro h; rw [h, zero_mul] at hu_sq; exact zero_ne_one hu_sq)]
  have hB_deg : Bpoly.natDegree = v.natDegree := by
    rw [Polynomial.natDegree_C_mul (by intro h; rw [h, zero_mul] at hu_sq; exact zero_ne_one hu_sq)]
  have hA_pos : 1 ≤ A.natDegree := by
    by_contra h0
    have hA0 : A.natDegree = 0 := by omega
    have hA1 : A = 1 := Polynomial.eq_one_of_monic_natDegree_zero hA_monic hA0
    have hu_eq : u = C u.leadingCoeff := by
      calc u = C (u.leadingCoeff * u.leadingCoeff) * u := by rw [hu_sq, map_one, one_mul]
        _ = C u.leadingCoeff * A := by dsimp only [A]; rw [map_mul]; ring
        _ = C u.leadingCoeff := by rw [hA1, mul_one]
    exact hnu_u (hu_eq ▸ Polynomial.isUnit_C.mpr hu_lc_unit)
  have hB_pos : 1 ≤ Bpoly.natDegree := by
    by_contra h0
    have hB0 : Bpoly.natDegree = 0 := by omega
    have hB1 : Bpoly = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB_monic hB0
    have hv_eq : v = C u.leadingCoeff := by
      calc v = C (u.leadingCoeff * u.leadingCoeff) * v := by rw [hu_sq, map_one, one_mul]
        _ = C u.leadingCoeff * Bpoly := by dsimp only [Bpoly]; rw [map_mul]; ring
        _ = C u.leadingCoeff := by rw [hB1, mul_one]
    exact hnu_v (hv_eq ▸ Polynomial.isUnit_C.mpr hu_lc_unit)
  have hdeg_sum : A.natDegree + Bpoly.natDegree = n := by
    have h := congrArg Polynomial.natDegree hAB
    rw [hInt_natDegree, Polynomial.natDegree_mul hA_monic.ne_zero hB_monic.ne_zero] at h
    exact h.symm
  have hinit_bit : ∀ d, 1 ≤ d → d ≤ n / 2 → Nat.testBit ((1 <<< (n / 2 + 1)) - 2) d = true := by
    intro d hd1 hd2
    rw [Nat.shiftLeft_eq, one_mul]
    have hsub : 2 ^ (n / 2 + 1) - 2 = 2 * (2 ^ (n / 2) - 1) := by
      have : 1 ≤ 2 ^ (n / 2) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']; omega
    rw [hsub]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hsh : 2 * (2 ^ (n / 2) - 1) = (2 ^ (n / 2) - 1) <<< 1 := by
      rw [Nat.shiftLeft_eq, pow_one, mul_comm]
    rw [hsh, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
      show d' + 1 - 1 = d' by omega]
    exact testBit_two_pow_sub_one (n / 2) d' (by omega)
  by_cases hle : A.natDegree ≤ n / 2
  · exact checkStepsGo_sound hAB hA_monic hA_pos hle ss _ (hinit_bit A.natDegree hA_pos hle) hck
  · have hB_le : Bpoly.natDegree ≤ n / 2 := by omega
    exact checkStepsGo_sound (by rw [mul_comm]; exact hAB) hB_monic hB_pos hB_le ss _
      (hinit_bit Bpoly.natDegree hB_pos hB_le) hck

private lemma hInt_irred_of_qIrred {n q : ℕ} (hq : q.Prime) (hq900 : q ≤ 900)
    (hgt : 2 * n + 1 ≤ q) (hn2 : 2 ≤ n) (hn180 : n ≤ 180)
    (hck : checkNoFactorPacked q (n / 2) n (hModP n q) (hModP n q % B ^ n) = true) :
    Irreducible (hInt n) := by
  have : Fact q.Prime := ⟨hq⟩
  have hap := hModP_eq_map (n := n) hq hq900 (by omega)
  have hsp := lanesLe_split_top hap.1
  have hno := checkNoFactorPacked_sound hq hq900 hsp.1 hap.2.2 hck
  have hm_poly : toPoly q (n + 1) (hModP n q) = X ^ n + toPoly q n (hModP n q % B ^ n) := by
    conv_lhs => rw [hap.2.2]
    exact add_powB_toPoly (by omega) (by have := lt_of_le_of_lt hq900 B_gt_900; omega) hsp.1
  have hdeg_m : (X ^ n + toPoly q n (hModP n q % B ^ n) : Polynomial (ZMod q)).natDegree = n := monic_natDegree_eq
  have hirr_m : Irreducible ((hInt n).map (Int.castRingHom (ZMod q))) := by
    rw [← hap.2.1, hm_poly]
    exact irred_of_no_factor_le (by rw [hdeg_m]; omega) (by rw [hdeg_m]; exact hno)
  have hm := hInt_monic n
  have hfnu : ¬ IsUnit (hInt n) := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hInt_natDegree] at this; omega
  refine ⟨hfnu, ?_⟩
  intro u v huv
  by_contra hneither; push Not at hneither; obtain ⟨hnu_u, hnu_v⟩ := hneither
  have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
    have h := congrArg Polynomial.leadingCoeff huv
    rw [hm.leadingCoeff, Polynomial.leadingCoeff_mul] at h; exact h.symm
  have hu_lc_ne : (Int.castRingHom (ZMod q)) u.leadingCoeff ≠ 0 := by
    intro h0; have := congrArg (Int.castRingHom (ZMod q)) hlc; rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this
  have hv_lc_ne : (Int.castRingHom (ZMod q)) v.leadingCoeff ≠ 0 := by
    intro h0; have := congrArg (Int.castRingHom (ZMod q)) hlc; rw [map_mul, h0, mul_zero, map_one] at this; exact zero_ne_one this
  have hfac := congrArg (Polynomial.map (Int.castRingHom (ZMod q))) huv
  rw [Polynomial.map_mul] at hfac
  rcases hirr_m.isUnit_or_isUnit hfac with h1 | h2
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit h1
    rw [natDegree_map_eq_of_lc_ne _ hu_lc_ne] at h0
    have hu_eq : u = C u.leadingCoeff := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp [Polynomial.leadingCoeff]
    exact hnu_u (hu_eq ▸ Polynomial.isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨v.leadingCoeff, hlc⟩))
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit h2
    rw [natDegree_map_eq_of_lc_ne _ hv_lc_ne] at h0
    have hv_eq : v = C v.leadingCoeff := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp [Polynomial.leadingCoeff]
    exact hnu_v (hv_eq ▸ Polynomial.isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨u.leadingCoeff, by rw [mul_comm]; exact hlc⟩))

private lemma checkCert_sound {n : ℕ} {c : Cert} (hn : 2 ≤ n)
    (hodd : Odd n) (hnpp : ∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1))
    (hn2p : ∀ r : ℕ, n ≠ 2 ^ r + 1) (hck : checkCert n c = true) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  cases c with
  | skipEven =>
      unfold checkCert at hck
      have h0 : n % 2 = 0 := Nat.eq_of_beq_eq_true hck
      obtain ⟨k, hk⟩ := hodd; omega
  | skipPrimePow p r =>
      unfold checkCert at hck
      have ⟨hp_b, heq_b⟩ := Bool.and_eq_true_iff.mp hck
      exact absurd (Nat.eq_of_beq_eq_true heq_b) (hnpp p r (isPrimeSmall_sound hp_b).1)
  | skipPow2Plus1 r =>
      unfold checkCert at hck
      exact absurd (Nat.eq_of_beq_eq_true hck) (hn2p r)
  | qIrred q =>
      unfold checkCert at hck; dsimp only at hck
      cases hcond : isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 180
      · rw [hcond] at hck; simp at hck
      · rw [hcond] at hck; dsimp only at hck; simp only [powB_eq] at hck
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨hq_b, hgt_b⟩, hn2_b⟩, hn180_b⟩
        have ⟨hq, hq900⟩ := isPrimeSmall_sound hq_b
        exact irred_g_of_irred_h (by omega)
          (hInt_irred_of_qIrred hq hq900 (Nat.le_of_ble_eq_true hgt_b)
            (Nat.le_of_ble_eq_true hn2_b) (Nat.le_of_ble_eq_true hn180_b) hck)
  | steps ss =>
      unfold checkCert at hck; dsimp only at hck
      exact irred_g_of_irred_h (by omega) (hInt_irred_of_steps hn ss hck)

private lemma checkAllGo_cons (k : ℕ) (c : Cert) (cs : List Cert) :
    checkAllGo k (c :: cs) = (checkCert k c && checkAllGo (k + 1) cs) := rfl

private lemma checkAllGo_sound :
    ∀ k cs, checkAllGo k cs = true →
    ∀ n, k ≤ n → n < k + cs.length → 2 ≤ n →
    Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → (∀ r : ℕ, n ≠ 2 ^ r + 1) →
    Irreducible (OMA.S_oeis_a002893.g n) := by
  intro k cs
  induction cs generalizing k with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons c cs ih =>
      intro hck n h1 h2 hn hodd hnpp hn2p
      rw [checkAllGo_cons] at hck
      have ⟨hc, hcs⟩ := Bool.and_eq_true_iff.mp hck
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact checkCert_sound hn hodd hnpp hn2p hc
      · exact ih (k + 1) hcs n (by omega) (by simp at h2; omega) hn hodd hnpp hn2p

def certs0 : List Cert := [
  Cert.skipEven,
  Cert.skipPrimePow 3 0,
  Cert.skipEven,
  Cert.skipPrimePow 5 0,
  Cert.skipEven,
  Cert.skipPrimePow 7 0,
  Cert.skipEven,
  Cert.skipPrimePow 3 1,
  Cert.skipEven,
  Cert.skipPrimePow 11 0,
  Cert.skipEven,
  Cert.skipPrimePow 13 0,
  Cert.skipEven,
  Cert.qIrred 61,
  Cert.skipEven,
  Cert.skipPrimePow 17 0,
  Cert.skipEven,
  Cert.skipPrimePow 19 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 19 2 [[6,8]] [], Step.lucasP 17 2 [] [[2,14,12,15]]],
  Cert.skipEven,
  Cert.skipPrimePow 23 0,
  Cert.skipEven,
  Cert.skipPrimePow 5 1,
  Cert.skipEven,
  Cert.skipPrimePow 3 2,
  Cert.skipEven,
  Cert.skipPrimePow 29 0,
  Cert.skipEven,
  Cert.skipPrimePow 31 0
]

lemma certs0_len : certs0.length = 30 := rfl

lemma check_0 : checkAllGo 2 certs0 = true := by decide +kernel

def certs1 : List Cert := [
  Cert.skipEven,
  Cert.skipPow2Plus1 5,
  Cert.skipEven,
  Cert.steps [Step.lucasP 31 4 [[6],[22,29,26]] [], Step.lucasP 29 4 [[10]] [[17,21,4,5,4]], Step.qNoRoot 79],
  Cert.skipEven,
  Cert.skipPrimePow 37 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 37 2 [[15],[30]] [], Step.lucasP 31 2 [] [[5,13,8,20,16,7,23,4]]],
  Cert.skipEven,
  Cert.skipPrimePow 41 0,
  Cert.skipEven,
  Cert.skipPrimePow 43 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 43 2 [[32],[19]] [], Step.lucasP 41 2 [] [[29,33,11,32]]],
  Cert.skipEven,
  Cert.skipPrimePow 47 0,
  Cert.skipEven,
  Cert.skipPrimePow 7 1,
  Cert.skipEven,
  Cert.steps [Step.lucasP 47 4 [[23,38,28,32]] [], Step.lucasP 43 4 [[14,8,7]] [[4,41,8,22,35]]],
  Cert.skipEven,
  Cert.skipPrimePow 53 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 53 2 [[44],[17]] [], Step.lucasP 47 2 [[16]] [[23,29,22,23,7,45,18]], Step.lucasP 43 1 [] [[15,40,20,19,14,31,16,34,39,27,35,30]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 53 4 [[8],[22,24,24]] [], Step.lucasP 47 4 [[4]] [[35,36,30,44,27,23,16,39,8]], Step.lucasP 43 1 [] [[8,2,31,6,33,37,35,4,40,27,18,2,21,5]]],
  Cert.skipEven,
  Cert.skipPrimePow 59 0,
  Cert.skipEven,
  Cert.skipPrimePow 61 0
]

lemma certs1_len : certs1.length = 30 := rfl

lemma check_1 : checkAllGo 32 certs1 = true := by decide +kernel

def certs2 : List Cert := [
  Cert.skipEven,
  Cert.steps [Step.lucasP 61 2 [[6,8]] [], Step.qNoFac 157 2],
  Cert.skipEven,
  Cert.skipPow2Plus1 6,
  Cert.skipEven,
  Cert.skipPrimePow 67 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 67 2 [[59],[16]] [], Step.lucasP 59 2 [] [[27,46,34,40,50,25,2,21,55,23]]],
  Cert.skipEven,
  Cert.skipPrimePow 71 0,
  Cert.skipEven,
  Cert.skipPrimePow 73 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 73 2 [[6,8]] [], Step.lucasP 67 2 [[27]] [[30,27,59,8,28,34,34]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 73 4 [[15],[22],[71,68]] [], Step.lucasP 71 4 [] [[1,55,59,48,1,1]]],
  Cert.skipEven,
  Cert.skipPrimePow 79 0,
  Cert.skipEven,
  Cert.skipPrimePow 3 3,
  Cert.skipEven,
  Cert.skipPrimePow 83 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 83 2 [[37],[54]] [], Step.lucasP 73 2 [[29]] [[61,51,72,58,16,59,18,54,22,10,40]], Step.lucasP 71 1 [] [[38,35,49,44,47,42,1,50,15,47,22,58,57,37]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 83 4 [[55],[39,70,60]] [], Step.lucasP 79 4 [[10],[47,51]] [[61,54,20,60,67]], Step.lucasP 73 3 [] [[34,46,33,33,52,24,10,1,55,31,64,20,46,27]]],
  Cert.skipEven,
  Cert.skipPrimePow 89 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 89 2 [[63],[34]] [], Step.qNoFac 193 2]
]

lemma certs2_len : certs2.length = 30 := rfl

lemma check_2 : checkAllGo 62 certs2 = true := by decide +kernel

def certs3 : List Cert := [
  Cert.skipEven,
  Cert.steps [Step.lucasP 89 4 [[70,53,38,32]] [], Step.lucasP 71 4 [[50,19,42]] [[3,51,23,51,23,20,29,70,55,30,70,10,7,52,60,56,45,24,3]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 89 6 [[34,83,86,79,15,72]] [], Step.lucasP 83 6 [] [[16,2,3,51,45,44,3,16,49,54,74,39]]],
  Cert.skipEven,
  Cert.skipPrimePow 97 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 97 2 [[6,8]] [], Step.lucasP 79 2 [] [[69,52,68,2,31,44,18,45,72,54,17,75,36,30,40,75,78,52,61,10]]],
  Cert.skipEven,
  Cert.skipPrimePow 101 0,
  Cert.skipEven,
  Cert.skipPrimePow 103 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 103 2 [[6,8]] [], Step.lucasP 101 2 [] [[70,17,14,32]]],
  Cert.skipEven,
  Cert.skipPrimePow 107 0,
  Cert.skipEven,
  Cert.skipPrimePow 109 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 109 2 [[6,8]] [], Step.lucasP 107 2 [] [[70,106,2,32]]],
  Cert.skipEven,
  Cert.skipPrimePow 113 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 113 2 [[6,8]] [], Step.lucasP 107 2 [[21]] [[32,84,38,63,102,103,0]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 113 4 [[70,94,103,32]] [], Step.lucasP 109 4 [[14,62,3]] [[94,44,81,16,16]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 113 6 [[83],[59],[58,34],[40,9]] [], Step.lucasP 109 6 [[35,63],[54,53],[56,25,108],[1,19,85]] [], Step.lucasP 107 6 [[28]] [[63,72,76,36,1,20,101,18,48,24,46]]],
  Cert.skipEven,
  Cert.skipPrimePow 11 1
]

lemma certs3_len : certs3.length = 30 := rfl

lemma check_3 : checkAllGo 92 certs3 = true := by decide +kernel

def certs4 : List Cert := [
  Cert.skipEven,
  Cert.steps [Step.lucasP 113 10 [[77,44,15,40,77],[91,53,84,40,10]] [], Step.lucasP 109 10 [] [[22,36,75,5,73,8,24,92,47,9,96,21,91,65]]],
  Cert.skipEven,
  Cert.skipPrimePow 5 2,
  Cert.skipEven,
  Cert.skipPrimePow 127 0,
  Cert.skipEven,
  Cert.skipPow2Plus1 7,
  Cert.skipEven,
  Cert.skipPrimePow 131 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 131 2 [[6,8]] [], Step.lucasP 109 2 [] [[34,14,85,94,15,28,68,37,94,59,94,102,71,89,34,18,11,101,24,25,103,35,19,62]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 131 4 [[82,33],[36,130]] [], Step.lucasP 127 4 [[77,25]] [[22,124,108,60,20,103]], Step.lucasP 113 2 [[67]] [[45,60,69,92,35,23,79,97,20,41,100,10,89,89,94,39,85,0,11,12,110]]],
  Cert.skipEven,
  Cert.skipPrimePow 137 0,
  Cert.skipEven,
  Cert.skipPrimePow 139 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 139 2 [[6,8]] [], Step.lucasP 137 2 [[45]] [[32,116,124]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 139 4 [[63],[99],[132],[16]] [], Step.lucasP 137 4 [[51]] [[2,108,73,5,21]], Step.lucasP 127 1 [] [[58,75,34,8,8,88,103,59,5,46,64,80,36,105,40,4]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 139 6 [[90,37,43,77,99,72]] [], Step.lucasP 131 6 [] [[77,7,71,97,89,73,56,22,45,65,50,52,37,130]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 139 8 [[69],[117],[5],[98],[96,31,21,117]] [], Step.lucasP 137 8 [[121],[116],[72,116,41,95,33,116,33,100]] [], Step.lucasP 131 8 [[46,94],[32,112,38,120,57,51,109],[118,91,9,99,39,99,47]] [], Step.lucasP 113 2 [] [[26,99,16,105,109,40,4,43,28,1,112,85,106,20,57,82,81,55,110,46,61,34,107,21,4,87,76,34,75,25,90,48,96,52]]],
  Cert.skipEven,
  Cert.skipPrimePow 149 0,
  Cert.skipEven,
  Cert.skipPrimePow 151 0
]

lemma certs4_len : certs4.length = 30 := rfl

lemma check_4 : checkAllGo 122 certs4 = true := by decide +kernel

def certs5 : List Cert := [
  Cert.skipEven,
  Cert.steps [Step.lucasP 151 2 [[118],[41]] [], Step.lucasP 149 2 [[70]] [[1,45,111]], Step.lucasP 131 1 [] [[70,88,34,118,35,59,129,102,77,123,130,104,4,67,32,40,80,41,85,44,2,51]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 151 4 [[131],[72,48,52]] [], Step.lucasP 149 4 [[19],[133],[144,50,106,69]] [], Step.lucasP 139 4 [] [[49,85,76,51,110,42,64,39,94,42,8,122,15,42,81,95]]],
  Cert.skipEven,
  Cert.skipPrimePow 157 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 157 2 [[22],[143]] [], Step.lucasP 139 2 [] [[26,72,53,22,1,109,27,28,26,4,57,102,76,42,75,117,61,112,38,105]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 157 4 [[70,6,59,32]] [], Step.lucasP 139 4 [[34],[127,117]] [[57,129,71,74,15,74,47,52,60,54,81,112,35,93,82,31,131,40,122]]],
  Cert.skipEven,
  Cert.skipPrimePow 163 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 163 2 [[97],[74]] [], Step.lucasP 157 2 [[154,3]] [[106,52,29,16,93,125]], Step.lucasP 151 2 [[114]] [[70,69,33,51,35,75,149,67,102,87,40,25,127]]],
  Cert.skipEven,
  Cert.skipPrimePow 167 0,
  Cert.skipEven,
  Cert.skipPrimePow 13 1,
  Cert.skipEven,
  Cert.steps [Step.lucasP 163 8 [[98,57],[128,141,145,101,70,71]] [], Step.lucasP 149 8 [[90],[78],[81,111]] [[129,45,22,92,28,145,78,0,112,48,131,127,110,85,57,72,121,93]], Step.qNoFac 353 2],
  Cert.skipEven,
  Cert.skipPrimePow 173 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 173 2 [[27],[154]] [], Step.lucasP 167 2 [] [[11,43,137,28,149,95,28,128]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 173 4 [[70,147,43,32]] [], Step.lucasP 139 4 [[80,23,50]] [[41,138,5,71,62,34,16,26,23,51,101,3,134,64,50,111,47,107,38,125,48,39,87,43,56,49,84,48,49,128,92,122,25,102,58]]],
  Cert.skipEven,
  Cert.skipPrimePow 179 0,
  Cert.skipEven,
  Cert.skipPrimePow 181 0
]

lemma certs5_len : certs5.length = 30 := rfl

set_option maxRecDepth 2500 in
lemma check_5 : checkAllGo 152 certs5 = true := by decide +kernel

def certs6 : List Cert := [
  Cert.skipEven,
  Cert.steps [Step.lucasP 181 2 [[6,8]] [], Step.lucasP 179 2 [] [[70,141,37,32]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 181 4 [[146],[179,27,67]] [], Step.lucasP 173 4 [] [[166,68,98,66,70,87,28,82,11,65,13,115]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 181 6 [[21],[18,108],[103,82,124]] [], Step.lucasP 179 6 [[171],[178,101],[132,82,68,110,35]] [], Step.lucasP 167 6 [[13],[111,106]] [[66,43,45,24,137,11,146,32,69,79,58,86,160,145,139,138,13]], Step.lucasP 163 3 [] [[85,50,1,114,143,152,12,78,128,50,112,110,27,84,135,93,55,4,99,79,114,59,4,11]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 181 8 [[159],[139,2,47,75,69,40,150]] [], Step.lucasP 179 8 [[44,105],[82,81,144,16,59,100,162,95]] [], Step.lucasP 173 8 [[123,77],[24,123,92,110,149]] [[112,69,112,94,63,3,76,24,113]]],
  Cert.skipEven,
  Cert.skipPrimePow 191 0,
  Cert.skipEven,
  Cert.skipPrimePow 193 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 193 2 [[6,8]] [], Step.lucasP 179 2 [[63]] [[54,178,56,129,109,161,124,3,129,33,127,95,166,117,91]]],
  Cert.skipEven,
  Cert.skipPrimePow 197 0,
  Cert.skipEven,
  Cert.skipPrimePow 199 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 199 2 [[76],[131]] [], Step.lucasP 197 2 [[131]] [[184,183,98]], Step.lucasP 173 1 [] [[33,150,98,86,84,134,143,21,87,6,36,10,126,101,16,25,131,93,107,39,74,19,82,156,105,171,89,11]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 199 4 [[116],[115],[10,0]] [], Step.lucasP 193 4 [[177]] [[81,93,175,188,113,126,191,166,23]], Step.lucasP 191 1 [] [[169,4,109,140,57,71,5,74,141,12,160,97]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 199 6 [[79],[62,148],[187,105,44]] [], Step.lucasP 197 6 [] [[65,190,47,105,23,74,173,128]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 199 8 [[117,139],[34,93,135],[132,62,53]] [], Step.lucasP 197 8 [[30]] [[196,113,76,96,80,60,64,155,170]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 199 10 [[84,32,113,145,165,25,112,47,11,1]] [], Step.lucasP 197 10 [[153,68,129,108,123,84],[185,117,89,132,12,7]] []],
  Cert.skipEven,
  Cert.skipPrimePow 211 0
]

lemma certs6_len : certs6.length = 30 := rfl

lemma check_6 : checkAllGo 182 certs6 = true := by decide +kernel

def certs7 : List Cert := [
  Cert.skipEven,
  Cert.steps [Step.lucasP 211 2 [[6,8]] [], Step.lucasP 193 2 [[117]] [[12,137,147,15,7,150,109,184,7,124,65,98,45,69,177,101,57,45,104]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 211 4 [[70,109,5,32]] [], Step.lucasP 199 4 [[32],[63],[107]] [[76,80,64,140,117,34,5,57,15,13,64,57,111]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 211 6 [[68],[81,11],[42,19,204]] [], Step.lucasP 197 6 [[158],[143,11]] [[1,52,34,3,177,124,113,134,18,84,117,49,101,15,18,124,40]], Step.lucasP 191 3 [[128,97],[73,145],[58,85,147]] [[83,35,95,187,91,163,25,184,95,39,41,22,8,177,176,29,151,73,8]], Step.lucasP 179 3 [[93]] [[11,17,19,138,158,47,60,24,106,63,18,43,116,41,90,94,28,88,42,151,16,101,81,142,138,102,168,144,107,6,79,59,7,161,55,92,110]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 211 8 [[163],[98],[144,202],[16,164,28,87]] [], Step.lucasP 199 8 [[56,164,114,152,46,94,116]] [[31,115,165,154,23,134,148,167,149,118,2,51,87]], Step.lucasP 193 7 [[49]] [[17,76,3,124,97,177,56,127,161,149,139,168,81,160,81,162,101,50,43,21,52,164,142,167,145]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 211 10 [[175,23,39],[145,68,87],[152,87,186,74]] [], Step.lucasP 199 10 [[175,187,58]] [[110,176,37,49,5,153,95,173,182,55,41,88,86,28,146,104,131,141,114]], Step.lucasP 197 3 [[36]] [[83,175,64,139,75,165,87,107,61,180,140,52,8,144,42,67,150,118,106,179,182,28,131]]],
  Cert.skipEven,
  Cert.skipPrimePow 223 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 223 2 [[6,8]] [], Step.lucasP 197 2 [[11]] [[164,76,55,152,135,138,174,94,4,56,26,5,38,58,179,19,109,178,192,72,94,161,30,135,114,169,178]]],
  Cert.skipEven,
  Cert.skipPrimePow 227 0,
  Cert.skipEven,
  Cert.skipPrimePow 229 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 229 2 [[6,8]] [], Step.lucasP 223 2 [] [[159,216,112,183,26,57,21,128]]],
  Cert.skipEven,
  Cert.skipPrimePow 233 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 233 2 [[6,8]] [], Step.lucasP 223 2 [[75]] [[87,69,153,186,30,182,42,87,96,126,213]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 233 4 [[70,87,216,32]] [], Step.lucasP 229 4 [[49]] [[43,84,159,34,148,146,79]]],
  Cert.skipEven,
  Cert.skipPrimePow 239 0,
  Cert.skipEven,
  Cert.skipPrimePow 241 0
]

lemma certs7_len : certs7.length = 30 := rfl

lemma check_7 : checkAllGo 212 certs7 = true := by decide +kernel

def certs8 : List Cert := [
  Cert.skipEven,
  Cert.skipPrimePow 3 4,
  Cert.skipEven,
  Cert.steps [Step.lucasP 241 4 [[205],[65,13,68]] [], Step.lucasP 233 4 [[128],[6]] [[202,189,52,69,100,46,47,115,72,154]], Step.lucasP 227 1 [] [[137,90,122,3,109,121,169,135,173,86,37,62,48,110,169,165,168,194]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 241 6 [[98],[219],[34,221,195,237]] [], Step.lucasP 239 6 [[77,68],[133,13,80,111,69,60]] [], Step.lucasP 233 6 [[59],[128,183,196,1,190,173]] [[54,50,132,133,156,72,160]], Step.lucasP 229 6 [[171,137,206],[38,119,49,45,158]] [[74,39,129,2,140,133,92,57,226,55]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 241 8 [[232,162,30,190],[16,63,66,179]] [], Step.lucasP 239 8 [[35],[66],[212,115,124,210,143,84,80,99]] [], Step.lucasP 229 8 [[101,159],[82,117,152]] [[214,57,133,218,192,97,1,39,180,122,92,120,207,60,31]]],
  Cert.skipEven,
  Cert.skipPrimePow 251 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 251 2 [[6,8]] [], Step.lucasP 233 2 [] [[121,121,207,212,177,171,183,138,48,2,133,27,37,161,31,142,44,151,143,101]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 251 4 [[43],[236],[247,4]] [], Step.lucasP 241 4 [] [[222,61,23,96,18,57,18,143,5,227,153,125,40,151]]],
  Cert.skipEven,
  Cert.skipPrimePow 257 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 257 2 [[6,8]] [], Step.lucasP 241 2 [] [[17,232,16,152,210,143,157,226,229,21,79,158,209,92,203,183,192,166]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 257 4 [[183],[209],[32,154]] [], Step.lucasP 241 4 [] [[2,63,114,50,192,165,114,145,57,236,36,157,209,54,240,28,129,150,182,77]]],
  Cert.skipEven,
  Cert.skipPrimePow 263 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 263 2 [[6,8]] [], Step.lucasP 251 2 [[7]] [[75,135,122,142,113,177,56,75,211,226,237,54,134]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 263 4 [[72],[169,203,223]] [], Step.lucasP 233 4 [[104],[127,22]] [[64,185,48,78,205,152,82,104,98,14,37,135,96,128,2,147,9,63,130,127,106,88,20,86,53,16,89,13,57,212,89]], Step.lucasP 211 3 [[142,118],[60,167],[199,176],[167,175],[7,20,115]] [[86,83,10,103,1,196,107,120,210,197,18,179,57,120,171,146,43,13,160,143,131,57,73,189,84,76,7,189,152,47,37,193,23,180,28,33,151,89,99,97,90,116,13,85,35]], Step.lucasP 197 3 [[154]] [[183,194,123,11,191,191,149,162,114,131,94,111,142,17,108,9,186,30,68,191,57,169,96,172,150,96,165,95,140,164,129,42,115,10,187,79,37,1,186,178,43,69,35,110,19,78,162,34,59,146,187,50,40,74,183,17,150,13,157,122,188,41,103,185,85,0,62,136,190]]],
  Cert.skipEven,
  Cert.skipPrimePow 269 0,
  Cert.skipEven,
  Cert.skipPrimePow 271 0
]

lemma certs8_len : certs8.length = 30 := rfl

lemma check_8 : checkAllGo 242 certs8 = true := by decide +kernel

def certs9 : List Cert := [
  Cert.skipEven,
  Cert.steps [Step.lucasP 271 2 [[191],[88]] [], Step.lucasP 269 2 [[153]] [[171,168,148]], Step.lucasP 263 1 [] [[130,182,28,207,232,247,169,15,52,200]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 271 4 [[3],[204,129,29]] [], Step.lucasP 269 4 [[230,204],[134,114],[6,23]] [], Step.lucasP 263 4 [[226],[111,149]] [[65,261,113,241,57,253,22,254,176]]],
  Cert.skipEven,
  Cert.skipPrimePow 277 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 277 2 [[252],[33]] [], Step.lucasP 263 2 [] [[202,212,250,208,61,88,154,57,84,69,79,73,99,239,136,249]]],
  Cert.skipEven,
  Cert.skipPrimePow 281 0,
  Cert.skipEven,
  Cert.skipPrimePow 283 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 283 2 [[263],[28]] [], Step.lucasP 281 2 [[23]] [[113,9,9]], Step.lucasP 269 1 [] [[159,74,244,57,210,229,100,221,156,177,249,39,222,265,51,243]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 283 4 [[128],[246],[133,224]] [], Step.lucasP 281 4 [[274]] [[149,50,246,217,79]], Step.lucasP 277 1 [] [[274,96,205,122,38,164,112,197,239,200]]],
  Cert.skipEven,
  Cert.skipPrimePow 17 1,
  Cert.skipEven,
  Cert.steps [Step.lucasP 283 8 [[135,40,219,136,4,177,176,128]] [], Step.lucasP 271 8 [] [[253,30,155,196,26,239,266,45,199,108,35,146,222,50,19,57,79,119,71,258]]],
  Cert.skipEven,
  Cert.skipPrimePow 293 0,
  Cert.skipEven,
  Cert.steps [Step.lucasP 293 2 [[208],[93]] [], Step.lucasP 277 2 [] [[83,275,74,155,210,156,111,47,85,240,159,190,109,116,196,68,15,94]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 293 4 [[79],[237],[77],[225]] [], Step.lucasP 281 4 [[49]] [[167,277,180,273,142,108,258,3,46,142,214,220,53,207,182]], Step.lucasP 251 1 [] [[217,189,61,243,74,20,220,99,14,218,164,155,56,148,247,139,53,65,70,10,24,159,75,24,85,69,46,63,248,19,133,112,222,94,53,189,192,77,149,232,171,92,159,103,244,216]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 293 6 [[97],[79,135,164,259,268]] [], Step.lucasP 283 6 [[37],[70,34,112]] [[13,13,182,235,161,127,90,215,269,188,118,80]], Step.lucasP 263 1 [] [[4,40,252,48,188,109,157,140,206,178,209,232,195,44,229,114,130,61,146,114,41,91,180,39,51,89,232,212,245,249,160,246,11,175,198,225]]],
  Cert.skipEven,
  Cert.steps [Step.lucasP 293 8 [[289],[264,0,103],[116,114,194,29]] [], Step.lucasP 283 8 [[65],[78],[268,37],[11,67]] [[14,197,254,73,100,204,70,3,143,268,29,118]], Step.lucasP 281 5 [[237,195],[239,82,62],[262,15,279,207,50]] [[23,154,235,185,235,184,248,23,162,212]], Step.lucasP 277 5 [[240],[192],[158],[160]] [[114,241,192,40,133,217,96,70,149,181,98,267,37,50,199,37,214,147,4,125]], Step.lucasP 271 3 [[171]] [[15,142,6,257,205,55,78,221,234,202,136,136,242,113,42,74,89,245,164,62,145,232,202,77,187,43,240,160,3]]]
]

lemma certs9_len : certs9.length = 30 := rfl

lemma check_9 : checkAllGo 272 certs9 = true := by decide +kernel

end A002893Proof

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R2_H1_R1.H1 := by
  intro n h1 h2 hodd hnpp hn2p
  if c0 : n ≤ 31 then
    exact A002893Proof.checkAllGo_sound 2 A002893Proof.certs0 A002893Proof.check_0 n (by omega) (by rw [A002893Proof.certs0_len]; omega) (by omega) hodd hnpp hn2p
  else
  if c1 : n ≤ 61 then
    exact A002893Proof.checkAllGo_sound 32 A002893Proof.certs1 A002893Proof.check_1 n (by omega) (by rw [A002893Proof.certs1_len]; omega) (by omega) hodd hnpp hn2p
  else
  if c2 : n ≤ 91 then
    exact A002893Proof.checkAllGo_sound 62 A002893Proof.certs2 A002893Proof.check_2 n (by omega) (by rw [A002893Proof.certs2_len]; omega) (by omega) hodd hnpp hn2p
  else
  if c3 : n ≤ 121 then
    exact A002893Proof.checkAllGo_sound 92 A002893Proof.certs3 A002893Proof.check_3 n (by omega) (by rw [A002893Proof.certs3_len]; omega) (by omega) hodd hnpp hn2p
  else
  if c4 : n ≤ 151 then
    exact A002893Proof.checkAllGo_sound 122 A002893Proof.certs4 A002893Proof.check_4 n (by omega) (by rw [A002893Proof.certs4_len]; omega) (by omega) hodd hnpp hn2p
  else
  if c5 : n ≤ 181 then
    exact A002893Proof.checkAllGo_sound 152 A002893Proof.certs5 A002893Proof.check_5 n (by omega) (by rw [A002893Proof.certs5_len]; omega) (by omega) hodd hnpp hn2p
  else
  if c6 : n ≤ 211 then
    exact A002893Proof.checkAllGo_sound 182 A002893Proof.certs6 A002893Proof.check_6 n (by omega) (by rw [A002893Proof.certs6_len]; omega) (by omega) hodd hnpp hn2p
  else
  if c7 : n ≤ 241 then
    exact A002893Proof.checkAllGo_sound 212 A002893Proof.certs7 A002893Proof.check_7 n (by omega) (by rw [A002893Proof.certs7_len]; omega) (by omega) hodd hnpp hn2p
  else
  if c8 : n ≤ 271 then
    exact A002893Proof.checkAllGo_sound 242 A002893Proof.certs8 A002893Proof.check_8 n (by omega) (by rw [A002893Proof.certs8_len]; omega) (by omega) hodd hnpp hn2p
  else
  exact A002893Proof.checkAllGo_sound 272 A002893Proof.certs9 A002893Proof.check_9 n (by omega) (by rw [A002893Proof.certs9_len]; omega) (by omega) hodd hnpp hn2p
