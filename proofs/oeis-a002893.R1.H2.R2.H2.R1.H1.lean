import OMAReductions.R_oeis_a002893_R1_H2_R2_H2_R1

-- Step oeis-a002893.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a002893.R1.H2.R2.H2.R1
-- Credit: @seionwon
-- Lucas (X+2)^p lifting idea inspired by merged Barrucand sieve proofs on main.

open Polynomial

namespace A002893Proof

private inductive Step where
  | lucasP (p D : ℕ) (sirs birs : List (List ℕ))
  | qNoRoot (q : ℕ)
  | qNoFac (q D : ℕ)

private inductive Cert where
  | skipOdd
  | skipPrimePow (p r : ℕ)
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
  | Cert.skipOdd => Nat.beq (n % 2) 1
  | Cert.skipPrimePow p r => isPrimeSmall p && Nat.beq n (p ^ (r + 1))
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
    (heven : Even n) (hnpp : ∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1))
    (hck : checkCert n c = true) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  cases c with
  | skipOdd =>
      unfold checkCert at hck
      have h1 : n % 2 = 1 := Nat.eq_of_beq_eq_true hck
      obtain ⟨k, hk⟩ := heven; omega
  | skipPrimePow p r =>
      unfold checkCert at hck
      have ⟨hp_b, heq_b⟩ := Bool.and_eq_true_iff.mp hck
      exact absurd (Nat.eq_of_beq_eq_true heq_b) (hnpp p r (isPrimeSmall_sound hp_b).1)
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
    Even n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    Irreducible (OMA.S_oeis_a002893.g n) := by
  intro k cs
  induction cs generalizing k with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons c cs ih =>
      intro hck n h1 h2 hn heven hnpp
      rw [checkAllGo_cons] at hck
      have ⟨hc, hcs⟩ := Bool.and_eq_true_iff.mp hck
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact checkCert_sound hn heven hnpp hc
      · exact ih (k + 1) hcs n (by omega) (by simp at h2; omega) hn heven hnpp

def certs0 : List Cert := [
  Cert.skipPrimePow 2 0,
  Cert.skipOdd,
  Cert.skipPrimePow 2 1,
  Cert.skipOdd,
  Cert.qIrred 31,
  Cert.skipOdd,
  Cert.skipPrimePow 2 2,
  Cert.skipOdd,
  Cert.qIrred 43,
  Cert.skipOdd,
  Cert.qIrred 83,
  Cert.skipOdd,
  Cert.qIrred 41,
  Cert.skipOdd,
  Cert.skipPrimePow 2 3,
  Cert.skipOdd,
  Cert.steps [Step.lucasP 17 1 [[2]] [], Step.lucasP 13 1 [] [[5,8,11,2,11]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 19 1 [[2]] [], Step.qNoRoot 79],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 19 3 [[8],[12,10]] [], Step.lucasP 17 3 [] [[14,16,11,5,16]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 23 1 [[2]] [], Step.lucasP 19 1 [] [[5,2,5,11,12]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 23 3 [[15],[9,3]] [], Step.lucasP 19 3 [] [[12,18,1,3,9,5,3]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 23 5 [[14],[2,21],[9,15]] [], Step.qNoFac 59 5],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 29 1 [[2]] [], Step.qNoRoot 67],
  Cert.skipOdd
]

lemma certs0_len : certs0.length = 30 := rfl

lemma check_0 : checkAllGo 2 certs0 = true := by decide +kernel

def certs1 : List Cert := [
  Cert.skipPrimePow 2 4,
  Cert.skipOdd,
  Cert.steps [Step.lucasP 29 5 [[3],[20],[19],[28,8]] [], Step.qNoFac 101 5],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 31 5 [[21,23],[12,20,27]] [], Step.lucasP 29 5 [[23]] [[8,5,5,11,22,17]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 37 1 [[2]] [], Step.lucasP 31 1 [] [[22,16,28,4,10,11,5]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 37 3 [[20,17,18]] [], Step.lucasP 29 3 [[6]] [[6,11,27,16,25,27,4,19,1,4]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 41 1 [[2]] [], Step.lucasP 37 1 [] [[30,11,2,8,13]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 43 1 [[2]] [], Step.lucasP 41 1 [] [[20,13,18]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 43 3 [[31],[27,30]] [], Step.qNoFac 103 3],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 47 1 [[2]] [], Step.lucasP 37 1 [] [[27,2,19,5,30,9,26,1,8,20,20]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 47 3 [[31],[34,34]] [], Step.lucasP 41 3 [[20]] [[12,16,17,22,18,6,16,19]], Step.qNoRoot 127],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 43 9 [[1],[8],[14],[21,10,19,23,16,10]] [], Step.lucasP 41 9 [[4],[25,29,29],[22,27,22,32,13,38,4]] [], Step.lucasP 37 8 [[7,26,5,17]] [[18,14,34,26,10,32,9,19,12,28,26]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 53 1 [[2]] [], Step.lucasP 41 1 [] [[7,5,22,10,24,1,19,13,19,7,20,14,10]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 53 3 [[50],[11,21]] [], Step.lucasP 43 3 [] [[18,41,13,22,26,31,1,35,32,32,28,40,37]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 53 5 [[51],[47],[34],[24,24]] [], Step.lucasP 47 5 [] [[9,20,45,45,1,10,7,23,5,8,7]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 59 1 [[2]] [], Step.lucasP 43 1 [] [[4,15,5,39,8,25,13,33,42,1,9,11,33,12,33,36,19]]],
  Cert.skipOdd
]

lemma certs1_len : certs1.length = 30 := rfl

lemma check_1 : checkAllGo 32 certs1 = true := by decide +kernel

def certs2 : List Cert := [
  Cert.steps [Step.lucasP 61 1 [[2]] [], Step.lucasP 47 1 [] [[36,9,36,31,36,22,29,13,16,43,2,45,35,21,27]]],
  Cert.skipOdd,
  Cert.skipPrimePow 2 5,
  Cert.skipOdd,
  Cert.steps [Step.lucasP 61 5 [[34],[47,44],[21,33]] [], Step.lucasP 53 5 [[31,52,3],[49,11,6]] [[42,45,28,15,19,19,11]], Step.lucasP 47 3 [] [[17,19,9,31,34,37,6,35,42,35,29,41,16,22,27,40,41,42,17]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 67 1 [[2]] [], Step.lucasP 61 1 [] [[16,14,51,45,39,23,37]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 67 3 [[20,54,18]] [], Step.lucasP 61 3 [[51]] [[18,16,2,6,0,10,41,50]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 71 1 [[2]] [], Step.lucasP 67 1 [] [[51,8,57,64,50]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 73 1 [[2]] [], Step.lucasP 71 1 [] [[20,54,18]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 73 3 [[20,54,18]] [], Step.lucasP 71 3 [[27]] [[33,11,50,23]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 73 5 [[11],[3,46,25,39]] [], Step.lucasP 71 5 [] [[24,49,17,53,5,19,27]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 79 1 [[2]] [], Step.lucasP 73 1 [] [[1,16,26,48,45,18,25]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 79 3 [[20,54,18]] [], Step.lucasP 73 3 [] [[2,30,55,41,60,41,11,38,16]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 83 1 [[2]] [], Step.lucasP 67 1 [] [[39,13,31,26,59,33,49,62,18,56,36,38,30,57,57,24,42]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 83 3 [[16],[22,2]] [], Step.lucasP 79 3 [[32,24]] [[48,26,45,48,74]], Step.lucasP 73 2 [[25]] [[70,7,59,8,6,31,36,37,41,21,63,21]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 83 5 [[8],[46,29],[7,13]] [], Step.lucasP 79 5 [[16],[64,56,77],[41,37,50,71,69]] [], Step.lucasP 67 5 [[40],[45,41]] [[26,40,22,62,50,30,20,13,33,3,54,24,39,6,16,13,49,64]], Step.lucasP 61 3 [[26]] [[59,14,22,25,25,43,39,50,20,33,11,4,12,27,59,42,37,55,45,4,58,19,57,56,47,29]], Step.qNoRoot 179],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 89 1 [[2]] [], Step.lucasP 73 1 [] [[36,12,31,28,70,22,42,51,2,22,24,8,47,32,68,16,67]]],
  Cert.skipOdd
]

lemma certs2_len : certs2.length = 30 := rfl

lemma check_2 : checkAllGo 62 certs2 = true := by decide +kernel

def certs3 : List Cert := [
  Cert.steps [Step.lucasP 89 3 [[35],[26,72]] [], Step.lucasP 83 3 [[68],[28]] [[70,18,14,71,74,34,66]], Step.lucasP 71 2 [[68,14]] [[45,27,20,49,32,1,36,64,46,13,21,22,18,61,18,42,21,46,16]], Step.lucasP 67 2 [[24]] [[34,17,20,33,51,6,26,30,7,35,29,21,39,27,28,65,12,42,12,29,40,39,36,20]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 89 5 [[74,59,42,66,50]] [], Step.lucasP 83 5 [[28],[31,1]] [[55,24,19,71,0,54,45,47]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 89 7 [[71],[29],[79,83],[7,20,4]] [], Step.lucasP 83 7 [[71,24],[14,76],[63,14,12,41],[59,24,37,50,31]] [], Step.lucasP 79 7 [[29,37],[27,58,33],[68,20,50,15,17],[30,3,43,75,54,18,17]] [], Step.lucasP 71 7 [[25],[66],[36]] [[13,68,61,57,33,27,23,67,60,61,59,35,45,55,45,53,41,0,68,55,36,58]], Step.lucasP 67 2 [[21]] [[22,2,23,62,61,22,10,18,25,10,20,62,11,32,56,11,14,37,50,30,63,1,49,65,40,42,55,53]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 97 1 [[2]] [], Step.lucasP 83 1 [] [[65,23,77,36,34,48,38,52,36,69,11,48,45,82,35]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 97 3 [[22],[45,93]] [], Step.lucasP 89 3 [[41,59]] [[33,70,78,37,16,3,35,14,5]], Step.lucasP 73 2 [] [[2,5,15,44,27,33,62,61,65,3,3,35,26,44,6,60,58,42,72,22,6,32,68,1,62,8,71]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 101 1 [[2]] [], Step.lucasP 83 1 [] [[67,2,63,52,38,77,11,37,56,81,65,74,10,61,26,9,55,67,58]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 103 1 [[2]] [], Step.lucasP 97 1 [] [[37,74,67,2,56,27,1]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 103 3 [[20,54,18]] [], Step.lucasP 79 3 [[44]] [[74,34,69,25,60,60,44,56,34,68,36,15,63,50,64,57,38,7,31,0,77,49,62,23,39,71]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 107 1 [[2]] [], Step.lucasP 79 1 [] [[52,26,3,6,53,47,34,54,11,33,46,61,2,2,13,2,42,11,7,14,3,46,29,9,41,54,21,15,23]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 109 1 [[2]] [], Step.lucasP 83 1 [] [[56,22,51,19,21,59,50,12,32,2,49,62,10,48,77,28,42,81,59,73,4,59,33,48,32,8,47]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 109 3 [[67],[67,60]] [], Step.lucasP 107 3 [[69,42],[106,88,8]] [], Step.lucasP 103 3 [[42,21,33]] [[5,32,64,69,99,26]], Step.lucasP 101 3 [[72,95],[6,75]] [[45,99,47,96,51,20,72]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 113 1 [[2]] [], Step.lucasP 109 1 [] [[34,6,38,55,50]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 113 3 [[95],[24,36]] [], Step.lucasP 109 3 [[38],[58]] [[34,61,16,32,2]], Step.lucasP 107 2 [] [[42,76,96,20,22,18,94,72,55]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 113 5 [[26,55,79,35,50]] [], Step.lucasP 107 5 [[99]] [[96,43,27,1,93,43,65,35,34,36]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 113 7 [[42,76,53,96,92,47,98]] [], Step.lucasP 103 7 [[1,64,57],[28,81,37,77,1,41]] [[26,97,5,91,62,95,43,68]]],
  Cert.skipOdd
]

lemma certs3_len : certs3.length = 30 := rfl

lemma check_3 : checkAllGo 92 certs3 = true := by decide +kernel

def certs4 : List Cert := [
  Cert.steps [Step.lucasP 113 9 [[49,32],[109,105,0,69,40,64,17]] [], Step.lucasP 109 9 [[21,4],[21,35],[73,16,18,51,91,19,2,27,81]] [], Step.lucasP 107 9 [[65],[92,76,86,63,102,20],[103,102,14,45,63,95,18,44]] [], Step.lucasP 97 9 [[6],[82],[16,53]] [[21,83,44,85,27,78,19,44,96,34,63,58,95,32,17,55,13,79,74,62,42]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 113 11 [[86,8,11,96,12,79,1,20,66,70,16]] [], Step.lucasP 107 11 [[18,79,104,75,88,12,92,61],[59,94,15,80,104,92,7,60,89]] []],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 113 13 [[12],[75],[62,36,55],[58,41,67,23,52,41,13,83]] [], Step.lucasP 109 13 [[78,1,61,6,83],[69,1,39,8,23,104,42,84,39,5,16,59]] [], Step.lucasP 107 12 [[38],[40,43]] [[40,59,41,54,68,47,9,26,48,83,11,40,64,88,85,106]]],
  Cert.skipOdd,
  Cert.skipPrimePow 2 6,
  Cert.skipOdd,
  Cert.steps [Step.lucasP 127 3 [[112],[77],[83]] [], Step.lucasP 113 3 [[21,88]] [[51,32,95,2,50,26,73,71,85,93,18,66,44,35,38]], Step.lucasP 109 2 [[92]] [[6,39,30,41,69,40,102,78,50,74,71,103,78,2,50,57,6,31,80,27]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 131 1 [[2]] [], Step.lucasP 113 1 [] [[15,100,65,47,92,31,107,46,27,85,64,12,19,55,95,12,89,70,44]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 131 3 [[20,54,18]] [], Step.lucasP 127 3 [[6,32]] [[64,8,96,20,66]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 131 5 [[55],[53,48],[91,78]] [], Step.lucasP 113 5 [[38]] [[108,61,11,45,26,93,78,64,50,81,14,89,3,38,45,22,65,0,47,83,79,3]], Step.lucasP 107 1 [] [[28,79,103,81,84,16,13,29,18,106,95,92,41,64,42,33,32,1,73,70,75,61,94,91,97,95,91,15,77]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 137 1 [[2]] [], Step.lucasP 109 1 [] [[55,30,50,65,69,63,44,86,71,25,48,85,92,81,86,26,83,21,83,15,77,50,42,99,63,77,16,59,47]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 139 1 [[2]] [], Step.lucasP 137 1 [] [[20,54,18]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 139 3 [[20,54,18]] [], Step.lucasP 137 3 [[64]] [[81,101,126,123]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 139 5 [[97],[65,116],[94,115]] [], Step.lucasP 137 5 [[59,72,115],[93,85,8,120]] [], Step.lucasP 131 4 [[43],[48,3]] [[25,111,29,115,83,39,13,24,101,30]], Step.lucasP 127 3 [[58,56],[52,69]] [[63,23,40,14,37,105,28,105,38,78,104,85,72]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 139 7 [[25],[37,64],[137,60,69,9]] [], Step.lucasP 137 7 [[39],[119],[109],[63,79,125,80,111,32]] [], Step.lucasP 131 7 [[69,117],[2,63,107,95]] [[60,39,65,84,54,73,118,80,107]], Step.lucasP 127 6 [[125,54],[76,49],[1,68,94],[10,35,51,104,111]] [[120,14,54,53,105,31,33]], Step.lucasP 113 2 [] [[69,72,32,41,108,49,68,95,77,57,87,109,17,82,49,50,42,93,65,104,3,10,110,106,53,55,58,45,22,47,27,78,31]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 139 9 [[107],[92],[79,110],[25,15,50,119,131]] [], Step.lucasP 131 9 [[121],[119,121],[28,122,55,65,116],[97,48,31,27,54,128,81,61,89]] [], Step.lucasP 127 9 [[112,70,20,101,123,50,55,20,64]] [[86,110,17,28,90,58,78,28,20,17,11,56]], Step.lucasP 113 9 [[66],[112,8,31,21,83]] [[100,18,7,19,34,110,80,48,13,17,108,9,40,30,53,42,34,100,90,37,18,60,5,63,71,71,40,7,41]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 149 1 [[2]] [], Step.lucasP 139 1 [] [[7,106,17,110,71,21,31,101,37,80,103]]],
  Cert.skipOdd
]

lemma certs4_len : certs4.length = 30 := rfl

lemma check_4 : checkAllGo 122 certs4 = true := by decide +kernel

def certs5 : List Cert := [
  Cert.steps [Step.lucasP 151 1 [[2]] [], Step.lucasP 149 1 [] [[20,54,18]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 151 3 [[145],[73],[102]] [], Step.lucasP 149 3 [[68]] [[30,148,36,131]], Step.lucasP 139 1 [] [[53,62,36,59,66,9,109,93,136,90,24,104,107,125,33]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 151 5 [[62],[43],[25],[122,71]] [], Step.lucasP 149 5 [[1,138,145],[5,35,85,102]] [], Step.lucasP 137 4 [[96]] [[106,60,123,29,56,80,131,103,124,2,4,87,32,95,134,55,133,78]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 157 1 [[2]] [], Step.lucasP 151 1 [] [[110,127,147,133,38,79,98]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 157 3 [[20,54,18]] [], Step.lucasP 151 3 [[73]] [[31,26,4,25,128,37,71,89]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 157 5 [[69],[147,137,27,138]] [], Step.lucasP 151 5 [[71],[3,34]] [[126,26,127,26,101,44,140,137]], Step.lucasP 139 1 [] [[7,49,75,58,133,3,138,25,111,39,47,114,66,77,72,17,66,15,51,76,66,136,85]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 163 1 [[2]] [], Step.lucasP 157 1 [] [[135,60,133,28,8,134,98]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 163 3 [[13],[143],[25]] [], Step.lucasP 157 3 [[66]] [[4,133,125,41,41,79,27,96]], Step.lucasP 131 1 [] [[49,4,45,47,32,29,40,117,54,62,128,114,122,29,103,34,85,129,123,33,9,63,99,51,103,114,68,2,79,109,5,126,107,116,92]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 167 1 [[2]] [], Step.lucasP 151 1 [] [[125,23,73,32,124,130,70,35,149,35,10,44,3,120,5,142,125]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 167 3 [[20,54,18]] [], Step.lucasP 139 3 [[74]] [[116,56,28,33,25,80,128,50,17,106,15,11,130,127,30,35,135,17,13,2,124,87,12,106,84,15,138,73,87,41]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 167 5 [[158],[78],[81,108,148]] [], Step.lucasP 157 5 [[42],[139,42,155,155],[106,115,35,132,118],[153,12,61,19,135]] [], Step.lucasP 151 5 [[100],[48,131]] [[14,90,30,44,97,29,90,117,124,88,37,6,57,37,24,95,52,47]], Step.lucasP 149 1 [] [[46,113,95,71,96,51,101,104,141,109,47,53,111,4,86,11,110,82,7,44,118,81,15]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 173 1 [[2]] [], Step.lucasP 139 1 [] [[12,78,87,43,101,40,21,41,119,122,106,50,125,6,85,3,56,88,110,78,97,15,4,39,66,106,33,95,38,93,46,21,100,91,87]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 173 3 [[168],[169,23]] [], Step.lucasP 167 3 [[60],[128]] [[72,60,1,92,165,141,141]], Step.lucasP 163 2 [[36,67]] [[142,159,56,40,24,138,43,128,140,55,108]], Step.lucasP 151 2 [] [[128,17,66,44,42,71,53,35,55,26,122,94,95,70,65,96,141,106,20,9,111,135,38,24,42]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 173 5 [[56,126],[91,86,97]] [], Step.lucasP 167 5 [[150],[146,79,59,67]] [[139,83,48,76,111,25]], Step.lucasP 151 5 [[37,57,98],[139,82,91]] [[18,141,127,1,77,95,114,78,113,11,15,136,130,2,87,116,19,6,11,11,61]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 179 1 [[2]] [], Step.lucasP 167 1 [] [[7,17,58,1,39,25,117,115,11,155,155,98,4]]],
  Cert.skipOdd
]

lemma certs5_len : certs5.length = 30 := rfl

lemma check_5 : checkAllGo 152 certs5 = true := by decide +kernel

def certs6 : List Cert := [
  Cert.steps [Step.lucasP 181 1 [[2]] [], Step.lucasP 179 1 [] [[20,54,18]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 181 3 [[7],[158,11]] [], Step.lucasP 179 3 [[178,120],[106,51,109]] [], Step.lucasP 167 3 [[1]] [[157,50,45,2,155,116,145,137,24,53,112,0,38,29,12,76]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 181 5 [[150],[142],[108,8,120]] [], Step.lucasP 179 5 [[5],[55],[170,164,177,91,38]] [], Step.lucasP 163 5 [[43,64],[137,118,14,38,20]] [[146,156,4,107,2,158,10,139,38,89,129,61,38,53,142,159]], Step.lucasP 157 5 [[89],[122],[49,133]] [[69,75,28,63,137,126,42,133,117,1,28,145,16,91,42,133,135,78,10,27,65,27,57,91,82]], Step.lucasP 151 2 [] [[115,68,107,126,85,24,86,87,64,47,74,127,104,85,38,111,104,140,36,41,51,97,43,28,120,140,60,135,43,85,108,96,22,33,34]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 181 7 [[62],[32,105,153,99,52,36]] [], Step.lucasP 179 7 [[64]] [[122,76,56,131,131,114,72,98]], Step.lucasP 167 1 [] [[92,126,122,103,58,131,74,84,127,15,116,94,129,128,45,81,19,95,52,72,47]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 181 9 [[35],[155],[50,108,64,112,84,69,153]] [], Step.lucasP 179 9 [[82,145],[168,159,105,123,130,64,145,65,97]] [], Step.lucasP 173 9 [[53,58,38,84,25,63]] [[125,43,43,168,117,129,164,26,147,137,169]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 191 1 [[2]] [], Step.lucasP 181 1 [] [[75,166,149,158,72,131,118,4,52,50,61]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 193 1 [[2]] [], Step.lucasP 179 1 [] [[58,153,94,124,81,50,69,153,5,168,92,85,51,99,92]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 193 3 [[20,54,18]] [], Step.lucasP 191 3 [] [[61,31,90,27,50]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 197 1 [[2]] [], Step.lucasP 193 1 [] [[59,13,70,21,50]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 199 1 [[2]] [], Step.lucasP 181 1 [] [[100,170,76,21,40,168,112,27,67,70,47,58,90,2,77,75,108,57,179]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 199 3 [[52],[31,165]] [], Step.lucasP 197 3 [[161,84],[190,143,163]] [], Step.lucasP 193 3 [] [[177,77,187,11,55,26,37,56,162]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 199 5 [[5],[61],[100,157,183]] [], Step.lucasP 197 5 [[29]] [[64,17,41,82,54,69]], Step.lucasP 181 1 [] [[145,165,73,53,52,102,174,83,74,49,19,119,94,80,134,112,104,6,66,145,12,153,153]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 199 7 [[49,103,90,180,23,59,98]] [], Step.lucasP 197 7 [[11,78,177,88],[86,30,177,102,74]] []],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 199 9 [[141],[112],[1],[99,147],[1,93,184,159]] [], Step.lucasP 197 9 [[80,111,193,160,89],[12,2,141,19,39,153]] [], Step.lucasP 193 6 [[178,147,36],[15,122,85,134]] [[62,33,8,146,162,166,177,87]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 199 11 [[117],[35,57,0],[107,99,104],[61,86,190,21]] [], Step.lucasP 197 11 [[122,34],[80,157,120,24,104],[33,134,155,174,100,3]] [], Step.lucasP 193 11 [[157],[29,118,105]] [[71,66,120,102,152,121,152,64,69,33,80,1,123]]],
  Cert.skipOdd
]

lemma certs6_len : certs6.length = 30 := rfl

lemma check_6 : checkAllGo 182 certs6 = true := by decide +kernel

def certs7 : List Cert := [
  Cert.steps [Step.lucasP 211 1 [[2]] [], Step.lucasP 193 1 [] [[167,73,175,126,72,121,170,91,66,147,59,47,7,41,64,164,127,9,143]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 211 3 [[20,54,18]] [], Step.lucasP 199 3 [[66,196]] [[184,41,146,181,170,149,96,134,78,161,4,181,55]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 211 5 [[91],[41],[67],[163,62]] [], Step.lucasP 199 5 [[30,30,46,84]] [[162,120,114,107,44,180,80,193,50,71,39,182,96]], Step.lucasP 197 4 [[185,180]] [[152,71,19,11,80,116,7,166,156,27,115,147,135,66,33,83,148]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 211 7 [[17],[53,113,78],[38,78,3]] [], Step.lucasP 199 7 [[184,54],[124,86],[167,2,90],[172,90,3,11,91],[7,189,37,47,28,71,3]] [], Step.lucasP 193 7 [[5],[3],[54,147,56,55]] [[75,160,53,130,135,126,68,57,26,133,76,63,80,28,47,22,27,157,29]], Step.lucasP 173 4 [[9]] [[130,39,20,149,165,78,7,156,36,32,91,22,97,69,140,0,153,66,98,125,124,73,19,36,74,83,134,95,95,102,3,140,150,23,74,38,33,128,136,11,62,123,118,62]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 211 9 [[137],[33,127,56,77,7,160,131,25]] [], Step.lucasP 199 9 [[183],[10,52]] [[150,121,149,174,113,62,23,56,26,197,70,149,156,152,186,163,146,50]], Step.lucasP 197 1 [] [[21,35,190,150,22,46,174,37,178,69,134,85,65,71,29,22,54,169,29,105,80,101,73]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 211 11 [[17,83,32],[140,162,153,131,48,2,164,210]] [], Step.lucasP 199 11 [[161],[50],[91]] [[127,159,80,15,67,101,149,74,77,50,78,30,135,181,31,176,35,48,136,159]], Step.lucasP 193 3 [[47]] [[94,43,160,64,140,56,0,27,17,104,168,29,177,58,3,93,147,71,10,81,63,190,126,181,142,117,53,91]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 223 1 [[2]] [], Step.lucasP 211 1 [] [[199,207,45,63,12,192,16,53,146,150,37,1,127]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 223 3 [[160],[28,81]] [], Step.lucasP 211 3 [[68,169]] [[19,207,202,90,194,43,82,12,205,70,135,25,70]], Step.lucasP 197 2 [[80]] [[54,175,28,90,73,152,142,170,23,50,68,155,66,13,175,93,110,184,88,165,178,1,172,55,90,191,163,26]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 227 1 [[2]] [], Step.lucasP 197 1 [] [[165,179,149,185,33,142,111,93,67,3,156,70,42,38,93,190,138,72,171,133,19,166,196,1,19,33,173,172,113,105,149]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 229 1 [[2]] [], Step.lucasP 227 1 [] [[20,54,18]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 229 3 [[61],[158,186]] [], Step.lucasP 227 3 [[50,209],[114,185,68]] [], Step.lucasP 211 3 [[112],[28,103,161]] [[117,70,78,86,79,50,190,132,1,41,157,169,161,53,203,28,187]], Step.lucasP 197 3 [] [[73,178,171,147,91,38,128,30,4,169,99,6,69,17,53,39,188,71,7,133,24,79,114,187,85,166,138,62,182,23,160,158,108,96,86]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 233 1 [[2]] [], Step.lucasP 229 1 [] [[23,147,168,142,50]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 233 3 [[45],[104,206]] [], Step.lucasP 229 3 [[175]] [[140,148,116,102,91,152]], Step.lucasP 211 1 [] [[194,39,114,176,199,122,148,168,71,60,41,99,201,124,161,166,7,90,36,59,162,37,169,51,195]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 233 5 [[174,188],[130,41,95]] [], Step.lucasP 229 5 [[29,84,106]] [[192,133,145,173,153,56]], Step.lucasP 227 3 [[214,94]] [[216,3,131,117,160,22,188,165,148]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 239 1 [[2]] [], Step.lucasP 233 1 [] [[170,74,224,6,35,83,98]]],
  Cert.skipOdd
]

lemma certs7_len : certs7.length = 30 := rfl

lemma check_7 : checkAllGo 212 certs7 = true := by decide +kernel

def certs8 : List Cert := [
  Cert.steps [Step.lucasP 241 1 [[2]] [], Step.lucasP 193 1 [] [[110,161,8,127,24,151,67,186,83,135,68,182,186,1,47,75,102,16,108,125,177,107,67,89,41,40,181,164,3,22,30,99,54,150,169,32,67,90,35,121,75,17,97,152,161,141,160,14,170]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 241 3 [[90],[213],[197]] [], Step.lucasP 239 3 [] [[13,77,88,122,50]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 241 5 [[86],[87,95,81,205]] [], Step.lucasP 239 5 [[223],[171],[26,164,182,116,182]] [], Step.lucasP 233 5 [] [[179,125,171,64,93,91,107,217,167,212,27,156,105]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 241 7 [[58,209,31,195,159,236,98]] [], Step.lucasP 239 7 [[6,174,45],[128,202,100],[77,196,17]] []],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 241 9 [[146],[214],[96,190,141,136,118,94,43]] [], Step.lucasP 227 9 [[116],[94,138,125],[154,9,218,221,121]] [[43,3,23,20,16,164,129,157,13,10,83,199,6,15]], Step.lucasP 223 9 [[185],[58,147]] [[145,106,43,14,127,221,135,21,55,173,190,9,51,219,151,132,11,105,163,74,82,64,53,11]], Step.lucasP 197 1 [] [[89,169,17,114,185,164,45,155,151,59,123,174,118,54,26,171,13,140,117,10,137,113,179,192,113,35,63,148,52,1,57,152,107,142,107,108,97,34,164,147,96,121,26,87,15,196,6,161,142,171,67,6,102]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 251 1 [[2]] [], Step.lucasP 239 1 [] [[37,187,52,44,173,21,79,104,92,41,204,176,99]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 251 3 [[49],[67,220]] [], Step.lucasP 241 3 [[151,66,77]] [[91,47,112,117,170,201,194,232,194,20]], Step.lucasP 239 3 [] [[67,153,191,113,151,71,112,47,140,181,76,104,64,186,211]]],
  Cert.skipOdd,
  Cert.skipPrimePow 2 7,
  Cert.skipOdd,
  Cert.steps [Step.lucasP 257 1 [[2]] [], Step.lucasP 211 1 [] [[58,42,162,149,65,54,189,169,44,159,56,2,64,24,73,93,205,79,175,137,55,203,84,157,76,79,180,196,4,57,6,33,77,103,188,146,203,15,195,8,134,137,155,125,13,47,198]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 257 3 [[20,54,18]] [], Step.lucasP 251 3 [[238,105]] [[25,23,176,51,131,47,57]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 257 5 [[223],[73],[108,83,11]] [], Step.lucasP 251 5 [[238],[218],[48],[122]] [[226,48,146,133,77,33,118]], Step.lucasP 233 4 [[229],[199,12]] [[106,160,120,65,160,46,71,169,62,108,59,108,4,194,145,8,75,171,178,119,24,130,82,223,135,43]], Step.lucasP 223 3 [[156]] [[55,184,43,150,207,152,7,221,6,160,196,150,21,191,96,159,105,71,186,214,14,160,108,6,179,24,222,29,131,48,61,78,117,207,135,199,128,210]], Step.qNoRoot 547],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 263 1 [[2]] [], Step.lucasP 257 1 [] [[91,44,108,169,85,76,98]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 263 3 [[9],[236,9]] [], Step.lucasP 257 3 [] [[47,78,230,168,33,52,27,66,162]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 263 5 [[252,172,159,74,50]] [], Step.lucasP 251 5 [[160,208,214],[130,42,196,110]] [[145,117,83,246,228,206,105,243,218,3]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 269 1 [[2]] [], Step.lucasP 263 1 [] [[13,40,146,12,41,16,98]]],
  Cert.skipOdd
]

lemma certs8_len : certs8.length = 30 := rfl

lemma check_8 : checkAllGo 242 certs8 = true := by decide +kernel

def certs9 : List Cert := [
  Cert.steps [Step.lucasP 271 1 [[2]] [], Step.lucasP 263 1 [] [[228,201,16,237,259,145,152,149,162]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 271 3 [[126],[112,163]] [], Step.lucasP 269 3 [[189]] [[91,218,240,130]], Step.lucasP 251 1 [] [[242,214,28,82,88,56,230,61,233,39,205,129,241,25,191,12,51,146,225,134,155,24,54]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 271 5 [[210,162],[218,106,159]] [], Step.lucasP 269 5 [] [[204,84,35,208,21,225,98]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 277 1 [[2]] [], Step.lucasP 271 1 [] [[180,19,22,114,110,207,98]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 277 3 [[20,54,18]] [], Step.lucasP 269 3 [[75],[244]] [[216,192,154,199,145,52,194,203,192]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 281 1 [[2]] [], Step.lucasP 277 1 [] [[252,88,61,46,50]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 283 1 [[2]] [], Step.lucasP 277 1 [] [[108,125,55,157,124,153,98]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 283 3 [[26],[262,275]] [], Step.lucasP 271 3 [[192]] [[256,174,206,55,107,145,107,116,172,1,137,215,83,258]], Step.lucasP 263 1 [] [[9,191,120,255,178,240,67,29,259,112,249,13,72,142,125,97,24,118,155,148,164,74,6]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 283 5 [[252,52,19,34,50]] [], Step.lucasP 277 5 [[25],[202],[77]] [[140,214,68,26,195,47,65,215]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 283 7 [[208],[158,138,3,117,56,173]] [], Step.lucasP 281 7 [[218],[249,168,52],[241,67,3,142,173]] [], Step.lucasP 277 6 [] [[81,8,39,34,209,263,256,5,59,120,235,217,61]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 283 9 [[243,32,124],[58,148,94,281,202,38]] [], Step.lucasP 277 9 [[253],[232],[173,273,255,74],[162,89,153,240,104,230,228,108,168]] [], Step.lucasP 251 9 [[43],[198,71,32],[169,178,243,55,146,3,24],[66,98,50,52,189,113,207,9,103]] [[160,226,250,64,185,143,230,20,194,147,14,157,50,11,48,30,84,50,83,148,148]], Step.lucasP 241 9 [[152,145],[56,137,172,29,136,225,210,67]] [[20,154,169,160,100,207,240,154,109,226,217,224,81,51,7,163,72,155,179,232,50,167,18,62,46,26,168,214,101,139,1,206,134,88,55,163,225,169,235,153,170]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 293 1 [[2]] [], Step.lucasP 283 1 [] [[196,174,117,54,1,122,59,112,8,38,242]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 293 3 [[67],[114,244]] [], Step.lucasP 281 3 [[114,24],[66,42]] [[180,40,136,32,49,258,208,135,125,278,103]], Step.lucasP 271 2 [[23]] [[51,145,245,159,36,10,97,59,213,148,34,187,87,53,27,27,48,118,146,249,4,213,131,143]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 293 5 [[31],[184,172],[66,140]] [], Step.lucasP 283 5 [[260],[74,149,83]] [[110,240,227,96,48,124,275,135,80,79,107]], Step.lucasP 281 4 [[124],[237]] [[179,24,249,80,149,146,23,58,149,53,241,140,234,160,217]], Step.lucasP 277 1 [] [[223,225,144,113,72,161,220,202,254,104,120,71,15,162,169,61,83,116,114,65,51]]],
  Cert.skipOdd,
  Cert.steps [Step.lucasP 293 7 [[30,183,204],[173,73,61,187]] [], Step.lucasP 283 7 [[208],[203]] [[265,278,66,155,111,122,118,84,37,114,11,116,225,115,167]]],
  Cert.skipOdd
]

lemma certs9_len : certs9.length = 30 := rfl

lemma check_9 : checkAllGo 272 certs9 = true := by decide +kernel

end A002893Proof

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R2_H2_R1.H1 := by
  intro n h1 h2 heven hnpp
  if c0 : n ≤ 31 then
    exact A002893Proof.checkAllGo_sound 2 A002893Proof.certs0 A002893Proof.check_0 n (by omega) (by rw [A002893Proof.certs0_len]; omega) (by omega) heven hnpp
  else
  if c1 : n ≤ 61 then
    exact A002893Proof.checkAllGo_sound 32 A002893Proof.certs1 A002893Proof.check_1 n (by omega) (by rw [A002893Proof.certs1_len]; omega) (by omega) heven hnpp
  else
  if c2 : n ≤ 91 then
    exact A002893Proof.checkAllGo_sound 62 A002893Proof.certs2 A002893Proof.check_2 n (by omega) (by rw [A002893Proof.certs2_len]; omega) (by omega) heven hnpp
  else
  if c3 : n ≤ 121 then
    exact A002893Proof.checkAllGo_sound 92 A002893Proof.certs3 A002893Proof.check_3 n (by omega) (by rw [A002893Proof.certs3_len]; omega) (by omega) heven hnpp
  else
  if c4 : n ≤ 151 then
    exact A002893Proof.checkAllGo_sound 122 A002893Proof.certs4 A002893Proof.check_4 n (by omega) (by rw [A002893Proof.certs4_len]; omega) (by omega) heven hnpp
  else
  if c5 : n ≤ 181 then
    exact A002893Proof.checkAllGo_sound 152 A002893Proof.certs5 A002893Proof.check_5 n (by omega) (by rw [A002893Proof.certs5_len]; omega) (by omega) heven hnpp
  else
  if c6 : n ≤ 211 then
    exact A002893Proof.checkAllGo_sound 182 A002893Proof.certs6 A002893Proof.check_6 n (by omega) (by rw [A002893Proof.certs6_len]; omega) (by omega) heven hnpp
  else
  if c7 : n ≤ 241 then
    exact A002893Proof.checkAllGo_sound 212 A002893Proof.certs7 A002893Proof.check_7 n (by omega) (by rw [A002893Proof.certs7_len]; omega) (by omega) heven hnpp
  else
  if c8 : n ≤ 271 then
    exact A002893Proof.checkAllGo_sound 242 A002893Proof.certs8 A002893Proof.check_8 n (by omega) (by rw [A002893Proof.certs8_len]; omega) (by omega) heven hnpp
  else
  exact A002893Proof.checkAllGo_sound 272 A002893Proof.certs9 A002893Proof.check_9 n (by omega) (by rw [A002893Proof.certs9_len]; omega) (by omega) heven hnpp
