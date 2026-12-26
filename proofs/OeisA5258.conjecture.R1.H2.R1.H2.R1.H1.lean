import OMAReductions.R_OeisA5258_conjecture_R1_H2_R1_H2_R1

-- Step OeisA5258.conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA5258.conjecture.R1.H2.R1.H2.R1
-- Credit: @seionwon

open Polynomial

namespace A5258Proof

private inductive Step where
  | modP (p D lc : ℕ) (sirs birs : List (List ℕ))
  | qNoRoot (q : ℕ)

private inductive Cert where
  | eisenstein
  | twoPow (r : ℕ)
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
    match Nat.ble 2 dm && Nat.ble dm 65 with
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

private def aperyModPGo (n p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | rem + 1, k, ck, pi, acc =>
    let acc' := acc + ck * pi
    let inv := powModNat (k + 1) (p - 2) p
    let inv3 := (((inv * inv) % p) * inv) % p
    let num := ((((n - k) * (n - k)) % p) * ((n + k + 1) % p)) % p
    let ck' := (((ck * num) % p) * inv3) % p
    aperyModPGo n p rem (k + 1) ck' (pi * B) acc'

private def aperyModP (n p g : ℕ) : ℕ :=
  aperyModPGo n p (g + 1) 0 1 1 0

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
        match Nat.ble dm 0 || Nat.ble 66 (dm + degRest) with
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
      let f := aperyModP n q n
      match checkNoRootGo q (n + 1) f q 0 with
      | false => none
      | true => some 0
  | Step.modP p D lc sirs birs =>
    let g := p - n - 1
    match isPrimeSmall p && Nat.ble (n + 1) p && Nat.ble p (2 * n) &&
          Nat.ble 1 lc && Nat.ble lc (p - 1) && Nat.ble 1 g && Nat.ble g 63 with
    | false => none
    | true =>
      match checkFactors p D true sirs with
      | none => none
      | some (degS, prodS) =>
        match checkFactors p D false birs with
        | none => none
        | some (degB, prodB) =>
          match Nat.beq (degS + degB) g with
          | false => none
          | true =>
            let prodAll := mulClean p g (scaleLanesGo p lc (degS + 1) 1 prodS 0) prodB
            let target := aperyModP n p g
            match Nat.beq prodAll target with
            | false => none
            | true =>
              let sm := subsetMask sirs
              let safeFirst := Nat.ble (2 * g + 1) n && Nat.beq D g
              let safeNext := Nat.ble (g + D + 1) n && Nat.beq (mask >>> (D + 1)) 0
              match safeFirst || safeNext with
              | false => none
              | true => some (mask &&& sm)

private def checkStepsGo (n : ℕ) : ℕ → List Step → Bool
  | mask, [] => Nat.beq mask 0
  | mask, s :: ss =>
    match checkStep n mask s with
    | none => false
    | some mask' => checkStepsGo n mask' ss

private def checkCert (n : ℕ) : Cert → Bool
  | Cert.eisenstein => isPrimeSmall (n + 1)
  | Cert.twoPow r => Nat.ble 1 r && Nat.beq n (1 <<< r)
  | Cert.qIrred q =>
    match isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 65 with
    | false => false
    | true =>
      let f := aperyModP n q n
      let lc := f / powB n
      let inv := powModNat lc (q - 2) q
      let fMonic := scaleLanesGo q inv (n + 1) 1 f 0
      let mtail := fMonic % powB n
      checkNoFactorPacked q (n / 2) n fMonic mtail
  | Cert.steps ss =>
    let initMask := (1 <<< (n / 2 + 1)) - 2
    checkStepsGo n initMask ss

private def checkAllGo : ℕ → List Cert → Bool
  | _, [] => true
  | n, c :: cs => checkCert n c && checkAllGo (n + 1) cs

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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm65 : dm ≤ 65)
    (hmtail : lanesLe (p - 1) dm mtail)
    (ha : lanesLe (p - 1) dm a) (hb : lanesLe (p - 1) dm b) :
    let r := mulModPacked p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) a b
    lanesLe (p - 1) dm r ∧
    (X ^ dm + toPoly p dm mtail) ∣ (toPoly p dm a * toPoly p dm b - toPoly p dm r) := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hBmul : dm * (p - 1) * (p - 1) < B := by
    have h1 : p - 1 ≤ 900 := by omega
    have h2 : dm * (p - 1) * (p - 1) ≤ 65 * 900 * 900 :=
      Nat.mul_le_mul (Nat.mul_le_mul hdm65 h1) h1
    have h3 : 65 * 900 * 900 < B := by decide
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
    have ha1 : dm * (p - 1) * (p - 1) ≤ 65 * 900 * 900 := Nat.mul_le_mul (Nat.mul_le_mul hdm65 h1) h1
    have ha2 : (dm - 1) * (p * p) ≤ 65 * (900 * 900) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp900 hp900)
    have h3 : 65 * 900 * 900 + 65 * (900 * 900) < B := by decide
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm65 : dm ≤ 65)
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
            exact mulModPacked_sound hp hp900 hdm2 hdm65 hmtail hacc hb
        cases hhalf0 : Nat.beq (e / 2) 0
        · have hhalf_lt : e / 2 < 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
            omega
          have hsq := mulModPacked_sound hp hp900 hdm2 hdm65 hmtail hb hb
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm65 : dm ≤ 65)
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
        have hgo := powModPackedGo_sound hp hp900 hdm2 hdm65 hmtail 10 xp p 1 (by omega) hxp h1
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
        mulModPacked_sound hp hp900 hdm2 hdm65 hmtail hacc hdiff.1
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
    (hp : p.Prime) (hp900 : p ≤ 900) (hmax : maxDeg ≤ 65)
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
        have h1 : (da + 1 - db) * (p * p) ≤ 66 * (900 * 900) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp900 hp900)
        have h2 : 900 + 66 * (900 * 900) < B := by decide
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

private lemma gcdPacked_sound {p maxDeg : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hmax : maxDeg ≤ 65) :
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
    cases hdm : Nat.ble 2 dm && Nat.ble dm 65
    · rw [hdm] at hck; simp at hck
    · rw [hdm] at hck
      have ⟨hd1, hd2⟩ := Bool.and_eq_true_iff.mp hdm
      have hdm2 : 2 ≤ dm := Nat.le_of_ble_eq_true hd1
      have hdm65 : dm ≤ 65 := Nat.le_of_ble_eq_true hd2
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
      have hprod := prodDiffGo_sound hp2 hp900 hdm2 hdm65 hmtail dlim 0 B 1 hB_lanes h1_lanes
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
      have hcop_pr := gcdPacked_sound hp hp900 hdm65 (dm + 2) hFull pr hfull_lanes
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hd : d1 + d2 ≤ 65)
    (ha : lanesLe (p - 1) (d1 + 1) a) (hb : lanesLe (p - 1) (d2 + 1) b) :
    lanesLe (p - 1) (d1 + d2 + 1) (mulClean p (d1 + d2) a b) ∧
    toPoly p (d1 + d2 + 1) (mulClean p (d1 + d2) a b) =
      toPoly p (d1 + 1) a * toPoly p (d2 + 1) b := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hBmul : (d1 + 1) * (p - 1) * (p - 1) < B := by
    have h1 : (d1 + 1) * (p - 1) * (p - 1) ≤ 66 * 900 * 900 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : 66 * 900 * 900 < B := by decide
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
          match Nat.ble dm 0 || Nat.ble 66 (dm + degRest) with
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
          match Nat.ble dm 0 || Nat.ble 66 (dm + degRest) with
          | true => none
          | false =>
            let dlim := match Nat.ble D (dm / 2) with | true => D | false => dm / 2
            match Nat.ble (D + 1) dm && checkNoFactorPacked p dlim dm hFull mtail with
            | false => none
            | true => some (dm + degRest, mulClean p (dm + degRest) hFull prodRest) := rfl

private lemma checkFactors_small_sound {p D : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) :
    ∀ ts degS prodS, checkFactors p D true ts = some (degS, prodS) →
    degS ≤ 65 ∧ lanesLe (p - 1) (degS + 1) prodS ∧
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
              cases hbd : Nat.ble dm 0 || Nat.ble 66 (dm + degRest)
              · rw [hbd] at h; dsimp only at h
                cases hok : Nat.ble dm D && checkNoFactorPacked p (dm / 2) dm hFull mtail
                · rw [hok] at h; simp at h
                · rw [hok] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have ⟨hbd1, hbd2⟩ := Bool.or_eq_false_iff.mp hbd
                  have hdm_pos : 1 ≤ dm := nat_le_of_ble_false hbd1
                  have hdeg_le : dm + degRest ≤ 65 := by have := nat_le_of_ble_false hbd2; omega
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
    degB ≤ 65 ∧ lanesLe (p - 1) (degB + 1) prodB ∧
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
              cases hbd : Nat.ble dm 0 || Nat.ble 66 (dm + degRest)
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
                  have hdeg_le : dm + degRest ≤ 65 := by have := nat_le_of_ble_false hbd2; omega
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

/-! ### Part 6: `aperyPolyZ`, divisibility of binomial coefficients, and `aperyModP` -/

private noncomputable def aperyPolyZ (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ)) * X ^ k

private lemma aperyPoly_eq_map (n : ℕ) :
    OeisA5258.aperyPoly n = (aperyPolyZ n).map (Int.castRingHom ℚ) := by
  unfold OeisA5258.aperyPoly aperyPolyZ
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

private lemma aperyPolyZ_coeff (n k : ℕ) :
    (aperyPolyZ n).coeff k = if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ) else 0 := by
  unfold aperyPolyZ
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma aperyPolyZ_natDegree (n : ℕ) : (aperyPolyZ n).natDegree = n := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [aperyPolyZ_coeff, if_neg (by omega)]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [aperyPolyZ_coeff, if_pos le_rfl]
    have hpos : 0 < n.choose n ^ 2 * (n + n).choose n := by
      have h1 : n.choose n = 1 := Nat.choose_self n
      have h2 : 0 < (n + n).choose n := Nat.choose_pos (by omega)
      rw [h1]; positivity
    exact_mod_cast hpos.ne'

private lemma aperyPolyZ_leadingCoeff (n : ℕ) :
    (aperyPolyZ n).leadingCoeff = (((2 * n).choose n : ℕ) : ℤ) := by
  rw [Polynomial.leadingCoeff, aperyPolyZ_natDegree, aperyPolyZ_coeff, if_pos le_rfl,
    Nat.choose_self, one_pow, one_mul, two_mul]

private lemma aperyPolyZ_isPrimitive (n : ℕ) : (aperyPolyZ n).IsPrimitive := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have h0 := congrArg (fun P => P.coeff 0) hq
  rw [aperyPolyZ_coeff, if_pos (Nat.zero_le n)] at h0
  simp only [Nat.choose_zero_right, one_pow, one_mul, Nat.cast_one, Polynomial.coeff_C_mul] at h0
  exact isUnit_iff_exists_inv.mpr ⟨q.coeff 0, h0.symm⟩

private lemma nat_dvd_choose_mid {n p k : ℕ} (hp : p.Prime) (hnp : n < p)
    (hlo : p ≤ n + k) (hk : k ≤ n) : p ∣ (n + k).choose k := by
  have hmul := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
  have hsub : n + k - k = n := by omega
  rw [hsub] at hmul
  have hdvd_fac : p ∣ (n + k).factorial := hp.dvd_factorial.mpr hlo
  rw [← hmul] at hdvd_fac
  have hnd1 : ¬ p ∣ k.factorial := by rw [hp.dvd_factorial]; omega
  have hnd2 : ¬ p ∣ n.factorial := by rw [hp.dvd_factorial]; omega
  rcases hp.dvd_mul.mp hdvd_fac with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h11 | h12
    · exact h11
    · exact absurd h12 hnd1
  · exact absurd h2 hnd2

private lemma not_sq_dvd_central_binom {n p : ℕ} (hp : p.Prime) (hlo : n < p) (hhi : p ≤ 2 * n) :
    ¬ p ^ 2 ∣ (2 * n).choose n := by
  have : Fact p.Prime := ⟨hp⟩
  intro hsq
  have hdvd_fac : p ^ 2 ∣ (2 * n).factorial := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    exact dvd_trans hsq ⟨n.factorial * (2 * n - n).factorial, by rw [← hmul, mul_assoc]⟩
  have hlt_pp : 2 * n < p ^ 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hlog : Nat.log p (2 * n) < 2 := Nat.log_lt_of_lt_pow (by omega) hlt_pp
  have hval := padicValNat_factorial (p := p) (n := 2 * n) (b := 2) hlog
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, pow_one] at hval
  have hdiv1 : 2 * n / p = 1 := by
    have h1 : 1 * p ≤ 2 * n := by omega
    have h2 : 2 * n < 2 * p := by omega
    exact Nat.div_eq_of_lt_le h1 h2
  rw [hdiv1] at hval
  have hfac_ne : (2 * n).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hle2 : 2 ≤ padicValNat p (2 * n).factorial :=
    (padicValNat_dvd_iff_le hfac_ne).mp hdvd_fac
  omega

private lemma not_dvd_central_binom_of_gt {n q : ℕ} (hq : q.Prime) (hgt : 2 * n < q) :
    ¬ q ∣ (2 * n).choose n := by
  intro hd
  have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hd_fac : q ∣ (2 * n).factorial :=
    dvd_trans hd ⟨n.factorial * (2 * n - n).factorial, by rw [← hmul, mul_assoc]⟩
  rw [hq.dvd_factorial] at hd_fac
  omega

private lemma padicValNat_central_two_pow (r : ℕ) (_hr : 1 ≤ r) :
    2 ∣ (2 * 2 ^ r).choose (2 ^ r) ∧ ¬ 2 ^ 2 ∣ (2 * 2 ^ r).choose (2 ^ r) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsum_pow : ∀ m : ℕ, ∑ i ∈ Finset.Ico 1 (m + 1), 2 ^ m / 2 ^ i = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hico : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp), Nat.div_self (by positivity)]
        have hsum : ∑ i ∈ Finset.Ico 1 (m + 1), 2 ^ (m + 1) / 2 ^ i =
            2 * ∑ i ∈ Finset.Ico 1 (m + 1), 2 ^ m / 2 ^ i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have him : i ≤ m := (Finset.mem_Ico.mp hi).2 |> Nat.lt_succ_iff.mp
          have h1 : 2 ^ m = 2 ^ (m - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel him]
          have h2 : 2 ^ (m + 1) = (2 * 2 ^ (m - i)) * 2 ^ i := by
            rw [pow_succ', h1, mul_assoc]
          rw [h1, h2, Nat.mul_div_cancel _ (by positivity), Nat.mul_div_cancel _ (by positivity)]
        rw [hsum, ih]
        have hge : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ']
        omega
  have hfac_pow : ∀ m : ℕ, padicValNat 2 (2 ^ m).factorial = 2 ^ m - 1 := by
    intro m
    have hlog : Nat.log 2 (2 ^ m) < m + 1 := by
      rw [Nat.log_pow (by decide)]; omega
    rw [padicValNat_factorial (p := 2) (n := 2 ^ m) (b := m + 1) hlog, hsum_pow]
  have hmul := Nat.choose_mul_factorial_mul_factorial (show 2 ^ r ≤ 2 * 2 ^ r by omega)
  have hsub : 2 * 2 ^ r - 2 ^ r = 2 ^ r := by omega
  rw [hsub] at hmul
  have h2r : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']
  have hch_ne : (2 * 2 ^ r).choose (2 ^ r) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hfac_ne : (2 ^ r).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hvp : padicValNat 2 ((2 * 2 ^ r).choose (2 ^ r)) + 2 * (2 ^ r - 1) = 2 ^ (r + 1) - 1 := by
    have h1 := congrArg (padicValNat 2) hmul
    rw [padicValNat.mul (mul_ne_zero hch_ne hfac_ne) hfac_ne,
      padicValNat.mul hch_ne hfac_ne, hfac_pow r] at h1
    have hfac2 : padicValNat 2 (2 * 2 ^ r).factorial = 2 ^ (r + 1) - 1 := by
      rw [h2r]; exact hfac_pow (r + 1)
    rw [hfac2] at h1
    omega
  have hvp1 : padicValNat 2 ((2 * 2 ^ r).choose (2 ^ r)) = 1 := by
    have hge : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ'] at hvp
    omega
  refine ⟨?_, ?_⟩
  · exact (padicValNat_dvd_iff_le hch_ne).mpr (by rw [hvp1])
  · intro h4
    have := (padicValNat_dvd_iff_le hch_ne).mp h4
    omega

private lemma aperyModPGo_succ (n p rem k ck pi acc : ℕ) :
    aperyModPGo n p (rem + 1) k ck pi acc =
      let acc' := acc + ck * pi
      let inv := powModNat (k + 1) (p - 2) p
      let inv3 := (((inv * inv) % p) * inv) % p
      let num := ((((n - k) * (n - k)) % p) * ((n + k + 1) % p)) % p
      let ck' := (((ck * num) % p) * inv3) % p
      aperyModPGo n p rem (k + 1) ck' (pi * B) acc' := rfl

private lemma aperyModPGo_shift (n p : ℕ) :
    ∀ rem k ck pi acc,
    aperyModPGo n p rem k ck pi acc = acc + pi * aperyModPGo n p rem k ck 1 0 := by
  intro rem
  induction rem with
  | zero => intro k ck pi acc; change acc = acc + pi * 0; simp
  | succ rem ih =>
      intro k ck pi acc
      rw [aperyModPGo_succ, aperyModPGo_succ]
      dsimp only
      rw [ih _ _ (pi * B) _, ih _ _ (1 * B) _]; ring

private lemma aperyModPGo_sound {n p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hnp : n < p) :
    ∀ rem k ck, k + rem ≤ n + 1 → ck < p →
    (ck : ZMod p) = ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ZMod p) →
    lanesLe (p - 1) rem (aperyModPGo n p rem k ck 1 0) ∧
    toPoly p rem (aperyModPGo n p rem k ck 1 0) =
      ∑ j ∈ Finset.range rem,
        C (((n.choose (k + j) ^ 2 * (n + (k + j)).choose (k + j) : ℕ) : ZMod p)) * X ^ j := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  intro rem
  induction rem with
  | zero => intro k ck _ _ _; change lanesLe (p - 1) 0 0 ∧ toPoly p 0 0 = _; simp [lanesLe, toPoly]
  | succ rem ih =>
      intro k ck hkr hck_lt hck_eq
      rw [aperyModPGo_succ]; dsimp only
      rw [aperyModPGo_shift]
      generalize hinv_def : powModNat (k + 1) (p - 2) p = inv
      set inv3 := (((inv * inv) % p) * inv) % p
      set num := ((((n - k) * (n - k)) % p) * ((n + k + 1) % p)) % p
      set ck' := (((ck * num) % p) * inv3) % p
      have hck'_lt : ck' < p := Nat.mod_lt _ hp.pos
      have hck'_eq : rem = 0 ∨
          (ck' : ZMod p) = ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) : ℕ) : ZMod p) := by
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
          have hch2 : (n + k + 1).choose (k + 1) * (k + 1) = (n + k + 1) * (n + k).choose k := by
            have hf1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + k + 1 by omega)
            have hf2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
            have hs1 : n + k + 1 - (k + 1) = n := by omega
            have hs2 : n + k - k = n := by omega
            rw [hs1, Nat.factorial_succ (n + k), Nat.factorial_succ k] at hf1
            rw [hs2] at hf2
            have hfac_ne : k.factorial * n.factorial ≠ 0 :=
              mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
            apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac_ne)
            calc (n + k + 1).choose (k + 1) * (k + 1) * (k.factorial * n.factorial)
                = (n + k + 1).choose (k + 1) * ((k + 1) * k.factorial) * n.factorial := by ring
              _ = (n + k + 1) * (n + k).factorial := hf1
              _ = (n + k + 1) * ((n + k).choose k * k.factorial * n.factorial) := by rw [hf2]
              _ = (n + k + 1) * (n + k).choose k * (k.factorial * n.factorial) := by ring
          have hcomb : (n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1)) * (k + 1) ^ 3 =
              (n.choose k ^ 2 * (n + k).choose k) * ((n - k) ^ 2 * (n + k + 1)) := by
            have hadd : n + (k + 1) = n + k + 1 := by omega
            rw [hadd]
            calc (n.choose (k + 1) ^ 2 * (n + k + 1).choose (k + 1)) * (k + 1) ^ 3
                = (n.choose (k + 1) * (k + 1)) ^ 2 * ((n + k + 1).choose (k + 1) * (k + 1)) := by ring
              _ = (n.choose k * (n - k)) ^ 2 * ((n + k + 1) * (n + k).choose k) := by rw [hch1, hch2]
              _ = (n.choose k ^ 2 * (n + k).choose k) * ((n - k) ^ 2 * (n + k + 1)) := by ring
          have hcombZ : ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) : ℕ) : ZMod p) *
              ((k + 1 : ℕ) : ZMod p) ^ 3 =
              ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ZMod p) *
                (((n - k : ℕ) : ZMod p) ^ 2 * ((n + k + 1 : ℕ) : ZMod p)) := by
            have h := congrArg (Nat.cast (R := ZMod p)) hcomb
            simpa [Nat.cast_mul, Nat.cast_pow] using h
          have hringZ1 : ∀ (a b c d : ZMod p), a * (b * b * c) * (d * d * d) = a * (b ^ 2 * c) * d ^ 3 :=
            fun _ _ _ _ => by ring
          have hringZ2 : ∀ (a b c : ZMod p), a * b ^ 3 * c ^ 3 = a * (c * b) ^ 3 :=
            fun _ _ _ => by ring
          have hck'_cast : (ck' : ZMod p) =
              (ck : ZMod p) * (((n - k : ℕ) : ZMod p) ^ 2 * ((n + k + 1 : ℕ) : ZMod p)) *
              ((inv : ZMod p) ^ 3) := by
            simp only [ck', num, inv3, ZMod.natCast_mod, Nat.cast_mul]
            exact hringZ1 _ _ _ _
          rw [hck'_cast, hck_eq, ← hcombZ]
          calc ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) : ℕ) : ZMod p) *
                ((k + 1 : ℕ) : ZMod p) ^ 3 * (inv : ZMod p) ^ 3
              = ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) : ℕ) : ZMod p) *
                ((inv : ZMod p) * ((k + 1 : ℕ) : ZMod p)) ^ 3 := hringZ2 _ _ _
            _ = ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) : ℕ) : ZMod p) := by
                rw [hinv, one_pow, mul_one]
      have htail : lanesLe (p - 1) rem (aperyModPGo n p rem (k + 1) ck' 1 0) ∧
          toPoly p rem (aperyModPGo n p rem (k + 1) ck' 1 0) =
            ∑ j ∈ Finset.range rem,
              C (((n.choose (k + 1 + j) ^ 2 * (n + (k + 1 + j)).choose (k + 1 + j) : ℕ) : ZMod p)) * X ^ j := by
        rcases hck'_eq with rfl | heq
        · change lanesLe (p - 1) 0 0 ∧ toPoly p 0 0 = _; simp [lanesLe, toPoly]
        · exact ih (k + 1) ck' (by omega) hck'_lt heq
      have hckB : ck < B := by omega
      have hstep_comb : ∀ (tval : ℕ),
          lanesLe (p - 1) rem tval →
          toPoly p rem tval =
            ∑ j ∈ Finset.range rem,
              C (((n.choose (k + 1 + j) ^ 2 * (n + (k + 1 + j)).choose (k + 1 + j) : ℕ) : ZMod p)) * X ^ j →
          lanesLe (p - 1) (rem + 1) (0 + ck * 1 + 1 * B * tval) ∧
          toPoly p (rem + 1) (0 + ck * 1 + 1 * B * tval) =
            ∑ j ∈ Finset.range (rem + 1),
              C (((n.choose (k + j) ^ 2 * (n + (k + j)).choose (k + j) : ℕ) : ZMod p)) * X ^ j := by
        intro tval ht1 ht2
        have h0 : 0 + ck * 1 + 1 * B * tval = ck + tval * B := by ring
        rw [h0]
        have hmod : (ck + tval * B) % B = ck := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hckB]
        have hdiv : (ck + tval * B) / B = tval := by
          rw [Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hckB, zero_add]
        refine ⟨⟨by rw [hmod]; omega, by rw [hdiv]; exact ht1⟩, ?_⟩
        simp only [toPoly, hmod, hdiv, ht2, hck_eq]
        rw [Finset.sum_range_succ']
        simp only [add_zero, pow_zero, mul_one, Finset.mul_sum]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have hidx : k + (j + 1) = k + 1 + j := by omega
        rw [hidx, pow_succ']; ring
      exact hstep_comb _ htail.1 htail.2

private lemma aperyModP_eq_map_gt2n {n q : ℕ} (hq : q.Prime) (hq900 : q ≤ 900) (hgt : 2 * n < q) :
    lanesLe (q - 1) (n + 1) (aperyModP n q n) ∧
    toPoly q (n + 1) (aperyModP n q n) = (aperyPolyZ n).map (Int.castRingHom (ZMod q)) := by
  have h1 := aperyModPGo_sound (n := n) hq hq900 (by omega) (n + 1) 0 1 (by omega) hq.one_lt (by simp)
  refine ⟨h1.1, ?_⟩
  rw [aperyModP, h1.2]
  unfold aperyPolyZ
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp

private lemma aperyModP_eq_map_mid {n p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900)
    (hlo : n < p) (hhi : p ≤ 2 * n) :
    lanesLe (p - 1) (p - n) (aperyModP n p (p - n - 1)) ∧
    toPoly p (p - n) (aperyModP n p (p - n - 1)) = (aperyPolyZ n).map (Int.castRingHom (ZMod p)) := by
  have hg : (p - n - 1) + 1 = p - n := by omega
  have h1 := aperyModPGo_sound (n := n) hp hp900 hlo (p - n) 0 1 (by omega) hp.one_lt (by simp)
  refine ⟨by rw [aperyModP, hg]; exact h1.1, ?_⟩
  rw [aperyModP, hg, h1.2]
  ext k
  rw [Polynomial.coeff_map, aperyPolyZ_coeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, zero_add]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  by_cases hkg : k < p - n
  · rw [if_pos hkg, if_pos (by omega)]
    simp
  · rw [if_neg hkg]
    by_cases hkn : k ≤ n
    · rw [if_pos hkn]
      have hdvd := nat_dvd_choose_mid hp hlo (by omega) hkn
      have hdvd2 : p ∣ n.choose k ^ 2 * (n + k).choose k := dvd_mul_of_dvd_right hdvd _
      have hz : ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hdvd2
      simpa using hz.symm
    · rw [if_neg hkn, map_zero]

/-! ### Part 7: Root evaluation, polynomial map degree helper, and main soundness -/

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

private lemma checkStep_sound {n mask : ℕ} {s : Step} {mask' : ℕ}
    {u v : Polynomial ℤ}
    (huv : aperyPolyZ n = u * v)
    (hu_pos : 1 ≤ u.natDegree) (hu_le : u.natDegree ≤ n / 2)
    (hbit : Nat.testBit mask u.natDegree = true)
    (hstep : checkStep n mask s = some mask') :
    Nat.testBit mask' u.natDegree = true := by
  have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hu_pos
  have hf0 : aperyPolyZ n ≠ 0 := by
    intro h0
    have := aperyPolyZ_natDegree n
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  have hv0 : v ≠ 0 := by intro h0; rw [h0, mul_zero] at huv; exact hf0 huv
  have hdeg_sum : u.natDegree + v.natDegree = n := by
    have := congrArg Polynomial.natDegree huv
    rw [aperyPolyZ_natDegree, Polynomial.natDegree_mul hu0 hv0] at this
    exact this.symm
  cases s with
  | qNoRoot q =>
      unfold checkStep at hstep; dsimp only at hstep
      cases hcond : Nat.beq mask 2 && isPrimeSmall q && Nat.ble (2 * n + 1) q
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; dsimp only at hstep
        have ⟨hc12, hc3⟩ := Bool.and_eq_true_iff.mp hcond
        have ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc12
        have hm2 : mask = 2 := Nat.eq_of_beq_eq_true hc1
        have ⟨hq, hq900⟩ := isPrimeSmall_sound hc2
        have hgt : 2 * n + 1 ≤ q := Nat.le_of_ble_eq_true hc3
        cases hnr : checkNoRootGo q (n + 1) (aperyModP n q n) q 0
        · rw [hnr] at hstep; simp at hstep
        · exfalso
          have : Fact q.Prime := ⟨hq⟩
          have hu1 : u.natDegree = 1 := by
            rw [hm2] at hbit
            have hlt : u.natDegree < 2 := by
              by_contra hge
              have : Nat.testBit 2 u.natDegree = false := by
                rw [Nat.testBit_eq_decide_div_mod_eq]
                have hpow : 4 ≤ 2 ^ u.natDegree := by
                  have : 2 ^ 2 ≤ 2 ^ u.natDegree := Nat.pow_le_pow_right (by decide) (by omega)
                  exact this
                have hdiv : 2 / 2 ^ u.natDegree = 0 := Nat.div_eq_of_lt (by omega)
                simp [hdiv]
              rw [this] at hbit; exact absurd hbit (by decide)
            omega
          -- q does not divide lc(aperyPolyZ n) = lc(u) * lc(v), so q does not divide lc(u)
          have hnd_lc : ¬ (q : ℤ) ∣ (aperyPolyZ n).leadingCoeff := by
            rw [aperyPolyZ_leadingCoeff, Int.natCast_dvd_natCast]
            exact not_dvd_central_binom_of_gt (n := n) hq (by omega)
          have hlc_mul : (aperyPolyZ n).leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
            rw [huv, Polynomial.leadingCoeff_mul]
          have hnd_u : (Int.castRingHom (ZMod q)) u.leadingCoeff ≠ 0 := by
            intro h0
            have hd : (q : ℤ) ∣ u.leadingCoeff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
            exact hnd_lc (by rw [hlc_mul]; exact dvd_mul_of_dvd_left hd _)
          have hdeg_um : (u.map (Int.castRingHom (ZMod q))).natDegree = 1 := by
            rw [natDegree_map_eq_of_lc_ne _ hnd_u, hu1]
          obtain ⟨r, hr⟩ := linear_has_root hdeg_um
          have hdvd_map : u.map (Int.castRingHom (ZMod q)) ∣ (aperyPolyZ n).map (Int.castRingHom (ZMod q)) := by
            refine ⟨v.map (Int.castRingHom (ZMod q)), ?_⟩
            rw [huv, Polynomial.map_mul]
          have hf_ev : ((aperyPolyZ n).map (Int.castRingHom (ZMod q))).eval r = 0 := by
            obtain ⟨w, hw⟩ := hdvd_map
            rw [hw, Polynomial.eval_mul, hr, zero_mul]
          have hap := aperyModP_eq_map_gt2n (n := n) hq hq900 (by omega)
          rw [← hap.2] at hf_ev
          have hno := checkNoRootGo_sound hq.pos (by omega) q 0 hnr r.val (Nat.zero_le _) (by simpa using ZMod.val_lt r)
          rw [ZMod.natCast_zmod_val] at hno
          exact hno hf_ev
  | modP p D lc sirs birs =>
      unfold checkStep at hstep; dsimp only at hstep
      set g := p - n - 1
      cases hcond : isPrimeSmall p && Nat.ble (n + 1) p && Nat.ble p (2 * n) &&
          Nat.ble 1 lc && Nat.ble lc (p - 1) && Nat.ble 1 g && Nat.ble g 63
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; dsimp only at hstep
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨hp_all, hlo_b⟩, hhi_b⟩, hlc1_b⟩, hlc2_b⟩, hg1_b⟩, hg63_b⟩
        have ⟨hp, hp900⟩ := isPrimeSmall_sound hp_all
        have : Fact p.Prime := ⟨hp⟩
        have hlo : n + 1 ≤ p := Nat.le_of_ble_eq_true hlo_b
        have hhi : p ≤ 2 * n := Nat.le_of_ble_eq_true hhi_b
        have hlc1 : 1 ≤ lc := Nat.le_of_ble_eq_true hlc1_b
        have hlc2 : lc ≤ p - 1 := Nat.le_of_ble_eq_true hlc2_b
        have hg1 : 1 ≤ g := Nat.le_of_ble_eq_true hg1_b
        have hg63 : g ≤ 63 := Nat.le_of_ble_eq_true hg63_b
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
                cases hdeg : Nat.beq (degS + degB) g
                · rw [hdeg] at hstep; simp at hstep
                · rw [hdeg] at hstep; dsimp only at hstep
                  have hdeg_eq : degS + degB = g := Nat.eq_of_beq_eq_true hdeg
                  set prodAll := mulClean p g (scaleLanesGo p lc (degS + 1) 1 prodS 0) prodB
                  set target := aperyModP n p g
                  cases heq : Nat.beq prodAll target
                  · rw [heq] at hstep; simp at hstep
                  · rw [heq] at hstep; dsimp only at hstep
                    have hprod_eq : prodAll = target := Nat.eq_of_beq_eq_true heq
                    set safeFirst := Nat.ble (2 * g + 1) n && Nat.beq D g
                    set safeNext := Nat.ble (g + D + 1) n && Nat.beq (mask >>> (D + 1)) 0
                    cases hsafe : safeFirst || safeNext
                    · rw [hsafe] at hstep; simp at hstep
                    · rw [hsafe] at hstep; dsimp only at hstep
                      simp only [Option.some.injEq] at hstep
                      subst hstep
                      -- Step A: Show (aperyPolyZ n).map (ZMod p) = C lc * hs.prod * rem
                      obtain ⟨hdegS_le, hprodS_lanes, hs, hhs_len, hhs_all, hprodS_poly⟩ :=
                        checkFactors_small_sound hp hp900 sirs degS prodS hS
                      obtain ⟨hdegB_le, hprodB_lanes, hrem_no⟩ :=
                        checkFactors_big_sound hp hp900 birs degB prodB hB
                      have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
                      have hsc := scaleLanesGo_sound (p := p) (c := lc) hp.one_le hpB (degS + 1) prodS
                      have hmc := mulClean_sound hp.two_le hp900 (by omega : degS + degB ≤ 65) hsc.1 hprodB_lanes
                      have hap := aperyModP_eq_map_mid hp hp900 (by omega) hhi
                      have hpg : g + 1 = p - n := by omega
                      have hap_g : toPoly p (g + 1) target = (aperyPolyZ n).map (Int.castRingHom (ZMod p)) := by
                        have h2 := hap.2
                        change toPoly p (p - n) target = _ at h2
                        rwa [← hpg] at h2
                      have hf_eq : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) =
                          C (lc : ZMod p) * hs.prod * toPoly p (degB + 1) prodB := by
                        rw [← hap_g, ← hprod_eq]
                        dsimp only [prodAll]
                        rw [← hdeg_eq]
                        rw [hmc.2, hsc.2, hprodS_poly]
                      have hf_deg_le : ((aperyPolyZ n).map (Int.castRingHom (ZMod p))).natDegree ≤ g := by
                        rw [← hap_g]
                        by_contra hgt_g
                        push Not at hgt_g
                        have hc0 := toPoly_coeff_of_ge p (g + 1) target
                          (toPoly p (g + 1) target).natDegree (by omega)
                        have hne : toPoly p (g + 1) target ≠ 0 := by
                          intro h0; rw [h0, Polynomial.natDegree_zero] at hgt_g; omega
                        exact Polynomial.leadingCoeff_ne_zero.mpr hne hc0
                      have hf_ne : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) ≠ 0 := by
                        intro h0
                        have hc0 := congrArg (fun P => P.coeff 0) h0
                        rw [Polynomial.coeff_map, aperyPolyZ_coeff, if_pos (Nat.zero_le n)] at hc0
                        simp at hc0
                      -- Step B: Establish g < n - u.natDegree AND u.natDegree ≤ D!
                      have hbounds : g < n - u.natDegree ∧ u.natDegree ≤ D := by
                        rcases Bool.or_eq_true_iff.mp hsafe with hsf | hsn
                        · have ⟨hsf1, hsf2⟩ := Bool.and_eq_true_iff.mp hsf
                          have h2g : 2 * g + 1 ≤ n := Nat.le_of_ble_eq_true hsf1
                          have hDg : D = g := Nat.eq_of_beq_eq_true hsf2
                          have hgn : g < n - u.natDegree := by omega
                          -- Also prove u.natDegree ≤ g (= D) right here using lc(u) non-divisibility!
                          have hnd_sq : ¬ (p : ℤ) ^ 2 ∣ (aperyPolyZ n).leadingCoeff := by
                            rw [aperyPolyZ_leadingCoeff]
                            have : ((p : ℤ) ^ 2) = (((p ^ 2 : ℕ) : ℤ)) := by push_cast; rfl
                            rw [this, Int.natCast_dvd_natCast]
                            exact not_sq_dvd_central_binom hp (by omega) hhi
                          have hlc_mul : (aperyPolyZ n).leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
                            rw [huv, Polynomial.leadingCoeff_mul]
                          have hu_lc_ne : (Int.castRingHom (ZMod p)) u.leadingCoeff ≠ 0 := by
                            intro hu_z
                            have hdu : (p : ℤ) ∣ u.leadingCoeff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hu_z
                            have hnv : ¬ (p : ℤ) ∣ v.leadingCoeff := by
                              intro hdv
                              apply hnd_sq
                              rw [hlc_mul, sq]
                              exact mul_dvd_mul hdu hdv
                            have hv_lc_ne : (Int.castRingHom (ZMod p)) v.leadingCoeff ≠ 0 := by
                              intro hv_z
                              exact hnv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hv_z)
                            have hv_deg : (v.map (Int.castRingHom (ZMod p))).natDegree = v.natDegree :=
                              natDegree_map_eq_of_lc_ne _ hv_lc_ne
                            have hv_dvd : v.map (Int.castRingHom (ZMod p)) ∣ (aperyPolyZ n).map (Int.castRingHom (ZMod p)) :=
                              ⟨u.map (Int.castRingHom (ZMod p)), by rw [huv, Polynomial.map_mul, mul_comm]⟩
                            have hv_le := Polynomial.natDegree_le_of_dvd hv_dvd hf_ne
                            omega
                          have hu_deg : (u.map (Int.castRingHom (ZMod p))).natDegree = u.natDegree :=
                            natDegree_map_eq_of_lc_ne _ hu_lc_ne
                          have hu_dvd : u.map (Int.castRingHom (ZMod p)) ∣ (aperyPolyZ n).map (Int.castRingHom (ZMod p)) :=
                            ⟨v.map (Int.castRingHom (ZMod p)), by rw [huv, Polynomial.map_mul]⟩
                          have hu_le_g := Polynomial.natDegree_le_of_dvd hu_dvd hf_ne
                          exact ⟨hgn, by omega⟩
                        · have ⟨hsn1, hsn2⟩ := Bool.and_eq_true_iff.mp hsn
                          have hgD : g + D + 1 ≤ n := Nat.le_of_ble_eq_true hsn1
                          have hshr0 : mask >>> (D + 1) = 0 := Nat.eq_of_beq_eq_true hsn2
                          have huD : u.natDegree ≤ D := by
                            by_contra hgtD
                            push Not at hgtD
                            have htb : Nat.testBit (mask >>> (D + 1)) (u.natDegree - (D + 1)) = true := by
                              rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hgtD]
                              exact hbit
                            rw [hshr0, Nat.zero_testBit] at htb
                            exact absurd htb (by decide)
                          exact ⟨by omega, huD⟩
                      -- Step C: Since g < n - u.natDegree = v.natDegree, p cannot divide lc(u), so u mod p has degree u.natDegree ≤ D!
                      have hnd_sq : ¬ (p : ℤ) ^ 2 ∣ (aperyPolyZ n).leadingCoeff := by
                        rw [aperyPolyZ_leadingCoeff]
                        have : ((p : ℤ) ^ 2) = (((p ^ 2 : ℕ) : ℤ)) := by push_cast; rfl
                        rw [this, Int.natCast_dvd_natCast]
                        exact not_sq_dvd_central_binom hp (by omega) hhi
                      have hlc_mul : (aperyPolyZ n).leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
                        rw [huv, Polynomial.leadingCoeff_mul]
                      have hu_lc_ne : (Int.castRingHom (ZMod p)) u.leadingCoeff ≠ 0 := by
                        intro hu_z
                        have hdu : (p : ℤ) ∣ u.leadingCoeff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hu_z
                        have hnv : ¬ (p : ℤ) ∣ v.leadingCoeff := by
                          intro hdv; apply hnd_sq; rw [hlc_mul, sq]; exact mul_dvd_mul hdu hdv
                        have hv_lc_ne : (Int.castRingHom (ZMod p)) v.leadingCoeff ≠ 0 :=
                          fun hv_z => hnv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hv_z)
                        have hv_deg : (v.map (Int.castRingHom (ZMod p))).natDegree = v.natDegree :=
                          natDegree_map_eq_of_lc_ne _ hv_lc_ne
                        have hv_dvd : v.map (Int.castRingHom (ZMod p)) ∣ (aperyPolyZ n).map (Int.castRingHom (ZMod p)) :=
                          ⟨u.map (Int.castRingHom (ZMod p)), by rw [huv, Polynomial.map_mul, mul_comm]⟩
                        have hv_le := Polynomial.natDegree_le_of_dvd hv_dvd hf_ne
                        omega
                      set um := u.map (Int.castRingHom (ZMod p))
                      have hum_deg : um.natDegree = u.natDegree := natDegree_map_eq_of_lc_ne _ hu_lc_ne
                      have hum_ne : um ≠ 0 := by
                        intro h0; rw [h0, Polynomial.natDegree_zero] at hum_deg; omega
                      have hum_dvd : um ∣ C (lc : ZMod p) * hs.prod * toPoly p (degB + 1) prodB := by
                        rw [← hf_eq]
                        exact ⟨v.map (Int.castRingHom (ZMod p)), by rw [huv, Polynomial.map_mul]⟩
                      have hcop_rem : IsCoprime um (toPoly p (degB + 1) prodB) :=
                        isCoprime_of_no_factor_le hum_ne (by rw [hum_deg]; exact hbounds.2) hrem_no
                      have hum_dvd_hs : um ∣ hs.prod := by
                        have h1 : um ∣ C (lc : ZMod p) * hs.prod := hcop_rem.dvd_of_dvd_mul_right hum_dvd
                        have hlc_ne : (lc : ZMod p) ≠ 0 := by
                          intro h0
                          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff lc p).mp h0)
                          omega
                        obtain ⟨w, hw⟩ := h1
                        refine ⟨C (lc : ZMod p)⁻¹ * w, ?_⟩
                        calc hs.prod = C (lc : ZMod p)⁻¹ * (C (lc : ZMod p) * hs.prod) := by
                              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul]
                          _ = C (lc : ZMod p)⁻¹ * (um * w) := by rw [hw]
                          _ = um * (C (lc : ZMod p)⁻¹ * w) := by ring
                      have hsm_bit := deg_dvd_prod_irred_mask hhs_len hhs_all hum_dvd_hs
                      rw [hum_deg] at hsm_bit
                      rw [Nat.testBit_and, hbit, hsm_bit]; rfl

private lemma checkStepsGo_cons (n mask : ℕ) (s : Step) (ss : List Step) :
    checkStepsGo n mask (s :: ss) =
      match checkStep n mask s with
      | none => false
      | some mask' => checkStepsGo n mask' ss := rfl

private lemma checkStepsGo_sound {n : ℕ} {u v : Polynomial ℤ}
    (huv : aperyPolyZ n = u * v) (hu_pos : 1 ≤ u.natDegree) (hu_le : u.natDegree ≤ n / 2) :
    ∀ ss mask, Nat.testBit mask u.natDegree = true →
    checkStepsGo n mask ss = true → False := by
  intro ss
  induction ss with
  | nil =>
      intro mask hbit hck
      change Nat.beq mask 0 = true at hck
      have hm0 : mask = 0 := Nat.eq_of_beq_eq_true hck
      rw [hm0, Nat.zero_testBit] at hbit
      exact absurd hbit (by decide)
  | cons s ss ih =>
      intro mask hbit hck
      rw [checkStepsGo_cons] at hck
      cases hs : checkStep n mask s with
      | none => rw [hs] at hck; simp at hck
      | some mask' =>
          rw [hs] at hck
          exact ih mask' (checkStep_sound huv hu_pos hu_le hbit hs) hck

private lemma irred_of_mod_p_const {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hdiv : ∀ k, 1 ≤ k → k ≤ n → (p : ℤ) ∣ (aperyPolyZ n).coeff k)
    (hnsq : ¬ (p : ℤ) ^ 2 ∣ (aperyPolyZ n).leadingCoeff) :
    Irreducible (aperyPolyZ n) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfne : aperyPolyZ n ≠ 0 := by
    intro h0; have := aperyPolyZ_natDegree n; rw [h0, Polynomial.natDegree_zero] at this; omega
  have hfnu : ¬ IsUnit (aperyPolyZ n) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [aperyPolyZ_natDegree] at h0; omega
  refine ⟨hfnu, ?_⟩
  intro u v huv
  by_contra hneither
  push Not at hneither
  obtain ⟨hnu_u, hnu_v⟩ := hneither
  have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact hfne huv
  have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; exact hfne huv
  have hprim := aperyPolyZ_isPrimitive n
  have hdeg_pos : ∀ w : Polynomial ℤ, w ∣ aperyPolyZ n → ¬ IsUnit w → 1 ≤ w.natDegree := by
    intro w hwd hwnu
    by_contra h0
    have hw0 : w.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hw0] at hwd hwnu
    exact hwnu (Polynomial.isUnit_C.mpr (hprim (w.coeff 0) hwd))
  have hu_pos : 1 ≤ u.natDegree := hdeg_pos u ⟨v, huv⟩ hnu_u
  have hv_pos : 1 ≤ v.natDegree := hdeg_pos v ⟨u, by rw [mul_comm]; exact huv⟩ hnu_v
  have hf_map : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) = 1 := by
    ext k
    rw [Polynomial.coeff_map, aperyPolyZ_coeff]
    cases k with
    | zero => simp
    | succ k' =>
        simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hkn : k' + 1 ≤ n
        · have hd := hdiv (k' + 1) (by omega) hkn
          rw [aperyPolyZ_coeff, if_pos hkn] at hd
          rw [if_pos hkn]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
        · rw [if_neg hkn, map_zero]
  have hlc_mul : (aperyPolyZ n).leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
    rw [huv, Polynomial.leadingCoeff_mul]
  have hnot_both : ¬ ((p : ℤ) ∣ u.leadingCoeff ∧ (p : ℤ) ∣ v.leadingCoeff) := by
    rintro ⟨h1, h2⟩
    apply hnsq; rw [hlc_mul, sq]; exact mul_dvd_mul h1 h2
  have hcontra : ∀ w : Polynomial ℤ, 1 ≤ w.natDegree → w ∣ aperyPolyZ n → ¬ (p : ℤ) ∣ w.leadingCoeff → False := by
    intro w hw_pos hwd hnd
    have hlc_ne : (Int.castRingHom (ZMod p)) w.leadingCoeff ≠ 0 :=
      fun h0 => hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
    have hdeg := natDegree_map_eq_of_lc_ne (Int.castRingHom (ZMod p)) hlc_ne
    obtain ⟨w', hw'⟩ := hwd
    have hdvd1 : w.map (Int.castRingHom (ZMod p)) ∣ 1 := by
      rw [← hf_map, hw', Polynomial.map_mul]; exact dvd_mul_right _ _
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1)
    omega
  by_cases hdu : (p : ℤ) ∣ u.leadingCoeff
  · exact hcontra v hv_pos ⟨u, by rw [mul_comm]; exact huv⟩ (fun hdv => hnot_both ⟨hdu, hdv⟩)
  · exact hcontra u hu_pos ⟨v, huv⟩ hdu

private lemma checkCert_sound {n : ℕ} {c : Cert} (hn : 1 ≤ n) (hck : checkCert n c = true) :
    Irreducible (OeisA5258.aperyPoly n) := by
  rw [aperyPoly_eq_map]
  have hmap : Int.castRingHom ℚ = algebraMap ℤ ℚ := by ext; simp
  rw [hmap]
  have hiff := (aperyPolyZ_isPrimitive n).irreducible_iff_irreducible_map_fraction_map (K := ℚ)
  rw [← hiff]
  cases c with
  | eisenstein =>
      unfold checkCert at hck; dsimp only at hck
      obtain ⟨hp, _⟩ := isPrimeSmall_sound hck
      refine irred_of_mod_p_const hp hn ?_ ?_
      · intro k hk1 hkn
        rw [aperyPolyZ_coeff, if_pos hkn, Int.natCast_dvd_natCast]
        exact dvd_mul_of_dvd_right (nat_dvd_choose_mid hp (by omega) (by omega) hkn) _
      · rw [aperyPolyZ_leadingCoeff]
        have : ((n + 1 : ℕ) : ℤ) ^ 2 = ((((n + 1) ^ 2 : ℕ) : ℤ)) := by push_cast; rfl
        rw [this, Int.natCast_dvd_natCast]
        exact not_sq_dvd_central_binom hp (by omega) (by omega)
  | twoPow r =>
      unfold checkCert at hck; dsimp only at hck
      have ⟨hr1_b, hnr_b⟩ := Bool.and_eq_true_iff.mp hck
      have hr1 : 1 ≤ r := Nat.le_of_ble_eq_true hr1_b
      have hnr : n = 2 ^ r := by
        have h2 : n = 1 <<< r := Nat.eq_of_beq_eq_true hnr_b
        simpa [Nat.shiftLeft_eq] using h2
      subst hnr
      refine irred_of_mod_p_const Nat.prime_two hn ?_ ?_
      · intro k hk1 hkn
        rw [aperyPolyZ_coeff, if_pos hkn, Int.natCast_dvd_natCast]
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · exact dvd_mul_of_dvd_right (by simpa [two_mul] using (padicValNat_central_two_pow r hr1).1) _
        · have hd := Nat.Prime.dvd_choose_pow Nat.prime_two (by omega) (by omega : k ≠ 2 ^ r)
          exact dvd_mul_of_dvd_left (dvd_pow hd (by decide)) _
      · rw [aperyPolyZ_leadingCoeff]
        have : ((2 : ℕ) : ℤ) ^ 2 = (((2 ^ 2 : ℕ) : ℤ)) := by push_cast
        rw [this, Int.natCast_dvd_natCast]
        exact (padicValNat_central_two_pow r hr1).2
  | qIrred q =>
      unfold checkCert at hck; dsimp only at hck
      cases hcond : isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 65
      · rw [hcond] at hck; simp at hck
      · rw [hcond] at hck; dsimp only at hck
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨hq_b, hgt_b⟩, hn2_b⟩, hn65_b⟩
        have ⟨hq, hq900⟩ := isPrimeSmall_sound hq_b
        have : Fact q.Prime := ⟨hq⟩
        have hgt : 2 * n + 1 ≤ q := Nat.le_of_ble_eq_true hgt_b
        have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true hn2_b
        have hn65 : n ≤ 65 := Nat.le_of_ble_eq_true hn65_b
        have hqB : q < B := lt_of_le_of_lt hq900 B_gt_900
        have hap := aperyModP_eq_map_gt2n (n := n) hq hq900 (by omega)
        set f := aperyModP n q n
        set lc := f / B ^ n
        set inv := powModNat lc (q - 2) q
        set fMonic := scaleLanesGo q inv (n + 1) 1 f 0
        set mtail := fMonic % B ^ n
        simp only [powB_eq] at hck
        have hsp_f := lanesLe_split_top hap.1
        have hlc_coeff : (lc : ZMod q) = (((2 * n).choose n : ℕ) : ZMod q) := by
          have hcf := congrArg (fun P => P.coeff n) hap.2
          rw [toPoly_split_top hap.1] at hcf
          simp only [Polynomial.coeff_add, toPoly_coeff_of_ge q n _ n le_rfl, zero_add,
            Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_map,
            aperyPolyZ_coeff, if_pos le_rfl, Nat.choose_self, one_pow, one_mul] at hcf
          rw [two_mul]
          simpa using hcf
        have hlc_ne : (lc : ZMod q) ≠ 0 := by
          rw [hlc_coeff]
          intro h0
          exact not_dvd_central_binom_of_gt (n := n) hq (by omega) ((ZMod.natCast_eq_zero_iff _ q).mp h0)
        have hinv_mul := powModNat_inv hq hq900 hlc_ne
        have hsc := scaleLanesGo_sound (p := q) (c := inv) hq.one_le hqB (n + 1) f
        have hsp_m := lanesLe_split_top hsc.1
        have htop_one : fMonic / B ^ n = 1 := by
          have hcf := congrArg (fun P => P.coeff n) hsc.2
          rw [toPoly_split_top hsc.1, toPoly_split_top hap.1] at hcf
          simp only [Polynomial.coeff_add, toPoly_coeff_of_ge q n _ n le_rfl, zero_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcf
          change ((fMonic / B ^ n : ℕ) : ZMod q) = (inv : ZMod q) * (lc : ZMod q) at hcf
          rw [hinv_mul] at hcf
          have hle_q : fMonic / B ^ n < q := by
            have hle1 : fMonic / B ^ n ≤ q - 1 := hsp_m.2
            omega
          have hval := congrArg ZMod.val hcf
          rw [ZMod.val_natCast_of_lt hle_q, ZMod.val_one] at hval
          exact hval
        have hfull_eq : fMonic = mtail + B ^ n := by
          have := Nat.div_add_mod fMonic (B ^ n)
          rw [htop_one, mul_one, add_comm] at this
          exact this.symm
        have hno := checkNoFactorPacked_sound hq hq900 hsp_m.1 hfull_eq hck
        have hm_poly : toPoly q (n + 1) fMonic = X ^ n + toPoly q n mtail := by
          rw [hfull_eq]; exact add_powB_toPoly (by omega) (by omega) hsp_m.1
        have hdeg_m : (X ^ n + toPoly q n mtail : Polynomial (ZMod q)).natDegree = n := monic_natDegree_eq
        have hirr_m : Irreducible (X ^ n + toPoly q n mtail : Polynomial (ZMod q)) :=
          irred_of_no_factor_le (by rw [hdeg_m]; omega) (by rw [hdeg_m]; exact hno)
        have hfne : aperyPolyZ n ≠ 0 := by
          intro h0; have := aperyPolyZ_natDegree n; rw [h0, Polynomial.natDegree_zero] at this; omega
        have hfnu : ¬ IsUnit (aperyPolyZ n) := by
          intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [aperyPolyZ_natDegree] at this; omega
        refine ⟨hfnu, ?_⟩
        intro u v huv
        by_contra hneither
        push Not at hneither
        obtain ⟨hnu_u, hnu_v⟩ := hneither
        have hprim := aperyPolyZ_isPrimitive n
        have hdeg_pos : ∀ w : Polynomial ℤ, w ∣ aperyPolyZ n → ¬ IsUnit w → 1 ≤ w.natDegree := by
          intro w hwd hwnu
          by_contra h0
          have hw0 : w.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hw0] at hwd hwnu
          exact hwnu (Polynomial.isUnit_C.mpr (hprim (w.coeff 0) hwd))
        have hu_pos : 1 ≤ u.natDegree := hdeg_pos u ⟨v, huv⟩ hnu_u
        have hv_pos : 1 ≤ v.natDegree := hdeg_pos v ⟨u, by rw [mul_comm]; exact huv⟩ hnu_v
        have hnd_lc : ¬ (q : ℤ) ∣ (aperyPolyZ n).leadingCoeff := by
          rw [aperyPolyZ_leadingCoeff, Int.natCast_dvd_natCast]
          exact not_dvd_central_binom_of_gt (n := n) hq (by omega)
        have hlc_mul : (aperyPolyZ n).leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
          rw [huv, Polynomial.leadingCoeff_mul]
        have hu_lc_ne : (Int.castRingHom (ZMod q)) u.leadingCoeff ≠ 0 := by
          intro h0; exact hnd_lc (by rw [hlc_mul]; exact dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0) _)
        have hv_lc_ne : (Int.castRingHom (ZMod q)) v.leadingCoeff ≠ 0 := by
          intro h0; exact hnd_lc (by rw [hlc_mul]; exact dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0) _)
        have hfac_m : (X ^ n + toPoly q n mtail : Polynomial (ZMod q)) =
            (C (inv : ZMod q) * u.map (Int.castRingHom (ZMod q))) * v.map (Int.castRingHom (ZMod q)) := by
          rw [← hm_poly, hsc.2, hap.2, huv, Polynomial.map_mul, mul_assoc]
        rcases hirr_m.isUnit_or_isUnit hfac_m with h1 | h2
        · have hinv_ne : (inv : ZMod q) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hinv_mul; exact zero_ne_one hinv_mul
          have hu_unit : IsUnit (u.map (Int.castRingHom (ZMod q))) :=
            isUnit_of_mul_isUnit_right h1
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
          rw [natDegree_map_eq_of_lc_ne _ hu_lc_ne] at h0; omega
        · have h0 := Polynomial.natDegree_eq_zero_of_isUnit h2
          rw [natDegree_map_eq_of_lc_ne _ hv_lc_ne] at h0; omega
  | steps ss =>
      unfold checkCert at hck; dsimp only at hck
      have hfne : aperyPolyZ n ≠ 0 := by
        intro h0; have := aperyPolyZ_natDegree n; rw [h0, Polynomial.natDegree_zero] at this; omega
      have hfnu : ¬ IsUnit (aperyPolyZ n) := by
        intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [aperyPolyZ_natDegree] at this; omega
      refine ⟨hfnu, ?_⟩
      intro u v huv
      by_contra hneither
      push Not at hneither
      obtain ⟨hnu_u, hnu_v⟩ := hneither
      have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact hfne huv
      have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; exact hfne huv
      have hprim := aperyPolyZ_isPrimitive n
      have hdeg_pos : ∀ w : Polynomial ℤ, w ∣ aperyPolyZ n → ¬ IsUnit w → 1 ≤ w.natDegree := by
        intro w hwd hwnu
        by_contra h0
        have hw0 : w.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hw0] at hwd hwnu
        exact hwnu (Polynomial.isUnit_C.mpr (hprim (w.coeff 0) hwd))
      have hu_pos : 1 ≤ u.natDegree := hdeg_pos u ⟨v, huv⟩ hnu_u
      have hv_pos : 1 ≤ v.natDegree := hdeg_pos v ⟨u, by rw [mul_comm]; exact huv⟩ hnu_v
      have hdeg_sum : u.natDegree + v.natDegree = n := by
        have := congrArg Polynomial.natDegree huv
        rw [aperyPolyZ_natDegree, Polynomial.natDegree_mul hu0 hv0] at this
        exact this.symm
      have hinit_bit : ∀ d, 1 ≤ d → d ≤ n / 2 → Nat.testBit ((1 <<< (n / 2 + 1)) - 2) d = true := by
        intro d hd1 hd2
        rw [Nat.shiftLeft_eq, one_mul]
        have hsub : 2 ^ (n / 2 + 1) - 2 = 2 * (2 ^ (n / 2) - 1) := by
          have : 1 ≤ 2 ^ (n / 2) := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ']; omega
        rw [hsub, Nat.testBit_eq_decide_div_mod_eq]
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
        have hd' : d' < n / 2 := by omega
        have h2m : 2 ^ (n / 2) - 1 = (2 ^ (n / 2 - d') - 1) * 2 ^ d' + (2 ^ d' - 1) := by
          have h1 : 1 ≤ 2 ^ (n / 2 - d') := Nat.one_le_pow _ _ (by decide)
          have h2 : 1 ≤ 2 ^ d' := Nat.one_le_pow _ _ (by decide)
          have hmul : 2 ^ (n / 2 - d') * 2 ^ d' = 2 ^ (n / 2) := by
            rw [← pow_add, Nat.sub_add_cancel hd'.le]
          zify [h1, h2, Nat.one_le_pow (n / 2) 2 (by decide)]
          have hmulZ : ((2 ^ (n / 2 - d') : ℕ) : ℤ) * ((2 ^ d' : ℕ) : ℤ) = ((2 ^ (n / 2) : ℕ) : ℤ) := by
            exact_mod_cast hmul
          linarith
        have hlt_rem : 2 ^ d' - 1 < 2 ^ d' := by have := Nat.one_le_pow d' 2 (by decide); omega
        rw [h2m, mul_comm (2 ^ (n / 2 - d') - 1), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_rem, add_zero]
        have hge2 : 2 ≤ 2 ^ (n / 2 - d') := by
          have : 1 ≤ n / 2 - d' := by omega
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ (n / 2 - d') := Nat.pow_le_pow_right (by decide) this
        have heven : 2 ∣ 2 ^ (n / 2 - d') := by
          obtain ⟨t, ht⟩ : ∃ t, n / 2 - d' = t + 1 := ⟨n / 2 - d' - 1, by omega⟩
          rw [ht, pow_succ']; exact dvd_mul_right 2 _
        obtain ⟨q, hq⟩ := heven
        have hqpos : 1 ≤ q := by omega
        have hodd : (2 * q - 1) % 2 = 1 := by omega
        simp [hq, hodd]
      by_cases hle : u.natDegree ≤ n / 2
      · exact checkStepsGo_sound huv hu_pos hle ss _ (hinit_bit u.natDegree hu_pos hle) hck
      · have hv_le : v.natDegree ≤ n / 2 := by omega
        exact checkStepsGo_sound (by rw [mul_comm]; exact huv) hv_pos hv_le ss _
          (hinit_bit v.natDegree hv_pos hv_le) hck

private lemma checkAllGo_cons (k : ℕ) (c : Cert) (cs : List Cert) :
    checkAllGo k (c :: cs) = (checkCert k c && checkAllGo (k + 1) cs) := rfl

private lemma checkAllGo_sound :
    ∀ k cs, checkAllGo k cs = true →
    ∀ n, k ≤ n → n < k + cs.length → 1 ≤ n → Irreducible (OeisA5258.aperyPoly n) := by
  intro k cs
  induction cs generalizing k with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons c cs ih =>
      intro hck n h1 h2 hn
      rw [checkAllGo_cons] at hck
      have ⟨hc, hcs⟩ := Bool.and_eq_true_iff.mp hck
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact checkCert_sound hn hc
      · exact ih (k + 1) hcs n (by omega) (by simp at h2; omega) hn

private def certs0 : List Cert := [
  Cert.eisenstein,
  Cert.eisenstein,
  Cert.qIrred 19,
  Cert.eisenstein,
  Cert.qIrred 43,
  Cert.eisenstein,
  Cert.qIrred 41,
  Cert.twoPow 3,
  Cert.steps [Step.modP 11 1 7 [[8]] [], Step.modP 13 1 3 [] [[9,10,9]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 13 1 9 [[3]] [], Step.modP 17 1 8 [] [[16,16],[2,12,4]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 17 3 8 [[15,11,12]] [], Step.modP 19 3 13 [] [[3,11,6,8,13]]],
  Cert.steps [Step.modP 17 2 2 [[9,8]] [], Step.modP 23 2 8 [[16]] [[16,4,5,20,20,17,5]]],
  Cert.steps [Step.modP 17 1 13 [[4]] [], Step.modP 23 1 21 [] [[3,7],[19,15,15,10,20]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 19 1 15 [[14]] [], Step.modP 29 1 9 [] [[13,27,2,24,21,14,2,10,23,2,19]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 23 3 14 [[7],[4,21]] [], Step.modP 29 3 5 [] [[14,25,21,6],[17,21,22,18,28]]],
  Cert.steps [Step.modP 23 2 13 [[16,11]] [], Step.modP 29 2 7 [] [[8,26,20,0],[14,3,18,27]]],
  Cert.steps [Step.modP 23 1 19 [[17]] [], Step.modP 41 1 16 [] [[13,8],[40,22,34],[27,21,28,17,28,17,7,19,31,31,0,0,34,25]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 29 5 6 [[23],[2],[19],[23,20]] [], Step.modP 37 5 27 [] [[11,18,30,12,27,32,23,35,6,25,10,1,6]]],
  Cert.steps [Step.modP 29 4 28 [[28,13,13,28]] [], Step.modP 31 4 5 [[3]] [[29,10,16,21,11]]],
  Cert.steps [Step.modP 29 3 6 [[5,21,21]] [], Step.modP 37 3 11 [] [[27,4,6,15,36,17,29,1,31,35,25]]],
  Cert.steps [Step.modP 29 2 7 [[20],[23]] [], Step.modP 37 2 3 [] [[16,0,8],[4,23,24],[16,10,20,21]]],
  Cert.steps [Step.modP 29 1 25 [[7]] [], Step.modP 37 1 33 [] [[9,3,7,10,15,23,9,34,7]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 31 1 27 [[23]] [], Step.modP 37 1 30 [] [[21,27,34,35,29,9,26]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 37 5 25 [[32,21],[29,30,24]] [], Step.modP 41 5 5 [[22,6]] [[22,38,17,38,10,8,2]], Step.modP 47 2 20 [] [[30,1,10],[16,39,41,44,38],[4,14,43,20,35,43,7]]],
  Cert.twoPow 5,
  Cert.steps [Step.modP 37 3 7 [[31],[22,33]] [], Step.modP 43 3 3 [] [[29,1,8,31,2,17,8,38,30]]],
  Cert.steps [Step.modP 37 2 36 [[36,18]] [], Step.modP 41 2 33 [[15]] [[14,35,9,11,4]]],
  Cert.steps [Step.modP 37 1 33 [[9]] [], Step.modP 43 1 22 [] [[2,7,37,6,3,23,9]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 41 3 10 [[37,28,30]] [], Step.modP 43 3 7 [[17]] [[30,39,12,14]]],
  Cert.steps [Step.modP 41 2 36 [[26],[35]] [], Step.modP 43 2 41 [] [[21,7,13,42]]],
  Cert.steps [Step.modP 41 1 37 [[10]] [], Step.modP 71 1 63 [] [[66,33],[33,67,37],[52,4,43,66,43,23,36,65,26,46,30,52],[25,30,55,30,16,64,38,29,37,28,8,27,48,30]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 43 1 39 [[32]] [], Step.modP 61 1 25 [] [[47,14],[56,9,51,49],[1,21,50,16,51],[16,60,27,25,21,27,3,49]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 47 3 23 [[45,2,11]] [], Step.modP 59 3 44 [] [[55,20,33,44,16,15,33,29,47,3,33,42,25,48,11]]],
  Cert.steps [Step.modP 47 2 36 [[17,23]] [], Step.modP 79 2 73 [[74]] [[22,31,45,71,15,6,27,24,12,13],[48,28,63,4,69,11,33,36,8,54,9,55,0,6,10,58,68,12,28,16,14,52,23]]],
  Cert.steps [Step.modP 47 1 43 [[35]] [], Step.modP 53 1 43 [] [[21,20],[36,31],[14,42,40]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 53 5 43 [[12],[34,34,9,0]] [], Step.modP 59 5 42 [[15],[2,46]] [[45,16,16,19,9,33,43,10]], Step.modP 61 1 4 [] [[49,41,0],[56,4,26],[33,60,0],[6,8,7,47]]],
  Cert.steps [Step.modP 53 4 24 [[6],[17],[16,29]] [], Step.modP 61 4 5 [] [[49,58,46,30,18,36,49,13,35,23,42,58]]],
  Cert.steps [Step.modP 53 3 24 [[42,51,39]] [], Step.modP 59 3 43 [[47]] [[2,44,0,37],[2,54,41,17]]],
  Cert.steps [Step.modP 53 2 36 [[28,26]] [], Step.modP 71 2 36 [] [[51,22,3,49],[60,35,56,69,9],[51,2,48,9,8,56,63,0,8,62,8]]]
]

private lemma check_0 : checkAllGo 1 certs0 = true := by decide +kernel

private def certs1 : List Cert := [
  Cert.steps [Step.modP 53 1 49 [[13]] [], Step.modP 59 1 18 [] [[23,21,37,25,58,28,13]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 59 5 39 [[4,42],[14,47,1]] [], Step.modP 67 5 13 [] [[31,5,21,58,40,29,49,2,53,53,65,18,47]]],
  Cert.steps [Step.modP 59 4 3 [[54],[55,57,4]] [], Step.modP 71 4 1 [[12,17]] [[6,44,23,55,4,16,39,17,36,31,63,58,63,50]]],
  Cert.steps [Step.modP 59 3 13 [[36],[44,37]] [], Step.modP 61 3 58 [[45]] [[14,20,55,30]], Step.modP 79 1 57 [] [[3,73,78],[77,71,50,70,30,20,48,71,64],[3,66,11,50,66,74,35,20,78,69,30]]],
  Cert.steps [Step.modP 59 2 36 [[25],[4]] [], Step.modP 61 2 20 [[55]] [[31,6,5]], Step.modP 67 1 29 [] [[27,41],[7,43,40],[36,46,65,41,17]]],
  Cert.steps [Step.modP 59 1 55 [[44]] [], Step.modP 61 1 27 [] [[52,5,45]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 61 1 57 [[15]] [], Step.modP 73 1 69 [] [[18,53,34,12,33,25,1,41,65,58,4,40,15]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 67 5 12 [[4],[7,28,43,45]] [], Step.modP 73 5 6 [] [[61,28,71,9,48,8,25,69,9,69,52]]],
  Cert.steps [Step.modP 67 4 9 [[15,41,16,66]] [], Step.modP 71 4 6 [[38],[33,20]] [[35,22,45,59,11]]],
  Cert.steps [Step.modP 67 3 2 [[54],[18,29]] [], Step.modP 71 3 63 [[39],[67,13,69],[26,68,50]] [], Step.modP 79 3 30 [[71,38,43]] [[44,70,23,57],[76,25,32,57,38,60,36,74]], Step.modP 103 3 65 [[77]] [[61,69,53,100,80],[75,66,98,6,81],[88,22,49,18,73,89,41,9,85,43,41,92,70,18,25,98,18,66,36,1,27,22,57,51,30,56,23,87]]],
  Cert.twoPow 6,
  Cert.steps [Step.modP 67 1 63 [[50]] [], Step.modP 71 1 41 [] [[26,6,66,4,52]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 71 3 26 [[40],[17,48]] [], Step.modP 73 3 6 [[71]] [[6,18,43,19]], Step.modP 107 1 28 [] [[52,10],[42,45],[74,88,27,67,97,76,103,20,95,34,73],[27,54,23,41,41,3,83,53,1,13,42,49,14,86,2,59,91,51,13,106,82,61,75,103]]],
  Cert.steps [Step.modP 71 2 36 [[13],[22]] [], Step.modP 83 2 27 [] [[40,77,6,4,47,47,19,18,43,57,45,16,55,38]]],
  Cert.steps [Step.modP 71 1 67 [[53]] [], Step.modP 97 1 16 [] [[6,8],[40,39,76],[41,46,42,42,70,41],[41,50,9,61,51,38,1,46],[51,46,80,91,60,90,70,89]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 73 1 69 [[18]] [], Step.modP 79 1 39 [] [[77,27,78,39,26,10,18]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 79 5 12 [[18],[62,22],[27,18]] [], Step.modP 89 5 20 [[19],[86,23,54,56]] [[21,4,14,39,19,25,70,34,33,77]], Step.modP 97 5 22 [[18,9,66],[14,3,94,23,92],[29,9,39,43,23]] [[64,24,29,66,17,95,47,44,65,80]], Step.modP 113 5 13 [[47,81]] [[84,63,3,75,76,6,10,37,52,79,107],[38,35,39,102,56,81,38,71,60,48,79],[108,111,91,3,20,88,105,14,36,96,108,20,11,55,34]]],
  Cert.steps [Step.modP 79 4 2 [[48],[14,25,30]] [], Step.modP 89 4 72 [[71,11]] [[16,53,16,13,87,78,5,22,24,73,83,30]]],
  Cert.steps [Step.modP 79 3 74 [[70],[74],[33]] [], Step.modP 89 3 49 [[34]] [[32,8,50,3,67,40,34,0,7,53,45,74]], Step.modP 109 1 74 [] [[18,28],[86,49],[1,75,48,9,46,51,8,86,63],[31,87,64,75,35,32,0,83,4,86,21,48,76,0,81,56,76,90,4,97]]],
  Cert.steps [Step.modP 79 2 36 [[31],[8]] [], Step.modP 83 2 38 [[39]] [[76,30,28,35,1]], Step.modP 97 1 43 [] [[19,55],[71,26,95,21,83,6,80,46,64,19,80,89,89,91,25,89,76,37]]],
  Cert.steps [Step.modP 79 1 75 [[59]] [], Step.modP 83 1 74 [] [[46,20,8,63,61]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 83 3 15 [[15],[38,5]] [], Step.modP 97 3 33 [] [[17,64,95,90,89,95,85],[60,47,50,8,42,82,18,7,85,32]]],
  Cert.steps [Step.modP 83 2 36 [[30,41]] [], Step.modP 89 2 68 [] [[72,69,59,65,3,3,66,87]]],
  Cert.steps [Step.modP 83 1 79 [[62]] [], Step.modP 103 1 31 [] [[10,3,42,48],[1,43,33,46,38,66,84,65,81,47,0,3,29,85,79,51,24]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 89 5 42 [[53,72,16,84,21]] [], Step.modP 127 5 108 [[22]] [[24,34,70,52,31,31,8,16,125,67,115,72,99,123,27,100,28,44,116,94,118,0,99,39,87,121,39,118,26,27,70,60,91,37,84,83,89,6,100,52,89,126]]],
  Cert.steps [Step.modP 89 4 5 [[85],[40,15,3]] [], Step.modP 103 4 76 [[18,33]] [[32,31,42,63,42,14,95,87,6,56,65,50,44,88,39,14]]],
  Cert.steps [Step.modP 89 3 45 [[2,82,66]] [], Step.modP 137 3 101 [] [[82,49,57,67,119,51,107],[85,115,42,103,67,78,129,95,42,93,22],[15,136,133,93,9,98,5,131,127,94,116,79,127,127,58,86,61,62,85,2,133,134,53,27,90,103,107,126,3,88,45,27,98]]],
  Cert.steps [Step.modP 89 2 36 [[13],[31]] [], Step.modP 113 2 105 [[2]] [[42,17,95,77,40],[19,47,92,112,37,54,74,47,49,75,32,29,18,45,63,82,23,89,80,8]], Step.qNoRoot 179],
  Cert.steps [Step.modP 89 1 85 [[22]] [], Step.modP 107 1 66 [] [[10,1],[103,10,58,102],[52,33,54,104,90,79,59,50,8,30,94,68,26]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 97 7 86 [[16,28],[27,6,63,80,43]] [], Step.modP 103 7 69 [[47],[37,85]] [[77,38,44,97,26,101,59,15,67,45]], Step.modP 107 2 43 [] [[85,92,2,56,86],[63,27,96,63,35,86,37,24,72,37,102,97]]],
  Cert.steps [Step.modP 97 6 79 [[70,81,58,80,13,47]] [], Step.modP 101 6 22 [] [[23,46,22,58,57,51,12,37,71,48]]],
  Cert.steps [Step.modP 97 5 31 [[88],[30,42],[45,87]] [], Step.modP 101 5 95 [[57],[15,77]] [[77,15,41,87,98,91]], Step.modP 109 3 63 [] [[70,44,55,61,58],[45,72,65,53,52],[95,102,27,21,93,25,22]]],
  Cert.steps [Step.modP 97 4 50 [[38],[80,54,58]] [], Step.modP 103 4 58 [[25],[101],[44,60,46,19],[97,94,14,7]] [], Step.modP 107 4 27 [[1,83,41,41]] [[4,15,80,50,42,10,15,49,9,9]], Step.modP 137 4 4 [[122,11,57]] [[131,57,91,91,116,70,126,5,4,8,14,135,118,20,111,36,31],[94,34,10,21,126,40,102,104,69,23,79,69,19,12,112,85,68,45,93,98,81,23,110,38]]],
  Cert.steps [Step.modP 97 3 85 [[31],[91,41]] [], Step.modP 101 3 97 [[60,73,0]] [[93,52,59,74]], Step.modP 127 3 85 [] [[78,89,47,85],[86,32,1,108,62,21],[33,14,86,61,99,90,86,87,18,69,0,18,51,13,68,70,50,37,7,90,8,39,108]]],
  Cert.steps [Step.modP 97 2 36 [[62,48]] [], Step.modP 103 2 25 [[93]] [[9,51,23],[58,4,18,88]]],
  Cert.steps [Step.modP 97 1 93 [[24]] [], Step.modP 101 1 25 [] [[68,31],[95,46,94]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 101 3 4 [[12],[40,63]] [], Step.modP 107 3 55 [[81]] [[96,35,61,84,104,14,11,104]], Step.modP 113 1 51 [] [[33,101],[47,70,24,49,13,0,25,112,97,53,39,22,93]]],
  Cert.steps [Step.modP 101 2 36 [[54],[97]] [], Step.modP 113 2 98 [[43]] [[21,10,61,15,59,56],[98,31,35,65,103,109,67]], Step.modP 127 1 68 [] [[125,50],[104,10],[57,33,106,120],[114,8,4,14,58,107,16],[92,49,32,1,12,97,34,38,106,114,27,114,51]]],
  Cert.steps [Step.modP 101 1 97 [[25]] [], Step.modP 137 1 81 [] [[22,44,105,37,99,64,91,98,16,104,59,117,113,107,51,98,77,96,77,18,97,119,1,43,123,71,3,8,55,99,112,125,61,39,65,107,25]]],
  Cert.eisenstein
]

private lemma check_1 : checkAllGo 51 certs1 = true := by decide +kernel

private def certs2 : List Cert := [
  Cert.steps [Step.modP 103 1 99 [[77]] [], Step.modP 109 1 25 [] [[93,60],[77,0],[58,12,20]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 107 3 28 [[51],[81],[1]] [], Step.modP 113 3 4 [[8]] [[53,50,21,30,111,8,75,18]], Step.modP 109 1 43 [] [[104,59],[73,82,76]]],
  Cert.steps [Step.modP 107 2 36 [[3,53]] [], Step.modP 127 2 8 [] [[123,2,126],[112,55,115,17,7,44,61],[68,67,116,46,114,42,28,79,123,126,89,125]]],
  Cert.steps [Step.modP 107 1 103 [[80]] [], Step.modP 163 1 37 [] [[128,136,69,86,150],[89,121,113,33,37,31,124,86,144],[15,100,86,23,75,67,118,114,147],[52,32,47,20,155,54,116,13,0,72,35,124,4,54,87,73,91,1,10,56,57,140,79,110,160,14,33,22,103,100,7,154,37,156]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 109 1 105 [[27]] [], Step.modP 131 1 76 [] [[1,57,117,41],[50,99,126,56,9,11,130,105,29,80,65,115,50,81,71,95,58,0,117]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 113 3 52 [[35],[66,49]] [], Step.modP 131 3 79 [[108],[74]] [[68,73,89,22,13,93,130,118,14,84,14,93,71,72,65,130,76,106,42]], Step.modP 137 2 50 [] [[85,2,94],[67,24,68,87,27,59,92,113,58],[15,60,0,107,112,19,122,70,20,115,40,115,70,64,81]]],
  Cert.steps [Step.modP 113 2 36 [[22,56]] [], Step.modP 127 2 62 [] [[84,77,22,40,52,51,20,37,54,100,111,48,4,67,62,123]]],
  Cert.steps [Step.modP 113 1 109 [[28]] [], Step.modP 139 1 134 [] [[56,77,50],[56,120,118,45,74,32],[128,4,116,31,35,40,77],[117,31,39,132,98,124,61,122,108,93,8]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 127 13 93 [[112,117,25],[64,38,119,99,100,113,17,2,10,67]] [], Step.modP 137 13 121 [[60,69,4,28,11]] [[136,104,2,125,68,52,91,10,31,11,89,119,78,51,81,71,56,86]]],
  Cert.steps [Step.modP 127 12 104 [[59,124,98],[54,53,121,107,14,92,77,81,26]] [], Step.modP 137 12 103 [[98],[74,47],[19,111]] [[16,32,21,115,120,42,9,87,86,17,59,56,8,0,22,78,81]], Step.modP 131 3 100 [[9,97],[54,14]] [[130,84,7,66,89,11,69,44,5,119,23,16]]],
  Cert.steps [Step.modP 127 11 112 [[2],[67,9],[110,60],[74,83],[89,108,79,2]] [], Step.modP 131 11 57 [] [[23,105,115,7,42,15,54,109,14,94,106,125,92,34,29]]],
  Cert.steps [Step.modP 127 10 79 [[70],[55,120,74],[110,81,19,80,58,44]] [], Step.modP 137 10 109 [[128],[87,101,132],[77,97,36,114,8,31,122,69],[133,28,43,78,117,26,100,77]] [], Step.modP 131 9 34 [[6],[7,12,96]] [[10,21,87,91,61,54,67,126,49,91]], Step.modP 163 4 49 [[2,10]] [[138,71,112,119,153,133,9,93],[65,3,106,67,137,147,39,139,82,11,6,47,45,110,133,102,49,48,44,58,45,5,18,75,134,64,109,73,25,114,41,27,17,4,144,130]]],
  Cert.steps [Step.modP 127 9 67 [[83,18],[80,12,96],[126,121,123,106]] [], Step.modP 137 9 63 [[58],[5,124],[61,3,133,136,126],[75,36,1,23,9],[51,14,124,109,44,55]] [], Step.modP 149 9 39 [[123,137]] [[2,114,118,89,2,140,49,59,121,132,103,72,133,94],[18,89,60,110,64,111,33,41,73,136,81,72,39,67,22]], Step.modP 167 2 148 [[115]] [[85,49,6],[53,111,116,81,18,46,119,5,36,164],[3,57,142,157,32,0,148,8,144,24,80,154,36,96,7,50,16,42,154,12,104,159,63,20,89,103,150,52,111,29,54,4,82,29,162]]],
  Cert.steps [Step.modP 127 8 71 [[34,15],[56,46],[93,113,82,64]] [], Step.modP 137 8 103 [] [[4,38,32,40,52,126,16,24,71,112,12,110,107,72,41,125,61,64]]],
  Cert.steps [Step.modP 127 7 118 [[110,15],[105,13],[125,110,2]] [], Step.modP 139 7 110 [[112,35,90,87,95,101]] [[109,32,93,82,126,88,2,112,41,8,72,82,68]]],
  Cert.steps [Step.modP 127 6 82 [[12],[121],[41,100],[63,83]] [], Step.modP 139 6 112 [[40],[96],[86]] [[68,19,100,41,74,71,38,19,86,73,70,102,20,57,121]], Step.modP 137 3 59 [[114]] [[44,21,113,119,114,69],[40,49,71,49,95,26,80,24,87]], Step.modP 151 1 116 [] [[44,20,35],[83,128,54,48,48],[51,71,117,60,57,64,126,76,3,63,55,137,124,36,4,140,142,27,112,79,147,136]]],
  Cert.steps [Step.modP 127 5 123 [[7],[121],[31,42,93]] [], Step.modP 131 5 32 [[56,115,36]] [[53,74,61,126,17,60]], Step.modP 137 3 30 [[36]] [[77,59,27,64,72,71,7,57,110,60,53,6,65,63]]],
  Cert.steps [Step.modP 127 4 74 [[116],[105,39,10]] [], Step.modP 131 4 107 [[15,109,53,37],[4,95,7,92]] [], Step.modP 151 4 47 [[98],[19,48]] [[108,43,99,149,90,50,71,133],[143,121,122,101,100,77,67,33],[137,50,7,149,32,45,113,77,134]]],
  Cert.steps [Step.modP 127 3 108 [[20,56,31]] [], Step.modP 131 3 110 [] [[106,65,14,27,66,36,31]]],
  Cert.steps [Step.modP 127 2 36 [[60,63]] [], Step.modP 137 2 34 [] [[133,29,62,85,91,88,35,39,66,94,86,134]]],
  Cert.steps [Step.modP 127 1 123 [[95]] [], Step.modP 157 1 39 [] [[153,120,104,35,92,122,117,62,59,127,45,99,63,72,19,94,7,113,133,70,4,142,35,23,133,122,4,96,146,2,110]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 131 3 124 [[16],[69,16]] [], Step.modP 137 3 49 [[108],[67]] [[120,111,23,82,69,127,131]], Step.modP 139 2 90 [[53]] [[32,2,125],[85,59,63,62,67,22,132]], Step.modP 167 1 135 [] [[95,165],[106,70],[147,89,23],[73,34,89,63,13,79,145],[42,33,87,33,144,131,61,58,29,86,123,141,16,137,53,106,43,98,54,148,140,52,44,24,130]]],
  Cert.twoPow 7,
  Cert.steps [Step.modP 131 1 127 [[98]] [], Step.modP 151 1 126 [] [[108,8,11],[101,12,44,108,120,91],[126,2,103,95,146,49,65,66,150,124,64,6]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 137 5 64 [[67],[29],[28,53,74]] [], Step.modP 139 5 97 [[73],[24,121,113],[118,120,125]] [], Step.modP 157 4 90 [[133],[130]] [[114,65,103,57,80,155,133,139,53,124,96,95,6,57,58,52,6,144,67,117,78,145,84]], Step.modP 167 1 86 [] [[134,59,117,87,52,41,109,14,43,65,43,32,113,33,158,140,164,69,127,77,127,121,79,25,60,47,117,72,39,75,27,48,51,19,33]]],
  Cert.steps [Step.modP 137 4 105 [[48],[85,75,88]] [], Step.modP 139 4 38 [[91]] [[49,135,27,136,116]], Step.modP 157 1 10 [] [[132,126,76],[20,79,44,141,62,4,91],[72,138,152,139,134,41,0,147,155,71,150,88,29,141]]],
  Cert.steps [Step.modP 137 3 11 [[9],[18,93]] [], Step.modP 139 3 19 [[58]] [[125,47,107,45]], Step.modP 163 1 99 [] [[28,92,95,31,64,134,162,133,136,127,78,71,110,14,42,145,13,100,66,113,38,138,72,126,138,112,152,86,115]]],
  Cert.steps [Step.modP 137 2 36 [[118,68]] [], Step.modP 139 2 35 [[138]] [[135,118,0]]],
  Cert.steps [Step.modP 137 1 133 [[34]] [], Step.modP 139 1 17 [] [[90,128,34]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 139 1 135 [[104]] [], Step.modP 149 1 114 [] [[17,41,18,16,146,74,93,79,88,44,109]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 149 9 119 [[144,30,95,79,94,14,41,85,35]] [], Step.modP 151 9 61 [[7]] [[29,7,115,34,41,80,1,77,4,28]]],
  Cert.steps [Step.modP 149 8 7 [[145,134,8],[133,147,111,125,139]] [], Step.modP 151 8 94 [] [[98,106,42,78,121,22,43,84,34,73]]],
  Cert.steps [Step.modP 149 7 124 [[109],[133,35],[115,37,56,115]] [], Step.modP 151 7 147 [[133]] [[86,51,106,30,134,135,94,129]], Step.modP 163 1 73 [] [[72,44],[66,81,99,39],[107,114,47,84,99,51,121,110,58,151,133,0,28,75,34]]],
  Cert.steps [Step.modP 149 6 6 [[23],[115],[100,32,57,84]] [], Step.modP 163 6 161 [] [[81,153,111,79,58,24,50,140,25],[1,125,157,150,162,64,17,84,38,105,133]]],
  Cert.steps [Step.modP 149 5 119 [[144,6,2,52,36]] [], Step.modP 151 5 131 [] [[83,113,119,134,138,86,36]]],
  Cert.steps [Step.modP 149 4 132 [[110],[129,9,38]] [], Step.modP 151 4 22 [[83]] [[54,2,125,121,142]], Step.modP 157 1 144 [] [[8,73],[92,77,36],[35,85,119,70,125,81,45]]],
  Cert.steps [Step.modP 149 3 47 [[130,18,111]] [], Step.modP 157 3 138 [] [[33,9,22,28,76,17,147,1,72,85,115]]],
  Cert.steps [Step.modP 149 2 36 [[142],[81]] [], Step.modP 151 2 68 [[23]] [[14,70,127]], Step.modP 181 1 138 [] [[101,152,98,119,174,43,61,140,37,26,81,8,73,63,1,15,85,95,150,42,12,74,126,123,15,19,180,69,8,73,24,100,158,82]]],
  Cert.steps [Step.modP 149 1 145 [[37]] [], Step.modP 151 1 53 [] [[57,133,37]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 151 1 147 [[113]] [], Step.modP 157 1 144 [] [[113,79],[141,21],[58,153,16]]],
  Cert.eisenstein
]

private lemma check_2 : checkAllGo 101 certs2 = true := by decide +kernel

private def certs3 : List Cert := [
  Cert.steps [Step.modP 157 5 81 [[126,85,37,16,38]] [], Step.modP 167 5 136 [[151],[50,13]] [[2,116,135,83,81,86,118,65,159,83,53,41]]],
  Cert.steps [Step.modP 157 4 33 [[24,129],[45,27]] [], Step.modP 167 4 61 [[3],[97,21]] [[75,136,143,147,164,97,133,145,141,138,56]], Step.modP 191 2 67 [[147]] [[160,94,34],[61,185,21,6],[152,73,73,17,45,2,25,64,183,8,2,156,176,94,159,160,44,42,179,107,18,108,28,62,109,64,159,172,63,90]]],
  Cert.steps [Step.modP 157 3 71 [[115,132,117]] [], Step.modP 163 3 3 [[1],[158]] [[76,97,143,39,138,133,124]]],
  Cert.steps [Step.modP 157 2 36 [[48,78]] [], Step.modP 163 2 49 [] [[148,84,64],[108,124,128,131,97]]],
  Cert.steps [Step.modP 157 1 153 [[39]] [], Step.modP 191 1 37 [] [[120,156,33],[126,113,154,81,40,68,41,142,110,47,183,64,170,54,29,45,156,6,188,156,121,32,109,128,6,167,180,188,95,10,65,6]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 163 5 66 [[125,138],[119,22,146]] [], Step.modP 173 5 52 [[119,95]] [[160,134,37,89,98,27,25,57,112,21,84,160,31]], Step.modP 197 2 7 [[48]] [[127,137,127,114],[106,11,93,27,11,37,4,98,67,55,12,131,115,37,95,167],[146,196,8,42,50,152,83,160,93,9,26,162,96,22,67,108,42,6]]],
  Cert.steps [Step.modP 163 4 10 [[49,153,135,162]] [], Step.modP 179 4 168 [[99],[33]] [[60,117,143,135,73],[64,36,108,140,128,175,175,4,79,36,57,13,148]]],
  Cert.steps [Step.modP 163 3 89 [[155],[19,48]] [], Step.modP 167 3 53 [] [[104,1,148,123,124,11,40]]],
  Cert.steps [Step.modP 163 2 36 [[77,81]] [], Step.modP 167 2 72 [] [[58,149,52,44,86,82]]],
  Cert.steps [Step.modP 163 1 159 [[122]] [], Step.qNoRoot 337],
  Cert.eisenstein,
  Cert.steps [Step.modP 167 3 101 [[43,107,41]] [], Step.modP 173 3 124 [] [[74,51,31,104],[99,46,104,119,110]]],
  Cert.steps [Step.modP 167 2 36 [[116,83]] [], Step.modP 173 2 126 [] [[92,69,104,10,147,124,143,171]]],
  Cert.steps [Step.modP 167 1 163 [[125]] [], Step.modP 197 1 158 [] [[116,181],[171,82,54,75,47,161,176,152,184,106,42,140,174],[92,59,62,90,163,101,87,16,137,53,164,106,78,185,88,179]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 173 5 160 [[58],[53,162,40,157]] [], Step.modP 191 5 119 [[41],[120,176]] [[144,99,132,41,110,93,152,76,147,168,114,3,163,137,43,15,53,6,116,16]], Step.modP 227 1 168 [] [[207,169,211],[196,62,186,182,67,139,168,49],[55,165,38,14,9,47,77,192,136,100,161,43,36,166,19,141,75,52,199,181,54,102,214,51,177,47,69,202,184,149,218,83,201,132,105,116,2,72,198,101,98,147,60,105,184,159,173,9]]],
  Cert.steps [Step.modP 173 4 56 [[131],[131,47,41]] [], Step.modP 191 4 121 [[45,76]] [[128,166,21,94,47,36,181,44,89,106,121,157,183,144,103,124,173,163,115,14]]],
  Cert.steps [Step.modP 173 3 119 [[134],[75,168]] [], Step.modP 181 3 167 [[79]] [[69,161,84,50],[8,22,41,45,123,4]], Step.modP 193 1 186 [] [[100,131],[93,161,167],[5,40,55,89],[41,17,175,97,136],[190,40,182,174,111,97,127,171,2]]],
  Cert.steps [Step.modP 173 2 36 [[149,86]] [], Step.modP 181 2 34 [] [[120,110,97],[157,102,16,144,119,78,172]]],
  Cert.steps [Step.modP 173 1 169 [[43]] [], Step.modP 181 1 126 [] [[39,38,29],[114,83,11,75,44,14]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 179 5 41 [[62],[5,44,142,71]] [], Step.modP 191 5 63 [] [[94,49,148,48,49,151,72,105,153,145,117,56,54,95,22,45,139]]],
  Cert.steps [Step.modP 179 4 67 [[115],[112,34,63]] [], Step.modP 191 4 12 [[38,61]] [[111,1,94,173,145,13,21,122,72,154,138,28,86,126]]],
  Cert.steps [Step.modP 179 3 137 [[115],[31],[77]] [], Step.modP 181 3 27 [[46,27],[152,110,17]] [], Step.modP 193 3 49 [[137,9,23]] [[110,2,2,183],[177,33,39,179,3,123,166,125,129,31]], Step.modP 211 3 3 [[52,163]] [[10,65,181,59,117,10,68,71,171,156],[150,92,26,24,69,52,94,52,140,208,144,103,74,125,171,176,194,33,158,23,104,8,147]]],
  Cert.steps [Step.modP 179 2 36 [[42],[47]] [], Step.modP 191 2 158 [] [[82,150,17,119],[113,189,166,185,180],[147,158,95,118,175]]],
  Cert.steps [Step.modP 179 1 175 [[134]] [], Step.modP 181 1 143 [] [[100,87,135]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 181 1 177 [[45]] [], Step.modP 191 1 14 [] [[41,187,81,56,144,3,151,175,69,101,45]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 191 9 33 [[37],[163,92,128,79,156,182,126,104]] [], Step.modP 193 9 97 [[32],[48,159,72,175],[48,139,96,43,88,128]] [], Step.modP 197 1 6 [] [[182,192,0,71],[116,4,90,153,105,2,159,128,186,129,73]]],
  Cert.steps [Step.modP 191 8 172 [[58],[190,78],[13,75,32,93,53]] [], Step.modP 197 8 107 [[11],[107]] [[95,68,123,148,127,35,112,79,16,3,92,174]], Step.modP 199 2 80 [] [[102,181,189,44,7,151,166,10,48,9,119,18,125,73,59,195]]],
  Cert.steps [Step.modP 191 7 155 [[60],[123,7,156,27,24,177]] [], Step.modP 199 7 174 [[67]] [[187,129,35,22,5,28,137,101,56,181,78,102,62,178]], Step.modP 193 1 130 [] [[32,122],[30,48],[106,10,13,114,69]]],
  Cert.steps [Step.modP 191 6 6 [[32,142,50,164,43,94]] [], Step.modP 193 6 54 [[49]] [[31,7,104,2,184,55,142]]],
  Cert.steps [Step.modP 191 5 99 [[172],[72,28],[44,133]] [], Step.modP 199 5 83 [[138,159,134],[17,26,149,136]] [[85,141,65,120,38,75]], Step.modP 197 4 163 [[43,108],[103,31,160]] [[149,119,49,124,5,74]], Step.modP 227 3 148 [[99]] [[23,184,51,148,39,95,151,212,102,179,59],[94,106,34,134,182,76,119,70,22,30,2,78,217,34,132,81,172,50,26,82,183,125,44,125,67,174,191,31,2]]],
  Cert.steps [Step.modP 191 4 125 [[10],[90,159,180]] [], Step.modP 197 4 112 [[86],[56,168,128,21]] [[33,138,39,178,186]], Step.modP 223 4 17 [[134,130,147]] [[216,157,29,73,33],[54,75,45,206,104,203,47,4,182],[11,56,2,66,201,144,192,186,97,70,119,110,49,143,141,150,104,202,75]]],
  Cert.steps [Step.modP 191 3 173 [[137],[45,101]] [], Step.modP 197 3 55 [[54],[194,174,29]] [[35,83,87,38,161]], Step.modP 211 3 210 [[163]] [[133,157,68,149],[78,66,5,120,66],[79,75,33,10,124,95,85,115,69,87,128,52,91]], Step.modP 227 1 208 [] [[202,49,13,171],[173,115,138,105,216,106,90,101,44,113,2,124,97,165,27,120,213,131,139,212,3,204,48,190,56,166,33,126,209,221,8,124,160,176,103]]],
  Cert.steps [Step.modP 191 2 36 [[176],[110]] [], Step.modP 193 2 75 [[84]] [[179,17,108]], Step.modP 197 1 88 [] [[51,70],[142,16,105,103,27,125]]],
  Cert.steps [Step.modP 191 1 187 [[143]] [], Step.modP 193 1 179 [] [[124,31,144]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 193 1 189 [[48]] [], Step.modP 199 1 186 [] [[174,128,97],[169,33,181,150]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 197 3 191 [[164,8,147]] [], Step.modP 211 3 8 [[186,165]] [[96,83,46,33,109,137,7,80,78,138,117,136,13,197,200]]],
  Cert.steps [Step.modP 197 2 36 [[104,98]] [], Step.modP 223 2 172 [] [[208,2,77,131,191,75,222],[129,58,179,220,182,55,114,38,114],[15,28,201,141,158,27,54,207,15,218,3,103]]],
  Cert.steps [Step.modP 197 1 193 [[49]] [], Step.modP 227 1 153 [] [[15,96,36,147,24,16,87,47,163,185,35,13,6,180],[109,3,13,94,49,128,67,86,221,93,73,135,86,151,130,180,96]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 199 1 195 [[149]] [], Step.modP 227 1 61 [] [[184,156,219],[216,76,103,223,112,66],[226,184,159,173,73,33,142],[104,139,23,27,135,174,61,34,78,61,186,45,190]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 211 11 106 [[108],[20,103,101,156],[76,55,29,30,18,208]] [], Step.modP 227 11 198 [[3]] [[221,197,169,111,107,203,97,200,166,143,48,139],[217,18,155,167,190,0,23,18,97,49,218,92,219,135]], Step.modP 239 1 77 [] [[133,183],[64,206,45,11,169,44,218],[18,29,53,50,189,149,45,38,0,73,225],[65,176,121,66,167,175,217,201,24,142,4,102,63,60,238,91,13,163,141]]],
  Cert.steps [Step.modP 211 10 70 [[85],[106,197,58,172],[201,91,196,45,57]] [], Step.modP 233 10 74 [[192,127,113,174]] [[30,135,179,70,167,31,107,59,194,71,173],[73,78,116,229,172,22,151,226,229,148,40,42,37,25,63,32,111]], Step.modP 229 4 214 [] [[61,89,226,130,212,114,140,221,139,211,56,208,127,20,167,151,66,98,43,227,29,101,156,98,104,165,97,222]]]
]

private lemma check_3 : checkAllGo 151 certs3 = true := by decide +kernel

private def certs4 : List Cert := [
  Cert.steps [Step.modP 211 9 129 [[110],[8,111,173],[106,195,86,41,84]] [], Step.modP 227 9 211 [] [[213,105,71,197,72,209,115,164,195,206],[151,145,38,51,142,6,115,13,109,1,68,66,167,62,185]]],
  Cert.steps [Step.modP 211 8 1 [[112],[5],[83],[102,147,12,86,9]] [], Step.modP 227 8 78 [[172,72,177,106]] [[79,192,62,49,0,203,109,64,142,0,168,206,147,159,41,197,177,193,22,115]]],
  Cert.steps [Step.modP 211 7 29 [[173],[202,206,199,166,107,89]] [], Step.modP 223 7 158 [[217]] [[219,220,29,63,188,87,59,174,164,173,89,193,15,5,129,143,127,57]], Step.modP 239 1 231 [] [[17,82,126,6],[114,92,32,7,218],[54,131,196,235,192,146,131,111,137,81,56,235,25,9,92,110,92,117,98,107,234,168,174,53,21,66]]],
  Cert.steps [Step.modP 211 6 70 [[47],[202],[3,76,191,66]] [], Step.modP 241 6 180 [] [[45,77,150,67,239,213,147,161,16,72,211,196],[141,14,62,126,193,159,46,23,41,207,215,2,89,137,97,202,146,187,201,123,41,34,167,36]]],
  Cert.steps [Step.modP 211 5 7 [[168],[143,128,111,200]] [], Step.modP 223 5 216 [] [[191,86,125,122,8,145,211,143,210,114,88,85,101,190,29,197,163]]],
  Cert.steps [Step.modP 211 4 47 [[9,155,123,210]] [], Step.modP 223 4 17 [[148],[53,17]] [[37,146,101,89,33,120,154,135,111,72,169,50,54]]],
  Cert.steps [Step.modP 211 3 22 [[40],[170,12]] [], Step.modP 223 3 204 [] [[176,73,154,60,120,13,162,185,112,11,126,184,24,109,52]]],
  Cert.steps [Step.modP 211 2 36 [[135],[181]] [], Step.modP 233 2 177 [] [[151,197,214,23,104,134,27,97],[209,71,160,139,85,164,215,158,184,102,188,5,176,136,144,130]]],
  Cert.steps [Step.modP 211 1 207 [[158]] [], Step.modP 223 1 95 [] [[54,222,3,34,179,138,38,154,70,150,84,220,164]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 223 11 24 [[144],[162],[11,1,142,35,105,33,69,72,193]] [], Step.modP 239 11 77 [] [[171,110,72,50,87,229,91,52,90,139,97,14,33],[163,161,71,155,6,207,158,79,46,30,86,158,26,20]]],
  Cert.steps [Step.modP 223 10 56 [[112,146],[8,26,221,24,151,121,147,186]] [], Step.modP 229 10 193 [[154,46,117],[145,121,215],[201,173,220,205,169,61,92,153,47,122]] [], Step.modP 241 10 24 [[234],[179],[134,226]] [[32,7,117,136,44,44,178,176,84,154,46,56,3,205,136,54,76,211,176,78,56,194,100,77]]],
  Cert.steps [Step.modP 223 9 187 [[130,110],[149,140,111,99,114,93,55]] [], Step.modP 227 9 95 [[96,23,145]] [[210,8,45,171,13,146,147,142,77,22]]],
  Cert.steps [Step.modP 223 8 82 [[152],[115],[79,91],[95,55,114,86]] [], Step.modP 227 8 172 [[81],[153]] [[86,127,127,11,63,70,11,31,175,217]], Step.modP 251 2 189 [] [[85,50,134,202,14,176,37,145,156,82,40,169,56,50,47,7,202,243,76,28,213,115,111,239,72,209,59,37,63,2,230,182,14,33,26,242]]],
  Cert.steps [Step.modP 223 7 13 [[4,64,3],[193,94,114,51]] [], Step.modP 229 7 1 [[92],[197]] [[118,194,145,73,164,225,174,164,57,1,223]]],
  Cert.steps [Step.modP 223 6 132 [[150],[114],[212],[98,133,80]] [], Step.modP 233 6 46 [[63,118]] [[16,154,227,39,168,30,221,29,16,182,223,91,176,111]], Step.modP 239 2 90 [] [[162,115,112,20,109,43,20,170,137,117,148,133,177,103,13,93,20,103,180,80,14,114]]],
  Cert.steps [Step.modP 223 5 51 [[199],[189],[169],[211,55]] [], Step.modP 227 5 52 [[8]] [[221,123,146,105,86,136,62,160]], Step.modP 239 1 207 [] [[38,28,104],[91,27,73,99,87,226,193,3,134,101,7,83,97,167,14,232,97,70]]],
  Cert.steps [Step.modP 223 4 217 [[64],[32],[126,126]] [], Step.modP 229 4 148 [[208],[34,220,32,205]] [[20,95,56,120,157]], Step.modP 233 4 102 [[48],[120,49]] [[222,228,132,225,31,171,187,230,99,137,16]], Step.modP 251 1 119 [] [[172,194,145,237,186,151,193,210,134,19,105],[11,173,5,230,107,167,198,182,111,114,157,230,209,14,143,79,241,156,238,77,138]]],
  Cert.steps [Step.modP 223 3 46 [[143],[221,135]] [], Step.modP 227 3 179 [] [[52,85,114,58,214,212,55]]],
  Cert.steps [Step.modP 223 2 36 [[31,111]] [], Step.modP 229 2 55 [] [[25,59,219,218,181,146,86,227]]],
  Cert.steps [Step.modP 223 1 219 [[167]] [], Step.modP 251 1 116 [] [[179,120,23,177],[219,133,131,12,147,107],[187,208,6,245,242,129,11,186,168,195,49,175,27,154,135,166,62,192,148]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 227 3 54 [[158],[99,125]] [], Step.modP 229 3 158 [[90,123],[177,210,162]] [], Step.modP 241 3 143 [[221]] [[115,93,161,86,188,83,2,46],[89,156,204,65,230,200,171,30]]],
  Cert.steps [Step.modP 227 2 36 [[82,113]] [], Step.modP 241 2 181 [] [[93,25,216,49,226,39,9,23],[13,106,8,3,167,239,49,214]]],
  Cert.steps [Step.modP 227 1 223 [[170]] [], Step.modP 239 1 65 [] [[67,83],[230,124,151,38,42,143,193,27,238,164,93]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 229 1 225 [[57]] [], Step.modP 241 1 225 [] [[193,15],[166,26,123],[240,7,119,26,93,23,129,160]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 233 3 66 [[213],[3,194]] [], Step.modP 241 3 98 [] [[91,215,70,86,172,164,183,184,189,37,178]]],
  Cert.steps [Step.modP 233 2 36 [[123,116]] [], Step.modP 241 2 87 [] [[103,60,229,38],[126,43,240,127,90,80]]],
  Cert.steps [Step.modP 233 1 229 [[58]] [], Step.modP 251 1 246 [] [[120,116,21,52,106,194,23],[105,204,224,95,166,14,23,46,38,230,1,35]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 239 5 70 [[131],[143],[167,192,143]] [], Step.modP 241 5 10 [[65,6],[184,187],[177,33,227]] [], Step.modP 251 5 246 [[43,226,12],[133,170,54,146],[216,92,67,95]] [[174,3,209,5,99,182]], Step.modP 263 4 195 [[73,23],[205,28],[69,232,142,5]] [[46,31,60,187,4,66,46,177,30,240,19,20,62,36,95,24,183,30,191,180,134]], Step.modP 281 4 200 [[15],[159,107]] [[106,205,219,31,168,184,26,217,76,196,3,218,95,170,61,157,22,161,168,224,91,146],[158,13,164,178,222,50,179,34,276,274,72,17,44,166,37,146,201,238,16,65,121,212]]],
  Cert.steps [Step.modP 239 4 120 [[101],[142,96,137]] [], Step.modP 263 4 100 [] [[206,198,11,188,107],[236,147,130,152,256],[70,139,217,119,42,5,59,153],[219,136,21,234,258,94,79,143,40,3]]],
  Cert.steps [Step.modP 239 3 78 [[84],[169,214]] [], Step.modP 241 3 120 [[153]] [[126,200,223,147]], Step.modP 251 1 18 [] [[180,174,118],[120,171,31,101,199,201,120,118,112,171,175,192]]],
  Cert.steps [Step.modP 239 2 36 [[37],[82]] [], Step.modP 241 2 80 [[151,126],[233,114]] [], Step.modP 269 2 120 [[34]] [[6,178,0,44,47,253,214,210,29,36,51,80,264,96,14,146,88,88,216,155,214,5,107,201,171,99,241,267,181,242,227]]],
  Cert.steps [Step.modP 239 1 235 [[179]] [], Step.modP 263 1 146 [] [[45,29],[198,94,143,250,239,256,70,83,126],[140,49,107,114,233,146,237,154,76,99,217,235,108,36]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 241 1 237 [[60]] [], Step.modP 257 1 199 [] [[50,8,216,39,12,77],[88,97,82,163,214,91,45,248,73,62,240]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 251 9 46 [[136,106],[66,102,234,80,160,237,80]] [], Step.modP 263 9 230 [[209,188],[170,119,101,242,246,183]] [[168,247,43,151,214,190,57,231,146,38,15,56,84]], Step.modP 269 2 115 [] [[115,69,249],[221,241,105,206,137],[224,141,167,244,102,182],[175,37,162,245,21,207],[268,220,137,149,125,90,227]]],
  Cert.steps [Step.modP 251 8 243 [[236],[68,0],[151,119,62,220,13]] [], Step.modP 263 8 253 [[221,103]] [[203,2,42,5,151,15,225,199,23],[137,200,90,108,182,209,27,47,132]], Step.modP 257 2 44 [] [[36,230,252,10,237],[153,104,138,124,4,234,161,25,145]]],
  Cert.steps [Step.modP 251 7 53 [[136],[235],[157,173],[175,52,19]] [], Step.modP 257 7 137 [[53],[174,18],[229,3,136,82,4],[78,167,130,5,243]] [], Step.modP 263 7 227 [[2],[93],[108,111,2,88]] [[170,21,227,42,128,200,40,8,54,235,122,227,141]], Step.modP 269 6 44 [[34],[76,11,239]] [[90,78,144,64,49,5,194],[65,28,161,167,102,164,208,56,227,111,152,147,177,132]], Step.modP 293 1 35 [] [[100,251],[162,26,289,51],[196,192,176,0,164,16,180,283,251,82,226,127,55,220,262,220,15,227,16,117,182],[127,181,190,232,20,180,171,4,12,36,155,175,196,36,114,29,55,55,21,15,126,163]]],
  Cert.steps [Step.modP 251 6 125 [[227],[51],[89,71,132,97]] [], Step.modP 263 6 104 [[228]] [[119,14,248,24,201,3,5,103,197,139,103,216,120,17,200,228,162]], Step.modP 269 1 142 [] [[82,36],[7,130,267,40,95,124,0,237,14,215,46,152,240,2,114,41,26,65,204,174,244,227]]],
  Cert.steps [Step.modP 251 5 250 [[43],[177],[220,136,218]] [], Step.modP 257 5 196 [[84,132]] [[241,73,22,194,117,224,18,180,58]], Step.modP 263 2 41 [] [[61,199,59],[194,194,234,20,77,216],[186,1,121,149,23,163,84,181]]],
  Cert.steps [Step.modP 251 4 131 [[165],[26,208,85]] [], Step.modP 263 4 39 [] [[169,144,238,1,11,49,226],[148,100,168,210,222,162,166,199,33]]],
  Cert.steps [Step.modP 251 3 102 [[200],[211,113]] [], Step.modP 269 3 148 [] [[20,84,7,32,24,122,137,68,231,218,204,81,120,232,209,129,110,6,193,197,62]]],
  Cert.steps [Step.modP 251 2 36 [[22],[103]] [], Step.modP 257 2 143 [[164]] [[251,108,29],[114,249,49,62]], Step.modP 271 1 138 [] [[217,43],[14,13,153,142,227,200],[155,234,236,104,117,94,90,0,226,57,153,122,45,158]]],
  Cert.steps [Step.modP 251 1 247 [[188]] [], Step.modP 257 1 200 [] [[113,238],[16,83,246,198,210]]],
  Cert.eisenstein
]

private lemma check_4 : checkAllGo 201 certs4 = true := by decide +kernel

private def certs5 : List Cert := [
  Cert.steps [Step.modP 257 5 232 [[212],[6],[223,54,102]] [], Step.modP 271 5 115 [[188]] [[117,249,71,186,48,113],[73,31,259,159,191,171,47,20,51,23,97,33]], Step.modP 263 1 115 [] [[15,232],[36,155],[104,262,90],[26,182,26,112]]],
  Cert.steps [Step.modP 257 4 17 [[121,236,155,256]] [], Step.modP 263 4 68 [[82]] [[134,232,91,199,126,201,35,211,47]]],
  Cert.steps [Step.modP 257 3 114 [[124,216,192]] [], Step.modP 269 3 44 [[118]] [[236,207,2,151,7,237],[95,207,90,206,73,64,56,112]]],
  Cert.steps [Step.modP 257 2 36 [[50,128]] [], Step.modP 263 2 26 [] [[172,56,97,51,18,31,164,261]]],
  Cert.steps [Step.modP 257 1 253 [[64]] [], Step.modP 263 1 94 [] [[14,40,200,27,141,247,64]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 263 5 142 [[223],[226],[183,73,10]] [], Step.modP 271 5 43 [[262]] [[7,111,120,49,242,15,232,182,243,63,217,209]], Step.modP 283 1 35 [] [[152,105],[221,119,261,280,203,123,180],[121,89,72,158,95,65,133,15,237,222,9,257,205,108,249,204]]],
  Cert.steps [Step.modP 263 4 166 [[108],[159],[5,258]] [], Step.modP 269 4 57 [[245,136]] [[152,220,239,117,223,33,238,265]], Step.modP 283 2 99 [[36]] [[96,254,207,170],[173,68,223,160,212,15,226,239],[277,67,159,20,207,96,41,13,168,79,115]]],
  Cert.steps [Step.modP 263 3 126 [[140],[180,188]] [], Step.modP 271 3 181 [[210]] [[118,158,198,181,199],[123,101,238,113,198]], Step.modP 269 1 81 [] [[152,220],[13,11,229,192,89,29,114]]],
  Cert.steps [Step.modP 263 2 36 [[95,131]] [], Step.modP 293 2 144 [] [[236,185,39,250],[37,64,152,27,121,214],[244,160,44,222,149,270,203],[4,85,217,116,54,140,217,79,210,244,149,161,234,274,204]]],
  Cert.steps [Step.modP 263 1 259 [[197]] [], Step.modP 269 1 79 [] [[126,42,4,175,72,216,200]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 269 5 249 [[191],[264,55,157,144]] [], Step.modP 271 5 120 [] [[201,195,10,136,191,38,66]]],
  Cert.steps [Step.modP 269 4 58 [[179],[62],[163,27]] [], Step.modP 271 4 126 [[218,34],[95,182,6,100]] [], Step.modP 283 4 218 [[211],[132,187]] [[39,221,229,241,242,253,264,254,132,25,37,220,257,265,22]], Step.modP 277 2 76 [] [[81,201,1,202],[210,25,66,163,216,253,106,72]]],
  Cert.steps [Step.modP 269 3 138 [[152],[224,49]] [], Step.modP 271 3 181 [[127,95],[175,234,107]] [], Step.modP 281 3 116 [[248,131]] [[114,184,270,110,199,135,236,171,25,67,158,9,76]], Step.modP 307 2 131 [] [[75,83,165,110,40,96,268,172,19,278,110,4,210,121,184,6,120,11,133,114,166,260,267,117,197,26,228,117,33,83,125,45,270,303,89,153,271,128,32,265,220]]],
  Cert.steps [Step.modP 269 2 36 [[212],[191]] [], Step.modP 271 2 22 [] [[37,94,86,270]]],
  Cert.steps [Step.modP 269 1 265 [[67]] [], Step.modP 283 1 255 [] [[209,202],[215,228,138],[216,254,108,24,153,277,232,206,12,10]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 271 1 267 [[203]] [], Step.modP 283 1 39 [] [[254,29,259,19,106,158,141,212,200,260,163,38,209]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 277 5 206 [[106],[17,165],[26,74]] [], Step.modP 281 5 232 [[6,70]] [[108,171,180,159,5,206,279]], Step.modP 283 2 72 [[133]] [[97,262,206,228,128],[253,65,67,282,90]]],
  Cert.steps [Step.modP 277 4 191 [[272,68],[172,208]] [], Step.modP 281 4 45 [[197],[15,43]] [[68,81,235,167,39]], Step.modP 293 2 33 [[235]] [[54,127,52,193,278],[63,179,106,44,42,1],[79,8,12,89,215,56,93,67]]],
  Cert.steps [Step.modP 277 3 154 [[216],[127,268]] [], Step.modP 281 3 53 [[149,273]] [[126,102,155,233,217]], Step.modP 293 2 255 [] [[239,200,204,14,53,5,142,76,139,272,244,108,252,275,86,292,160,48,215]]],
  Cert.steps [Step.modP 277 2 36 [[177,138]] [], Step.modP 293 2 36 [] [[133,285,158],[39,85,230,241,3,48,39],[161,248,243,56,96,26,213,238]]],
  Cert.steps [Step.modP 277 1 273 [[69]] [], Step.modP 283 1 119 [] [[88,196,262,43,117,259,69]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 281 3 162 [[256],[109,235]] [], Step.modP 283 3 171 [[238]] [[131,88,197,256]], Step.modP 293 1 260 [] [[71,143,122,13,54,33,132,185,32,239,56,35,179,227,216]]],
  Cert.steps [Step.modP 281 2 36 [[134],[6]] [], Step.modP 283 2 89 [[249]] [[270,126,33]], Step.modP 313 1 158 [] [[216,286,186,74,69,29,134],[95,141,282,270,278,107,260,134],[94,204,38,271,160,200,200,80],[6,33,125,227,143,108,218,263,36,181,113]]],
  Cert.steps [Step.modP 281 1 277 [[70]] [], Step.modP 283 1 166 [] [[104,102,70]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 283 1 279 [[212]] [], Step.modP 293 1 55 [] [[281,131,276],[194,79,105,40,129,181,271,234]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 293 9 262 [[71],[112,268,242,244],[219,189,257,49]] [], Step.modP 307 9 111 [[86,157],[246,84],[98,115,76],[70,273,202,276,246,11,116,104],[39,280,291,55,28,2,265,264]] [], Step.modP 317 8 251 [[44],[181]] [[259,188,236,219,140,287,238,89,31],[285,83,204,171,238,284,0,144,196,154],[282,68,86,59,277,223,15,237,143,263,198,295]]],
  Cert.steps [Step.modP 293 8 191 [[169],[124,50],[156,200,244,140,72]] [], Step.modP 313 8 238 [[267],[125,62,51,302]] [[213,97,81,179,148,205,91,42,6],[275,143,260,180,105,66,197,45,213,46,121,68,298,44]], Step.modP 307 5 145 [[65],[266,248]] [[217,250,151,288,37,218],[104,162,160,257,63,31,305,39,147,249,35,245,231]], Step.modP 311 1 125 [] [[12,167,299,16,178,273,69],[147,220,95,135,176,222,92,137,133,68,265,149,14,226,143,61,63,156,80]]],
  Cert.steps [Step.modP 293 7 269 [[61,214,38,197,140,67,218]] [], Step.modP 307 7 125 [[159],[63,229,152,144]] [[295,176,292,186,31,279,51,64,130,22,196,56,26,300,242,229]]],
  Cert.steps [Step.modP 293 6 267 [[181],[77],[238],[252,243,235]] [], Step.modP 307 6 149 [[115]] [[70,230,188,93,192,260,240,125,74,3,237,273,95,1,138,241,59,43,187]], Step.modP 311 1 156 [] [[130,225],[169,127,211,278,144,106,195,257,14,193,220],[28,270,272,57,255,42,190,294,282,60,171]]],
  Cert.steps [Step.modP 293 5 77 [[158,137],[203,189,228]] [], Step.modP 307 5 231 [[59,298,122,228]] [[170,293,176,95,187,224,127,14,147,113,243,47,206,89,151]]],
  Cert.steps [Step.modP 293 4 212 [[170,287,81,292]] [], Step.modP 307 4 53 [[111,271],[22,109,81]] [[302,200,243,161,95,142],[248,298,151,72,126,16,269]]],
  Cert.steps [Step.modP 293 3 186 [[287],[225,225]] [], Step.modP 313 3 58 [] [[4,142,274,152,135,184,164,68],[85,50,173,191,257,11,196,46,246,160,278,252,2,113,161]]],
  Cert.steps [Step.modP 293 2 36 [[57,146]] [], Step.modP 307 2 63 [[235]] [[89,3,278,41,4,6,249,204,43,132,59,63,235,76,68]]],
  Cert.steps [Step.modP 293 1 289 [[73]] [], Step.modP 317 1 145 [] [[287,211],[299,7,150,150,172,227,310,174,80,172,179,303,182,93,243,122,98,268,47,83,83,298,179]]],
  Cert.eisenstein,
  Cert.steps [Step.modP 307 13 154 [[2,123,86,286,152,202,210,40,225,284,72,32,227]] [], Step.modP 313 13 76 [[197,126,283,278,116,15,30,157],[6,288,63,75,86,61,226,277,135,88,73]] []],
  Cert.steps [Step.modP 307 12 176 [[74],[212],[193],[29],[217,11,130,108,78,263,193,103]] [], Step.modP 311 12 83 [[27],[209,194],[232,120,260,129,180],[290,204,135,167,173,163,243,217]] [], Step.modP 313 11 241 [[304],[54,271,213],[107,271,287],[225,4,116,211],[215,103,243,218,296,197,76]] [], Step.modP 331 11 43 [[109,244,70,168,153,264],[237,185,14,101,72,157]] [[292,235,42,321,322,274,65,236,148,208,260,239,278,234,273,136,240,209,32,71,217,233,330,232]]],
  Cert.steps [Step.modP 307 11 154 [[87],[64,297],[254,285],[299,276,4,67,178,19]] [], Step.modP 317 11 260 [[307,304,194,60,224],[146,174,253,249,57,261,58],[296,174,7,54,70,25,316,310,109]] [], Step.modP 311 9 299 [[195,45,24,144]] [[145,24,287,25,235,258,222,220,46,234,241]]],
  Cert.steps [Step.modP 307 10 294 [[159],[214],[209,198,260],[187,70,161,272,132]] [], Step.modP 311 10 280 [[138]] [[266,198,46,169,272,68,187,44,204,243,83,100,14]], Step.modP 317 1 167 [] [[86,289,28],[41,217,200,287,8],[11,41,53,112,14,195,199,181,50,35,257,276]]],
  Cert.steps [Step.modP 307 9 205 [[142],[197,233,292],[249,151,293,90,101]] [], Step.modP 311 9 238 [[47,24,103,277,189],[31,235,17,251,39,183,63,41]] [], Step.modP 313 8 197 [[27],[195],[258,83,172,96,208,222],[66,98,240,196,171,168,100]] [], Step.modP 317 8 43 [[238],[136,302],[221,172]] [[313,138,246,169,104,2,289,120,173,80,24,298,134,155]]],
  Cert.steps [Step.modP 307 8 269 [[255],[181,19,204,305,226,181,50]] [], Step.modP 313 8 256 [[279,34],[46,88,103]] [[302,162,122,52,234,59,8,152,16]]],
  Cert.steps [Step.modP 307 7 45 [[243],[286,1,122,33,25,139]] [], Step.modP 313 7 18 [[221]] [[227,238,276,279,48,67,143,90,166,193,36,167]], Step.modP 311 1 97 [] [[198,11],[66,206,188],[241,267,13,297,2,187]]],
  Cert.steps [Step.modP 307 6 9 [[159],[168],[91,167,247,132]] [], Step.modP 331 6 297 [[92,117,252]] [[317,265,144,127,15,132,74,90,82],[96,180,301,195,240,250,48,252,241,32,54,9,137,98,219,149,303,155]]],
  Cert.steps [Step.modP 307 5 45 [[116,303,98,190,229]] [], Step.modP 317 5 142 [[169,307,186],[206,170,96,256]] [[270,151,56,90,274,209,81,109]]]
]

private lemma check_5 : checkAllGo 251 certs5 = true := by decide +kernel


private theorem aperyPoly_irred_le_301 (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 301) :
    Irreducible (OeisA5258.aperyPoly n) := by
  by_cases c0 : n ≤ 50
  · exact checkAllGo_sound 1 certs0 check_0 n h1 (by simp [certs0]; omega) h1
  · by_cases c1 : n ≤ 100
    · exact checkAllGo_sound 51 certs1 check_1 n (by omega) (by simp [certs1]; omega) h1
    · by_cases c2 : n ≤ 150
      · exact checkAllGo_sound 101 certs2 check_2 n (by omega) (by simp [certs2]; omega) h1
      · by_cases c3 : n ≤ 200
        · exact checkAllGo_sound 151 certs3 check_3 n (by omega) (by simp [certs3]; omega) h1
        · by_cases c4 : n ≤ 250
          · exact checkAllGo_sound 201 certs4 check_4 n (by omega) (by simp [certs4]; omega) h1
          · exact checkAllGo_sound 251 certs5 check_5 n (by omega) (by simp [certs5]; omega) h1

end A5258Proof

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 _ _
  exact A5258Proof.aperyPoly_irred_le_301 n h1 h2
