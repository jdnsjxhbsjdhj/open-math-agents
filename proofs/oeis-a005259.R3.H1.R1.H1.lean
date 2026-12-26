import OMAReductions.R_oeis_a005259_R3_H1_R1

-- Step oeis-a005259.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a005259.R3.H1.R1
-- Credit: @seionwon

open Polynomial

namespace A005259Proof

private inductive Step where
  | modP (p D lc : ℕ) (sirs birs : List (List ℕ))
  | qNoRoot (q : ℕ)

private inductive Cert where
  | primeSkip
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
    match Nat.ble 2 dm && Nat.ble dm 75 with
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
    let inv2 := (inv * inv) % p
    let inv4 := (inv2 * inv2) % p
    let a := (n - k) % p
    let b := (n + k + 1) % p
    let num := (((a * a) % p) * ((b * b) % p)) % p
    let ck' := (((ck * num) % p) * inv4) % p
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
        match Nat.ble dm 0 || Nat.ble 76 (dm + degRest) with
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
          Nat.ble 1 lc && Nat.ble lc (p - 1) && Nat.ble g 73 && Nat.ble (2 * g + 1) n with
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
              let loMask := mask &&& ((1 <<< (g + 1)) - 1)
              let half := (n - g) / 2
              let hiEmpty := Nat.beq (mask >>> half) 0
              let evenGap := Nat.beq ((n - g) % 2) 0
              let needCase3 := evenGap && !hiEmpty
              let okLo := Nat.beq (loMask >>> (D + 1)) 0
              let okC3 := !needCase3 || Nat.beq (mask >>> (half + D + 1)) 0
              match okLo && okC3 with
              | false => none
              | true =>
                let sm := subsetMask sirs
                let allowed := match needCase3 with
                  | true => sm ||| (sm <<< half)
                  | false => sm
                some (mask &&& allowed)

private def checkStepsGo (n : ℕ) : ℕ → List Step → Bool
  | mask, [] => Nat.beq mask 0
  | mask, s :: ss =>
    match checkStep n mask s with
    | none => false
    | some mask' => checkStepsGo n mask' ss

private def checkCert (n : ℕ) : Cert → Bool
  | Cert.primeSkip => isPrimeSmall n
  | Cert.qIrred q =>
    match isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 75 with
    | false => false
    | true =>
      let f := aperyModP n q n
      let pn := powB n
      let lc := f / pn
      let inv := powModNat lc (q - 2) q
      let fMonic := scaleLanesGo q inv (n + 1) 1 f 0
      let mtail := fMonic % pn
      checkNoFactorPacked q (n / 2) n fMonic mtail
  | Cert.steps ss =>
    checkStepsGo n ((1 <<< (n / 2 + 1)) - 2) ss

private def checkStepGo (start stride : ℕ) : List Cert → Bool
  | [] => true
  | c :: cs => checkCert start c && checkStepGo (start + stride) stride cs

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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm75 : dm ≤ 75)
    (hmtail : lanesLe (p - 1) dm mtail)
    (ha : lanesLe (p - 1) dm a) (hb : lanesLe (p - 1) dm b) :
    let r := mulModPacked p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) a b
    lanesLe (p - 1) dm r ∧
    (X ^ dm + toPoly p dm mtail) ∣ (toPoly p dm a * toPoly p dm b - toPoly p dm r) := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hBmul : dm * (p - 1) * (p - 1) < B := by
    have h1 : p - 1 ≤ 900 := by omega
    have h2 : dm * (p - 1) * (p - 1) ≤ 75 * 900 * 900 :=
      Nat.mul_le_mul (Nat.mul_le_mul hdm75 h1) h1
    have h3 : 75 * 900 * 900 < B := by decide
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
    have ha1 : dm * (p - 1) * (p - 1) ≤ 75 * 900 * 900 := Nat.mul_le_mul (Nat.mul_le_mul hdm75 h1) h1
    have ha2 : (dm - 1) * (p * p) ≤ 75 * (900 * 900) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp900 hp900)
    have h3 : 75 * 900 * 900 + 75 * (900 * 900) < B := by decide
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm75 : dm ≤ 75)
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
            exact mulModPacked_sound hp hp900 hdm2 hdm75 hmtail hacc hb
        cases hhalf0 : Nat.beq (e / 2) 0
        · have hhalf_lt : e / 2 < 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
            omega
          have hsq := mulModPacked_sound hp hp900 hdm2 hdm75 hmtail hb hb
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm75 : dm ≤ 75)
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
        have hgo := powModPackedGo_sound hp hp900 hdm2 hdm75 hmtail 10 xp p 1 (by omega) hxp h1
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
        mulModPacked_sound hp hp900 hdm2 hdm75 hmtail hacc hdiff.1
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
    (hp : p.Prime) (hp900 : p ≤ 900) (hmax : maxDeg ≤ 75)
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
        have h1 : (da + 1 - db) * (p * p) ≤ 76 * (900 * 900) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp900 hp900)
        have h2 : 900 + 76 * (900 * 900) < B := by decide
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

private lemma gcdPacked_sound {p maxDeg : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hmax : maxDeg ≤ 75) :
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
    cases hdm : Nat.ble 2 dm && Nat.ble dm 75
    · rw [hdm] at hck; simp at hck
    · rw [hdm] at hck
      have ⟨hd1, hd2⟩ := Bool.and_eq_true_iff.mp hdm
      have hdm2 : 2 ≤ dm := Nat.le_of_ble_eq_true hd1
      have hdm75 : dm ≤ 75 := Nat.le_of_ble_eq_true hd2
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
      have hprod := prodDiffGo_sound hp2 hp900 hdm2 hdm75 hmtail dlim 0 B 1 hB_lanes h1_lanes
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
      have hcop_pr := gcdPacked_sound hp hp900 hdm75 (dm + 2) hFull pr hfull_lanes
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hd : d1 + d2 ≤ 75)
    (ha : lanesLe (p - 1) (d1 + 1) a) (hb : lanesLe (p - 1) (d2 + 1) b) :
    lanesLe (p - 1) (d1 + d2 + 1) (mulClean p (d1 + d2) a b) ∧
    toPoly p (d1 + d2 + 1) (mulClean p (d1 + d2) a b) =
      toPoly p (d1 + 1) a * toPoly p (d2 + 1) b := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hBmul : (d1 + 1) * (p - 1) * (p - 1) < B := by
    have h1 : (d1 + 1) * (p - 1) * (p - 1) ≤ 76 * 900 * 900 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : 76 * 900 * 900 < B := by decide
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

private lemma monic_X_pow_add_toPoly {p dm mtail : ℕ} [Fact p.Prime] :
    (X ^ dm + toPoly p dm mtail : Polynomial (ZMod p)).Monic := by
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
  exact (Polynomial.monic_X_pow dm).add_of_left hlt

private lemma checkFactors_cons_small (p D : ℕ) (tail : List ℕ) (rest : List (List ℕ)) :
    checkFactors p D true (tail :: rest) =
      match checkFactors p D true rest with
      | none => none
      | some (degRest, prodRest) =>
        match packMonic p tail with
        | none => none
        | some (dm, hFull, mtail) =>
          match Nat.ble dm 0 || Nat.ble 76 (dm + degRest) with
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
          match Nat.ble dm 0 || Nat.ble 76 (dm + degRest) with
          | true => none
          | false =>
            let dlim := match Nat.ble D (dm / 2) with | true => D | false => dm / 2
            match Nat.ble (D + 1) dm && checkNoFactorPacked p dlim dm hFull mtail with
            | false => none
            | true => some (dm + degRest, mulClean p (dm + degRest) hFull prodRest) := rfl

private lemma checkFactors_small_sound {p D : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) :
    ∀ ts degS prodS, checkFactors p D true ts = some (degS, prodS) →
    degS ≤ 75 ∧ lanesLe (p - 1) (degS + 1) prodS ∧
    (toPoly p (degS + 1) prodS).Monic ∧ (toPoly p (degS + 1) prodS).natDegree = degS ∧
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
      have h1 : toPoly p 1 1 = 1 := by simp [toPoly, Nat.mod_eq_of_lt (by decide : 1 < B)]
      refine ⟨by omega, ?_, by rw [h1]; exact Polynomial.monic_one, by rw [h1]; simp,
        [], ⟨rfl, by intro i hi; simp at hi, by rw [h1]; simp⟩⟩
      exact ⟨by rw [Nat.mod_eq_of_lt (by decide : 1 < B)]; omega,
        by rw [Nat.div_eq_of_lt (by decide : 1 < B)]; rfl⟩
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
              cases hbd : Nat.ble dm 0 || Nat.ble 76 (dm + degRest)
              · rw [hbd] at h; dsimp only at h
                cases hok : Nat.ble dm D && checkNoFactorPacked p (dm / 2) dm hFull mtail
                · rw [hok] at h; simp at h
                · rw [hok] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have ⟨hbd1, hbd2⟩ := Bool.or_eq_false_iff.mp hbd
                  have hdm_pos : 1 ≤ dm := nat_le_of_ble_false hbd1
                  have hdeg_le : dm + degRest ≤ 75 := by have := nat_le_of_ble_false hbd2; omega
                  have hck_true : checkNoFactorPacked p (dm / 2) dm hFull mtail = true := (Bool.and_eq_true_iff.mp hok).2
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
                      have hmon_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).Monic :=
                        monic_X_pow_add_toPoly
                      have hirr : Irreducible (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)) :=
                        irred_of_no_factor_le (by rw [hdeg_h]; exact hdm_pos) (by rw [hdeg_h]; exact hno)
                      obtain ⟨_, hpr_lanes, hpr_mon, hpr_deg, hs_rest, hlen_rest, hall_rest, hprod_rest⟩ :=
                        ih degRest prodRest hrest
                      have hmc := mulClean_sound hp2 hp900 hdeg_le hfull_lanes hpr_lanes
                      refine ⟨hdeg_le, hmc.1, by rw [hmc.2, hfull_poly]; exact hmon_h.mul hpr_mon,
                        by rw [hmc.2, hfull_poly, hmon_h.natDegree_mul hpr_mon, hdeg_h, hpr_deg],
                        (X ^ tail.length + toPoly p tail.length mt) :: hs_rest,
                        ⟨by simp [hlen_rest], ?_, ?_⟩⟩
                      · intro i hi
                        cases i with
                        | zero => exact ⟨hirr, hdeg_h⟩
                        | succ i' => simpa using hall_rest i' (by simp at hi; omega)
                      · rw [hmc.2, hfull_poly, hprod_rest, List.prod_cons]
              · rw [hbd] at h; simp at h

private lemma checkFactors_big_sound {p D : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) :
    ∀ ts degB prodB, checkFactors p D false ts = some (degB, prodB) →
    degB ≤ 75 ∧ lanesLe (p - 1) (degB + 1) prodB ∧
    (toPoly p (degB + 1) prodB).Monic ∧ (toPoly p (degB + 1) prodB).natDegree = degB ∧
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
      have h1 : toPoly p 1 1 = 1 := by simp [toPoly, Nat.mod_eq_of_lt (by decide : 1 < B)]
      refine ⟨by omega, ?_, by rw [h1]; exact Polynomial.monic_one, by rw [h1]; simp, ?_⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt (by decide : 1 < B)]; omega,
          by rw [Nat.div_eq_of_lt (by decide : 1 < B)]; rfl⟩
      · intro q hq hqdvd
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
              cases hbd : Nat.ble dm 0 || Nat.ble 76 (dm + degRest)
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
                  have hdeg_le : dm + degRest ≤ 75 := by have := nat_le_of_ble_false hbd2; omega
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
                      have hmon_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).Monic :=
                        monic_X_pow_add_toPoly
                      have hno_D : ∀ q : Polynomial (ZMod p), Irreducible q →
                          q ∣ (X ^ tail.length + toPoly p tail.length mt) → D < q.natDegree := by
                        intro q hq hqdvd
                        dsimp only [dlim] at hno
                        cases hle_half : Nat.ble D (tail.length / 2)
                        · rw [hle_half] at hno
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
                      obtain ⟨_, hpr_lanes, hpr_mon, hpr_deg, hrest_no⟩ := ih degRest prodRest hrest
                      have hmc := mulClean_sound hp2 hp900 hdeg_le hfull_lanes hpr_lanes
                      refine ⟨hdeg_le, hmc.1, by rw [hmc.2, hfull_poly]; exact hmon_h.mul hpr_mon,
                        by rw [hmc.2, hfull_poly, hmon_h.natDegree_mul hpr_mon, hdeg_h, hpr_deg], ?_⟩
                      intro q hq hqdvd
                      rw [hmc.2, hfull_poly] at hqdvd
                      rcases hq.prime.dvd_or_dvd hqdvd with h1 | h2
                      · exact hno_D q hq h1
                      · exact hrest_no q hq h2
              · rw [hbd] at h; simp at h

/-! ### Part 6: `aperyPolyZ` (A005259), binomial divisibility, `aperyModP`, and p-adic slope lemma -/

private noncomputable def aperyPolyZ (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ℤ)) * X ^ k

private lemma aperyPoly_eq_map (n : ℕ) :
    OMA.S_oeis_a005259.aperyPoly n = (aperyPolyZ n).map (Int.castRingHom ℚ) := by
  unfold OMA.S_oeis_a005259.aperyPoly aperyPolyZ
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

private lemma aperyPolyZ_coeff (n k : ℕ) :
    (aperyPolyZ n).coeff k = if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ℤ) else 0 := by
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
    have hpos : 0 < n.choose n ^ 2 * (n + n).choose n ^ 2 := by
      have h1 : n.choose n = 1 := Nat.choose_self n
      have h2 : 0 < (n + n).choose n := Nat.choose_pos (by omega)
      rw [h1]; positivity
    exact_mod_cast hpos.ne'

private lemma aperyPolyZ_leadingCoeff (n : ℕ) :
    (aperyPolyZ n).leadingCoeff = ((((2 * n).choose n) ^ 2 : ℕ) : ℤ) := by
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

private lemma not_cube_dvd_central_binom_sq {n p : ℕ} (hp : p.Prime) (hlo : n < p) (hhi : p ≤ 2 * n) :
    ¬ p ^ 3 ∣ ((2 * n).choose n) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hcube
  have hne : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hnsq := not_sq_dvd_central_binom hp hlo hhi
  have hlt2 : padicValNat p ((2 * n).choose n) < 2 := by
    by_contra hge
    push Not at hge
    exact hnsq ((padicValNat_dvd_iff_le hne).mpr hge)
  have hge3 : 3 ≤ padicValNat p (((2 * n).choose n) ^ 2) :=
    (padicValNat_dvd_iff_le (pow_ne_zero 2 hne)).mp hcube
  rw [sq, padicValNat.mul hne hne] at hge3
  omega

private lemma aperyModPGo_succ (n p rem k ck pi acc : ℕ) :
    aperyModPGo n p (rem + 1) k ck pi acc =
      let acc' := acc + ck * pi
      let inv := powModNat (k + 1) (p - 2) p
      let inv2 := (inv * inv) % p
      let inv4 := (inv2 * inv2) % p
      let a := (n - k) % p
      let b := (n + k + 1) % p
      let num := (((a * a) % p) * ((b * b) % p)) % p
      let ck' := (((ck * num) % p) * inv4) % p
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
    (ck : ZMod p) = ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod p) →
    lanesLe (p - 1) rem (aperyModPGo n p rem k ck 1 0) ∧
    toPoly p rem (aperyModPGo n p rem k ck 1 0) =
      ∑ j ∈ Finset.range rem,
        C (((n.choose (k + j) ^ 2 * (n + (k + j)).choose (k + j) ^ 2 : ℕ) : ZMod p)) * X ^ j := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  intro rem
  induction rem with
  | zero =>
      intro k ck _ _ _
      change lanesLe (p - 1) 0 0 ∧ toPoly p 0 0 = _
      simp [lanesLe, toPoly]
  | succ rem ih =>
      intro k ck hkr hck_lt hck_eq
      rw [aperyModPGo_succ]; dsimp only
      rw [aperyModPGo_shift]
      generalize hinv_def : powModNat (k + 1) (p - 2) p = inv
      set inv2 := (inv * inv) % p
      set inv4 := (inv2 * inv2) % p
      set a := (n - k) % p
      set b := (n + k + 1) % p
      set num := (((a * a) % p) * ((b * b) % p)) % p
      set ck' := (((ck * num) % p) * inv4) % p
      have hck'_lt : ck' < p := Nat.mod_lt _ hp.pos
      have hck'_eq : rem = 0 ∨
          (ck' : ZMod p) = ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) := by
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
          have hcomb : (n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2) * (k + 1) ^ 4 =
              (n.choose k ^ 2 * (n + k).choose k ^ 2) * ((n - k) ^ 2 * (n + k + 1) ^ 2) := by
            have hadd : n + (k + 1) = n + k + 1 := by omega
            rw [hadd]
            calc (n.choose (k + 1) ^ 2 * (n + k + 1).choose (k + 1) ^ 2) * (k + 1) ^ 4
                = (n.choose (k + 1) * (k + 1)) ^ 2 * ((n + k + 1).choose (k + 1) * (k + 1)) ^ 2 := by ring
              _ = (n.choose k * (n - k)) ^ 2 * ((n + k + 1) * (n + k).choose k) ^ 2 := by rw [hch1, hch2]
              _ = (n.choose k ^ 2 * (n + k).choose k ^ 2) * ((n - k) ^ 2 * (n + k + 1) ^ 2) := by ring
          have hcombZ : ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) *
              ((k + 1 : ℕ) : ZMod p) ^ 4 =
              ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod p) *
                (((n - k : ℕ) : ZMod p) ^ 2 * ((n + k + 1 : ℕ) : ZMod p) ^ 2) := by
            have h := congrArg (Nat.cast (R := ZMod p)) hcomb
            simpa [Nat.cast_mul, Nat.cast_pow] using h
          have hringZ1 : ∀ (x y z w : ZMod p), x * (y * y * (z * z)) * (w * w * (w * w)) = x * (y ^ 2 * z ^ 2) * w ^ 4 :=
            fun _ _ _ _ => by ring
          have hringZ2 : ∀ (x y z : ZMod p), x * y ^ 4 * z ^ 4 = x * (z * y) ^ 4 :=
            fun _ _ _ => by ring
          have hck'_cast : (ck' : ZMod p) =
              (ck : ZMod p) * (((n - k : ℕ) : ZMod p) ^ 2 * ((n + k + 1 : ℕ) : ZMod p) ^ 2) *
              ((inv : ZMod p) ^ 4) := by
            simp only [ck', num, a, b, inv4, inv2, ZMod.natCast_mod, Nat.cast_mul]
            exact hringZ1 _ _ _ _
          rw [hck'_cast, hck_eq, ← hcombZ]
          calc ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) *
                ((k + 1 : ℕ) : ZMod p) ^ 4 * (inv : ZMod p) ^ 4
              = ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) *
                ((inv : ZMod p) * ((k + 1 : ℕ) : ZMod p)) ^ 4 := hringZ2 _ _ _
            _ = ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) := by
                rw [hinv, one_pow, mul_one]
      have htail : lanesLe (p - 1) rem (aperyModPGo n p rem (k + 1) ck' 1 0) ∧
          toPoly p rem (aperyModPGo n p rem (k + 1) ck' 1 0) =
            ∑ j ∈ Finset.range rem,
              C (((n.choose (k + 1 + j) ^ 2 * (n + (k + 1 + j)).choose (k + 1 + j) ^ 2 : ℕ) : ZMod p)) * X ^ j := by
        rcases hck'_eq with rfl | heq
        · change lanesLe (p - 1) 0 0 ∧ toPoly p 0 0 = _; simp [lanesLe, toPoly]
        · exact ih (k + 1) ck' (by omega) hck'_lt heq
      have hckB : ck < B := by omega
      have hstep_comb : ∀ (tval : ℕ),
          lanesLe (p - 1) rem tval →
          toPoly p rem tval =
            ∑ j ∈ Finset.range rem,
              C (((n.choose (k + 1 + j) ^ 2 * (n + (k + 1 + j)).choose (k + 1 + j) ^ 2 : ℕ) : ZMod p)) * X ^ j →
          lanesLe (p - 1) (rem + 1) (0 + ck * 1 + 1 * B * tval) ∧
          toPoly p (rem + 1) (0 + ck * 1 + 1 * B * tval) =
            ∑ j ∈ Finset.range (rem + 1),
              C (((n.choose (k + j) ^ 2 * (n + (k + j)).choose (k + j) ^ 2 : ℕ) : ZMod p)) * X ^ j := by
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
      have hdvd2 : p ∣ n.choose k ^ 2 * (n + k).choose k ^ 2 :=
        dvd_mul_of_dvd_right (dvd_pow hdvd (by decide)) _
      have hz : ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hdvd2
      simpa using hz.symm
    · rw [if_neg hkn, map_zero]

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

private lemma split_mod_p {p : ℕ} [Fact p.Prime] (u : Polynomial ℤ)
    (hu_ne : u.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdu_dvd : (p : ℤ) ∣ u.leadingCoeff)
    (hdu_nsq : ¬ (p : ℤ) ^ 2 ∣ u.leadingCoeff) :
    (u.map (Int.castRingHom (ZMod p))).natDegree < u.natDegree ∧
    ∃ u0 u1 : Polynomial ℤ,
      u = u0 + C (p : ℤ) * u1 ∧
      (∀ k, (u.map (Int.castRingHom (ZMod p))).natDegree < k → u0.coeff k = 0) ∧
      ¬ (p : ℤ) ∣ u0.coeff (u.map (Int.castRingHom (ZMod p))).natDegree ∧
      (∀ k, u.natDegree < k → u1.coeff k = 0) ∧
      ¬ (p : ℤ) ∣ u1.coeff u.natDegree := by
  set du := (u.map (Int.castRingHom (ZMod p))).natDegree
  have hdu_le : du ≤ u.natDegree := Polynomial.natDegree_map_le
  have hdu_lt : du < u.natDegree := by
    by_contra hge
    have heq : du = u.natDegree := by omega
    have hlc0 : (u.map (Int.castRingHom (ZMod p))).coeff du = 0 := by
      rw [heq, Polynomial.coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdu_dvd
    exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne hlc0
  have hdvd_hi : ∀ k, du < k → (p : ℤ) ∣ u.coeff k := by
    intro k hk
    have hz : (u.map (Int.castRingHom (ZMod p))).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
    rw [Polynomial.coeff_map] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  let u0 : Polynomial ℤ := ∑ k ∈ Finset.range (du + 1), C (u.coeff k) * X ^ k
  let u1 : Polynomial ℤ := ∑ k ∈ Finset.Ioc du u.natDegree, C (u.coeff k / (p : ℤ)) * X ^ k
  have hu0_c : ∀ k, u0.coeff k = if k ≤ du then u.coeff k else 0 := by
    intro k
    unfold u0
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hu1_c : ∀ k, u1.coeff k = if du < k ∧ k ≤ u.natDegree then u.coeff k / (p : ℤ) else 0 := by
    intro k
    unfold u1
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_Ioc]
  refine ⟨hdu_lt, u0, u1, ?_, ?_, ?_, ?_, ?_⟩
  · ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hu0_c, hu1_c]
    by_cases h1 : k ≤ du
    · rw [if_pos h1, if_neg (by omega), mul_zero, add_zero]
    · rw [if_neg h1, zero_add]
      by_cases h2 : k ≤ u.natDegree
      · rw [if_pos ⟨by omega, h2⟩]
        exact (Int.mul_ediv_cancel' (hdvd_hi k (by omega))).symm
      · rw [if_neg (by omega), mul_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro k hk; rw [hu0_c, if_neg (by omega)]
  · rw [hu0_c, if_pos le_rfl]
    intro hd
    have hz : (u.map (Int.castRingHom (ZMod p))).coeff du = 0 := by
      rw [Polynomial.coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne hz
  · intro k hk; rw [hu1_c, if_neg (by omega)]
  · rw [hu1_c, if_pos ⟨hdu_lt, le_rfl⟩]
    intro hd
    apply hdu_nsq
    have hmul : (p : ℤ) * (u.coeff u.natDegree / (p : ℤ)) = u.leadingCoeff :=
      Int.mul_ediv_cancel' hdu_dvd
    obtain ⟨t, ht⟩ := hd
    refine ⟨t, ?_⟩
    rw [← hmul, ht]; ring

private lemma coeff_mul_eq_zero_of_gt {P Q : Polynomial ℤ} {a b k : ℕ}
    (hP : ∀ i, a < i → P.coeff i = 0) (hQ : ∀ j, b < j → Q.coeff j = 0) (hk : a + b < k) :
    (P * Q).coeff k = 0 := by
  have hPd : P.natDegree ≤ a := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP
  have hQd : Q.natDegree ≤ b := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hQ
  have hmul : (P * Q).natDegree ≤ a + b := le_trans Polynomial.natDegree_mul_le (add_le_add hPd hQd)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hmul hk)

private lemma coeff_mul_top {P Q : Polynomial ℤ} {a b : ℕ}
    (hP : ∀ i, a < i → P.coeff i = 0) (hPa : P.coeff a ≠ 0)
    (hQ : ∀ j, b < j → Q.coeff j = 0) (hQb : Q.coeff b ≠ 0) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  have hPd : P.natDegree = a := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP)
    (Polynomial.le_natDegree_of_ne_zero hPa)
  have hQd : Q.natDegree = b := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hQ)
    (Polynomial.le_natDegree_of_ne_zero hQb)
  have hP0 : P ≠ 0 := by intro h0; subst h0; exact hPa (by simp)
  have hQ0 : Q ≠ 0 := by intro h0; subst h0; exact hQb (by simp)
  have hmul : (P * Q).natDegree = a + b := by rw [Polynomial.natDegree_mul hP0 hQ0, hPd, hQd]
  calc (P * Q).coeff (a + b) = (P * Q).leadingCoeff := by rw [Polynomial.leadingCoeff, hmul]
    _ = P.leadingCoeff * Q.leadingCoeff := Polynomial.leadingCoeff_mul P Q
    _ = P.coeff a * Q.coeff b := by rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hPd, hQd]

private lemma deg_sub_mod_eq_half {n p g : ℕ} {u v : Polynomial ℤ}
    (hp : p.Prime) [Fact p.Prime]
    (huv : aperyPolyZ n = u * v)
    (hdeg_sum : u.natDegree + v.natDegree = n)
    (hdu_dvd : (p : ℤ) ∣ u.leadingCoeff) (hdv_dvd : (p : ℤ) ∣ v.leadingCoeff)
    (hnd_cube : ¬ (p : ℤ) ^ 3 ∣ (aperyPolyZ n).leadingCoeff)
    (hhi_sq : ∀ k, g < k → (p : ℤ) ^ 2 ∣ (aperyPolyZ n).coeff k)
    (hf_ne : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdeg_fmod : ((aperyPolyZ n).map (Int.castRingHom (ZMod p))).natDegree = g) :
    (n - g) % 2 = 0 ∧ u.natDegree = (u.map (Int.castRingHom (ZMod p))).natDegree + (n - g) / 2 := by
  have hmap_mul : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) =
      u.map (Int.castRingHom (ZMod p)) * v.map (Int.castRingHom (ZMod p)) := by rw [huv, Polynomial.map_mul]
  have hum_ne : u.map (Int.castRingHom (ZMod p)) ≠ 0 := by intro h0; apply hf_ne; rw [hmap_mul, h0, zero_mul]
  have hvm_ne : v.map (Int.castRingHom (ZMod p)) ≠ 0 := by intro h0; apply hf_ne; rw [hmap_mul, h0, mul_zero]
  have hd_sum : (u.map (Int.castRingHom (ZMod p))).natDegree + (v.map (Int.castRingHom (ZMod p))).natDegree = g := by
    rw [← hdeg_fmod, hmap_mul, Polynomial.natDegree_mul hum_ne hvm_ne]
  have hlc_mul : (aperyPolyZ n).leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
    rw [huv, Polynomial.leadingCoeff_mul]
  have hdu_nsq : ¬ (p : ℤ) ^ 2 ∣ u.leadingCoeff := by
    intro h2; apply hnd_cube; rw [hlc_mul]
    have h3 : (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) := by ring
    rw [h3]; exact mul_dvd_mul h2 hdv_dvd
  have hdv_nsq : ¬ (p : ℤ) ^ 2 ∣ v.leadingCoeff := by
    intro h2; apply hnd_cube; rw [hlc_mul]
    have h3 : (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 := by ring
    rw [h3]; exact mul_dvd_mul hdu_dvd h2
  obtain ⟨hdu_lt, u0, u1, hu_eq, hu0_hi, hu0_nd, hu1_hi, hu1_nd⟩ :=
    split_mod_p u hum_ne hdu_dvd hdu_nsq
  obtain ⟨hdv_lt, v0, v1, hv_eq, hv0_hi, hv0_nd, hv1_hi, hv1_nd⟩ :=
    split_mod_p v hvm_ne hdv_dvd hdv_nsq
  have hp_int_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_ne0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu0_ne : u0.coeff (u.map (Int.castRingHom (ZMod p))).natDegree ≠ 0 := fun h0 => hu0_nd (by rw [h0]; exact dvd_zero _)
  have hu1_ne : u1.coeff u.natDegree ≠ 0 := fun h0 => hu1_nd (by rw [h0]; exact dvd_zero _)
  have hv0_ne : v0.coeff (v.map (Int.castRingHom (ZMod p))).natDegree ≠ 0 := fun h0 => hv0_nd (by rw [h0]; exact dvd_zero _)
  have hv1_ne : v1.coeff v.natDegree ≠ 0 := fun h0 => hv1_nd (by rw [h0]; exact dvd_zero _)
  have hcross_dvd : ∀ k, g < k → (p : ℤ) ∣ (u0 * v1 + u1 * v0).coeff k := by
    intro k hk
    have hexp : aperyPolyZ n = u0 * v0 + C (p : ℤ) * (u0 * v1 + u1 * v0) + C ((p : ℤ) ^ 2) * (u1 * v1) := by
      rw [huv, hu_eq, hv_eq, map_pow]; ring
    have hc := congrArg (fun P => P.coeff k) hexp
    rw [Polynomial.coeff_add, Polynomial.coeff_add,
      coeff_mul_eq_zero_of_gt hu0_hi hv0_hi (by omega), zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hc
    have hsq := hhi_sq k hk
    rw [hc] at hsq
    have hd1 : (p : ℤ) ^ 2 ∣ (p : ℤ) * (u0 * v1 + u1 * v0).coeff k := by
      have h2 : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * (u1 * v1).coeff k := dvd_mul_right _ _
      exact (dvd_add_left h2).mp hsq
    obtain ⟨t, ht⟩ := hd1
    refine ⟨t, ?_⟩
    apply mul_left_cancel₀ hp_ne0
    calc (p : ℤ) * (u0 * v1 + u1 * v0).coeff k = (p : ℤ) ^ 2 * t := ht
      _ = (p : ℤ) * ((p : ℤ) * t) := by ring
  have hgap_eq : (u.map (Int.castRingHom (ZMod p))).natDegree + v.natDegree =
      u.natDegree + (v.map (Int.castRingHom (ZMod p))).natDegree := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hK_gt : g < u.natDegree + (v.map (Int.castRingHom (ZMod p))).natDegree := by omega
      have hd := hcross_dvd (u.natDegree + (v.map (Int.castRingHom (ZMod p))).natDegree) hK_gt
      rw [Polynomial.coeff_add, coeff_mul_eq_zero_of_gt hu0_hi hv1_hi hlt, zero_add,
        coeff_mul_top hu1_hi hu1_ne hv0_hi hv0_ne] at hd
      rcases hp_int_prime.dvd_or_dvd hd with h1 | h2
      · exact hu1_nd h1
      · exact hv0_nd h2
    · have hK_gt : g < (u.map (Int.castRingHom (ZMod p))).natDegree + v.natDegree := by omega
      have hd := hcross_dvd ((u.map (Int.castRingHom (ZMod p))).natDegree + v.natDegree) hK_gt
      rw [Polynomial.coeff_add, coeff_mul_eq_zero_of_gt hu1_hi hv0_hi hgt, add_zero,
        coeff_mul_top hu0_hi hu0_ne hv1_hi hv1_ne] at hd
      rcases hp_int_prime.dvd_or_dvd hd with h1 | h2
      · exact hu0_nd h1
      · exact hv1_nd h2
  exact ⟨by omega, by omega⟩

/-! ### Part 7: `checkStep_sound`, `checkStepsGo_sound`, `checkCert_sound` -/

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
          have hnd_sq : ¬ q ∣ ((2 * n).choose n) ^ 2 := by
            intro hd
            exact not_dvd_central_binom_of_gt (n := n) hq (by omega) (hq.dvd_of_dvd_pow hd)
          have hnd_lc : ¬ (q : ℤ) ∣ (aperyPolyZ n).leadingCoeff := by
            rw [aperyPolyZ_leadingCoeff, Int.natCast_dvd_natCast]
            exact hnd_sq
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
          Nat.ble 1 lc && Nat.ble lc (p - 1) && Nat.ble g 73 && Nat.ble (2 * g + 1) n
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; dsimp only at hstep
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨hp_all, hlo_b⟩, hhi_b⟩, hlc1_b⟩, hlc2_b⟩, hg73_b⟩, h2g_b⟩
        have ⟨hp, hp900⟩ := isPrimeSmall_sound hp_all
        have : Fact p.Prime := ⟨hp⟩
        have hlo : n + 1 ≤ p := Nat.le_of_ble_eq_true hlo_b
        have hhi : p ≤ 2 * n := Nat.le_of_ble_eq_true hhi_b
        have hlc1 : 1 ≤ lc := Nat.le_of_ble_eq_true hlc1_b
        have hlc2 : lc ≤ p - 1 := Nat.le_of_ble_eq_true hlc2_b
        have hg73 : g ≤ 73 := Nat.le_of_ble_eq_true hg73_b
        have h2g : 2 * g + 1 ≤ n := Nat.le_of_ble_eq_true h2g_b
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
                    set loMask := mask &&& ((1 <<< (g + 1)) - 1)
                    set half := (n - g) / 2
                    set hiEmpty := Nat.beq (mask >>> half) 0
                    set evenGap := Nat.beq ((n - g) % 2) 0
                    set needCase3 := evenGap && !hiEmpty
                    set okLo := Nat.beq (loMask >>> (D + 1)) 0
                    set okC3 := !needCase3 || Nat.beq (mask >>> (half + D + 1)) 0
                    cases hok : okLo && okC3
                    · rw [hok] at hstep; simp at hstep
                    · rw [hok] at hstep; dsimp only at hstep
                      simp only [Option.some.injEq] at hstep
                      subst hstep
                      have ⟨hokLo_b, hokC3_b⟩ := Bool.and_eq_true_iff.mp hok
                      have hlo_shr0 : loMask >>> (D + 1) = 0 := Nat.eq_of_beq_eq_true hokLo_b
                      obtain ⟨hdegS_le, hprodS_lanes, hprodS_mon, hprodS_deg, hs, hhs_len, hhs_all, hprodS_poly⟩ :=
                        checkFactors_small_sound hp hp900 sirs degS prodS hS
                      obtain ⟨hdegB_le, hprodB_lanes, hprodB_mon, hprodB_deg, hrem_no⟩ :=
                        checkFactors_big_sound hp hp900 birs degB prodB hB
                      have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
                      have hsc := scaleLanesGo_sound (p := p) (c := lc) hp.one_le hpB (degS + 1) prodS
                      have hmc := mulClean_sound hp.two_le hp900 (by omega : degS + degB ≤ 75) hsc.1 hprodB_lanes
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
                      have hlc_ne : (lc : ZMod p) ≠ 0 := by
                        intro h0
                        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff lc p).mp h0)
                        omega
                      have hdeg_fmod : ((aperyPolyZ n).map (Int.castRingHom (ZMod p))).natDegree = g := by
                        rw [hf_eq, mul_assoc, Polynomial.natDegree_C_mul hlc_ne, ← hprodS_poly,
                          hprodS_mon.natDegree_mul hprodB_mon, hprodS_deg, hprodB_deg, hdeg_eq]
                      have hf_ne : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) ≠ 0 := by
                        intro h0
                        have hc0 := congrArg (fun P => P.coeff 0) h0
                        rw [Polynomial.coeff_map, aperyPolyZ_coeff, if_pos (Nat.zero_le n)] at hc0
                        simp at hc0
                      set um := u.map (Int.castRingHom (ZMod p))
                      have hum_dvd : um ∣ C (lc : ZMod p) * hs.prod * toPoly p (degB + 1) prodB := by
                        rw [← hf_eq]
                        exact ⟨v.map (Int.castRingHom (ZMod p)), by rw [huv, Polynomial.map_mul]⟩
                      have hum_ne : um ≠ 0 := by
                        intro h0; apply hf_ne; rw [huv, Polynomial.map_mul]; exact mul_eq_zero_of_left h0 _
                      have hum_sm : um.natDegree ≤ D → Nat.testBit (subsetMask sirs) um.natDegree = true := by
                        intro humD
                        have hcop_rem : IsCoprime um (toPoly p (degB + 1) prodB) :=
                          isCoprime_of_no_factor_le hum_ne humD hrem_no
                        have hum_dvd_hs : um ∣ hs.prod := by
                          have h1 : um ∣ C (lc : ZMod p) * hs.prod := hcop_rem.dvd_of_dvd_mul_right hum_dvd
                          obtain ⟨w, hw⟩ := h1
                          refine ⟨C (lc : ZMod p)⁻¹ * w, ?_⟩
                          calc hs.prod = C (lc : ZMod p)⁻¹ * (C (lc : ZMod p) * hs.prod) := by
                                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul]
                            _ = C (lc : ZMod p)⁻¹ * (um * w) := by rw [hw]
                            _ = um * (C (lc : ZMod p)⁻¹ * w) := by ring
                        exact deg_dvd_prod_irred_mask hhs_len hhs_all hum_dvd_hs
                      have hdv_dvd : (p : ℤ) ∣ v.leadingCoeff := by
                        by_contra hnv
                        have hv_lc_ne : (Int.castRingHom (ZMod p)) v.leadingCoeff ≠ 0 :=
                          fun hv_z => hnv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hv_z)
                        have hv_deg : (v.map (Int.castRingHom (ZMod p))).natDegree = v.natDegree :=
                          natDegree_map_eq_of_lc_ne _ hv_lc_ne
                        have hv_dvd : v.map (Int.castRingHom (ZMod p)) ∣ (aperyPolyZ n).map (Int.castRingHom (ZMod p)) :=
                          ⟨u.map (Int.castRingHom (ZMod p)), by rw [huv, Polynomial.map_mul, mul_comm]⟩
                        have hv_le := Polynomial.natDegree_le_of_dvd hv_dvd hf_ne
                        omega
                      have hallow : Nat.testBit (match needCase3 with
                          | true => subsetMask sirs ||| (subsetMask sirs <<< half)
                          | false => subsetMask sirs) u.natDegree = true := by
                        by_cases hdu_dvd : (p : ℤ) ∣ u.leadingCoeff
                        · have hnd_cube : ¬ (p : ℤ) ^ 3 ∣ (aperyPolyZ n).leadingCoeff := by
                            rw [aperyPolyZ_leadingCoeff]
                            have : ((p : ℤ) ^ 3) = (((p ^ 3 : ℕ) : ℤ)) := by push_cast; rfl
                            rw [this, Int.natCast_dvd_natCast]
                            exact not_cube_dvd_central_binom_sq hp (by omega) hhi
                          have hhi_sq : ∀ k, g < k → (p : ℤ) ^ 2 ∣ (aperyPolyZ n).coeff k := by
                            intro k hk
                            rw [aperyPolyZ_coeff]
                            by_cases hkn : k ≤ n
                            · rw [if_pos hkn]
                              have : ((p : ℤ) ^ 2) = (((p ^ 2 : ℕ) : ℤ)) := by push_cast; rfl
                              rw [this, Int.natCast_dvd_natCast]
                              have hd := nat_dvd_choose_mid hp (by omega) (by omega) hkn
                              exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
                            · rw [if_neg hkn]; exact dvd_zero _
                          have ⟨heven, hdeg_eq3⟩ :=
                            deg_sub_mod_eq_half hp huv hdeg_sum hdu_dvd hdv_dvd hnd_cube hhi_sq hf_ne hdeg_fmod
                          change u.natDegree = um.natDegree + half at hdeg_eq3
                          have heven_t : evenGap = true := nat_beq_of_eq heven
                          have hhi_f : hiEmpty = false := by
                            cases h : hiEmpty
                            · rfl
                            · have hshr0 : mask >>> half = 0 := Nat.eq_of_beq_eq_true h
                              have htb : Nat.testBit (mask >>> half) um.natDegree = true := by
                                rw [Nat.testBit_shiftRight, add_comm, ← hdeg_eq3]
                                exact hbit
                              rw [hshr0, Nat.zero_testBit] at htb
                              exact absurd htb (by decide)
                          have hnc3 : needCase3 = true := by simp [needCase3, heven_t, hhi_f]
                          have hhi_shr0 : mask >>> (half + D + 1) = 0 := by
                            dsimp only [okC3] at hokC3_b
                            rw [hnc3] at hokC3_b
                            exact Nat.eq_of_beq_eq_true (by simpa using hokC3_b)
                          have hum_le_D : um.natDegree ≤ D := by
                            by_contra hgtD
                            push Not at hgtD
                            have htb : Nat.testBit (mask >>> (half + D + 1)) (u.natDegree - (half + D + 1)) = true := by
                              rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega)]
                              exact hbit
                            rw [hhi_shr0, Nat.zero_testBit] at htb
                            exact absurd htb (by decide)
                          have hsm := hum_sm hum_le_D
                          rw [hnc3]; dsimp only
                          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
                          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                          right
                          exact ⟨by omega, by simpa [hdeg_eq3, Nat.add_sub_cancel] using hsm⟩
                        · have hu_lc_ne : (Int.castRingHom (ZMod p)) u.leadingCoeff ≠ 0 :=
                            fun hu_z => hdu_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hu_z)
                          have hum_deg : um.natDegree = u.natDegree := natDegree_map_eq_of_lc_ne _ hu_lc_ne
                          have hu_le_g : u.natDegree ≤ g := by
                            rw [← hum_deg, ← hdeg_fmod]
                            exact Polynomial.natDegree_le_of_dvd (by rw [hf_eq]; exact hum_dvd) hf_ne
                          have hlo_bit : Nat.testBit loMask u.natDegree = true := by
                            rw [Nat.testBit_and, hbit, Bool.true_and]
                            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_eq_decide_div_mod_eq]
                            have h1 : 1 ≤ 2 ^ (g + 1 - u.natDegree) := Nat.one_le_pow _ _ (by decide)
                            have h2 : 1 ≤ 2 ^ u.natDegree := Nat.one_le_pow _ _ (by decide)
                            have hmul : 2 ^ (g + 1 - u.natDegree) * 2 ^ u.natDegree = 2 ^ (g + 1) := by
                              rw [← pow_add, Nat.sub_add_cancel (by omega)]
                            have hsplit : 2 ^ (g + 1) - 1 =
                                2 ^ u.natDegree * (2 ^ (g + 1 - u.natDegree) - 1) + (2 ^ u.natDegree - 1) := by
                              zify [h1, h2, Nat.one_le_pow (g + 1) 2 (by decide)]
                              have hmulZ : ((2 ^ (g + 1 - u.natDegree) : ℕ) : ℤ) * ((2 ^ u.natDegree : ℕ) : ℤ) =
                                  ((2 ^ (g + 1) : ℕ) : ℤ) := by exact_mod_cast hmul
                              linarith
                            have hlt_r : 2 ^ u.natDegree - 1 < 2 ^ u.natDegree := by omega
                            rw [hsplit, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_r, add_zero]
                            obtain ⟨t, ht⟩ : ∃ t, g + 1 - u.natDegree = t + 1 := ⟨g - u.natDegree, by omega⟩
                            rw [ht, pow_succ']
                            have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
                            have hodd : (2 * 2 ^ t - 1) % 2 = 1 := by omega
                            simp [hodd]
                          have hu_le_D : u.natDegree ≤ D := by
                            by_contra hgtD
                            push Not at hgtD
                            have htb : Nat.testBit (loMask >>> (D + 1)) (u.natDegree - (D + 1)) = true := by
                              rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hgtD]
                              exact hlo_bit
                            rw [hlo_shr0, Nat.zero_testBit] at htb
                            exact absurd htb (by decide)
                          have hsm := hum_sm (by omega)
                          rw [hum_deg] at hsm
                          cases needCase3
                          · exact hsm
                          · dsimp only; rw [Nat.testBit_or, hsm]; rfl
                      rw [Nat.testBit_and, hbit, hallow]; rfl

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

private lemma checkCert_sound {n : ℕ} {c : Cert} (hn : 1 ≤ n) (hnp : ¬ n.Prime) (hck : checkCert n c = true) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  rw [aperyPoly_eq_map]
  have hmap : Int.castRingHom ℚ = algebraMap ℤ ℚ := by ext; simp
  rw [hmap]
  have hiff := (aperyPolyZ_isPrimitive n).irreducible_iff_irreducible_map_fraction_map (K := ℚ)
  rw [← hiff]
  cases c with
  | primeSkip =>
      unfold checkCert at hck; dsimp only at hck
      exact absurd (isPrimeSmall_sound hck).1 hnp
  | qIrred q =>
      unfold checkCert at hck; dsimp only at hck
      cases hcond : isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 75
      · rw [hcond] at hck; simp at hck
      · rw [hcond] at hck; dsimp only at hck
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨hq_b, hgt_b⟩, hn2_b⟩, hn75_b⟩
        have ⟨hq, hq900⟩ := isPrimeSmall_sound hq_b
        have : Fact q.Prime := ⟨hq⟩
        have hgt : 2 * n + 1 ≤ q := Nat.le_of_ble_eq_true hgt_b
        have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true hn2_b
        have hn75 : n ≤ 75 := Nat.le_of_ble_eq_true hn75_b
        have hqB : q < B := lt_of_le_of_lt hq900 B_gt_900
        have hap := aperyModP_eq_map_gt2n (n := n) hq hq900 (by omega)
        set f := aperyModP n q n
        set lc := f / B ^ n
        set inv := powModNat lc (q - 2) q
        set fMonic := scaleLanesGo q inv (n + 1) 1 f 0
        set mtail := fMonic % B ^ n
        simp only [powB_eq] at hck
        have hsp_f := lanesLe_split_top hap.1
        have hlc_coeff : (lc : ZMod q) = ((((2 * n).choose n) ^ 2 : ℕ) : ZMod q) := by
          have hcf := congrArg (fun P => P.coeff n) hap.2
          rw [toPoly_split_top hap.1] at hcf
          simp only [Polynomial.coeff_add, toPoly_coeff_of_ge q n _ n le_rfl, zero_add,
            Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_map,
            aperyPolyZ_coeff, if_pos le_rfl, Nat.choose_self, one_pow, one_mul] at hcf
          rw [two_mul]
          simpa using hcf
        have hnd_sq : ¬ q ∣ ((2 * n).choose n) ^ 2 := by
          intro hd
          exact not_dvd_central_binom_of_gt (n := n) hq (by omega) (hq.dvd_of_dvd_pow hd)
        have hlc_ne : (lc : ZMod q) ≠ 0 := by
          rw [hlc_coeff]
          intro h0
          exact hnd_sq ((ZMod.natCast_eq_zero_iff _ q).mp h0)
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
          exact hnd_sq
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
        · have hu_unit : IsUnit (u.map (Int.castRingHom (ZMod q))) :=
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

private lemma checkStepGo_cons (start stride : ℕ) (c : Cert) (cs : List Cert) :
    checkStepGo start stride (c :: cs) = (checkCert start c && checkStepGo (start + stride) stride cs) := rfl

private lemma checkStepGo_sound (stride : ℕ) :
    ∀ start cs, checkStepGo start stride cs = true →
    ∀ j, j < cs.length → 1 ≤ start + j * stride → ¬ (start + j * stride).Prime →
    Irreducible (OMA.S_oeis_a005259.aperyPoly (start + j * stride)) := by
  intro start cs
  induction cs generalizing start with
  | nil => intro _ j hj; simp at hj
  | cons c cs ih =>
      intro hck j hj h1 hnp
      rw [checkStepGo_cons] at hck
      have ⟨hc, hcs⟩ := Bool.and_eq_true_iff.mp hck
      cases j with
      | zero =>
          simp only [zero_mul, add_zero] at h1 hnp ⊢
          exact checkCert_sound h1 hnp hc
      | succ j' =>
          have heq : start + (j' + 1) * stride = (start + stride) + j' * stride := by ring
          rw [heq] at h1 hnp ⊢
          exact ih (start + stride) hcs j' (by simp at hj; omega) h1 hnp

private def certs0 : List Cert := [
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.qIrred 23,
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.qIrred 101,
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.qIrred 61,
  Cert.primeSkip,
  Cert.steps [Step.modP 31 5 16 [[2,2,5,8,14]] [], Step.modP 29 0 23 [] [[14],[10,10]]],
  Cert.qIrred 233,
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 37 3 30 [[21,27,30]] [], Step.modP 41 3 21 [] [[2,40,33,33,1,23,2]]],
  Cert.steps [Step.modP 37 1 4 [[28]] [], Step.modP 41 2 36 [] [[8,25,36,10,37]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 41 1 4 [[31]] [], Step.modP 43 1 13 [] [[10,21,13]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 47 1 4 [[12]] [], Step.modP 53 3 10 [[38,16]] [[6,18,19,32,36]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 53 3 29 [[36],[43,6]] [], Step.modP 61 5 52 [[8,42,36,25]] [[11,51,11,34,17,43,51]], Step.modP 71 9 49 [[42]] [[70,4,67,51,55,8,59,1,48,50,69,7,11,30,40,35,8,36,10,15]]],
  Cert.steps [Step.modP 53 1 4 [[40]] [], Step.modP 67 7 14 [[26,16,9],[51,50,40],[50,21,10,20],[26,4,42,32,4]] [], Step.modP 61 4 9 [[16]] [[25,28,2,19,0,27,39,50]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 59 3 46 [[51],[21,25]] [], Step.modP 61 3 3 [[50,48],[24,22,4]] [], Step.modP 67 5 54 [[14]] [[60,6,29,47,47,66,17,20,22,33]]],
  Cert.steps [Step.modP 59 1 4 [[15]] [], Step.modP 61 1 34 [] [[9,15,48]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 67 3 65 [[33,62,19]] [], Step.modP 73 3 4 [[6,38]] [[70,28,6,8,24,71,37]]],
  Cert.steps [Step.modP 67 1 4 [[17]] [], Step.modP 71 2 30 [] [[45,30,50,40,24]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 71 1 4 [[18]] [], Step.modP 79 4 40 [[47,39]] [[74,53,53,64,16,15,1]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 79 3 5 [[16,13,22]] [], Step.modP 83 3 11 [[49,70,11]] [[81,27,15,22]], Step.modP 89 3 40 [] [[69,36,9,40,10,34,4,49,32,87,5,42,20]]],
  Cert.steps [Step.modP 79 1 4 [[20]] [], Step.modP 97 9 24 [[23],[32],[31,84],[55,12,77,70]] [[22,21,72,19,38,34,70,68,79,79,51]], Step.qNoRoot 157],
  Cert.primeSkip,
  Cert.steps [Step.modP 83 1 4 [[21]] [], Step.modP 89 3 8 [[74,49,73]] [[66,53,51,6]], Step.modP 107 12 99 [[37],[1,28],[5,16,36,79,56,15,52]] [[6,96,87,55,99,27,81,73,79,11,18,66,64,77,66]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 89 3 44 [[87,68,69]] [], Step.modP 97 4 73 [[34]] [[80,79,86,60,82,67,4,86,82,69]]],
  Cert.steps [Step.modP 89 1 4 [[67]] [], Step.modP 97 4 44 [[58,5,5]] [[55,93,35,34,51,88]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 97 5 66 [[25,93,95,72,79]] [], Step.modP 103 5 19 [[37],[90],[99,80,26,97],[80,68,28,33,38]] [], Step.modP 113 5 82 [[57]] [[77,51,35,47,21,72,108],[16,84,109,112,68,107,9,65,76,78,52,53,30]]],
  Cert.steps [Step.modP 97 3 12 [[31],[6,44]] [], Step.modP 109 7 84 [[19],[56,63,39,89,84]] [[27,86,26,48,93,16,72,89,35]], Step.modP 103 3 16 [[37,57],[50,46,61]] [[37,52,47,31]], Step.modP 113 8 112 [[83]] [[49,20,50,20,94,94,100,98,58,1,41,72,18,92,18,42,112,92]]],
  Cert.steps [Step.modP 97 1 4 [[73]] [], Step.modP 101 2 76 [] [[4,65,54,81,82]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 101 1 4 [[76]] [], Step.modP 107 3 64 [] [[102,49,76,100,34,83,39]]],
  Cert.primeSkip
]

private lemma check_0 : checkStepGo 3 2 certs0 = true := by decide +kernel

private def certs1 : List Cert := [
  Cert.primeSkip,
  Cert.steps [Step.modP 107 1 4 [[27]] [], Step.modP 131 12 94 [[21],[99],[102,121],[78,22,93,95,68,16,32]] [[56,32,115,39,16,11,103,96,97,97,48,102,82,47]], Step.modP 139 1 77 [] [[77,132,102,124],[55,84,119,30,115,134,74,25,52,37,106,74,52,29,82,33,92,109,83,62,81,79,112,30,70,45,56,22,44]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 113 1 4 [[85]] [], Step.modP 127 7 41 [[91,65],[18,94,86,41]] [[66,74,109,6,91,62,121,43,109]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 127 11 15 [[23,1,110],[33,119,102,64],[79,73,27,15]] [], Step.modP 131 11 74 [[58],[98],[20,0],[71,56,58,70,49,73,52,59,72,65,64]] [], Step.modP 139 11 49 [[55],[102],[125],[13,121,114],[75,118,106,89]] [[99,69,76,78,123,38,130,133,109,61,102,56,99]], Step.modP 137 5 8 [[17],[29,26]] [[85,122,132,2,77,16,107,125,98,95,11,51,16,25,131,18,42,33]], Step.modP 149 3 103 [[144]] [[88,130,39,83,103],[19,26,57,141,6],[56,57,89,130,12,108,115,137],[115,93,119,107,18,139,130,87,99,50,136,30,133,143]]],
  Cert.steps [Step.modP 127 9 60 [[79],[45],[91,100,110,70,5,40,55]] [], Step.modP 139 9 121 [[28],[71,129],[85,64,97]] [[43,127,49,10,135,109,100,8,128,17,55,109,76,120,30]], Step.modP 151 12 64 [[108,34],[126,51,93,142],[38,51,83,93],[144,55,78,97,132],[57,76,75,50,101,45,110,2],[150,47,125,51,93,16,132,86,47,58]] [], Step.modP 137 5 74 [] [[50,100,59,72,2,64,18,65,77,103,73,133,93,36,112,50,9,72,56]]],
  Cert.steps [Step.modP 127 7 9 [[108],[74,68,3],[58,91,60]] [], Step.modP 131 7 9 [[40],[124,83,113],[38,60,107,121,42,36,41]] [], Step.modP 139 7 29 [[28],[108,127,76,120]] [[32,21,69,46,47,48,122,17,53,50,59,51,89,116]], Step.modP 151 4 110 [[136,32,115]] [[104,0,142,31,108,85,54,74,39],[92,31,124,108,117,131,113,29,145,133,88,16,72,66,117,115,125,24,124]]],
  Cert.steps [Step.modP 127 5 4 [[83,59],[57,54,106]] [], Step.modP 131 5 99 [[87],[17,87,4,123],[46,85,108,105]] [], Step.modP 137 7 107 [[13],[44,131,74,34]] [[90,116,9,71,114,77,115,76,120,112]], Step.modP 151 5 16 [[33]] [[135,134,67,73,35,98,5],[19,42,26,109,100,144,17,33,97,20,62,93,28,12,67,100,136,76,118,111,59]]],
  Cert.steps [Step.modP 127 3 19 [[7],[106,27]] [], Step.modP 131 3 21 [[95,54,53]] [[83,50,78,123]], Step.modP 137 6 19 [[31,7],[58,38,106]] [[14,121,37,73,90,112,33,32]], Step.modP 157 3 39 [[141]] [[142,94,33,17,16,137,86],[5,9,1,107,9,44,133,96,133,98],[101,146,2,17,154,131,131,114,53,114,155,87,139,128,65]]],
  Cert.steps [Step.modP 127 1 4 [[32]] [], Step.modP 131 2 100 [[42]] [[82,70,118,128]], Step.modP 139 1 65 [] [[32,40,62,17],[111,110,108,11,47,103,74,110,60]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 131 1 4 [[33]] [], Step.modP 137 3 49 [[118],[52]] [[94,15,48,80,82]], Step.modP 163 1 77 [] [[69,35,153,136],[121,75,57,83,10,76,19,51,146,129,77,142,36,12,42,35,55,32,119,96,41,80,104,5,156,106,6,102,14]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 139 5 120 [[117,77,20,65,41]] [], Step.modP 137 0 126 [] [[111],[80,131]]],
  Cert.steps [Step.modP 137 1 4 [[103]] [], Step.modP 149 6 123 [[129,71],[109,42],[21,132]] [[103,22,73,33,77,48,58]], Step.modP 151 7 137 [[79,20,133,37,19]] [[114,96,84,135,36,29,118,1,7,75]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 149 7 25 [[6,42,130,85,112,42,124]] [], Step.modP 151 7 4 [[125]] [[45,40,67,98,64,83,43,84]], Step.modP 163 7 90 [[16],[146,53,45,159,58]] [[38,23,52,155,155,81,162,52,2,48,75,162,139,132,77]]],
  Cert.steps [Step.modP 149 5 30 [[5,30,129,73,118]] [], Step.modP 151 5 20 [] [[68,36,68,9,2,145,50]]],
  Cert.steps [Step.modP 149 3 102 [[27],[65],[22]] [], Step.modP 151 3 84 [[122,13],[83,138,31]] [], Step.modP 163 8 34 [[27],[122]] [[87,136,133,96,20,36,82,120,128,54,92,63,112,107,127]], Step.modP 179 2 158 [[65]] [[74,151,140],[101,33,138,58],[167,164,91,127,79,87,30,143,147,90,62,151],[160,154,94,115,28,41,17,176,5,83,157,60,82]]],
  Cert.steps [Step.modP 149 1 4 [[112]] [], Step.modP 157 4 145 [[22,35],[18,29,113],[71,102,86,147]] [], Step.modP 199 25 124 [[86,61,101,133,195,109,101,185],[23,23,154,124,72,192,7,116,34,112,0,101],[119,88,113,108,89,51,164,118,178,173,59,46,107,112,162],[110,55,30,189,116,1,127,56,168,89,23,176,6,67,37,53]] []],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 157 3 86 [[4],[89,116]] [], Step.modP 163 4 160 [[81,21,85]] [[55,49,56,124,18,139]], Step.modP 193 18 110 [[79,1,161,99,49,176],[113,71,13,79,174,154,83],[49,129,144,101,55,76,36,161,135,86,72],[101,14,57,158,167,19,48,145,87,11,24,168,58,83,1]] [], Step.modP 179 11 125 [] [[116,158,17,14,81,144,129,82,48,171,57,20,49,156,155,31,100,61,172,124,65,36,139,107,22]]],
  Cert.steps [Step.modP 157 1 4 [[118]] [], Step.modP 163 3 81 [[54]] [[6,89,126,77,145,162]], Step.modP 173 1 6 [] [[98,11],[168,38,61,11,92,144,78,63,141,164,97,160,80,21,18]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 163 3 74 [[130],[109,76]] [], Step.modP 167 3 114 [[149]] [[80,69,93,100,24,72]], Step.modP 173 1 169 [] [[74,139,125,35,146],[45,28,94,110,6,107,135,26]]],
  Cert.steps [Step.modP 163 1 4 [[41]] [], Step.modP 167 2 44 [[73]] [[30,92,162,142]], Step.qNoRoot 331],
  Cert.primeSkip,
  Cert.steps [Step.modP 167 1 4 [[42]] [], Step.modP 173 3 92 [[45,92,85]] [[72,122,169,57]], Step.modP 191 12 12 [[151],[25],[126],[23,180],[168,55],[142,109,90]] [[97,106,97,60,60,167,93,154,163,146,77,95,161,170,150]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 173 3 54 [[157,118,132]] [], Step.modP 193 10 7 [[113,172,76,50],[59,68,173,72,30]] [[73,91,156,17,190,100,72,123,189,46,37,162,27,4]]],
  Cert.steps [Step.modP 173 1 4 [[130]] [], Step.modP 179 3 66 [[72,77],[128,147],[64,92,12]] [], Step.modP 191 9 134 [[65],[190,7,131,14,42]] [[93,46,104,38,36,135,10,85,189,71,118,13,31]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 179 3 42 [[81,29,47]] [], Step.modP 191 6 128 [[5],[35,30,14,69,124,86]] [[173,98,25,2,140,106,174,13]], Step.modP 193 7 144 [[132,142,10,153,105]] [[154,105,25,121,143,25,65,149,26,122,161,112]]],
  Cert.steps [Step.modP 179 1 4 [[45]] [], Step.modP 181 1 38 [] [[81,80,138]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 191 7 36 [[64],[3],[69,133,20,140,184]] [], Step.modP 199 7 25 [[9],[169,120,33,138,135,179]] [[112,144,165,2,107,164,4,117]], Step.modP 197 7 28 [[16],[150],[16,100,165]] [[53,93,45,50,154,95,58,56]], Step.modP 211 12 47 [[174,55],[29,16],[24,97,78,10,173,110,59,18]] [[189,208,210,189,203,117,133,51,189,92,141,8,80,42,146]], Step.modP 233 23 26 [[115,158],[18,38,188,89,97],[113,82,122,52,85,85,104,34,149,192,104],[126,51,93,66,103,49,194,47,187,111,122],[146,114,152,54,152,68,21,229,0,93,163,156,73,45,177,32,61,87,58,61]] []],
  Cert.steps [Step.modP 193 7 27 [[143,109,131,157,162,100,157]] [], Step.modP 191 0 92 [] [[138,85],[104,184,160]]],
  Cert.steps [Step.modP 191 3 18 [[83],[73,158]] [], Step.modP 199 5 131 [[130],[117]] [[31,124,12,4,21,23,134,183,32]], Step.modP 227 2 19 [[95,127]] [[105,116,159],[81,165,126,11,204,225,41],[190,158,107,63,152,67,182,163,100,100,90,64,10],[19,95,89,51,70,93,78,89,44,166,138,57,158,100]], Step.modP 233 2 184 [[222]] [[79,203,76,108,114],[4,168,70,226,225,16,172,134,205,154,66,191,229,179,34,92,190,216,183,213,77,220,89,81,112,66,36,212,157,119,227,76,122,193,214,56,223,123,112]]],
  Cert.steps [Step.modP 191 1 4 [[48]] [], Step.modP 199 4 116 [[122,27,124]] [[26,186,102,59,14,145]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 197 1 4 [[148]] [], Step.modP 229 16 144 [[114],[10,115,158,203,139],[56,23,61,160,133,44,137,62,161,143,185,153,5],[186,68,204,48,93,99,190,125,0,228,209,193,134,186]] [], Step.modP 223 1 218 [] [[64,169],[87,59],[53,33],[195,134,222],[47,88,58,95,96,188,77,65,67,156,196,194,130,38,9,108,30,201]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 211 9 82 [[49,85,1],[47,207,46,175,190,72]] [], Step.modP 227 11 16 [[146],[134,64,34],[66,49,66],[222,149,139,37]] [[12,200,108,199,109,161,165,200,21,204,3,57,33,157]], Step.modP 233 14 38 [[132,149,101,48,72,232,104,152,128,97,180,54,223]] [[36,202,83,208,200,212,110,59,57,66,208,45,5,23,141,64,103,192]]]
]

private lemma check_1 : checkStepGo 103 2 certs1 = true := by decide +kernel

private def certs2 : List Cert := [
  Cert.steps [Step.modP 223 19 65 [[11,90,10,26,216,45,138,204,177],[160,195,220,67,189,40,132,96,184,192]] [], Step.modP 211 3 182 [[1],[26,130]] [[68,152,61,145]], Step.modP 241 18 48 [[72],[4,89,71]] [[205,198,78,222,215,99,91,17,78,183,225,54,214,93,89,123,62,41,75,192,195,182,34,203,171,233,92,183,178,50,3,173,139]]],
  Cert.steps [Step.modP 211 5 204 [[197],[154],[192,135,130]] [], Step.modP 223 8 7 [[49],[112,42,182],[201,77,205,184,37],[62,55,177,99,218,70,14,83]] [], Step.modP 229 11 144 [[211],[117],[214,7,172,227,110,179,65,31,97]] [[218,176,110,13,222,55,36,204,208,108,54,108]], Step.modP 239 16 34 [[52],[146,148,147],[50,14,36],[238,108,153,98],[105,175,159,128,211]] [[183,219,127,202,171,55,181,99,7,66,19,145,237,215,73,136,27]], Step.modP 227 10 26 [[13],[12,145]] [[174,106,73,68,78,37,155,18,128,77,143,87,11,143,12,199,183,9]], Step.modP 233 1 181 [] [[112,175,131,142,62,18,214,117,63,169,210,14,4,104,231,33,200,218,25,13,184,101,46,89,113,204,124]]],
  Cert.steps [Step.modP 211 3 189 [[163,51,55]] [], Step.modP 223 6 19 [[197],[157,0,151],[209,117,56,159]] [[116,200,144,187,151,134,51]], Step.modP 227 3 29 [[216]] [[85,212,27,186],[201,106,139,19,39],[186,85,1,160,76,122,46,174,160]]],
  Cert.steps [Step.modP 211 1 4 [[53]] [], Step.modP 223 6 128 [[80],[89,82,221,163]] [[87,196,36,25,55,104,109,78]], Step.modP 229 1 213 [] [[174,196],[159,102,159,46,61,159,168,194,147,147,155,167,195,150,123,223,66]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 223 9 36 [[144],[7],[25,65],[157,126],[84,52,180]] [], Step.modP 239 12 186 [[165],[213,121,13,71,97,173,206,69,106,45,172]] [[180,104,141,189,213,231,229,22,190,93,165,140,118]], Step.modP 227 6 132 [[1,30],[43,96],[72,15,107],[41,108,187,4,156,93]] [], Step.modP 241 13 10 [[178],[181,212],[38,177,8],[100,101,69,32]] [[159,30,18,111,184,65,201,40,114,68,157,151,82,21,88,0,174]]],
  Cert.steps [Step.modP 223 7 210 [[2],[60,141,153,111,129,66]] [], Step.modP 227 7 19 [[114,15,88,69,116],[24,3,210,117,62,198]] [], Step.modP 239 6 165 [[196],[49,177]] [[221,71,180,88,82,97,173],[230,19,55,46,207,74,67,107,165,232,220,147,124]]],
  Cert.steps [Step.modP 223 5 172 [[102],[64,121],[142,62]] [], Step.modP 227 5 175 [[92],[144]] [[139,117,72,173,143,175,68]], Step.modP 233 5 214 [] [[49,71,9,26,8,51,85,167,219,152,109,49,13,229,231]]],
  Cert.steps [Step.modP 223 3 177 [[57],[95,1]] [], Step.modP 233 6 120 [] [[200,144,117,33,52,129,56,91,170,128,187,107,217]]],
  Cert.steps [Step.modP 223 1 4 [[56]] [], Step.modP 229 3 9 [[125,210]] [[103,119,16,82,203]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 227 1 4 [[57]] [], Step.modP 233 3 8 [[72],[120]] [[23,58,107,38,228]], Step.modP 271 1 1 [] [[147,265,84],[240,116,231,245],[157,202,157,216,212,239,248,196,243,267,6,242,137,171],[30,101,120,7,29,55,46,48,197,225,62,252,65,199,10,228,244,238,184,226,42,58,95,74]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 233 1 4 [[175]] [], Step.modP 241 4 229 [[120],[229,137]] [[164,200,93,106,83,185]], Step.modP 251 1 5 [] [[233,161,13],[228,62,14],[166,205,114,106,94,117,107,54,46,230,159,27,126]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 239 3 161 [[116],[232,185]] [], Step.modP 257 10 193 [[4,136,103],[223,71,116,54],[171,163,125,186,70,122],[53,208,149,72,197,105,196,24]] [], Step.modP 251 7 233 [[235,18]] [[95,150,138,56,100,215,197,199,182,3,227,107,101]]],
  Cert.steps [Step.modP 239 1 4 [[60]] [], Step.modP 251 6 39 [[123,92],[68,62,24],[79,152,6],[15,98,70,228,234]] [], Step.modP 263 12 117 [[246],[95,93,20,91],[121,192,148,240,37,131]] [[130,125,74,4,94,2,15,18,64,143,36,117,220,17]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 251 7 198 [[161,135,194,100,66,22,75]] [], Step.modP 257 7 120 [] [[15,79,121,35,52,21,184,2,200,46,34,70,235]]],
  Cert.steps [Step.modP 251 5 1 [[97],[186],[118],[222,170]] [], Step.modP 257 5 61 [[6,75],[162,248,130]] [[233,176,243,133,169,18]], Step.modP 269 11 203 [[13],[167],[136,182],[207,134],[92,119,250]] [[22,224,260,18,27,122,200,0,8,203,142,110,52,126]], Step.modP 271 10 62 [[34,185,185,136,228,237,227,208,126]] [[140,29,188,2,169,16,268,260,46,44,242,48,199,199,189,98]]],
  Cert.steps [Step.modP 257 9 153 [[42,189,241,34,29,104,89,134,213]] [], Step.modP 251 0 149 [] [[160],[50,156]]],
  Cert.steps [Step.modP 251 1 4 [[63]] [], Step.modP 263 6 4 [[38],[46,69]] [[152,7,97,40,61,46,220,246,59,1]], Step.modP 271 1 228 [] [[261,75,145],[173,72,37],[2,85,129,257,259,149,219,100,246,84,15,218,92,183,267]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 257 3 143 [[155],[102,40]] [], Step.modP 263 4 173 [[46]] [[205,228,203,70,181,99,50,40]], Step.modP 283 1 116 [] [[82,2],[176,25,46,13,136],[38,89,181,51,77,59],[163,137,237,89,124,17,139],[223,74,193,46,81,101,234,244,228]]],
  Cert.steps [Step.modP 257 1 4 [[193]] [], Step.modP 263 3 169 [[3,182]] [[83,55,145,179,159]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 263 3 137 [[96],[241],[257]] [], Step.modP 271 5 90 [[29,214],[154,260],[13,231,131],[55,215,105,35]] [], Step.modP 269 4 188 [[106],[2],[244]] [[56,86,263,15,4,139]], Step.modP 277 7 39 [[48]] [[62,7,35,208,5,253,47,93,37,259,253,73,182,14,25,232]]],
  Cert.steps [Step.modP 263 1 4 [[66]] [], Step.modP 271 4 126 [[268],[264],[57]] [[13,160,2,208,45,41]], Step.modP 311 1 64 [] [[114,31],[32,65,259],[67,240,115,175,224,100,239,217,134,161,45,11,293,221,14],[167,117,215,93,268,264,80,102,11,154,255,124,38,297,265,185,277,248,52,125,91,73,303,181,310,6,51,97,63]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 271 5 90 [[268,10,219,112,74]] [], Step.modP 269 0 131 [] [[157],[35,47]]],
  Cert.steps [Step.modP 269 1 4 [[202]] [], Step.modP 277 4 250 [[126,265,144]] [[174,1,113,155,170,84]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 277 3 123 [[239],[95,248]] [], Step.modP 283 4 23 [[229,245],[62,250,135],[192,147,199,277]] [], Step.modP 307 16 302 [[129],[22],[215,221,294,3,199,278,211],[17,233,110,135,18,216,101]] [[111,240,302,223,305,202,242,96,149,147,79,295,180,19,147,110,193]], Step.modP 331 28 318 [[187,309,230,316,161,134,15,321,147,175],[149,184,180,309,280,24,205,181,27,318,9,261,6,49,136,70,292,283,122],[145,31,221,226,32,59,260,169,10,60,320,212,66,118,286,172,282,59,232,176,207,317,277,165,232,251,110,267]] [], Step.modP 313 19 100 [[272],[38,220,307,27,283,299]] [[55,92,103,280,172,270,165,33,152,86,5,214,256,270,215,139,151,92,199,285,61,148,263,303,309,277,66,201,144,139,309,44]]],
  Cert.steps [Step.modP 277 1 4 [[208]] [], Step.modP 283 3 164 [[140,205],[249,194],[137,238,250]] [], Step.modP 281 2 279 [[79]] [[16,19,55,138]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 281 1 4 [[211]] [], Step.modP 283 1 117 [] [[179,23,73]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 293 7 24 [[232,33,81,156,81,235,232]] [], Step.modP 307 7 182 [[7,189,292,172],[158,79,299,85],[85,200,80,135,292]] [[16,64,139,61,122,157,189,252]]],
  Cert.steps [Step.modP 293 5 216 [[238,138],[141,193,88]] [], Step.modP 307 9 76 [[5,185],[7,240],[190,278,142,263]] [[185,149,96,297,100,142,281,273,288,124,93]], Step.modP 313 2 143 [] [[135,51,284,22,136,110,147,108],[282,108,79,73,218,195,167,225,248,305,72,235,263,190,280,61,283]]],
  Cert.steps [Step.modP 293 3 107 [[36],[184,186]] [], Step.modP 313 11 255 [[24,13,243],[252,99,169,69,260,19,212]] [[102,210,113,10,62,234,112,293,259,130,106,149,225]], Step.modP 307 7 104 [] [[62,62,150,68,184,232,299,68,113,276,127,110,70,9,133,219,149]]],
  Cert.steps [Step.modP 293 1 4 [[220]] [], Step.modP 307 7 285 [[36,104,123,224,281]] [[119,213,211,197,123,123,215,98,208,159]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 311 15 12 [[265,233,235,224,96,161],[40,247,66,136,18,20,85,174,284]] [], Step.modP 307 9 153 [[194]] [[288,224,33,43,35,27,101,269,216,220]]],
  Cert.steps [Step.modP 307 9 102 [[289],[146,87,153],[191,78,9,198,269]] [], Step.modP 311 9 73 [[167],[211,143,48],[140,273,50,267,138,20,137,60,216]] [], Step.modP 313 9 116 [[110],[305,252,67,17,56],[231,108,156,3,5,96,168,269,125]] [], Step.modP 347 9 131 [[250,144],[295,112,333,334,178,67],[298,139,253,263,13,58]] [[26,121,233,87,224,168,55,91,299,163,64,13,42,291],[63,277,317,122,47,102,283,67,124,210,246,271,171,177,137,126,58,346,29,105,127]]],
  Cert.steps [Step.modP 311 11 214 [[87],[37,292,13,278,292,290,184,44,226,21]] [], Step.modP 307 1 262 [[226],[148]] [[151,182,147,134,22]], Step.modP 353 1 244 [] [[159,44,166,86,127,252,69,90,180,180,298,264,91,101,11,160,338,314,270,347],[218,333,85,233,26,42,225,3,203,203,350,128,93,55,162,102,331,323,341,23,166,37,188,129,147,340,290,196,330,117,108,315,267]]],
  Cert.steps [Step.modP 307 5 262 [[191,287,248,58,83]] [], Step.modP 311 5 242 [[272]] [[239,282,166,95,103,52,103,137]]],
  Cert.steps [Step.modP 307 3 93 [[274,160,79]] [], Step.modP 317 5 53 [[176],[286,20,310],[261,207,149],[57,304,70],[197,309,209]] [], Step.modP 347 3 329 [] [[158,277,220,260],[128,199,265,346,185,125,37,287,193,59,92,337,65],[335,102,103,37,119,344,281,156,61,232,98,273,322,145,62,125,142,282,154,2,115,41,334,166,305,224]]]
]

private lemma check_2 : checkStepGo 203 2 certs2 = true := by decide +kernel

theorem irred_odd_comp_le_303 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 303) (hodd : Odd n) (hnp : ¬ n.Prime) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  obtain ⟨k, hk⟩ := hodd
  by_cases h1 : k ≤ 50
  · have heq : n = 3 + (k - 1) * 2 := by omega
    rw [heq] at hnp ⊢
    exact checkStepGo_sound 2 3 certs0 check_0 (k - 1) (by simp [certs0]; omega) (by omega) hnp
  · by_cases h2 : k ≤ 100
    · have heq : n = 103 + (k - 51) * 2 := by omega
      rw [heq] at hnp ⊢
      exact checkStepGo_sound 2 103 certs1 check_1 (k - 51) (by simp [certs1]; omega) (by omega) hnp
    · have heq : n = 203 + (k - 101) * 2 := by omega
      rw [heq] at hnp ⊢
      exact checkStepGo_sound 2 203 certs2 check_2 (k - 101) (by simp [certs2]; omega) (by omega) hnp

end A005259Proof

theorem OMA.solution : OMA.R_oeis_a005259_R3_H1_R1.H1 := by
  intro n hlo hhi hodd hnp
  exact A005259Proof.irred_odd_comp_le_303 n hlo hhi hodd hnp
