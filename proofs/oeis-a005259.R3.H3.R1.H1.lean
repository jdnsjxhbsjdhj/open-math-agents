import OMAReductions.R_oeis_a005259_R3_H3_R1

-- Step oeis-a005259.R3.H3.R1.H1: hypothesis H1 of reduction oeis-a005259.R3.H3.R1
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
  Cert.qIrred 19,
  Cert.qIrred 41,
  Cert.qIrred 53,
  Cert.steps [Step.modP 11 0 1 [] [], Step.modP 13 1 10 [] [[4,1]]],
  Cert.qIrred 59,
  Cert.steps [Step.modP 19 4 17 [[9,9,16,4]] [], Step.modP 17 0 2 [] [[11],[7]]],
  Cert.steps [Step.modP 17 0 1 [] [], Step.modP 19 1 17 [] [[9,1]]],
  Cert.steps [Step.modP 19 0 1 [] [], Step.modP 23 2 1 [[20]] [[15,2,7]]],
  Cert.qIrred 229,
  Cert.steps [Step.modP 23 0 1 [] [], Step.modP 29 3 16 [[13],[25]] [[13,17,7,0]]],
  Cert.steps [Step.modP 29 4 28 [[28,6,20,4]] [], Step.modP 31 4 5 [[8,26,2],[7,26,7]] []],
  Cert.qIrred 347,
  Cert.steps [Step.modP 29 0 1 [] [], Step.modP 37 4 36 [[8,4,7]] [[23,25,27,14,9]]],
  Cert.steps [Step.modP 31 0 1 [] [], Step.modP 37 3 1 [[14],[23]] [[10,28,36,9]]],
  Cert.qIrred 67,
  Cert.steps [Step.modP 37 2 36 [[36,1]] [], Step.modP 41 2 33 [] [[5,5,8,5,40,9]]],
  Cert.steps [Step.modP 37 0 1 [] [], Step.modP 41 2 21 [[21]] [[4,34,24]]],
  Cert.qIrred 181,
  Cert.steps [Step.modP 41 0 1 [] [], Step.modP 43 1 36 [] [[6,1]]],
  Cert.steps [Step.modP 43 0 1 [] [], Step.modP 47 2 12 [[28]] [[27,31,23]]],
  Cert.steps [Step.modP 53 8 28 [[36,11,43,4,43,25,9,16]] [], Step.modP 47 0 36 [] [[42],[6]]],
  Cert.steps [Step.modP 47 0 1 [] [], Step.modP 53 3 52 [[8],[7]] [[35,32,35,47]]],
  Cert.steps [Step.modP 59 10 21 [[45,48,5,7,22,9,51,36,36,25]] [], Step.modP 53 0 24 [] [[2],[31],[40,24]]],
  Cert.steps [Step.modP 53 2 36 [[28,1]] [], Step.modP 59 3 5 [] [[42,17,49,45],[34,57,45,30]]],
  Cert.steps [Step.modP 53 0 1 [] [], Step.modP 59 3 46 [[15,42]] [[36,49,55,26]]],
  Cert.steps [Step.modP 59 4 3 [[7],[45,7,56]] [], Step.modP 61 4 20 [[50]] [[28,40,17,49,20]], Step.modP 73 7 36 [[5],[64,18]] [[26,33,50,9,31,17,72,14,71,44,52,56,18,53,58]], Step.modP 79 1 16 [] [[5,64,42,67,8,2,23,16,50,31,25,76,72,8,20,32,46,52,18,45,62,10,40,65]]],
  Cert.steps [Step.modP 59 2 36 [[41,1]] [], Step.modP 61 2 20 [[60]] [[3,44,5]], Step.modP 79 10 10 [[26]] [[55,0,21,51,75,69,69,60,47,29,54,24,38,66,44,29,44,71,8,66,16]]],
  Cert.steps [Step.modP 59 0 1 [] [], Step.modP 61 1 36 [] [[39,1]]],
  Cert.steps [Step.modP 61 0 1 [] [], Step.modP 67 3 62 [[16,13]] [[36,9,9,63]]],
  Cert.qIrred 449,
  Cert.steps [Step.modP 67 2 36 [[54,1]] [], Step.modP 79 6 25 [[42,4,4,14,19,50]] [[55,33,78,72,51,8,53,78]], Step.modP 83 8 23 [[27,14,47,65,46,73]] [[27,30,12,64,67,72,73,50,1,34,74,8]]],
  Cert.steps [Step.modP 67 0 1 [] [], Step.modP 71 2 1 [] [[1,45,6,4]]],
  Cert.steps [Step.modP 71 2 36 [[40],[32]] [], Step.modP 83 7 27 [[55],[52,41,21,72,42,41],[36,62,23,22,0,82,36]] [], Step.modP 97 14 50 [[42],[37,52]] [[65,78,29,12,48,90,20,82,16,87,24,44,65,7,63,33,19,65,45,66,62,95,7,19,5]], Step.qNoRoot 137],
  Cert.steps [Step.modP 71 0 1 [] [], Step.modP 79 4 49 [[5]] [[10,14,15,8,2,40,11]]],
  Cert.steps [Step.modP 73 0 1 [] [], Step.modP 79 3 23 [[29],[70]] [[1,40,56,68]]],
  Cert.steps [Step.modP 79 4 2 [[64],[50,69,19]] [], Step.modP 83 4 25 [[44,5],[68,19],[44,24,69,75]] [], Step.modP 89 5 72 [[59]] [[63,87,86,49,4,40,19,34,64,43,7,45,79]]],
  Cert.steps [Step.modP 79 2 36 [[43],[37]] [], Step.modP 89 6 44 [[67],[66,11,52,46]] [[70,65,6,72,2,57,12]], Step.modP 101 11 87 [[20,22,23,74],[69,82,78,24,71,20]] [[94,90,79,59,49,100,41,34,23,68,89,9,40,50]]],
  Cert.steps [Step.modP 79 0 1 [] [], Step.modP 83 2 3 [[29]] [[21,22,58]]],
  Cert.steps [Step.modP 83 2 36 [[30,1]] [], Step.modP 97 7 25 [[69,88,28]] [[60,79,38,2,49,3,62,21,6,19,68,84,36]]],
  Cert.steps [Step.modP 83 0 1 [] [], Step.modP 109 13 82 [[87],[54,100,31,24,14],[57,32,80,54,73,11,48,108,31],[16,67,57,38,99,102,0,36,29,40,37]] []],
  Cert.steps [Step.modP 89 4 5 [[17],[22,61,76]] [], Step.modP 97 5 3 [[77,12,42],[63,74,63],[53,44,60],[36,96,65]] [], Step.modP 101 3 1 [[70],[12]] [[42,79,74,71,100],[88,56,41,20,28,41,45,97,84]]],
  Cert.steps [Step.modP 89 2 36 [[7],[83]] [], Step.modP 109 11 20 [[105,36,16,101,57],[15,76,88,71,58,17,104,10],[108,81,34,37,56,37,46,30,54]] []],
  Cert.steps [Step.modP 89 0 1 [] [], Step.modP 97 4 88 [[7]] [[20,95,48,91,77,9,9]]],
  Cert.steps [Step.modP 97 6 79 [[70,96,94,49,1,9]] [], Step.modP 101 6 22 [[74],[32,87,11],[5,34,61,56,21,41]] [], Step.modP 103 6 36 [[100],[38,32]] [[58,26,33,75,91,34,45,78,7]]],
  Cert.steps [Step.modP 97 4 50 [[33,8,65,4]] [], Step.modP 101 4 31 [[11],[27]] [[19,74,94,36,30,79]], Step.modP 107 5 27 [] [[4,64,37,47,47,44,30,12,49,16,53,40,37,49]]],
  Cert.steps [Step.modP 103 8 25 [[33,92,56,36,17,19,23,16]] [], Step.modP 97 0 36 [] [[12],[86]]],
  Cert.steps [Step.modP 97 0 1 [] [], Step.modP 103 3 9 [] [[23,93,30,68,91,9]]],
  Cert.steps [Step.modP 101 2 36 [[87,1]] [], Step.modP 103 2 59 [] [[7,19,50,4]]],
  Cert.steps [Step.modP 101 0 1 [] [], Step.modP 113 6 62 [[81,70,11]] [[52,14,104,26,73,13,15,91,25]]],
  Cert.steps [Step.modP 103 0 1 [] [], Step.modP 107 2 85 [] [[34,11,89,4]]]
]

private lemma check_0 : checkStepGo 4 2 certs0 = true := by decide +kernel

private def certs1 : List Cert := [
  Cert.steps [Step.modP 107 2 36 [[3,1]] [], Step.modP 113 3 31 [[42],[61,89,103]] [[93,7,53,97]], Step.modP 127 10 8 [[61],[41,89,47],[64,44,90,113,9]] [[35,77,42,125,108,10,55,45,27,123,3,105,4]]],
  Cert.steps [Step.modP 107 0 1 [] [], Step.modP 109 1 36 [] [[106,1]]],
  Cert.steps [Step.modP 109 0 1 [] [], Step.modP 113 2 41 [] [[102,7,57,4]]],
  Cert.steps [Step.modP 113 2 36 [[40],[74]] [], Step.modP 139 14 41 [[120],[136,48,3,128,53,75,109,49,134]] [[16,12,72,37,101,67,57,74,71,97,121,24,133,7,75,11,113,81]], Step.modP 163 1 143 [] [[12,68],[29,118,11],[104,123,87,103,66,99,134,6,122,125,106],[91,139,59,66,106,122,79,131,144,68,45,31,46,4,106,99,161,126,31,3,7,88,27,107,15,62,68,112,19,92,33,148,15,29,54,2]]],
  Cert.steps [Step.modP 113 0 1 [] [], Step.modP 127 7 73 [] [[87,30,94,21,35,15,121,15,52,87,44,2,61,49]]],
  Cert.steps [Step.modP 127 12 104 [[11],[5],[66],[122,1,43,74,84,117,69,82,81]] [], Step.modP 131 12 100 [[18],[123,93,10,17],[47,85,96,109,2],[114,107,0,115,28,27]] [], Step.modP 139 12 131 [[66],[123],[124,14,23,57,16],[27,72,63,3,0],[34,40,42,83,91,127,4,81,52,136,26,78]] [], Step.modP 151 12 81 [[56,72,102,49,51],[140,91,145,22,54,14],[147,63,19,126,2,77,88,70,95,121]] [[147,66,19,133,45,26,131,65,93,52,104,90,89,82,138]], Step.modP 149 11 64 [[96],[132],[99,71,7,29,38,136,117],[56,23,2,64,95,109,134,31,80,72,141]] [[125,11,96,31,58,96,55,110,24,69,105,95,60,101]], Step.modP 157 11 145 [[127],[7,12,108,123,142,50,2]] [[88,148,155,26,97,60,91,21,50,73,150,104,74,99,101],[31,151,45,130,88,138,124,149,109,152,26,5,63,25,66,146,11,95,54]]],
  Cert.steps [Step.modP 127 10 79 [[68],[27,123,80,38],[89,51,31,22,46]] [], Step.modP 131 10 34 [[75],[125,84,117,118,60,9],[34,81,20,23,41,17,96]] [], Step.modP 139 11 42 [[74],[13],[77],[81,23,63,86,119,118,18]] [[110,91,116,24,92,91,68,131,45,66,71,78]], Step.modP 137 9 109 [[8],[89]] [[27,35,20,39,72,49,62,45,27,26,91,38,45,96,80,2,95,3]], Step.modP 157 1 58 [] [[9,119],[44,82,46,31,67],[132,52,57,110,23,24,122,104,141,31,85,151,103,138,144],[40,141,50,93,121,101,57,18,70,13,131,73,64,141,31,10,86,70]]],
  Cert.steps [Step.modP 127 8 71 [[55,57,77,111],[123,110,25,32]] [], Step.modP 131 8 34 [[115],[118],[63,44,54],[105,119,129,117,7,40,11]] [], Step.modP 139 8 120 [[55],[88,75],[6,102]] [[2,132,93,63,77,76,73,103,90,59,48,5,136,9,7]], Step.modP 137 4 103 [] [[4,1,101,103,63,129,8,136,69,36,112,121,122,15,105,65,17,81]]],
  Cert.steps [Step.modP 127 6 82 [[9],[37,0,16,99,0]] [], Step.modP 131 6 20 [[11,63,115]] [[53,73,61,95,98,117,41]], Step.modP 139 7 112 [[125],[39,39,123,117]] [[87,44,33,119,97,117,136,11,12,102,118,34,117]]],
  Cert.steps [Step.modP 127 4 74 [[115,26,82,4]] [], Step.modP 131 4 107 [[40,63],[48,15,128],[86,75,87]] [], Step.modP 137 5 59 [] [[9,122,67,63,8,85],[8,84,109,69,109,63,74,101]]],
  Cert.steps [Step.modP 127 2 36 [[101],[27]] [], Step.modP 137 6 34 [[111,126,114,50,83,54],[95,126,111,127,126,119]] [], Step.modP 131 3 49 [[41],[127]] [[32,7,126,103]]],
  Cert.steps [Step.modP 127 0 1 [] [], Step.modP 131 2 53 [[22]] [[10,10,113]]],
  Cert.steps [Step.modP 131 2 36 [[91,1]] [], Step.modP 137 3 64 [] [[15,81,112,56,34,130,78,16]]],
  Cert.steps [Step.modP 131 0 1 [] [], Step.modP 137 3 129 [[93]] [[65,89,33,20,53]]],
  Cert.steps [Step.modP 137 4 105 [[107,56,38,4]] [], Step.modP 139 4 38 [[80]] [[54,16,41,94,68]], Step.modP 149 6 95 [[110],[22],[144]] [[132,30,121,119,66,62,24,127,105,135,81,8,86]]],
  Cert.steps [Step.modP 137 2 36 [[13],[125]] [], Step.modP 149 7 121 [[133],[128],[115],[84,79]] [[128,143,100,23,60,0,6,56,41]], Step.modP 151 2 21 [[141]] [[99,67,7],[146,136,103,54,135],[95,29,62,64,135,62,83]], Step.modP 191 1 64 [] [[6,170,136,183],[120,63,77,118],[52,162,49,94,160,73],[81,56,8,70,146,55,52,28,34,152,0,10,186,180,181],[23,109,154,64,182,42,18,47,84,162,138,50,94,31,135,85,21,170,114,30,71,140,111,77,16,52,38]]],
  Cert.steps [Step.modP 137 0 1 [] [], Step.modP 139 1 36 [] [[112,1]]],
  Cert.steps [Step.modP 139 0 1 [] [], Step.modP 149 5 16 [[103,5]] [[116,65,88,125,51,111,102,20]]],
  Cert.steps [Step.modP 151 10 94 [[59,88],[91,11,104,65],[127,52,131,23]] [], Step.modP 149 8 7 [[73],[18],[108,145,78,27,93,74]] [], Step.modP 157 8 124 [[22],[141,78,138,138]] [[78,112,29,122,8,44,120,95,58,132,61]], Step.modP 163 8 43 [[51,65,162,133,162]] [[152,111,0,123,161,133,126,120,79,40,14,24,11,74,23,46,122]]],
  Cert.steps [Step.modP 151 8 17 [[80,74,88,85,110,128,40,16]] [], Step.modP 149 0 6 [] [[25],[8,23],[56,96,110]]],
  Cert.steps [Step.modP 149 4 132 [[35,143,102,4]] [], Step.modP 151 4 22 [] [[103,39,125,37,123,9]]],
  Cert.steps [Step.modP 149 2 36 [[29,1]] [], Step.modP 151 2 68 [] [[20,148,128,4]]],
  Cert.steps [Step.modP 149 0 1 [] [], Step.modP 157 4 16 [[21],[30,84]] [[54,80,59,147,68]]],
  Cert.steps [Step.modP 151 0 1 [] [], Step.modP 157 3 10 [] [[110,145,56,111,10,9]]],
  Cert.steps [Step.modP 157 4 33 [[77],[65,86,84]] [], Step.modP 163 4 61 [[134],[3,9,1,14]] [[120,146,142,110,40]], Step.modP 173 9 73 [[60,108,134,146,21,96,169,41,139]] [[151,114,64,44,112,53,147,48,142,77,134]], Step.modP 167 6 61 [[106]] [[135,111,143,157,60,3,97,84,45,153,16,154,110]]],
  Cert.steps [Step.modP 157 2 36 [[48,1]] [], Step.modP 163 3 49 [[20,93,42]] [[82,108,98,76,137]], Step.modP 173 8 142 [[15,65,22,43],[11,15,158,67,127,46,126],[30,26,70,91,31,57,85]] []],
  Cert.steps [Step.modP 157 0 1 [] [], Step.modP 163 3 145 [[132]] [[26,4,148,115,40]]],
  Cert.steps [Step.modP 167 8 121 [[98,18,85,25,28,18,108,16]] [], Step.modP 163 0 10 [] [[62],[56,5,105]]],
  Cert.steps [Step.modP 163 2 36 [[77,1]] [], Step.modP 173 5 49 [[122],[145,82,109,171]] [[93,161,10,32,64,158,89]], Step.modP 179 8 42 [[173],[30,104,65,89,54,84]] [[98,170,81,133,155,94,152,128,149,153,3]]],
  Cert.steps [Step.modP 163 0 1 [] [], Step.modP 173 5 64 [[91],[18,20]] [[144,98,22,153,8,105,87]]],
  Cert.steps [Step.modP 167 2 36 [[24],[144]] [], Step.modP 173 4 126 [[92],[157,53]] [[54,79,27,30,44]], Step.modP 179 6 46 [[89],[160],[133,80]] [[116,56,77,39,128,109,96,177,118,78]], Step.modP 193 2 192 [[75]] [[34,179,19,119,137,124],[80,4,0,95,185,19,143,190,23,122,92,9,55,58,43,41,118,69,118,101,190]], Step.qNoRoot 337],
  Cert.steps [Step.modP 167 0 1 [] [], Step.modP 173 3 21 [[26]] [[141,71,154,133,156]]],
  Cert.steps [Step.modP 173 4 56 [[164],[163],[158,23]] [], Step.modP 179 5 68 [[129],[175]] [[134,158,131,171,134,115,148,79]], Step.modP 181 2 75 [[169]] [[155,124,145,102,7],[71,139,124,31,174,41]], Step.modP 193 1 98 [] [[27,14],[77,86,83,84,90],[38,61,31,176,104,83,79,6,90,39,102,69,84,103,89,152,40]]],
  Cert.steps [Step.modP 173 2 36 [[149,1]] [], Step.modP 191 9 25 [[150,102,186,24]] [[30,19,70,152,110,93,66,69,46,42,105,51,132,182,44,76]]],
  Cert.steps [Step.modP 173 0 1 [] [], Step.modP 179 3 125 [[78],[42]] [[148,139,103,68]]],
  Cert.steps [Step.modP 179 4 67 [[15],[25],[30],[113]] [], Step.modP 193 9 162 [[132],[50,115,134,81,70]] [[164,133,188,120,96,44,35,0,88,39,185,72]], Step.modP 191 1 12 [] [[16,117,48,150,144,5,144,180,9,85,149,49,50,162,154,64]]],
  Cert.steps [Step.modP 179 2 36 [[5,1]] [], Step.modP 191 6 158 [[45],[100,113,123,145,82]] [[115,170,179,126,84,84,57,113]], Step.modP 197 9 175 [[27],[137],[70,104,154,156,134,196]] [[123,171,162,82,82,64,165,195,58,89,195,134]]],
  Cert.steps [Step.modP 179 0 1 [] [], Step.modP 181 1 36 [] [[176,1]]],
  Cert.steps [Step.modP 181 0 1 [] [], Step.modP 191 5 43 [[132],[88,37]] [[108,62,107,92,92,119,47]]],
  Cert.steps [Step.modP 191 8 172 [[10,79,80,79,144,39,69,16]] [], Step.modP 199 8 80 [[138],[148],[152,1],[130,166,98]] [[164,66,7,98,60,172,26,120,77]], Step.modP 197 3 107 [[15],[157]] [[9,117,85,107,176,24,45,151,42,55,187,74]]],
  Cert.steps [Step.modP 193 8 54 [[75],[64,3,60,116,160,69,134]] [], Step.modP 191 1 6 [[29]] [[3,178],[176,176,184]], Step.modP 197 3 29 [[104],[194]] [[183,80,76,101,70,116,38,101,65,132]], Step.modP 223 1 116 [] [[193,200,179,151,180,192,136,78,133,6,76],[185,158,58,140,27,208,67,170,130,172,125,94,192,220,186,96,90,21,151,189,29,42,130,94,198,220,62]]],
  Cert.steps [Step.modP 191 4 125 [[145],[105,111,50]] [], Step.modP 193 4 137 [[142,107],[94,37,5,95]] [], Step.modP 211 11 93 [[59],[101,193],[121,158,210]] [[62,104,53,48,97,37,193,143,51,6,47,37,55,50,84,53,80,104]], Step.modP 227 4 196 [[178],[163]] [[135,195,3,138,205,44,110],[73,158,206,82,202,2,128,165,194],[13,30,138,180,178,134,111,118,116,141,165,70,127,219,73,32,219,182,219,84,14,209]]],
  Cert.steps [Step.modP 191 2 36 [[77],[115]] [], Step.modP 199 5 91 [[66,52,150]] [[94,53,78,96,9,71,74]]],
  Cert.steps [Step.modP 191 0 1 [] [], Step.modP 199 4 46 [[74]] [[19,101,62,169,150,115,141]]],
  Cert.steps [Step.modP 193 0 1 [] [], Step.modP 197 2 172 [[22]] [[173,72,179]]],
  Cert.steps [Step.modP 197 2 36 [[104,1]] [], Step.modP 199 2 124 [[123]] [[14,2,80]], Step.modP 223 13 172 [[158],[53],[219,48,120,216,176]] [[25,183,158,139,197,135,94,56,118,87,102,54,220,174,206,87,118,17,10,155,32]]],
  Cert.steps [Step.modP 197 0 1 [] [], Step.modP 211 7 196 [[202,0,202]] [[186,186,156,65,67,96,109,184,105,2,58]]],
  Cert.steps [Step.modP 199 0 1 [] [], Step.modP 211 6 189 [[73],[166,125]] [[127,129,171,63,158,64,36,67,49]]],
  Cert.steps [Step.modP 223 22 36 [[18,143],[157,66,181,83,112,161,24,55,48],[79,183,82,164,12,149,93,144,83,102,153]] [], Step.modP 211 9 70 [[96],[141],[194],[92],[42,153],[118,70,89,193]] [], Step.modP 227 13 167 [[177,53],[101,48,164,138]] [[116,150,77,195,12,10,8,34,59,64,12,207,118,161,166,75,54,134,91,205]], Step.modP 233 2 74 [[69]] [[75,123,27,180,193,20],[217,27,159,49,108,143,54,53,58,201,226,9,230,213,1,57,222,179,131,160,174,25,66,78,167]]],
  Cert.steps [Step.modP 211 8 1 [[1,120,36,37,6,82,53,16]] [], Step.modP 223 8 197 [[16],[175],[207,158,72,116,154,55,193,19]] [[22,73,46,113,47,104,165,167,4,113]], Step.modP 227 8 78 [[67]] [[59,84,218,74,202,145,204,29,27,40],[217,144,31,203,7,37,134,101,125,49,44,207,37]]]
]

private lemma check_1 : checkStepGo 104 2 certs1 = true := by decide +kernel

private def certs2 : List Cert := [
  Cert.steps [Step.modP 211 6 70 [[21,109],[30,165,76,111]] [], Step.modP 223 8 4 [[220,222,110,145,101],[110,151,39,56,14,122],[62,82,128,188,115,73,81]] [], Step.modP 227 8 69 [[3],[67],[125],[99,170,135]] [[171,115,87,109,122,136,54,154,81,98,175,225,217,74,64,18]], Step.modP 229 6 148 [[86]] [[31,124,143,180,104,168,173,20,61,2,111,167,32,20,2,86,194,184,133,188,164,125,58]]],
  Cert.steps [Step.modP 211 4 47 [[185],[24,41,30]] [], Step.modP 229 10 158 [[99,80],[197,15],[213,38,222,104,115,107,86,73],[77,81,137,163,146,199,155,5,65,182]] [], Step.modP 227 9 62 [[121],[198,183,120,61,80,222,58,183]] [[37,180,169,157,21,115,85,32,113,165,23]], Step.modP 223 7 17 [] [[105,115,86,58,68,18,132,30,56,2,25,43,121,213,211,64]]],
  Cert.steps [Step.modP 211 2 36 [[170,1]] [], Step.modP 223 6 2 [[163],[67],[170,163,57]] [[27,85,203,168,157,34,82,7,208]], Step.modP 233 2 177 [[130]] [[39,53,6,172,81,49],[204,168,6,192,69,21,92,221],[85,118,180,117,1,10,200,81,210]]],
  Cert.steps [Step.modP 211 0 1 [] [], Step.modP 227 8 85 [] [[219,144,70,129,85,85,92,190,29,205,33,133,25,100,104,64]]],
  Cert.steps [Step.modP 227 14 171 [[45,131,215,211],[148,215,152,195,34,121,17,67,156,65]] [], Step.modP 223 10 56 [[194],[76,71],[206,179,106,177,44,60,206]] [], Step.modP 229 10 193 [[65,32,219,107]] [[87,189,142,119,22,219,10,64,181,134,169,186]]],
  Cert.steps [Step.modP 223 8 82 [[68,172,47,25,31,183,119,16]] [], Step.modP 227 8 172 [[224],[78,196,168,212],[125,108,207,148,2,28,54]] [], Step.modP 229 8 130 [[68]] [[78,37,89,133,58,132,174,112,211,221,124,52,210]]],
  Cert.steps [Step.modP 223 6 132 [[168],[214,192,127,12,64]] [], Step.modP 229 6 33 [[76,14,153,163,184]] [[104,53,44,104,33,58,81]], Step.modP 227 5 30 [[115]] [[111,94,132,170,105,81,148,84,137]]],
  Cert.steps [Step.modP 223 4 217 [[37,82,211,4]] [], Step.modP 227 4 221 [[100]] [[213,105,111,16,99,193,143]]],
  Cert.steps [Step.modP 223 2 36 [[117],[107]] [], Step.modP 229 4 55 [[70,53]] [[213,25,46,147,177,192]], Step.modP 241 2 4 [] [[181,238,196,216,192,229,118,166,47,8,10,50,200,145,6,47,20,237,221,100]]],
  Cert.steps [Step.modP 223 0 1 [] [], Step.modP 233 5 169 [[192],[159,146]] [[158,5,64,3,153,181,153]]],
  Cert.steps [Step.modP 227 2 36 [[82,1]] [], Step.modP 241 7 181 [[204,106],[110,205,227]] [[18,41,223,165,43,30,110,239,11,197,213]], Step.modP 271 2 176 [[221]] [[232,264,168],[165,225,107,156,180,160],[188,107,79,253,11,190,36,28,106,21,210,6,21,167,249,9,217,121,98,83,118,265,6,187,235,33,193,65,14,116,93,117,24,255,30,251]]],
  Cert.steps [Step.modP 227 0 1 [] [], Step.modP 229 1 36 [] [[70,1]]],
  Cert.steps [Step.modP 229 0 1 [] [], Step.modP 239 5 81 [[216,92,178,214]] [[200,208,87,37,147,50]]],
  Cert.steps [Step.modP 233 2 36 [[223],[11]] [], Step.modP 239 4 101 [[166]] [[166,143,234,183,191,75,89]], Step.modP 271 1 200 [] [[201,66],[50,125,121],[75,243,43],[20,45,115,223,215],[125,227,75,131,21,49,41],[98,190,152,89,256,15,151,54,233,16,127,264,198,153,21,41,37,143,60,185]]],
  Cert.steps [Step.modP 233 0 1 [] [], Step.modP 239 3 68 [[199],[218]] [[238,233,185,70]]],
  Cert.steps [Step.modP 241 6 154 [[201],[216,153,105,73,49]] [], Step.modP 239 1 120 [[150],[206]] [[194,126]], Step.modP 251 6 67 [[206,105,51,50]] [[167,159,37,129,46,73,51,32,196,64,54,14]]],
  Cert.steps [Step.modP 239 2 36 [[153],[87]] [], Step.modP 241 2 80 [[15]] [[48,206,230]], Step.modP 251 6 27 [] [[93,211,21,80,15,13,74,122,48,35,201,12,197,49]]],
  Cert.steps [Step.modP 239 0 1 [] [], Step.modP 251 6 119 [[5],[139],[46],[155,23]] [[64,53,72,109,145,199,74]]],
  Cert.steps [Step.modP 241 0 1 [] [], Step.modP 251 5 149 [[169],[228]] [[206,75,155,53,126,84,46,130]]],
  Cert.steps [Step.modP 251 8 243 [[50],[81,39,129],[239,181,192,88]] [], Step.modP 263 10 253 [[11,196],[236,0,214]] [[41,78,15,14,139,14,175,148,254,37,251,54,148,21,216]], Step.modP 269 5 133 [] [[225,35,160,42,76,47,132,19,258,239,161],[53,252,37,16,178,193,189,98,12,20,189,198,221,179,8]]],
  Cert.steps [Step.modP 251 6 125 [[43,224],[70,102,240,36]] [], Step.modP 257 6 4 [[100],[147,223]] [[160,201,119,224,18,229,41,191,227]], Step.modP 269 9 142 [[102,68],[100,104]] [[194,196,185,46,28,27,153,189,121,149,27,225,78,159,264,81,8,52,0,241]], Step.modP 277 2 13 [] [[43,270,108,73],[256,25,37,261],[153,47,115,272,48,108,176,256,174,90,237,182,17,137,266,53,174,19,198,170,51,109,62,199]]],
  Cert.steps [Step.modP 251 4 131 [[23,164,58,4]] [], Step.modP 257 4 215 [[88,42]] [[118,97,195,4,167,136,135,240]]],
  Cert.steps [Step.modP 251 2 36 [[7,1]] [], Step.modP 263 6 242 [[34,91,10,104,162,116]] [[256,73,148,185,259,112,226,196]], Step.modP 271 10 138 [[256,115],[126,192,247],[244,238,49,81]] [[78,92,223,101,84,204,33,257,262,153,20,260,220]]],
  Cert.steps [Step.modP 251 0 1 [] [], Step.modP 257 3 22 [[33]] [[217,124,87,219,233]]],
  Cert.steps [Step.modP 257 4 17 [[204,207],[85,54]] [], Step.modP 263 5 68 [[246],[150],[91]] [[32,159,35,178,132,184,64]], Step.modP 269 6 264 [[227,256],[177,17,6,164,258]] [[241,1,102,93,155,129,196,242,88]], Step.modP 271 2 212 [] [[28,127,208,151],[198,269,129,228,50,49,246,3,259,41,260,200,99,201]]],
  Cert.steps [Step.modP 257 2 36 [[149],[109]] [], Step.modP 271 8 233 [[149],[264],[35,61,90,264]] [[124,75,101,38,100,254,216,125,181,200]], Step.modP 277 2 276 [[228,224]] [[134,265,138,111,64],[152,264,232,183,213,157,126,159,17,125,211,59,206,165,110]], Step.modP 281 2 4 [[146]] [[135,23,204],[24,136,59,180,127],[278,215,68,238,100,64,180,201,16,46,254,64,198,6,86,264,254]]],
  Cert.steps [Step.modP 257 0 1 [] [], Step.modP 269 6 248 [[150],[90,30],[159,181]] [[125,140,80,223,32,257,213]]],
  Cert.steps [Step.modP 263 4 166 [[113],[164,65,154]] [], Step.modP 277 8 241 [[143,252],[160,80,100,11,157,151,73]] [[54,175,220,209,22,177,36,185,33]], Step.modP 271 4 103 [[158]] [[213,268,141,1,167,74,145,22,213,51,149]]],
  Cert.steps [Step.modP 263 2 36 [[183],[81]] [], Step.modP 269 4 150 [[214,227],[187,52,163],[146,90,164]] [], Step.modP 271 4 20 [[226],[19,15,76],[142,134,183],[210,187,82]] [], Step.modP 277 7 23 [[250]] [[62,116,164,205,61,148,17,46,124,8,143,146,33,186,91]]],
  Cert.steps [Step.modP 263 0 1 [] [], Step.modP 271 4 74 [[232],[153,156]] [[52,137,43,207,170]]],
  Cert.steps [Step.modP 269 4 58 [[218,44,84,4]] [], Step.modP 317 24 247 [[194,111],[291,231,236,291,237,205],[190,132,23,133,313,236,200],[148,114,264,315,302,288,93,305,250,248,235,202,229,177,60,188,18],[127,213,156,227,52,282,309,72,210,128,152,302,256,210,252,118,30,197,101,142]] [], Step.modP 293 12 152 [[156,42,150,68]] [[279,288,203,11,219,19,107,172,54,81,94,200,171,283,2,272,221,53,29,137,96,255,68,128]]],
  Cert.steps [Step.modP 269 2 36 [[142,1]] [], Step.modP 271 2 22 [[72]] [[200,263,203]], Step.modP 281 6 31 [[35,58],[266,122,66]] [[110,234,163,21,69,228,61,38,206]]],
  Cert.steps [Step.modP 269 0 1 [] [], Step.modP 277 4 41 [[21,72,93]] [[157,236,131,235,200]]],
  Cert.steps [Step.modP 271 0 1 [] [], Step.modP 281 5 213 [[2],[209,200,42]] [[98,172,258,236,24,262]]],
  Cert.steps [Step.modP 277 4 191 [[235],[126,266,46]] [], Step.modP 283 4 151 [[33],[51]] [[282,120,165,97,73,257,117,224]], Step.modP 313 1 230 [] [[249,195,166,267,304,221,132,244,154],[269,50,31,37,111,84,290,158,38,214,219,188,68,144,120],[132,88,310,259,117,13,124,6,44,18,23,282,33,191,287,126]]],
  Cert.steps [Step.modP 277 2 36 [[177,1]] [], Step.modP 283 3 113 [[247]] [[8,280,208,180,191,106,52]]],
  Cert.steps [Step.modP 277 0 1 [] [], Step.modP 283 3 248 [[52]] [[225,146,20,38,240]]],
  Cert.steps [Step.modP 281 2 36 [[97],[185]] [], Step.modP 311 16 219 [[221,264,0,62],[27,87,202,75,221,183,78,92,276,14,243,184,42],[165,255,118,30,123,27,119,182,235,74,0,109,201,92,152]] [], Step.modP 317 18 278 [[118],[72],[40,239,127,203],[18,240,126,170,79,75,252,51,59,73,129]] [[118,129,235,90,148,16,244,316,89,32,253,105,279,14,287,309,82,225,116,31,156]]],
  Cert.steps [Step.modP 281 0 1 [] [], Step.modP 283 1 36 [] [[228,1]]],
  Cert.steps [Step.modP 283 0 1 [] [], Step.modP 293 5 14 [[254],[197,159]] [[189,31,160,224,112,8,198]]],
  Cert.steps [Step.modP 293 8 191 [[220,78],[247,33,207,93,97,231]] [], Step.modP 307 9 145 [[182,12],[146,205,271,89,136]] [[58,260,257,61,131,214,218,168,103,231,306,79,228,44,280]], Step.modP 313 10 238 [[290],[239]] [[29,55,225,29,93,193,264,17,44,24,129,43,216,249,263,272,164,244,107,109,216,224,227,243,192,293]], Step.modP 349 2 124 [[269]] [[79,120,234,97,45,162],[283,208,211,277,145,82,273,25,39,270,102],[62,41,41,75,132,332,256,0,146,141,308,167,298],[269,24,135,170,218,88,43,342,44,325,226,107,252,154,213,31,82,288,210,49,22,80,132,308,141,67,147,152,217,93,122,28,193]]],
  Cert.steps [Step.modP 293 6 267 [[194],[93,115,143,63,108]] [], Step.modP 307 8 149 [[56,262],[43,264]] [[280,196,202,276,81,163,287,58,146,86,139,159,172,303,49,188]]],
  Cert.steps [Step.modP 293 4 212 [[170,24,193,4]] [], Step.modP 307 7 53 [[182,27,197,241,212,90,305]] [[119,15,184,93,103,57,221,164,213,38,83]], Step.modP 317 12 193 [[78,26],[70,268,217,145],[225,72,113,47,212,125,246,183,182]] [[269,43,266,179,249,136,304,191,115,183,44,69,160]]],
  Cert.steps [Step.modP 293 2 36 [[57,1]] [], Step.modP 307 7 63 [[264,139,132]] [[199,32,48,82,144,43,239,168,42,70,92,229,239]]],
  Cert.steps [Step.modP 293 0 1 [] [], Step.modP 307 7 121 [[33,190,290]] [[154,185,107,135,169,56,106,241,125,259,66]]],
  Cert.steps [Step.modP 307 12 176 [[180],[281,131,283,254,119,232,244,44,162,124,163]] [], Step.modP 313 12 241 [[124],[310,93,227,260,175,19,211],[7,215,312,132,27,138,206,27,257,59]] [], Step.modP 317 11 182 [[107,7],[94,303,91,266],[117,194,121,210,218],[279,293,119,295,115,75,311,315,310,184,264]] [], Step.modP 311 11 83 [[129],[143]] [[162,91,15,211,202,230,293,56,227,64,67,131,237,103]]],
  Cert.steps [Step.modP 307 10 294 [[294],[229],[187,43,15],[232,44,219,109,101]] [], Step.modP 311 10 280 [[167],[21,251],[223,285],[281,44,196,24,66,69,260,89,279]] [], Step.modP 313 10 79 [[220],[90,257,4],[140,164,107,305],[29,6,16,172,293,45,200,161]] [], Step.modP 317 9 167 [[231],[189,12],[129,102,292]] [[118,26,48,265,118,228,262,251,261,117,152,178,163,199]], Step.modP 331 13 139 [[122],[214,268],[272,232,131,175,234,315,9,302,195,240,93,53]] [[6,139,37,126,116,314,241,199,127,13,214,188,153,185,189,319,201,52,177]], Step.modP 367 31 64 [[353,100],[364,217],[253,90],[73,142,153,291],[169,4,149,254,317,44,257,355,66,313,83,91,133,110,282],[307,219,212,336,146,179,244,227,290,62,106,3,244,252,236,332,233,153],[315,152,248,93,102,316,317,184,131,88,81,73,316,354,92,204,117,19,20,18,132,110,291,109,310,21,92]] [], Step.modP 337 16 200 [[212],[74],[135,26,62,33,232,314,77]] [[13,43,89,10,256,119,277,225,92,241,33,141,103,75,211,166,299,20,239,111,250,292,311,190,284,214,290,293,15,262,37]]],
  Cert.steps [Step.modP 311 12 121 [[300],[168,29,43,86,211,221,174,155,98,304,47]] [], Step.modP 307 1 269 [[263],[59],[8]] [[21,112],[37,95,188]], Step.qNoRoot 601],
  Cert.steps [Step.modP 307 6 9 [[158,275],[163,77,296,41]] [], Step.modP 311 6 173 [[111]] [[248,12,38,182,79,158,7,142,225]]],
  Cert.steps [Step.modP 307 4 295 [[140,15],[271,296]] [], Step.modP 313 5 197 [[83,168,166,224]] [[96,187,70,225,295,114]], Step.modP 317 4 51 [[242],[28]] [[30,10,256,165,95,285],[167,232,252,226,0,128]]]
]

private lemma check_2 : checkStepGo 204 2 certs2 = true := by decide +kernel

private def certs3 : List Cert := [
  Cert.steps [Step.modP 307 2 36 [[145,1]] [], Step.modP 313 3 117 [] [[206,261,38,96,98,119,275,16]]],
  Cert.steps [Step.modP 307 0 1 [] [], Step.modP 313 3 225 [] [[32,108,158,24,280,9]]],
  Cert.steps [Step.modP 313 4 205 [[142,147,238,4]] [], Step.modP 311 0 36 [] [[178],[134]]],
  Cert.steps [Step.modP 311 0 1 [] [], Step.modP 317 3 95 [[192],[219]] [[59,107,299,232]]],
  Cert.steps [Step.modP 313 0 1 [] [], Step.modP 317 2 145 [[56]] [[304,93,265]]],
  Cert.steps [Step.modP 317 2 36 [[273,1]] [], Step.modP 337 10 81 [[265,121],[287,336,312,110]] [[149,22,305,308,252,257,233,190,40,269,157,42,266,284,112,227]], Step.modP 349 2 66 [] [[318,328,252],[289,203,211],[65,35,90,27,213,42,280,60],[136,306,57,101,73,338,58,68,253,116,63,7,95,77,307,122,195,226,250,115]]],
  Cert.steps [Step.modP 317 0 1 [] [], Step.modP 331 7 203 [[41,240,11]] [[200,77,125,28,88,143,0,149,264,114,38]]],
  Cert.steps [Step.modP 337 18 3 [[173],[262,335,256,45,125],[224,320,204,233,30,309,323,332,262,228,204,120]] [], Step.modP 331 12 87 [[22],[325],[124,118,168],[190,72,49,125,174,233,183]] [], Step.modP 347 12 185 [[28],[178],[117,341],[276,60,341]] [[227,154,334,136,120,96,142,157,221,172,106,180,229,87,41,93,147,227,124,265,2]], Step.modP 359 5 250 [[57]] [[13,352,147,86,58,325,167,225,243,334,71,167,109,212],[60,123,105,167,171,278,13,7,227,274,204,167,260,167,136,59,208,198,45,320,197,62,201,332,131]], Step.modP 373 1 204 [] [[177,12],[301,147,4],[300,12,261,142,54,298,244,287],[117,258,107,183,280,99,252,362,323],[69,148,57,222,321,40,192,320,9,121,269,100,165,97,226,282,121,225,328,205,82,215,127,24,232,152,145,87,343,341,305,103]]],
  Cert.steps [Step.modP 331 10 54 [[141,126,167,139,79,150,91,265,167,25]] [], Step.modP 337 10 300 [[145,238,37]] [[25,10,159,233,183,163,120,286,185,138,324,87,27]], Step.modP 349 9 68 [[31],[2,285,189,141,343,32,84]] [[187,255,73,33,243,12,20,89,145,51,203,339,113,274,47,239,185,107,186,81]]],
  Cert.steps [Step.modP 331 8 197 [[252],[55,4,221,9,113,326,95]] [], Step.modP 337 8 246 [[216,134,309],[237,110,226],[11,117,235,269],[119,181,58,256]] [], Step.modP 349 10 80 [[177],[15],[138],[82,86,341,120,297,210]] [[286,140,22,287,14,334,231,105,89,223,180,310,345,150,91,99,327]], Step.modP 347 8 74 [[115,204]] [[143,157,146,246,5,322,236,170,64,311,5,33,264,148,1,324,87,224,175,13,36,287]]],
  Cert.steps [Step.modP 331 6 127 [[237],[254,68],[17,309,35]] [], Step.modP 337 6 243 [[323],[181],[45,313]] [[80,12,101,262,188,315,58,230]], Step.modP 353 12 82 [[129],[138,281,45],[347,134,251,269],[144,166,208,5,340]] [[273,319,69,11,58,321,337,306,292,191,262,166,50,280,119]], Step.modP 347 9 38 [[182,262,244]] [[159,233,19,248,269,318,58,309,1,124,125,294,120,231,142,220,95,265,224]], Step.modP 349 3 139 [[121],[108]] [[15,126,202,335,262,110,269,63,101,259,108,211,100,339,301,209,333,327,319,236,258,264]]],
  Cert.steps [Step.modP 331 4 266 [[59],[55],[157,221]] [], Step.modP 349 11 155 [[84,107],[125,131,68],[37,171,204,271,25,178],[299,166,196,87,141,86,105,321,272,40,117]] [], Step.modP 359 16 110 [[145,188,82],[232,244,333,210],[158,342,293,265,81],[344,98,189,67,68,60,283,287],[279,188,277,331,257,280,222,1,23,350,306,314]] [], Step.modP 353 13 78 [] [[86,317,272,253,253,162,321,342,182,324,262,197,240,32,242,144,328,88,345,38,122,157,36,41,182,169]]],
  Cert.steps [Step.modP 331 2 36 [[46,1]] [], Step.modP 349 9 335 [[220],[295,329,77],[347,201,254,32]] [[211,169,316,200,242,210,302,190,45,171,111,120]]],
  Cert.steps [Step.modP 331 0 1 [] [], Step.modP 347 8 71 [[211,120],[59,31,191,284,61]] [[233,39,189,330,268,189,112,114,230]]],
  Cert.steps [Step.modP 337 4 182 [[164],[251,217,177]] [], Step.modP 347 6 42 [[290,227]] [[119,5,216,29,267,193,261,32,44,231,127,169]]],
  Cert.steps [Step.modP 337 2 36 [[48],[290]] [], Step.modP 349 7 335 [[146],[215],[176,286,106,48]] [[59,315,265,100,179,160,271,338]], Step.modP 353 8 76 [[277]] [[91,111,23,304,54,101,3,14,255,327,40,13,266,148,107,200,157]], Step.modP 383 1 42 [] [[198,112],[240,85,228],[328,288,24],[25,309,151],[219,37,150,165],[178,270,142,90,143,167,288],[269,49,81,174,131,112,227],[221,50,297,324,14,137,92,42,265,326,2,217,179,253,256,180,238,372,147]]],
  Cert.steps [Step.modP 337 0 1 [] [], Step.modP 347 5 202 [[4],[109,272,178]] [[184,14,50,244,14,190]]],
  Cert.steps [Step.modP 347 8 267 [[94],[171,46,287],[28,110,69,329]] [], Step.modP 353 8 165 [[321,333],[243,204,257,112,22],[132,4,248,311,340,295,47]] [], Step.modP 359 10 328 [[222],[271],[245],[309,99,272,10,221,97,202],[12,290,319,50,68,61,247,184,109,237]] [], Step.modP 367 14 196 [[301,215],[333,198],[291,167]] [[310,151,32,101,25,24,25,243,295,84,188,63,46,165,159,191,305,228,56,190,209,350]]],
  Cert.steps [Step.modP 349 8 104 [[347],[250,288,243,36,288,240,18]] [], Step.modP 347 1 156 [[324],[145]] [[64,166],[215,68]], Step.modP 359 6 5 [] [[72,345,88,34,294,96,270,282,149,60,45,15,131,108,47,68,81,81]]],
  Cert.steps [Step.modP 349 6 122 [[226,106,130,335,158,9]] [], Step.modP 347 0 42 [] [[281],[87,54,70]]],
  Cert.steps [Step.modP 347 2 36 [[241,1]] [], Step.modP 349 2 14 [] [[25,228,80,4]]],
  Cert.steps [Step.modP 347 0 1 [] [], Step.modP 349 1 36 [] [[223,1]]],
  Cert.steps [Step.modP 349 0 1 [] [], Step.modP 359 5 127 [[298],[323,181]] [[183,223,317,7,90,304,264]]],
  Cert.steps [Step.modP 353 2 36 [[239],[115]] [], Step.modP 359 4 44 [[249]] [[83,70,177,106,76,291,126]], Step.modP 383 1 217 [] [[287,314,379,202],[11,236,125,148,260,365,271,76,79],[156,101,272,294,313,300,296,290,301],[367,316,126,65,52,226,78,274,292,57]]],
  Cert.steps [Step.modP 353 0 1 [] [], Step.modP 359 3 74 [[267],[143]] [[230,17,265,317]]],
  Cert.steps [Step.modP 359 4 233 [[316],[272,213,47]] [], Step.modP 379 11 83 [[117,243],[95,122,188,282],[52,317,90,140,102,259,200,309],[179,345,294,299,253,310,122,141,30,68]] [], Step.modP 389 15 30 [[81,25,5,27,256,5,120,356,121,188],[253,210,143,347,114,289,139,127,324,245,165],[254,19,200,316,171,333,148,139,279,28,211,40,325]] []],
  Cert.steps [Step.modP 359 2 36 [[54],[306]] [], Step.modP 367 5 170 [] [[231,28,227,290,248,190,91,309,1,25]]],
  Cert.steps [Step.modP 359 0 1 [] [], Step.modP 379 10 54 [[267,96,126],[27,107,236],[96,80,22],[276,24,182],[127,113,54],[324,246,284,117,238]] []],
  Cert.steps [Step.modP 367 6 134 [[353,313,258],[179,232,118]] [], Step.modP 373 6 257 [[359],[107,51,124,295]] [[276,178,26,227,361,21,128]]],
  Cert.steps [Step.modP 367 4 129 [[202,60,114,4]] [], Step.modP 373 4 94 [[288],[2,367,18,194]] [[196,99,183,367,289]], Step.modP 389 4 20 [[209]] [[379,181,62,71,70],[7,349,344,69,261,283],[27,131,140,137,78,193,219,79,69,169,353,340,27,385]]],
  Cert.steps [Step.modP 367 2 36 [[88],[280]] [], Step.modP 379 7 58 [[354]] [[201,147,286,81,106,325,73,302,14,45,218,172,74]], Step.modP 383 1 57 [] [[63,248,329],[258,93,204,171,68,231,55,57,19,99,137,134,221,290,135]]],
  Cert.steps [Step.modP 367 0 1 [] [], Step.modP 373 3 352 [[134],[113]] [[2,31,94,135]]],
  Cert.steps [Step.modP 373 4 51 [[54,370],[60,7]] [], Step.modP 389 10 69 [[238,256,352],[276,204,219],[104,277,350]] [[331,330,283,177,164,155,166,384,91,214,346]]],
  Cert.steps [Step.modP 373 2 36 [[114,1]] [], Step.modP 383 5 336 [[110,261,170],[164,382,211]] [[369,339,180,376,318,38]]],
  Cert.steps [Step.modP 373 0 1 [] [], Step.modP 383 5 286 [[222,235],[359,149]] [[18,284,209,150,185,24]]],
  Cert.steps [Step.modP 379 4 352 [[63],[295,6,320]] [], Step.modP 383 4 124 [[138,325],[58,5],[75,39,282,69]] [], Step.modP 389 5 298 [] [[218,54,141,348,316,187,7,249,209,1,17,171,348,49]]],
  Cert.steps [Step.modP 379 2 36 [[179,1]] [], Step.modP 389 5 20 [[58],[307,387]] [[307,8,176,28,169,31,132,367,369]], Step.modP 409 2 72 [] [[273,21,344],[140,318,365,169,27],[26,243,206,393,8,383],[386,262,161,130,323,214,291,211],[206,71,357,268,24,138,391,303,31,109]]],
  Cert.steps [Step.modP 379 0 1 [] [], Step.modP 383 2 304 [[261]] [[152,124,126]]],
  Cert.steps [Step.modP 389 8 311 [[384,143,323,211,74,327,283,16]] [], Step.modP 383 0 36 [] [[110],[274]]],
  Cert.steps [Step.modP 383 0 1 [] [], Step.modP 397 7 171 [[258,332],[211,139]] [[104,7,22,104,176,350,309,348,51,372]]],
  Cert.steps [Step.modP 389 4 232 [[166,270,216,4]] [], Step.modP 397 4 388 [[50],[77,359]] [[304,380,344,202,122,83,17,52,24]]],
  Cert.steps [Step.modP 389 2 36 [[335,1]] [], Step.modP 397 4 172 [[233]] [[189,140,298,138,322,108,27,206,189]]],
  Cert.steps [Step.modP 389 0 1 [] [], Step.modP 409 10 180 [[202,0,81],[335,245,124,284,212,211]] [[177,221,399,148,370,54,323,30,388,152,217]]],
  Cert.steps [Step.modP 397 6 226 [[354],[359,157],[338,370,292]] [], Step.modP 401 6 198 [[118],[197,107,20],[254,146,343,134,335,288]] [], Step.modP 409 8 162 [[310],[60,313],[346,54,41,233]] [[392,182,51,279,67,170,277,167,190,53,43]], Step.modP 419 12 35 [[45],[134],[267,404,345,373,131]] [[340,106,16,188,351,303,374,415,66,387,128,282,95,5,202,415,301,228,78,216,305]], Step.modP 443 6 170 [[276,65],[392,369,419,312,302,426]] [[42,370,190,384,53,9,73,316,190],[234,196,350,189,290,1,338,95,369,418,433],[216,212,3,214,402,112,182,286,12,422,62,332,311,230,175,117,59,336,168,356,113,274,90,5]], Step.modP 421 6 7 [[323]] [[224,18,120,225,308,374,377,240,127,138,377,235,386,239,34,195,81,187,63,99,45,81,196,208,112,6,102,127,323]]],
  Cert.steps [Step.modP 397 4 136 [[289,73,188,4]] [], Step.modP 401 4 241 [[48,52],[129,135,283],[162,128,82]] [], Step.modP 409 6 103 [[82,194,260]] [[143,50,369,185,240,379,223,272,32,290,294,77,213]]],
  Cert.steps [Step.modP 397 2 36 [[386,1]] [], Step.modP 409 6 231 [[235,98,392,240],[88,191,236,238,176],[92,357,251,350,42]] []],
  Cert.steps [Step.modP 397 0 1 [] [], Step.modP 401 2 88 [[330]] [[74,40,75]]],
  Cert.steps [Step.modP 401 2 36 [[85],[317]] [], Step.modP 409 5 274 [] [[103,77,100,154,192,247,18,27,34,25]]],
  Cert.steps [Step.modP 401 0 1 [] [], Step.modP 409 4 80 [] [[363,392,213,139,242,15,259,16]]],
  Cert.steps [Step.modP 409 6 193 [[95],[239],[21,37,30,84]] [], Step.modP 421 8 353 [[61],[288,344,261,250,232,113,373]] [[346,219,180,243,4,242,177,292,246,68]], Step.modP 433 14 95 [[86,67],[331,106,271],[87,294,115,296,392,80,39]] [[158,260,311,317,425,221,383,317,420,236,416,189,219,342,83,431,170,281]]]
]

private lemma check_3 : checkStepGo 304 2 certs3 = true := by decide +kernel

private def certs4 : List Cert := [
  Cert.steps [Step.modP 409 4 401 [[101],[41,400,312]] [], Step.modP 419 6 60 [[93],[208]] [[42,207,392,146,413,236,282,19,30,314,311,167]], Step.modP 421 1 191 [] [[152,374,409,307],[99,329,368,43,89,16,202,268,381,263,333,178]]],
  Cert.steps [Step.modP 409 2 36 [[101],[309]] [], Step.modP 421 7 130 [[171,228,340]] [[71,309,377,272,197,248,410,107,104,236,130]]],
  Cert.steps [Step.modP 409 0 1 [] [], Step.modP 419 5 110 [[277],[399,145]] [[301,54,291,79,14,265,22]]],
  Cert.steps [Step.modP 419 8 334 [[115],[87],[90,221],[158,207,210,12]] [], Step.modP 431 10 358 [[76],[421,100],[143,312,297,170,416,363,407],[230,312,300,355,270,28,413,165,183,379]] [], Step.modP 443 16 137 [[132,320,186,164,290,383],[53,82,124,223,166,95,16,420,75,392,126],[237,328,396,298,353,140,129,93,261,365,67,125,96,32,190]] [], Step.modP 439 13 130 [[147],[7,282,126,117],[85,61,257,385,165,317,412]] [[365,45,146,161,46,316,114,180,193,185,288,164,82,427,90,398]]],
  Cert.steps [Step.modP 419 6 273 [[196],[321,385,334,350,232]] [], Step.modP 421 6 344 [[63],[356,50,301],[30,135,255,73]] [], Step.modP 433 7 11 [[55,178,9,47],[68,197,187,13],[327,197,142,356,221],[308,300,349,151,265,287,252]] [], Step.modP 443 12 3 [[377,387,223],[21,401,54,379,155,47],[196,206,227,192,317,76,8]] [[341,413,5,26,129,336,186,112,155,398,435,317,284,390]]],
  Cert.steps [Step.modP 419 4 291 [[36,154,395,4]] [], Step.modP 431 6 162 [[361,196,190]] [[119,306,171,348,237,194,313,322,115,8,219,71,305]]],
  Cert.steps [Step.modP 419 2 36 [[291,1]] [], Step.modP 421 2 269 [[382]] [[161,261,43]], Step.modP 433 7 216 [[1,282],[9,422]] [[96,145,22,130,64,338,274,29,130,110,418,226]]],
  Cert.steps [Step.modP 419 0 1 [] [], Step.modP 421 1 36 [] [[269,1]]],
  Cert.steps [Step.modP 421 0 1 [] [], Step.modP 431 5 192 [] [[110,72,337,277,297,177,44,347,53,25]]],
  Cert.steps [Step.modP 431 8 152 [[372,401],[296,253,15,33,363,46]] [], Step.modP 433 8 39 [[306],[221],[315,354,3,323,4,74,223,364]] [], Step.modP 439 8 338 [[340],[84,44,246,423,70]] [[145,294,290,346,26,27,183,32,250,93]]],
  Cert.steps [Step.modP 433 8 111 [[394,35,2,300,430,66,162,16]] [], Step.modP 431 0 396 [] [[310],[408,355,212,312,130]]],
  Cert.steps [Step.modP 431 4 159 [[357],[147,285,78]] [], Step.modP 439 5 32 [] [[343,102,393,2,162,93,371,343,40,93,191,36]]],
  Cert.steps [Step.modP 431 2 36 [[135],[297]] [], Step.modP 443 7 208 [[194,84],[323,307,117],[302,85,301,24],[436,373,187,365,267]] [], Step.modP 449 10 28 [[281],[93,447,139,380,254]] [[286,438,273,222,31,211,144,48,257,90,272,220,423,14]]],
  Cert.steps [Step.modP 431 0 1 [] [], Step.modP 439 4 5 [[221],[334,432]] [[228,348,12,194,241]]],
  Cert.steps [Step.modP 433 0 1 [] [], Step.modP 449 8 156 [[364],[232],[293,61],[302,29,287]] [[173,173,82,184,101,348,30,416,18]]],
  Cert.steps [Step.modP 439 4 71 [[350],[203,81,93]] [], Step.modP 443 4 86 [[342,191],[382,308],[320,95,364,403]] [], Step.modP 449 5 350 [[438]] [[134,164,431,293,257,220,201,205,442,145,218,49,60]]],
  Cert.steps [Step.modP 439 2 36 [[227],[213]] [], Step.modP 457 10 338 [[61],[36,418,187,171,403],[115,344,218,436,308,304,209],[358,27,223,207,382,71,341]] [], Step.modP 461 1 237 [] [[114,162,36,202,274,450,276,165],[163,243,67,149,23,209,189,402,139,42,117,178,49,256,72,440]]],
  Cert.steps [Step.modP 439 0 1 [] [], Step.modP 443 2 27 [[172]] [[118,401,275]]],
  Cert.steps [Step.modP 443 2 36 [[160,1]] [], Step.modP 449 3 351 [[329],[208]] [[106,53,418,270,216,377]], Step.modP 457 2 336 [[366]] [[372,121,213,426,389,11,400,431,320,320,358,264,213,370,155]]],
  Cert.steps [Step.modP 443 0 1 [] [], Step.modP 463 10 179 [[119,455],[303,436,340,271],[253,190,76,334,453,22,313],[38,153,66,112,122,381,450]] []],
  Cert.steps [Step.modP 449 4 410 [[320],[327,60,133]] [], Step.modP 463 8 336 [[240,157],[276,334,188,244,100],[10,283,263,121,221],[216,54,379,5,459,66]] [], Step.modP 457 5 257 [] [[441,445,36,403,196,252,345,453,283,63,402,36]]],
  Cert.steps [Step.modP 449 2 36 [[235],[215]] [], Step.modP 457 5 389 [[453],[352,420]] [[366,226,350,371,250,390,66]], Step.modP 467 2 199 [[181]] [[228,394,325],[171,75,32,269],[279,466,438,215,47,338,29,360,323,15,321,259]], Step.modP 479 1 121 [] [[157,477,31,464,96,231,438,179,474,71,156,242,250,445,211],[335,5,426,124,435,246,28,161,244,21,144,437,272,76,324,319,45]]],
  Cert.steps [Step.modP 449 0 1 [] [], Step.modP 457 4 449 [[174,283,148]] [[87,36,224,57,325]]],
  Cert.steps [Step.modP 457 6 100 [[342,270],[262,319,263,196]] [], Step.modP 463 6 136 [[9,459,107,401]] [[188,400,237,147,143,269,326,98]], Step.modP 491 4 260 [[200],[331,212]] [[272,205,62,207,246,452,477],[194,343,37,403,398,405,104,86,20,308,334,449],[298,467,69,183,233,230,291,340,460,256,194,20,144,478,115,53,262,44]]],
  Cert.steps [Step.modP 457 4 330 [[273],[15,300,188]] [], Step.modP 461 4 61 [[266,299,212]] [[76,7,187,238,265]], Step.modP 463 4 361 [[300,108],[27,242,107]] [[69,297,74,124,273]], Step.modP 479 3 427 [[295,184]] [[272,467,34,317],[334,175,454,266,39,141],[154,366,119,411,159,381,69,367,364,163,65,34,278,6]]],
  Cert.steps [Step.modP 457 2 36 [[50],[408]] [], Step.modP 461 3 4 [[138,369,245],[76,271,225]] [], Step.modP 467 6 173 [[84,57],[301,341]] [[149,105,255,449,310,6,101,105]]],
  Cert.steps [Step.modP 457 0 1 [] [], Step.modP 463 3 4 [[447]] [[340,312,157,271,25]]],
  Cert.steps [Step.modP 461 2 36 [[397,1]] [], Step.modP 467 3 406 [] [[445,203,299,459],[372,411,274,24]]],
  Cert.steps [Step.modP 461 0 1 [] [], Step.modP 487 13 121 [[417],[98],[209],[78,189]] [[299,429,430,116,102,374,0,20,81,349,229,256,9,15,48,219,21,57,148,30,230]]],
  Cert.steps [Step.modP 463 0 1 [] [], Step.modP 479 8 151 [[268]] [[415,311,27,456,383,59,31,274,233,402,88,323,17,389,275]]],
  Cert.steps [Step.modP 467 2 36 [[13,1]] [], Step.modP 479 6 355 [[46],[151,272],[71,408]] [[100,299,409,317,228,464,452,183,281]], Step.modP 503 2 473 [[102]] [[308,191,7],[460,497,160,310,112,457,90,201,131,406,381,458,130],[194,377,347,482,476,368,207,271,223,45,151,432,156,197,489,112,80,309,401,386,122]]],
  Cert.steps [Step.modP 467 0 1 [] [], Step.modP 479 6 165 [[196]] [[64,304,367,149,328,216,70,233,155,360,319]]],
  Cert.steps [Step.modP 487 18 41 [[434,420,132,29,140,413,225,335,434],[158,300,291,225,212,53,356,413,134]] [], Step.modP 479 9 363 [[235],[132,55],[153,55,213,61,349,184,214]] [], Step.modP 499 9 70 [[131],[106]] [[421,273,23,245,425,90,450,382,298,33,201,33,347,463,460,261,317,413,461,380,166,138,331,405,146,380,193,487]]],
  Cert.steps [Step.modP 479 8 137 [[51],[231,238],[37,135,226,94,206]] [], Step.modP 487 8 33 [[248],[460],[309,27,364,482,458,222],[357,353,38,407,289,166,242,108]] [], Step.modP 499 13 169 [[293],[131,166,415],[292,45,122,82],[161,352,382,308,6,408]] [[125,350,374,183,222,59,163,359,372,451,408,317,458,495]], Step.modP 509 18 49 [[149],[273,200,493],[36,407,20,53,379,199],[204,188,455,117,468,499,391,273,39,472,404,212],[208,181,409,291,51,461,453,411,256,451,207,333,216,174,56,326]] [], Step.modP 503 15 283 [[335],[288],[462],[140],[351,242,431],[57,339,502,183,102,226,101]] [[447,247,246,418,392,58,431,309,287,134,497,368,390,221,196,8,403,8]], Step.modP 523 7 263 [] [[175,179,122,254,441,187,118,31,52,164,196,149,68,448,44,96,247,195,175,153,64,436,345,53,138,441,360,100,221,121,124,179,157,285,334,90,187,383,511,383,295,9,501,143,122,395,488,475,70,107,289,153]]],
  Cert.steps [Step.modP 479 6 198 [[75,96,20,320,167,9]] [], Step.modP 487 6 138 [[174],[54,411],[325,352]] [[209,63,250,255,461,142,280,143,86]], Step.modP 491 6 85 [[166]] [[373,28,202,480,453,228,69,370,41,345,430,411,155,411,439,489,406]]],
  Cert.steps [Step.modP 479 4 110 [[230],[39],[467,214]] [], Step.modP 487 6 162 [[291]] [[246,170,169,221,22,243,195,7,104,292,232]], Step.modP 509 1 30 [] [[241,235],[392,255,461,18,145],[456,312,455,364,183,414,346,456,426,335,57,417,225,195,140,76,504,91,479,169,71,487,200,453,121,12,418]]],
  Cert.steps [Step.modP 479 2 36 [[462],[18]] [], Step.modP 509 16 416 [[217],[51],[146,327,204,305,273,309,297,308],[206,73,92,103,315,150,194,248,84],[303,395,227,283,195,365,35,340,483,413,219,193,105]] [], Step.modP 499 10 116 [[342],[118,414],[33,24,329]] [[370,101,155,43,165,425,155,269,395,494,391,432,329,473,323,34]], Step.modP 503 2 243 [] [[408,207,29],[19,73,307,437,153,425,16,350,259,479,461,345,385,345,80,498,472,227,148,262,191,267,140]]],
  Cert.steps [Step.modP 479 0 1 [] [], Step.modP 487 4 408 [] [[450,70,253,78,62,382,60,16]]],
  Cert.steps [Step.modP 487 6 65 [[441],[251,154],[127,66,388]] [], Step.modP 491 6 451 [[105],[482],[282],[4],[135,337,53,6,206,134]] [], Step.modP 503 10 223 [[122],[418,197,420,130,410,329,175,367,421]] [[356,173,194,312,400,200,365,75,256,240,308,81]], Step.modP 499 8 142 [[448],[125,74]] [[460,475,26,207,130,241,161,423,274,239,174,397,55,50,58]], Step.modP 547 1 275 [] [[275,227,228,205,450,401,408],[77,435,1,113,364,50,313,438,302,529,254,328,410],[396,251,193,185,342,390,367,296,193,386,129,68,415],[257,2,290,250,174,42,185,470,334,491,127,484,85,252,186,313,496,57,306,461,416,405,291,437,68,191,310,524,392,305,13,140,403]]],
  Cert.steps [Step.modP 487 4 30 [[276,338,270,4]] [], Step.modP 491 4 14 [] [[456,230,470,180,199,51,274,16]]],
  Cert.steps [Step.modP 487 2 36 [[112],[376]] [], Step.modP 491 3 418 [[464,127],[127,174],[359,199]] [], Step.modP 499 6 36 [[224],[53],[297],[204,273]] [[460,485,228,294,77,90,487,315,200]], Step.modP 547 2 468 [[61]] [[104,284,520,351,477,161,469,427,25,487,306,445],[141,354,461,56,61,0,103,356,471,510,94,356,226,304],[465,73,88,460,63,499,251,321,505,496,422,351,104,469,39,249,234,391,483,269,456,229,252,456,112,261,23,446,300,116,415,97,223,283,151]]],
  Cert.steps [Step.modP 487 0 1 [] [], Step.modP 491 2 481 [] [[49,451,172,4]]],
  Cert.steps [Step.modP 491 2 36 [[341,1]] [], Step.modP 499 4 407 [[58,385,98,369]] [[212,34,13,41,123,155]], Step.modP 509 9 118 [[195],[256,212]] [[488,345,241,397,329,357,336,196,78,280,252,98,315,148,125,400,202]]],
  Cert.steps [Step.modP 491 0 1 [] [], Step.modP 499 4 337 [[280],[490]] [[456,114,149,494,375,244]]],
  Cert.steps [Step.modP 499 6 486 [[198],[403],[85],[22,335,321]] [], Step.modP 503 6 384 [[9],[403,420,470,243],[374,354,117,408,276]] [], Step.modP 509 8 382 [[89,482],[445,468,178],[310,463,404],[122,475,256],[92,130,305,91,271]] [], Step.modP 523 15 150 [[194],[178,248,274,104,465,184,288,29,188,28,379,143]] [[327,457,283,338,9,124,465,310,174,417,298,405,399,275,41,380,411]]],
  Cert.steps [Step.modP 499 4 409 [[438,51,409,4]] [], Step.modP 503 4 6 [] [[84,361,22,233,290,474,226,16]]],
  Cert.steps [Step.modP 499 2 36 [[402,1]] [], Step.modP 509 5 471 [[269],[503,391,88,226]] [[305,3,60,84,53,335,50]], Step.modP 521 11 484 [[111,300],[352,352,462],[97,351,54,96,376]] [[518,183,249,498,93,401,82,65,74,429,475,377,298,48]]],
  Cert.steps [Step.modP 499 0 1 [] [], Step.modP 509 5 121 [[44]] [[211,171,392,414,219,121,375,350,490]]],
  Cert.steps [Step.modP 503 2 36 [[32],[472]] [], Step.modP 509 4 156 [[180],[281,494]] [[442,194,6,452,360]], Step.modP 523 10 448 [[27,384],[240,422,147,50,380,231,69,344,83,267],[232,104,427,520,31,459,180,165,396,516]] [], Step.modP 521 9 501 [[469],[208,450,381]] [[392,78,89,366,304,294,69,390,112,332,366,441,513,399,0,292]]],
  Cert.steps [Step.modP 503 0 1 [] [], Step.modP 509 3 183 [[389,42]] [[251,200,263,476]]]
]

private lemma check_4 : checkStepGo 404 2 certs4 = true := by decide +kernel

private def certs5 : List Cert := [
  Cert.steps [Step.modP 509 4 319 [[411],[267],[483,344]] [], Step.modP 523 9 395 [[329,300,289],[244,17,350,114,183,456],[375,272,88,457,447,235,276,246,382]] [], Step.modP 521 8 452 [[345]] [[233,417,279,95,9,408,385,218,61,498,333,388,45,459,240]]],
  Cert.steps [Step.modP 509 2 36 [[99,1]] [], Step.modP 521 6 53 [[470,183,209,151,69]] [[101,35,346,414,220,298,67,70,501]]],
  Cert.steps [Step.modP 509 0 1 [] [], Step.modP 521 6 464 [[511],[178],[84,149]] [[363,208,337,192,212,159,350,240]]],
  Cert.steps [Step.modP 521 10 5 [[237],[466],[323,114,172,408,377,465,442,364]] [], Step.modP 523 10 371 [[304,192,97],[468,93,108,88],[503,367,41,158,374]] [], Step.modP 557 20 198 [[140,305,275],[110,534,242,202,539],[37,509,286,402,359],[375,363,100,441,0,272,310,556,550,454,285,545,510],[477,455,360,37,390,432,502,487,54,92,392,140,106,227,249,223,102,408,361,517]] [], Step.modP 541 12 372 [[237],[115,106],[208,36,127,143,55]] [[284,430,231,40,432,368,72,522,214,441,172,264,279,461,388,279,194,9,57,315,109,368]], Step.modP 571 8 434 [[305],[44],[129]] [[458,4,214,230,73,113,21,526,470,70,382],[275,32,395,22,517,564,217,92,325,334,113,386,448,159,489],[194,224,364,66,178,220,128,229,321,57,410,491,458,162,446,534,83,411,99,44,305,230,444,416,173,181,334,488,130,389,122]]],
  Cert.steps [Step.modP 523 10 464 [[401,17,406,67],[97,303,98,140,259,481]] [], Step.modP 521 6 59 [[175,141],[124,129],[77,338,121,267]] [], Step.modP 541 6 513 [[181,406,123,190]] [[413,116,105,201,62,250,375,197,231,249],[529,464,130,79,305,293,25,508,469,76,485,114,19,298]], Step.modP 569 4 395 [[439],[90,41]] [[67,113,362,541,37,43,428],[533,333,319,55,408,86,498,179,177,112,309,546,374,79,270,360,542,558,242,513,490,312,112],[282,69,300,306,430,137,442,492,76,521,51,296,306,520,332,519,501,455,2,1,144,234,333]]],
  Cert.steps [Step.modP 521 6 378 [[98,9,273],[59,365,257]] [], Step.modP 523 6 185 [[412],[210,308],[90,351,211,472,342]] [], Step.modP 547 13 442 [[402],[423],[285],[534,42,474,247,479,395,111,490,17,29,188,86,419]] [[164,411,410,102,267,142,209,118,184,151,255,293,379,390,440,368]], Step.modP 569 24 369 [[568,222,273],[161,404,362,542,273],[102,522,516,434,442,285,295,407,170,158,275,518,179,95,51,440,161,499]] [[444,157,472,248,498,283,179,440,316,233,529,197,371,141,114,311,531,448,422,181,268,386,506,350,507,265,257,253]], Step.modP 557 3 376 [] [[175,315,409,333,10,417],[414,174,446,210,294,465,234,50,404,383,409,141,293,457,336,321,137,166,90,528,253,182,31,55,506,109,52,282,445,487,269,427,162,330,415,24]]],
  Cert.steps [Step.modP 521 4 211 [[291],[318,467,234]] [], Step.modP 541 11 304 [[188,516],[207,258,282,477],[448,204,174,9,85,261]] [[367,355,357,98,106,346,176,407,259,420,470,513]], Step.modP 547 13 184 [[34],[251],[449,336],[73,278,520,235,489,148,254,516]] [[512,106,254,414,296,266,473,469,212,261,480,408,381,127,14,52,409,182]], Step.modP 563 4 161 [[269,518]] [[292,18,368,275,425],[425,15,271,290,140,551,131,214,503,124,321],[73,155,200,229,107,466,321,89,497,185,51,10,338,156,182,421,145,236,170,474,436,530,305,178,362,290,243,391]]],
  Cert.steps [Step.modP 521 2 36 [[178],[344]] [], Step.modP 523 2 193 [[470]] [[120,429,57]], Step.modP 541 10 432 [[483],[219,241,399,346,32,213,7,115]] [[388,129,30,424,449,6,14,523,246,159,16,217,64]], Step.modP 563 1 149 [] [[361,77],[539,414],[205,35,521,189],[246,219,508,243,170,341],[391,85,529,302,402,182,213,13,46,152,482,45],[246,518,269,90,379,356,136,138,343,555,9,386,37,212,512,195,325,544]]],
  Cert.steps [Step.modP 521 0 1 [] [], Step.modP 523 1 36 [] [[247,1]]],
  Cert.steps [Step.modP 523 0 1 [] [], Step.modP 547 12 374 [] [[215,47,85,488,213,344,56,435,113,442,86,82,114,505,470,233,19,100,435,60,319,427,321,144]]],
  Cert.steps [Step.modP 547 22 136 [[126,248],[424,195,199,61,272,175],[543,289,507,122,310,258,137,450,222,535,376,180,137,245]] [], Step.modP 541 16 139 [[529],[33],[240],[520,75],[43,251],[115,514],[67,446,44],[23,380,97,1]] [], Step.modP 557 16 324 [[383],[161,536,324,451,524,257,348,149,209,397,522,253]] [[310,181,219,40,111,242,336,457,364,154,161,47,196,435,148,32,254,328,177]], Step.modP 577 23 361 [[47,521,60],[358,191,248,463,68,357,21,239],[206,37,45,72,315,73,164,189,461,188,532,397,41,236,133,56,29]] [[194,228,566,154,210,415,488,258,387,273,571,95,120,299,393,542,566,237,576,269,562,88,144,348]]],
  Cert.steps [Step.modP 541 14 174 [[172,276,284,314],[172,104,465,430,486,417,481,492,468,276]] [], Step.modP 547 14 427 [[268,133,288,60,68,366,373,168],[213,495,490,158,118,108,152,203,505,448,288,479]] []],
  Cert.steps [Step.modP 541 12 380 [[84,326,371,506,411,74,95,402,115,399,245,36]] [], Step.modP 557 12 197 [[182,343,500,175,460,278],[200,505,246,144,65,325,403,304,352,262],[526,360,51,280,470,403,491,431,345,370,328,213]] [], Step.modP 547 12 182 [] [[544,282,422,210,530,264,502,285,239,346,60,479,353,239,388,15,456,81]]],
  Cert.steps [Step.modP 541 10 426 [[326],[425,523,248],[447,506,325,513,390,533]] [], Step.modP 557 12 448 [[211,31],[516,325,187,242],[74,405,475,173],[18,497,353,373,268,539],[331,166,193,203,397,119,109,138,204,298]] [], Step.modP 571 19 6 [[544,83,74,308],[7,538,405,404,171,429,307,35,418,128],[202,138,132,116,315,457,418,375,490,159,234],[259,373,267,44,305,449,524,225,287,57,397,131,292,315,301]] [], Step.modP 569 18 104 [[515,416],[297,139,303,425,66,523,505,338,533,418,432,449,95,91,442,544]] [[382,522,410,270,276,100,478,6,313,505,171,31,515,337,112,45,295,257,20,539]], Step.modP 563 15 269 [[279,86],[403,246,548,238,297,454]] [[521,508,58,410,70,272,87,169,545,190,86,8,509,474,6,491,328,237,54,381,9,183,393,279]]],
  Cert.steps [Step.modP 541 8 12 [[186,138],[183,425,299,364,417,419]] [], Step.modP 547 8 539 [[34],[15],[25],[402,214]] [[524,5,252,143,283,474,329,201,308]], Step.modP 557 10 384 [[98],[375,42,480,387,451],[129,309,274,249,36,448]] [[69,404,500,223,141,107,504,343,139,476,34,261]]],
  Cert.steps [Step.modP 541 6 78 [[99],[20],[157,84,533,431]] [], Step.modP 547 6 90 [[50],[460,351,189,329,545],[18,266,104,21,411,535]] [], Step.modP 563 13 441 [[131,173,319],[210,96,200,356,444,213,380,113]] [[264,310,329,194,381,423,317,209,457,406,434,479,167,289,354,18,327]]],
  Cert.steps [Step.modP 547 10 490 [[346,359,286,152],[237,88,51,242,537,420]] [], Step.modP 541 4 31 [[446],[540],[133,100]] [], Step.modP 557 9 173 [[453],[25,136,518,380,398]] [[198,268,160,353,412,321,118,197,8,220,445,471,483,363]]],
  Cert.steps [Step.modP 541 2 36 [[526,1]] [], Step.modP 557 8 119 [[241,25],[280,250,252,107],[24,140,309,86,314],[169,117,522,192,466,10,192]] [], Step.modP 599 2 422 [[135]] [[412,24,598,206,193,179],[14,103,582,486,11,154,131,300,58,519,535],[496,20,423,326,182,504,10,474,237,445,396,164],[592,212,376,557,221,189,374,83,407,282,571,51,162,145,266,67,385,422,343,535,24,126,572,353,408,335,511,440,239,486]]],
  Cert.steps [Step.modP 541 0 1 [] [], Step.modP 557 8 532 [] [[401,93,272,229,1,82,360,397,127,524,267,498,267,73,538,64]]],
  Cert.steps [Step.modP 547 4 524 [[193],[191,332,358]] [], Step.modP 557 6 518 [[258],[485],[138],[387,82]] [[206,495,25,409,25,411,212,437,200]], Step.modP 571 12 92 [[185],[396,125,137,29,523],[170,458,287,205,16,485]] [[323,569,379,214,119,143,231,123,278,123,569,104,221,59,278,145]], Step.modP 563 8 145 [[531],[402],[546,333]] [[272,454,302,558,445,127,83,172,252,137,494,168,127,206,177,523]], Step.modP 569 1 305 [] [[347,280,170,568,354,469,560,387,33,205,49,50,86,497,280,85,13,567,278,555,61,32,452,565,567,169]]],
  Cert.steps [Step.modP 547 2 36 [[76,1]] [], Step.modP 569 11 56 [[382,169,114,164,548,381,35,21,168,20,178]] [[47,438,363,475,51,422,156,498,481,401,17,391,535]], Step.modP 563 8 357 [[460]] [[547,365,93,217,463,535,94,228,66,529,437,529,20,196,207,119,184]]],
  Cert.steps [Step.modP 547 0 1 [] [], Step.modP 557 5 374 [[528],[498,228]] [[141,367,31,59,472,95,383]]],
  Cert.steps [Step.modP 557 8 139 [[533],[270],[126,240],[326,355,391,87]] [], Step.modP 571 11 494 [[67,308,35],[348,172,416,225,523,549,24]] [[37,58,209,404,52,360,32,112,197,431,138,62]], Step.modP 569 9 490 [[330],[141,176,42,540,477],[94,52,242,498,423,291,551],[548,49,444,243,362,294,449]] [], Step.modP 587 15 108 [[571],[345],[531,59,473,185,85,90,571],[230,342,356,356,427,430,98,363,18]] [[201,480,564,60,438,480,550,92,270,236,565,567,283,228,437,484,532,103,32,30]], Step.modP 601 7 299 [[199],[502],[137,487]] [[230,79,501,207,173,13,219,137,347,201,240,374,522,438,118,9,545,396,266,189,249,275,136,599,381,102,200,524,145,158,322,279,105,95,521,234,42,1,82,301,109,44,127,503,408,531,541,89]]],
  Cert.steps [Step.modP 557 6 452 [[100,22],[302,125,376,544]] [], Step.modP 563 6 548 [[280,293],[188,222],[39,145],[256,370,366,382,328,502]] [], Step.modP 577 6 542 [[321,167,383],[318,237,398,454,148],[555,278,473,506,207,9]] [[560,4,514,561,308,222,24,341,526,551,429,206]], Step.modP 569 6 528 [[564],[421],[103,252,260]] [[324,191,266,235,170,197,290,336,553,49,318,191,543]]],
  Cert.steps [Step.modP 557 4 444 [[235],[517,485,326]] [], Step.modP 563 4 19 [[110],[533]] [[495,318,75,542,255,278,286,508]], Step.modP 571 1 273 [] [[328,92],[327,147,387,222,212,353,410,462],[357,275,408,367,209,550,377,98]]],
  Cert.steps [Step.modP 557 2 36 [[294,1]] [], Step.modP 563 3 48 [] [[434,108,421,183,427,189,398,16]]],
  Cert.steps [Step.modP 557 0 1 [] [], Step.modP 563 3 268 [] [[271,57,70,557,278,9]]],
  Cert.steps [Step.modP 563 4 396 [[19],[379,459,548]] [], Step.modP 569 4 111 [[370],[164,308]] [[188,182,307,226,514,13,485]], Step.modP 571 4 293 [[382],[57,312,552,400]] [[570,381,207,140,4,468,396]], Step.modP 577 7 108 [] [[187,506,555,559,439,506,373,138,334,185,187,459,300,552,302,349,284,81]]],
  Cert.steps [Step.modP 563 2 36 [[391,1]] [], Step.modP 569 3 431 [[338]] [[122,191,426,318,335,96,247]]],
  Cert.steps [Step.modP 563 0 1 [] [], Step.modP 577 7 372 [[446,159,396,313,349,218]] [[212,410,489,429,406,554,560,408]]],
  Cert.steps [Step.modP 569 4 348 [[345,302,141,4]] [], Step.modP 587 9 477 [[291,213],[343,516,462],[471,515,361,256,525,118,178,472],[88,54,118,556,570,151,267,50,148]] [], Step.modP 593 12 124 [[153,508],[431,55]] [[248,339,175,346,70,263,204,557,280,485,364,528,406,73,257,571,146,536,455,302,91,438,398,226]]],
  Cert.steps [Step.modP 569 2 36 [[218],[352]] [], Step.modP 587 10 385 [[418,308,206,571,122,543,434,437]] [[134,556,316,117,91,568,55,308,218,201,390,250]]],
  Cert.steps [Step.modP 569 0 1 [] [], Step.modP 571 1 36 [] [[460,1]]],
  Cert.steps [Step.modP 571 0 1 [] [], Step.modP 593 11 179 [[445],[8],[556,496],[62,585,525]] [[414,229,393,468,282,236,9,132,114,392,498,542,374,31,426]]],
  Cert.steps [Step.modP 577 4 284 [[515,423],[91,158]] [], Step.modP 587 7 236 [[432,371,538,257],[91,24,317,49],[351,538,372,247,249,330]] [], Step.modP 593 4 570 [] [[261,27,314,477,517,358,515],[528,541,479,7,132,224,74,363,540,433,472,151,178]]],
  Cert.steps [Step.modP 577 2 36 [[470],[108]] [], Step.modP 599 12 486 [[533],[472,28,337,481],[358,308,124,259,320,577]] [[202,312,443,392,568,485,262,2,439,479,81,77,350]], Step.modP 593 8 34 [[535]] [[212,138,5,5,239,504,487,22,418,142,533,480,122,14,77,214,139]], Step.modP 607 1 584 [] [[414,87,507,271,37,196,474,592,149,135,520,283,112,128],[246,390,468,401,545,356,121,168,471,411,257,160,163,536,74,186,368,128]]],
  Cert.steps [Step.modP 577 0 1 [] [], Step.modP 607 15 69 [[383],[35,455,293,240,432,497],[171,23,362,194,79,139,248]] [[335,504,83,415,565,337,250,99,357,437,40,117,206,523,491,311]]],
  Cert.steps [Step.modP 587 8 175 [[176],[349,93,56],[304,563,441,371]] [], Step.modP 593 8 559 [[280],[520],[293,461]] [[513,370,544,559,571,45,351,27,105,567]], Step.modP 601 8 50 [[440],[34,125,484,433],[352,64,132,510,102,571,134]] [[172,15,185,526,579,398,571,354,525,316]], Step.modP 617 16 398 [[68,104],[226,86],[136,214],[334,579,554,115],[424,343,103,443,444,450],[445,161,595,254,206,314,610,562,128,105],[243,15,574,434,154,52,568,142,18,488,126,521]] [], Step.modP 599 7 361 [[413,569]] [[568,475,505,231,223,119,489,147,568,102,12,440,458,209,24,513,431,130]]],
  Cert.steps [Step.modP 587 6 278 [[546,321,110],[115,100,486]] [], Step.modP 593 6 439 [[82],[296,317,322,489]] [[122,300,124,291,373,94,58]]],
  Cert.steps [Step.modP 587 4 204 [[141,48,385,4]] [], Step.modP 593 4 591 [[437]] [[287,569,515,458,322,369,59,194,181]]],
  Cert.steps [Step.modP 587 2 36 [[212,1]] [], Step.modP 593 3 140 [[58,17,436]] [[101,191,188,362,173]], Step.modP 599 6 15 [[248],[167,169]] [[529,263,268,272,64,47,36,532,90,453,231]]],
  Cert.steps [Step.modP 587 0 1 [] [], Step.modP 601 7 263 [[128],[46,253,371,96,521]] [[325,527,353,221,37,236,10,1]]],
  Cert.steps [Step.modP 593 4 156 [[55],[32,120,542]] [], Step.modP 599 4 212 [[300],[531]] [[569,494,53,161,448,158,403,392]], Step.modP 601 1 540 [] [[266,5,49,122,266,457,39,534,313,39,48,36]]],
  Cert.steps [Step.modP 593 2 36 [[52],[542]] [], Step.modP 601 5 98 [[280]] [[318,536,392,281,517,104,11,452,346]], Step.modP 619 1 477 [] [[566,322,191,438,259,167,205],[499,171,79,394,584,4,504,241,13,560,603,459,593,425,261,185,439,164,559,17,610]]],
  Cert.steps [Step.modP 593 0 1 [] [], Step.modP 601 4 98 [[455,380]] [[57,356,38,490,268,237]]],
  Cert.steps [Step.modP 599 4 108 [[421],[246,125,182]] [], Step.modP 601 4 356 [[135]] [[30,566,173,550,475]], Step.modP 607 4 234 [[596,2],[505,282,387,581]] [[459,514,329,552,57,60]], Step.modP 619 10 118 [[333],[160],[295],[299]] [[374,586,238,459,23,577,139,21,560,23,59,471,339,421,31,46,249,309,313,295]]],
  Cert.steps [Step.modP 599 2 36 [[45],[555]] [], Step.modP 601 2 92 [[518]] [[455,489,87]], Step.modP 607 4 389 [[185,385]] [[342,570,270,383,3,456,587,247]]],
  Cert.steps [Step.modP 599 0 1 [] [], Step.modP 613 7 455 [[513],[460,58,593]] [[151,439,470,420,409,218,601,220,231,169]]],
  Cert.steps [Step.modP 601 0 1 [] [], Step.modP 607 3 334 [[363],[478]] [[377,386,283,382]]],
  Cert.steps [Step.modP 613 10 201 [[592],[289,245,126,112,387,271,445,349,46]] [], Step.modP 607 1 44 [[569],[181]] [[507,468]], Step.modP 661 1 652 [] [[450,564,630],[554,314,284,254,659,186,238,654,261],[82,239,379,630,370,383,637,450,141,376,57,583,517,431,565,463,593,87,71,48,91,521,69,247,347,149,246,302,196,418,620,646,25,332,235,459,253,311,73,23,58,501,614,220,327,611]]],
  Cert.steps [Step.modP 607 2 36 [[37],[571]] [], Step.modP 617 6 579 [[220],[145,254,107]] [[307,574,122,262,489,606,376,326]], Step.modP 619 1 148 [] [[573,482,333,244,265,79,118,187,526,23,355,115,239,49]]]
]

private lemma check_5 : checkStepGo 504 2 certs5 = true := by decide +kernel

theorem irred_even_le_604 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 302) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (2 * m)) := by
  have hnp : ¬ (2 * m).Prime := by
    intro hp
    have hd : 2 ∣ 2 * m := dvd_mul_right 2 m
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  by_cases h0 : m ≤ 51
  · have heq : 2 * m = 4 + (m - 2) * 2 := by omega
    rw [heq] at hnp ⊢
    exact checkStepGo_sound 2 4 certs0 check_0 (m - 2) (by simp [certs0]; omega) (by omega) hnp
  · by_cases h1 : m ≤ 101
    · have heq : 2 * m = 104 + (m - 52) * 2 := by omega
      rw [heq] at hnp ⊢
      exact checkStepGo_sound 2 104 certs1 check_1 (m - 52) (by simp [certs1]; omega) (by omega) hnp
    · by_cases h2 : m ≤ 151
      · have heq : 2 * m = 204 + (m - 102) * 2 := by omega
        rw [heq] at hnp ⊢
        exact checkStepGo_sound 2 204 certs2 check_2 (m - 102) (by simp [certs2]; omega) (by omega) hnp
      · by_cases h3 : m ≤ 201
        · have heq : 2 * m = 304 + (m - 152) * 2 := by omega
          rw [heq] at hnp ⊢
          exact checkStepGo_sound 2 304 certs3 check_3 (m - 152) (by simp [certs3]; omega) (by omega) hnp
        · by_cases h4 : m ≤ 251
          · have heq : 2 * m = 404 + (m - 202) * 2 := by omega
            rw [heq] at hnp ⊢
            exact checkStepGo_sound 2 404 certs4 check_4 (m - 202) (by simp [certs4]; omega) (by omega) hnp
          · have heq : 2 * m = 504 + (m - 252) * 2 := by omega
            rw [heq] at hnp ⊢
            exact checkStepGo_sound 2 504 certs5 check_5 (m - 252) (by simp [certs5]; omega) (by omega) hnp

end A005259Proof

theorem OMA.solution : OMA.R_oeis_a005259_R3_H3_R1.H1 := by
  intro m hlo hhi _ _
  exact A005259Proof.irred_even_le_604 m hlo hhi
