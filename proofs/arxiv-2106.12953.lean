import OMAStatements.S_arxiv_2106_12953

namespace MockFifth

/- For each fixed residue d, the kernel checks the two remaining residues.
This gives 30 independent checks for each of the two congruence systems. -/
private abbrev fifth_center_table_zero :
    ∀ d x y : Fin 30, (d.val*x.val)%30=11 → (d.val*y.val)%30=1 →
      x.val+y.val=12 ∨ x.val+y.val=24 ∨ x.val+y.val=36 ∨ x.val+y.val=48 := by
  intro d
  fin_cases d <;> decide +kernel

private abbrev fifth_center_table_one :
    ∀ d x y : Fin 30, (d.val*x.val)%30=17 → (d.val*y.val)%30=7 →
      x.val+y.val=12 ∨ x.val+y.val=24 ∨ x.val+y.val=36 ∨ x.val+y.val=48 := by
  intro d
  fin_cases d <;> decide +kernel

end MockFifth

namespace MockSigma

open Finset Real Set

private def cosDouble {K : Type*} [Ring K] (v : K) : ℕ → K
  | 0 => v
  | r+1 => 2*(cosDouble v r)^2-1

private def lowerSine {K : Type*} [Field K] [LinearOrder K] (x : K) : K :=
  let v := (31416/10000)*|x-1/2|/32
  cosDouble (1-v^2/2) 5

private def upperSine {K : Type*} [Field K] [LinearOrder K] (x : K) : K :=
  let v := (31415/10000)*|x-1/2|/32
  cosDouble (1-v^2/2+(5/96)*v^4) 5

private def firstCell (i : ℕ) : ℚ :=
  (([2158,1117,769,594,489,419,369,331,301,277,257,241,227,214,204,194,186,178,172,
    165,160,154,149,145,141,137,133,129,126,122,119,116,113,111,108,105,103,100][i]?.getD 0 : ℕ) : ℚ)/100

private def secondCell (i : ℕ) : ℚ :=
  (([1081,577,408,323,272,237,211,192,177,164,153,144,136,129,123,117,111,106,102,
    97,93,88,84,80,76,72,68,64,60,55,51][i]?.getD 0 : ℕ) : ℚ)/100

private def SineCellValid (x a b c : ℚ) : Prop :=
  0< c ∧
    c*upperSine x≤ lowerSine (x+a) ∧
    c*upperSine x≤ lowerSine (x+b)

private instance (x a b c : ℚ) : Decidable (SineCellValid x a b c) := by
  unfold SineCellValid
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def first_cells_checked :
    ∀ i : Fin 38, SineCellValid (((i.val:ℚ)+1)/100) (228/1000) (232/1000) (firstCell i) :=
  by intro i; fin_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def second_cells_checked :
    ∀ i : Fin 31, SineCellValid (2*((i.val:ℚ)+1)/100) (218/1000) (222/1000) (secondCell i) :=
  by intro i; fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def cell_products_checked :
    (2:ℚ)^53≤(∏ i ∈ range 38, firstCell i)*(∏ i ∈ range 31, secondCell i) ∧
      (2:ℚ)⁻¹^6≤(∏ i ∈ range 38, min 1 (firstCell i))*(∏ i ∈ range 31, min 1 (secondCell i)) :=
  by decide +kernel

end MockSigma


/- In long proofs, use the proof script as a local normalization rule.
Aesop extracts its proof term without retaining the intermediate tactic states
of every step while later series are checked. -/
namespace MockFinite

open Polynomial

private abbrev polynomial_zero_transfer {K F : Type*} [Field K] [CharZero K] [Field F]
    {n : ℕ} (hn : 0 < n) {z : K} (hz : IsPrimitiveRoot z n) {a : F}
    (ha : IsPrimitiveRoot a n) (P : Polynomial ℤ)
    (h : P.eval₂ (Int.castRingHom K) z = 0) :
    P.eval₂ (Int.castRingHom F) a = 0 := by
 aesop (add norm -1000 (by
  have hd : cyclotomic n ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hz hn]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn)
    rw [aeval_def, show algebraMap ℤ K = Int.castRingHom K from Subsingleton.elim _ _]
    exact h
  obtain ⟨R, hR⟩ := hd
  have hroot : (cyclotomic n ℤ).eval₂ (Int.castRingHom F) a = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic_int]
    exact ha.isRoot_cyclotomic hn
  rw [hR, eval₂_mul, hroot, zero_mul]))

private abbrev one_add_pow_ne_zero {F : Type*} [Field F] {n : ℕ} {x : F}
    (hn : Odd n) (hx : x ^ n = 1) (h2 : (2 : F) ≠ 0) (j : ℕ) :
    1 + x ^ j ≠ 0 := by
 aesop (add norm -1000 (by
  intro hz
  have hneg : x ^ j = -1 := by
    linear_combination hz
  have hpow : (x ^ j) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm j n, pow_mul, hx, one_pow]
  obtain ⟨k, hk⟩ := hn
  rw [hneg, hk, pow_add, pow_mul] at hpow
  norm_num at hpow
  exact h2 (by linear_combination -hpow)))

private def weightedPrefix {R : Type*} [Semiring R] (weight numeratorStep denominatorStep : ℕ → R) :
    ℕ → R × R
  | 0 => (0, 1)
  | k + 1 =>
    let (sum, product) := weightedPrefix weight numeratorStep denominatorStep k
    ((sum + weight k * product) * denominatorStep k, product * numeratorStep k)

private abbrev weightedPrefix_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (weight numeratorStep denominatorStep : ℕ → R) (n : ℕ) :
    Prod.map f f (weightedPrefix weight numeratorStep denominatorStep n) =
      weightedPrefix (f ∘ weight) (f ∘ numeratorStep) (f ∘ denominatorStep) n := by
 aesop (add norm -1000 (by
  induction n with
  | zero => simp [weightedPrefix, Prod.map]
  | succ n ih =>
    have hsum := congrArg Prod.fst ih
    have hprod := congrArg Prod.snd ih
    simp only [Prod.map_fst, Prod.map_snd] at hsum hprod
    simp only [weightedPrefix, Prod.map, map_mul, map_add, hsum, hprod, Function.comp_apply]))

private abbrev weightedPrefix_quotient {K : Type*} [Field K]
    (weight numeratorStep denominatorStep denominator : ℕ → K)
    (hstep : ∀ k, denominator (k + 1) = denominator k * denominatorStep k)
    (hnonzero : ∀ k, denominatorStep k ≠ 0) (n : ℕ) :
    let pair := weightedPrefix weight numeratorStep denominatorStep n
    pair.2 = (∏ j ∈ Finset.range n, numeratorStep j) ∧
    pair.1 / denominator n = ∑ k ∈ Finset.range n,
      weight k * (∏ j ∈ Finset.range k, numeratorStep j) / denominator k := by
 aesop (add norm -1000 (by
  induction n with
  | zero => simp [weightedPrefix]
  | succ n ih =>
    obtain ⟨hprod, hsum⟩ := ih
    simp only [weightedPrefix, Finset.prod_range_succ _ n, Finset.sum_range_succ, hstep n]
    constructor
    · rw [hprod]
    · rw [mul_div_mul_right _ _ (hnonzero n), add_div, hsum]
      exact congrArg (fun x : K => _ + weight n * x / denominator n) hprod))

private def powerResidue (p a e : ℕ) : ℕ := a ^ e % p

private abbrev cast_powerResidue (p a e : ℕ) :
    (powerResidue p a e : ZMod p) = (a : ZMod p)^e := by
  simp [powerResidue, ZMod.natCast_mod]

private def reducedPower (p a n e : ℕ) : ℕ := powerResidue p a (e % n)

private abbrev cast_reducedPower {p a n : ℕ} (e : ℕ) (hq : (a : ZMod p)^n = 1) :
    (reducedPower p a n e : ZMod p) = (a : ZMod p)^e := by
 aesop (add norm -1000 (by
  rw [reducedPower, cast_powerResidue]
  conv_rhs => rw [← Nat.mod_add_div e n, pow_add, pow_mul, hq, one_pow, mul_one]))

private def signedResidue (p k v : ℕ) : ℕ := if k % 2 = 0 then v % p else p - v % p

private abbrev signedResidue_le (p k v : ℕ) (hp : 0 < p) : signedResidue p k v ≤ p := by
 aesop (add norm -1000 (by
  unfold signedResidue
  split_ifs
  · exact (Nat.mod_lt _ hp).le
  · exact Nat.sub_le _ _))

private abbrev cast_signedResidue (p k v : ℕ) (hp : 0 < p) :
    (signedResidue p k v : ZMod p) = (-1 : ZMod p)^k * (v : ZMod p) := by
 aesop (add norm -1000 (by
  by_cases hk : k % 2 = 0
  · have he : Even k := Nat.even_iff.mpr hk
    simp [signedResidue, hk, he.neg_one_pow, ZMod.natCast_mod]
  · have ho : Odd k := Nat.odd_iff.mpr (by omega)
    rw [signedResidue, if_neg hk, Nat.cast_sub (Nat.mod_lt v hp).le, ZMod.natCast_self,
      zero_sub, ZMod.natCast_mod, ho.neg_one_pow, neg_one_mul]))

private def negativeExponent (n e : ℕ) : ℕ := n - e % n

private abbrev pow_negativeExponent {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {q : K}
    (hq : q ^ n = 1) (e : ℕ) : q ^ negativeExponent n e = q ^ (-(e : ℤ)) := by
 aesop (add norm -1000 (by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hq
    exact zero_ne_one hq
  have hr : q ^ e = q ^ (e % n) := by
    conv_lhs => rw [← Nat.mod_add_div e n, pow_add, pow_mul, hq, one_pow, mul_one]
  have hmul : q ^ negativeExponent n e * q ^ (e % n) = 1 := by
    rw [← pow_add, negativeExponent, Nat.sub_add_cancel (Nat.mod_lt _ hn).le, hq]
  rw [zpow_neg, zpow_natCast, hr]
  calc
    q ^ negativeExponent n e = q ^ negativeExponent n e * (q ^ (e % n) * (q ^ (e % n))⁻¹) := by
      rw [mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]
    _ = (q ^ (e % n))⁻¹ := by rw [← mul_assoc, hmul, one_mul]))

private structure Denominator where
  start : ℕ
  stride : ℕ
  growth : ℕ
  offset : ℕ := 0
  multiplicity : ℕ := 1

private def Denominator.factor {R : Type*} [Semiring R] (d : Denominator) (q : R) (j : ℕ) : R :=
  1 + q ^ (d.start + d.stride * j)

private def Denominator.index (d : Denominator) (k : ℕ) : ℕ := d.growth * k + d.offset

private def Denominator.initialProduct {R : Type*} [CommSemiring R] (d : Denominator) (q : R) (k : ℕ) : R :=
  (∏ j ∈ Finset.range (d.index k), d.factor q j) ^ d.multiplicity

private def Denominator.step {R : Type*} [CommSemiring R] (d : Denominator) (q : R) (k : ℕ) : R :=
  (∏ j ∈ Finset.range d.growth, d.factor q (d.index k + j)) ^ d.multiplicity

private abbrev Denominator.prefix_succ {R : Type*} [CommSemiring R]
    (d : Denominator) (q : R) (k : ℕ) : d.initialProduct q (k + 1) = d.initialProduct q k * d.step q k := by
 aesop (add norm -1000 (by
  have h : d.index (k + 1) = d.index k + d.growth := by simp [Denominator.index, mul_add, add_comm, add_left_comm]
  rw [Denominator.initialProduct, h, Finset.prod_range_add, mul_pow]
  rfl))

private abbrev Denominator.step_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (d : Denominator) (q : R) (k : ℕ) : f (d.step q k) = d.step (f q) k := by
  simp [Denominator.step, Denominator.factor, map_prod]

private abbrev Denominator.factor_ne_zero {K : Type*} [Field K] (d : Denominator) {n : ℕ}
    {q : K} (hn : Odd n) (hq : q ^ n = 1) (h2 : (2 : K) ≠ 0) (j : ℕ) : d.factor q j ≠ 0 :=
  one_add_pow_ne_zero hn hq h2 _

private abbrev Denominator.step_ne_zero {K : Type*} [Field K] (d : Denominator) {n : ℕ}
    {q : K} (hn : Odd n) (hq : q ^ n = 1) (h2 : (2 : K) ≠ 0) (k : ℕ) : d.step q k ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun _ _ => d.factor_ne_zero hn hq h2 _)

private abbrev Denominator.prefix_ne_zero {K : Type*} [Field K] (d : Denominator) {n : ℕ}
    {q : K} (hn : Odd n) (hq : q ^ n = 1) (h2 : (2 : K) ≠ 0) (k : ℕ) : d.initialProduct q k ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun _ _ => d.factor_ne_zero hn hq h2 _)

private structure Series where
  length : ℕ → ℕ
  weightParity : ℕ → ℕ
  weightExponent : ℕ → ℕ → ℕ
  numeratorStride : ℕ
  numeratorParity : ℕ
  denominator : Denominator

private def Series.weight {R : Type*} [Ring R] (s : Series) (n : ℕ) (q : R) (k : ℕ) : R :=
  (-1 : R) ^ s.weightParity k * q ^ s.weightExponent n k

private def Series.numeratorStep {R : Type*} [Ring R] (s : Series) (q : R) (k : ℕ) : R :=
  1 - (-1 : R) ^ (s.numeratorParity * k) * q ^ (1 + s.numeratorStride * k)

private def Series.scaled {R : Type*} [CommRing R] (s : Series) (n : ℕ) (q : R) : R :=
  (weightedPrefix (s.weight n q) (s.numeratorStep q) (s.denominator.step q) (s.length n)).1

private def Series.value {K : Type*} [Field K] (s : Series) (n : ℕ) (q : K) : K :=
  ∑ k ∈ Finset.range (s.length n),
    s.weight n q k * (∏ j ∈ Finset.range k, s.numeratorStep q j) / s.denominator.initialProduct q k

private abbrev Series.scaled_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : Series) (n : ℕ) (q : R) : f (s.scaled n q) = s.scaled n (f q) := by
 aesop (add norm -1000 (by
  have hw : f ∘ s.weight n q = s.weight n (f q) := by
    funext k; simp [Series.weight]
  have hp : f ∘ s.numeratorStep q = s.numeratorStep (f q) := by
    funext k; simp [Series.numeratorStep]
  have hd : f ∘ s.denominator.step q = s.denominator.step (f q) :=
    funext (s.denominator.step_map f q)
  have h := congrArg Prod.fst (weightedPrefix_map f (s.weight n q) (s.numeratorStep q)
    (s.denominator.step q) (s.length n))
  rw [hw, hp, hd] at h
  exact h))

private abbrev Series.scaled_quotient {K : Type*} [Field K] (s : Series) {n : ℕ} {q : K}
    (hn : Odd n) (hq : q ^ n = 1) (h2 : (2 : K) ≠ 0) :
    s.scaled n q / s.denominator.initialProduct q (s.length n) = s.value n q :=
  (weightedPrefix_quotient (s.weight n q) (s.numeratorStep q) (s.denominator.step q)
    (s.denominator.initialProduct q) (s.denominator.prefix_succ q)
    (s.denominator.step_ne_zero hn hq h2) (s.length n)).2

private abbrev Series.eval_scaled {R : Type*} [CommRing R] (s : Series) (n : ℕ) (x : R) :
    (s.scaled n (X : Polynomial ℤ)).eval₂ (Int.castRingHom R) x = s.scaled n x := by
  simpa using s.scaled_map (eval₂RingHom (Int.castRingHom R) x) n (X : Polynomial ℤ)

private abbrev Series.value_ne_zero_of_scaled {K F : Type*} [Field K] [CharZero K] [Field F]
    (s : Series) {n : ℕ} (hn : Odd n) {z : K} (hz : IsPrimitiveRoot z n) {a : F}
    (ha : IsPrimitiveRoot a n) (h : s.scaled n a ≠ 0) : s.value n z ≠ 0 := by
 aesop (add norm -1000 (by
  have h2 : (2 : K) ≠ 0 := by norm_num
  intro hz0
  rw [← s.scaled_quotient hn hz.pow_eq_one h2, div_eq_zero_iff] at hz0
  have hs := hz0.resolve_right (s.denominator.prefix_ne_zero hn hz.pow_eq_one h2 _)
  exact h ((s.eval_scaled n a).symm.trans
    (polynomial_zero_transfer hn.pos hz ha _ ((s.eval_scaled n z).trans hs)))))

private def residueProduct (p : ℕ) (term : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => residueProduct p term k * term k % p

private abbrev cast_residueProduct (p : ℕ) (term : ℕ → ℕ) (length : ℕ) :
    (residueProduct p term length : ZMod p) = ∏ j ∈ Finset.range length, (term j : ZMod p) := by
 aesop (add norm -1000 (by
  induction length with
  | zero => simp [residueProduct]
  | succ k ih => simp [residueProduct, ZMod.natCast_mod, ih, Finset.prod_range_succ]))

private def Denominator.stepResidue (d : Denominator) (p a n k : ℕ) : ℕ :=
  residueProduct p (fun j => 1 + reducedPower p a n (d.start + d.stride * (d.index k + j)))
    d.growth ^ d.multiplicity % p

private abbrev Denominator.cast_stepResidue (d : Denominator) {p a n : ℕ} (k : ℕ)
    (hq : (a : ZMod p)^n = 1) :
    (d.stepResidue p a n k : ZMod p) = d.step (a : ZMod p) k := by
 aesop (add norm -1000 (by
  simp [Denominator.stepResidue, Denominator.step, Denominator.factor, ZMod.natCast_mod,
    cast_residueProduct, fun e => cast_reducedPower e hq]))

private def Series.weightResidue (s : Series) (p a n k : ℕ) : ℕ :=
  signedResidue p (s.weightParity k) (reducedPower p a n (s.weightExponent n k))

private abbrev Series.cast_weightResidue (s : Series) {p a n : ℕ} (k : ℕ) (hp : 0 < p)
    (hq : (a : ZMod p)^n = 1) :
    (s.weightResidue p a n k : ZMod p) = s.weight n (a : ZMod p) k := by
 aesop (add norm -1000 (by
  simp [Series.weightResidue, Series.weight, fun i v => cast_signedResidue p i v hp,
    fun e => cast_reducedPower e hq]))

private def Series.numeratorResidue (s : Series) (p a n k : ℕ) : ℕ :=
  (p + 1 - signedResidue p (s.numeratorParity * k) (reducedPower p a n (1 + s.numeratorStride * k))) % p

private abbrev Series.cast_numeratorResidue (s : Series) {p a n : ℕ} (k : ℕ) (hp : 0 < p)
    (hq : (a : ZMod p)^n = 1) :
    (s.numeratorResidue p a n k : ZMod p) = s.numeratorStep (a : ZMod p) k := by
 aesop (add norm -1000 (by
  unfold Series.numeratorResidue Series.numeratorStep
  rw [ZMod.natCast_mod, Nat.cast_sub ((signedResidue_le _ _ _ hp).trans (Nat.le_succ p))]
  simp [fun i v => cast_signedResidue p i v hp, fun e => cast_reducedPower e hq]))

private def withNatural {α : Type*} (value : ℕ) (use : ℕ → α) : α :=
  match value with
  | 0 => use 0
  | k + 1 => use (k + 1)

private abbrev withNatural_eq {α : Type*} (value : ℕ) (use : ℕ → α) :
    withNatural value use = use value := by cases value <;> rfl

private def Series.residuePrefix (s : Series) (p a n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let (sum, product) := s.residuePrefix p a n k
    withNatural ((sum + s.weightResidue p a n k * product) * s.denominator.stepResidue p a n k % p)
      fun nextSum =>
        withNatural (product * s.numeratorResidue p a n k % p) fun nextProduct =>
          (nextSum, nextProduct)

private abbrev Series.cast_residuePrefix (s : Series) {p a n : ℕ} (k : ℕ)
    (hp : 0 < p) (hq : (a : ZMod p)^n = 1) :
    Prod.map (fun x : ℕ => (x : ZMod p)) (fun x : ℕ => (x : ZMod p)) (s.residuePrefix p a n k) =
      weightedPrefix (s.weight n (a : ZMod p)) (s.numeratorStep (a : ZMod p))
        (s.denominator.step (a : ZMod p)) k := by
 aesop (add norm -1000 (by
  induction k with
  | zero => simp [Series.residuePrefix, Prod.map, weightedPrefix]
  | succ k ih =>
    have hs := congrArg Prod.fst ih
    have ht := congrArg Prod.snd ih
    simp only [Prod.map_fst, Prod.map_snd] at hs ht
    simp only [Series.residuePrefix, withNatural_eq, Prod.map, ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_add, s.cast_weightResidue k hp hq, s.cast_numeratorResidue k hp hq,
      s.denominator.cast_stepResidue k hq, weightedPrefix, hs, ht]))

private def Series.scaledResidue (s : Series) (p a n : ℕ) : ℕ :=
  (s.residuePrefix p a n (s.length n)).1

private abbrev Series.cast_scaledResidue (s : Series) {p a n : ℕ}
    (hp : 0 < p) (hq : (a : ZMod p)^n = 1) :
    (s.scaledResidue p a n : ZMod p) = s.scaled n (a : ZMod p) :=
  congrArg Prod.fst (s.cast_residuePrefix (s.length n) hp hq)

private def shortLength (n : ℕ) : ℕ := (n + 1) / 2
private def zeroParity (_ : ℕ) : ℕ := 0
private def squareIndex (k : ℕ) : ℕ := k ^ 2
private def raisedSquareIndex (k : ℕ) : ℕ := (k + 1)^2
private def triangularIndex (k : ℕ) : ℕ := k * (k - 1) / 2
private def lowerIndex (k : ℕ) : ℕ := triangularIndex (k - 1)

private def linearDen : Denominator := ⟨1, 1, 1, 0, 1⟩
private def doubleDen : Denominator := ⟨1, 1, 2, 0, 1⟩
private def shiftedDoubleDen : Denominator := ⟨1, 1, 2, 1, 1⟩
private def evenDen : Denominator := ⟨2, 2, 1, 0, 1⟩
private def fourthDen : Denominator := ⟨4, 4, 1, 0, 1⟩
private def secondFourthDen : Denominator := ⟨2, 4, 1, 0, 1⟩
private def oddShiftedDen : Denominator := ⟨1, 2, 1, 1, 1⟩
private def oneDen : Denominator := ⟨1, 1, 0, 0, 1⟩

private def shortSeries (parity index : ℕ → ℕ) (d : Denominator) : Series :=
  ⟨shortLength, parity, fun _ => index, 2, 0, d⟩

private def alternatingSeries (index : ℕ → ℕ) : Series :=
  ⟨id, index, fun _ => index, 1, 1, oddShiftedDen⟩

private def longSeries (index : ℕ → ℕ) : Series :=
  ⟨id, id, fun _ => index, 1, 0, oddShiftedDen⟩

private def reciprocalSeries (index : ℕ → ℕ) : Series :=
  ⟨shortLength, zeroParity, fun n k => negativeExponent n (index k), 2, 0, linearDen⟩

private def originalSeries : List Series :=
  [shortSeries id squareIndex doubleDen,
   shortSeries id raisedSquareIndex shiftedDoubleDen,
   shortSeries id id linearDen,
   shortSeries id (fun _ => 0) linearDen,
   alternatingSeries (fun k => triangularIndex (k + 1)),
   alternatingSeries (fun k => triangularIndex (k + 2)),
   shortSeries squareIndex squareIndex evenDen,
   shortSeries (fun k => k * (k + 2)) (fun k => k * (k + 2)) evenDen,
   shortSeries squareIndex squareIndex fourthDen,
   shortSeries raisedSquareIndex raisedSquareIndex secondFourthDen,
   shortSeries squareIndex squareIndex oneDen,
   shortSeries raisedSquareIndex raisedSquareIndex oneDen,
   shortSeries id squareIndex { evenDen with multiplicity := 2 }]

private def primedSeries : List Series :=
  [shortSeries zeroParity id doubleDen,
   reciprocalSeries lowerIndex,
   longSeries (fun _ => 0),
   shortSeries zeroParity id shiftedDoubleDen,
   reciprocalSeries triangularIndex,
   longSeries (fun k => k + 1),
   shortSeries (fun k => k + k * (k + 1)) (fun k => k * (k + 1)) evenDen,
   shortSeries (fun k => k + k * (k - 1)) (fun k => k * (k - 1)) evenDen,
   shortSeries (fun k => k + 2 * k * (k + 1)) (fun k => 2 * k * (k + 1)) fourthDen,
   shortSeries (fun k => (k + 1) + (2 * k * (k + 1) + 1))
     (fun k => 2 * k * (k + 1) + 1) secondFourthDen]

private def allSeries : List Series := originalSeries ++ primedSeries

private def poch {K : Type*} [Field K] (a q : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, (1 - a * q ^ j)

private def originalValues {K : Type*} [Field K] (n : ℕ) (q : K) : List K :=
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  [
    ∑ k ∈ short, (-1 : K) ^ k * q ^ (k ^ 2) * poch q (q ^ 2) k / poch (-q) q (2*k),
    ∑ k ∈ short, (-1 : K) ^ k * q ^ ((k + 1) ^ 2) * poch q (q ^ 2) k /
      poch (-q) q (2*k + 1),
    ∑ k ∈ short, (-q) ^ k * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ short, (-1 : K) ^ k * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ long, (-q) ^ ((k + 1).choose 2) * poch q (-q) k /
      poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ long, (-q) ^ ((k + 2).choose 2) * poch q (-q) k /
      poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, (-q) ^ (k ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ (k * (k + 2)) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ (k ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 4)) (q ^ 4) k,
    ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 4) k,
    ∑ k ∈ short, (-q) ^ (k ^ 2) * poch q (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * poch q (q ^ 2) k,
    ∑ k ∈ short, (-1 : K) ^ k * q ^ (k ^ 2) * poch q (q ^ 2) k /
      (poch (-(q ^ 2)) (q ^ 2) k) ^ 2
  ]

private def primedValues {K : Type*} [Field K] (n : ℕ) (q : K) : List K :=
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  [
    ∑ k ∈ short, q ^ k * poch q (q ^ 2) k / poch (-q) q (2*k),
    ∑ k ∈ short, q ^ (-((k - 1).choose 2 : ℤ)) * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ long, (-1 : K) ^ k * poch q q k / poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, q ^ k * poch q (q ^ 2) k / poch (-q) q (2*k + 1),
    ∑ k ∈ short, q ^ (-(k.choose 2 : ℤ)) * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ long, (-1 : K) ^ k * q ^ (k + 1) * poch q q k / poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, (-1 : K) ^ k * (-q) ^ (k * (k + 1)) * poch q (q ^ 2) k /
      poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-1 : K) ^ k * (-q) ^ (k * (k - 1)) * poch q (q ^ 2) k /
      poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-1 : K) ^ k * (-q) ^ (2*k*(k + 1)) * poch q (q ^ 2) k /
      poch (-(q ^ 4)) (q ^ 4) k,
    ∑ k ∈ short, (-1 : K) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1) * poch q (q ^ 2) k /
      poch (-(q ^ 2)) (q ^ 4) k
  ]

private abbrev neg_power_rule {K : Type*} [Field K] (q : K) (e : ℕ) :
    (-q) ^ e = (-1 : K)^e * q^e := by rw [← mul_pow, neg_one_mul]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
private abbrev originalSeries_specs {K : Type*} [Field K] (n : ℕ) (q : K) :
    originalSeries.map (fun s => s.value n q) = originalValues n q := by
 aesop (add norm -1000 (by
  simp [originalSeries, originalValues, Series.value, Series.weight, Series.numeratorStep,
    Denominator.initialProduct, Denominator.index, Denominator.factor, shortSeries, alternatingSeries,
    shortLength, squareIndex, raisedSquareIndex, triangularIndex, linearDen, doubleDen,
    shiftedDoubleDen, evenDen, fourthDen, secondFourthDen, oddShiftedDen, oneDen,
    poch, Nat.choose_two_right, neg_power_rule q, pow_add, pow_mul, mul_assoc, mul_left_comm]))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
private abbrev primedSeries_specs {K : Type*} [Field K] (n : ℕ) (q : K)
    (hn : 0 < n) (hq : q ^ n = 1) :
    primedSeries.map (fun s => s.value n q) = primedValues n q := by
 aesop (add norm -1000 (by
  simp [primedSeries, primedValues, Series.value, Series.weight, Series.numeratorStep,
    Denominator.initialProduct, Denominator.index, Denominator.factor, shortSeries, longSeries,
    reciprocalSeries, shortLength, squareIndex, raisedSquareIndex, triangularIndex, lowerIndex,
    zeroParity, linearDen, doubleDen, shiftedDoubleDen, evenDen, fourthDen, secondFourthDen,
    oddShiftedDen, oneDen, poch, Nat.choose_two_right, pow_negativeExponent hn hq,
    neg_power_rule q, pow_add, pow_mul, mul_assoc]))

private abbrev allSeries_specs {K : Type*} [Field K] (n : ℕ) (q : K)
    (hn : 0 < n) (hq : q ^ n = 1) :
    allSeries.map (fun s => s.value n q) = originalValues n q ++ primedValues n q := by
  simp only [allSeries, List.map_append, originalSeries_specs, primedSeries_specs n q hn hq]

private def finiteCutoffs : List ℕ :=
  [255, 255, 255, 255, 255, 255, 45, 45, 255, 599, 45, 45, 45,
   255, 255, 1199, 255, 255, 45, 45, 45, 255, 599]

private def finiteSeries (n : ℕ) : List Series :=
  ((allSeries.zip finiteCutoffs).filter (fun entry => decide (n ≤ entry.2))).map Prod.fst

private noncomputable def properDivisorPolynomial (n : ℕ) : Polynomial ℤ :=
  ∏ d ∈ n.properDivisors, (X^d-1)

private abbrev cyclic_dvd_from_cyclotomic {n : ℕ} (hn : 0< n) {P : Polynomial ℤ}
    (hP : cyclotomic n ℤ ∣ P) : X^n-1 ∣ P*properDivisorPolynomial n := by
 aesop (add norm -1000 (by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hn ℤ, ← Nat.insert_self_properDivisors hn.ne',
    Finset.prod_insert Nat.self_notMem_properDivisors]
  apply mul_dvd_mul hP
  exact Finset.prod_dvd_prod_of_dvd _ _ fun d _ => cyclotomic.dvd_X_pow_sub_one d ℤ))

/- Evaluate the same product over proper divisors without building a Finset
during each kernel reduction. -/
private def divisorProduct (p a n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => if n%k = 0 then divisorProduct p a n k * (p+powerResidue p a k-1)
           else divisorProduct p a n k

private def divisorFactorResidue (p a n : ℕ) : ℕ := divisorProduct p a n n

private abbrev divisorFactorResidue_eq (p a n : ℕ) :
    divisorFactorResidue p a n = ∏ d ∈ n.properDivisors, (p+powerResidue p a d-1) := by
  have hset : n.properDivisors = (Finset.range n).filter (fun d => d ∣ n) := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_filter, Finset.mem_range, and_comm]
  have h (j : ℕ) : divisorProduct p a n j =
      ∏ d ∈ Finset.range j, (if d ∣ n then p+powerResidue p a d-1 else 1) := by
    induction j with
    | zero => simp [divisorProduct]
    | succ k ih =>
      rw [divisorProduct, Finset.prod_range_succ, ih]
      by_cases hk : k ∣ n
      · simp only [if_pos hk, if_pos (Nat.dvd_iff_mod_eq_zero.mp hk)]
      · simp only [if_neg hk, if_neg (mt Nat.dvd_iff_mod_eq_zero.mpr hk), mul_one]
  rw [hset, Finset.prod_filter]
  exact h n

private abbrev cast_divisorFactorResidue (p a n : ℕ) (hp : 0< p) :
    (divisorFactorResidue p a n : ZMod p) =
      (properDivisorPolynomial n).eval₂ (Int.castRingHom (ZMod p)) a := by
 aesop (add norm -1000 (by
  change _ = eval₂RingHom (Int.castRingHom (ZMod p)) (a:ZMod p) (properDivisorPolynomial n)
  rw [divisorFactorResidue_eq, properDivisorPolynomial, Nat.cast_prod, map_prod]
  apply Finset.prod_congr rfl
  intro d _
  rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one,
    cast_powerResidue,map_sub,map_pow,map_one,coe_eval₂RingHom,eval₂_X]))

private abbrev Series.ne_zero_of_cyclic_residue (s : Series) {n p a : ℕ} (hn : Odd n)
    (hp : 0< p) {q : ℂ} (hq : IsPrimitiveRoot q n) (ha : (a : ZMod p)^n=1)
    (h : (s.scaledResidue p a n * divisorFactorResidue p a n) % p ≠ 0) : s.value n q ≠ 0 := by
 aesop (add norm -1000 (by
  intro hz
  have h₂ : (2:ℂ)≠0 := by norm_num
  rw [← s.scaled_quotient hn hq.pow_eq_one h₂, div_eq_zero_iff] at hz
  have hscaled := hz.resolve_right (s.denominator.prefix_ne_zero hn hq.pow_eq_one h₂ _)
  let P := s.scaled n (X : Polynomial ℤ)
  have hd : cyclotomic n ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hq hn.pos]
    apply minpoly.isIntegrallyClosed_dvd (hq.isIntegral hn.pos)
    rw [aeval_def, show algebraMap ℤ ℂ = Int.castRingHom ℂ from Subsingleton.elim _ _, s.eval_scaled]
    exact hscaled
  obtain ⟨R,hR⟩ := cyclic_dvd_from_cyclotomic hn.pos hd
  let f := eval₂RingHom (Int.castRingHom (ZMod p)) (a:ZMod p)
  have hroot : f ((X : Polynomial ℤ)^n-1)=0 := by
    simp [f, ha]
  have hzero : f P * f (properDivisorPolynomial n)=0 := by
    rw [← map_mul,hR,map_mul,hroot,zero_mul]
  have hcast : ((s.scaledResidue p a n * divisorFactorResidue p a n : ℕ):ZMod p)=0 := by
    rw [Nat.cast_mul, s.cast_scaledResidue hp ha, cast_divisorFactorResidue p a n hp]
    simpa only [f, P, coe_eval₂RingHom, s.eval_scaled] using hzero
  apply h
  simpa using (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    (hcast.trans (Nat.cast_zero (R := ZMod p)).symm)))

private def compositeResidueCheck (p a n : ℕ) (series : List Series) : Bool :=
  decide (0< p) && (powerResidue p a n == 1%p) &&
    withNatural (divisorFactorResidue p a n % p) fun factor =>
      series.all fun s => (s.scaledResidue p a n * factor) % p != 0

private abbrev compositeResidueCheck_sound {p a n : ℕ} {series : List Series}
    (h : compositeResidueCheck p a n series = true) {q : ℂ} (hn : Odd n)
    (hq : IsPrimitiveRoot q n) {s : Series} (hs : s ∈ series) : s.value n q ≠ 0 := by
 aesop (add norm -1000 (by
  have h' : (0< p ∧ powerResidue p a n = 1%p) ∧
      series.all (fun t => (t.scaledResidue p a n * (divisorFactorResidue p a n % p)) % p != 0) = true := by
    simpa [compositeResidueCheck, withNatural_eq] using h
  have ha : (a:ZMod p)^n=1 := by
    rw [← cast_powerResidue, h'.1.2, ZMod.natCast_mod, Nat.cast_one]
  apply s.ne_zero_of_cyclic_residue hn h'.1.1 hq (p := p) (a := a) ha
  simpa [Nat.mul_mod_mod] using List.all_eq_true.mp h'.2 _ hs))

private def Covered (lo hi : ℕ) : Prop :=
  ∀ k, lo ≤ k → k < hi → ∀ q : ℂ, IsPrimitiveRoot q (2*k+1) →
    ∀ s ∈ finiteSeries (2*k+1), s.value (2*k+1) q ≠ 0

private abbrev joinCov {lo mid hi : ℕ} (left : Covered lo mid) (right : Covered mid hi) :
    Covered lo hi := by
 aesop (add norm -1000 (by
  intro k hklo hkhi q hq s hs
  by_cases hk : k < mid
  · exact left k hklo hk q hq s hs
  · exact right k (by omega) hkhi q hq s hs))

private def fixedBase (n : ℕ) : ℕ := if n=1 then 4 else if n=3 then 3 else 2

private def checkFixedOrder (n : ℕ) : Bool :=
  withNatural (fixedBase n ^ n - 1) fun p =>
    compositeResidueCheck p (fixedBase n) n (finiteSeries n)

/- Each application cert k checks the odd order 2*k+1 in the kernel. -/
private abbrev cert (k : ℕ) (h : checkFixedOrder (2*k+1) = true := by decide +kernel) :
    Covered k (k+1) := by
  intro j hj hj' q hq s hs
  have hkj : k = j := by omega
  subst j
  exact compositeResidueCheck_sound (by simpa [checkFixedOrder, withNatural_eq] using h)
    ⟨k,rfl⟩ hq hs

set_option maxHeartbeats 0 in
private abbrev span0 : Covered 0 12 :=
  (joinCov
    (joinCov (joinCov (cert 0) (joinCov (cert 1) (cert 2))) (joinCov (cert 3) (joinCov (cert 4) (cert 5))))
    (joinCov (joinCov (cert 6) (joinCov (cert 7) (cert 8))) (joinCov (cert 9) (joinCov (cert 10) (cert 11)))))

set_option maxHeartbeats 0 in
private abbrev span12 : Covered 12 24 :=
  (joinCov
    (joinCov (joinCov (cert 12) (joinCov (cert 13) (cert 14))) (joinCov (cert 15) (joinCov (cert 16) (cert 17))))
    (joinCov (joinCov (cert 18) (joinCov (cert 19) (cert 20))) (joinCov (cert 21) (joinCov (cert 22) (cert 23)))))

set_option maxHeartbeats 0 in
private abbrev span24 : Covered 24 36 :=
  (joinCov
    (joinCov (joinCov (cert 24) (joinCov (cert 25) (cert 26))) (joinCov (cert 27) (joinCov (cert 28) (cert 29))))
    (joinCov (joinCov (cert 30) (joinCov (cert 31) (cert 32))) (joinCov (cert 33) (joinCov (cert 34) (cert 35)))))

set_option maxHeartbeats 0 in
private abbrev span36 : Covered 36 48 :=
  (joinCov
    (joinCov (joinCov (cert 36) (joinCov (cert 37) (cert 38))) (joinCov (cert 39) (joinCov (cert 40) (cert 41))))
    (joinCov (joinCov (cert 42) (joinCov (cert 43) (cert 44))) (joinCov (cert 45) (joinCov (cert 46) (cert 47)))))

set_option maxHeartbeats 0 in
private abbrev span48 : Covered 48 60 :=
  (joinCov
    (joinCov (joinCov (cert 48) (joinCov (cert 49) (cert 50))) (joinCov (cert 51) (joinCov (cert 52) (cert 53))))
    (joinCov (joinCov (cert 54) (joinCov (cert 55) (cert 56))) (joinCov (cert 57) (joinCov (cert 58) (cert 59)))))

set_option maxHeartbeats 0 in
private abbrev span60 : Covered 60 72 :=
  (joinCov
    (joinCov (joinCov (cert 60) (joinCov (cert 61) (cert 62))) (joinCov (cert 63) (joinCov (cert 64) (cert 65))))
    (joinCov (joinCov (cert 66) (joinCov (cert 67) (cert 68))) (joinCov (cert 69) (joinCov (cert 70) (cert 71)))))

set_option maxHeartbeats 0 in
private abbrev span72 : Covered 72 84 :=
  (joinCov
    (joinCov (joinCov (cert 72) (joinCov (cert 73) (cert 74))) (joinCov (cert 75) (joinCov (cert 76) (cert 77))))
    (joinCov (joinCov (cert 78) (joinCov (cert 79) (cert 80))) (joinCov (cert 81) (joinCov (cert 82) (cert 83)))))

set_option maxHeartbeats 0 in
private abbrev span84 : Covered 84 96 :=
  (joinCov
    (joinCov (joinCov (cert 84) (joinCov (cert 85) (cert 86))) (joinCov (cert 87) (joinCov (cert 88) (cert 89))))
    (joinCov (joinCov (cert 90) (joinCov (cert 91) (cert 92))) (joinCov (cert 93) (joinCov (cert 94) (cert 95)))))

set_option maxHeartbeats 0 in
private abbrev span96 : Covered 96 108 :=
  (joinCov
    (joinCov (joinCov (cert 96) (joinCov (cert 97) (cert 98))) (joinCov (cert 99) (joinCov (cert 100) (cert 101))))
    (joinCov (joinCov (cert 102) (joinCov (cert 103) (cert 104))) (joinCov (cert 105) (joinCov (cert 106) (cert 107)))))

set_option maxHeartbeats 0 in
private abbrev span108 : Covered 108 120 :=
  (joinCov
    (joinCov (joinCov (cert 108) (joinCov (cert 109) (cert 110))) (joinCov (cert 111) (joinCov (cert 112) (cert 113))))
    (joinCov (joinCov (cert 114) (joinCov (cert 115) (cert 116))) (joinCov (cert 117) (joinCov (cert 118) (cert 119)))))

set_option maxHeartbeats 0 in
private abbrev span120 : Covered 120 132 :=
  (joinCov
    (joinCov (joinCov (cert 120) (joinCov (cert 121) (cert 122))) (joinCov (cert 123) (joinCov (cert 124) (cert 125))))
    (joinCov (joinCov (cert 126) (joinCov (cert 127) (cert 128))) (joinCov (cert 129) (joinCov (cert 130) (cert 131)))))

set_option maxHeartbeats 0 in
private abbrev span132 : Covered 132 144 :=
  (joinCov
    (joinCov (joinCov (cert 132) (joinCov (cert 133) (cert 134))) (joinCov (cert 135) (joinCov (cert 136) (cert 137))))
    (joinCov (joinCov (cert 138) (joinCov (cert 139) (cert 140))) (joinCov (cert 141) (joinCov (cert 142) (cert 143)))))

set_option maxHeartbeats 0 in
private abbrev span144 : Covered 144 156 :=
  (joinCov
    (joinCov (joinCov (cert 144) (joinCov (cert 145) (cert 146))) (joinCov (cert 147) (joinCov (cert 148) (cert 149))))
    (joinCov (joinCov (cert 150) (joinCov (cert 151) (cert 152))) (joinCov (cert 153) (joinCov (cert 154) (cert 155)))))

set_option maxHeartbeats 0 in
private abbrev span156 : Covered 156 168 :=
  (joinCov
    (joinCov (joinCov (cert 156) (joinCov (cert 157) (cert 158))) (joinCov (cert 159) (joinCov (cert 160) (cert 161))))
    (joinCov (joinCov (cert 162) (joinCov (cert 163) (cert 164))) (joinCov (cert 165) (joinCov (cert 166) (cert 167)))))

set_option maxHeartbeats 0 in
private abbrev span168 : Covered 168 180 :=
  (joinCov
    (joinCov (joinCov (cert 168) (joinCov (cert 169) (cert 170))) (joinCov (cert 171) (joinCov (cert 172) (cert 173))))
    (joinCov (joinCov (cert 174) (joinCov (cert 175) (cert 176))) (joinCov (cert 177) (joinCov (cert 178) (cert 179)))))

set_option maxHeartbeats 0 in
private abbrev span180 : Covered 180 192 :=
  (joinCov
    (joinCov (joinCov (cert 180) (joinCov (cert 181) (cert 182))) (joinCov (cert 183) (joinCov (cert 184) (cert 185))))
    (joinCov (joinCov (cert 186) (joinCov (cert 187) (cert 188))) (joinCov (cert 189) (joinCov (cert 190) (cert 191)))))

set_option maxHeartbeats 0 in
private abbrev span192 : Covered 192 204 :=
  (joinCov
    (joinCov (joinCov (cert 192) (joinCov (cert 193) (cert 194))) (joinCov (cert 195) (joinCov (cert 196) (cert 197))))
    (joinCov (joinCov (cert 198) (joinCov (cert 199) (cert 200))) (joinCov (cert 201) (joinCov (cert 202) (cert 203)))))

set_option maxHeartbeats 0 in
private abbrev span204 : Covered 204 216 :=
  (joinCov
    (joinCov (joinCov (cert 204) (joinCov (cert 205) (cert 206))) (joinCov (cert 207) (joinCov (cert 208) (cert 209))))
    (joinCov (joinCov (cert 210) (joinCov (cert 211) (cert 212))) (joinCov (cert 213) (joinCov (cert 214) (cert 215)))))

set_option maxHeartbeats 0 in
private abbrev span216 : Covered 216 228 :=
  (joinCov
    (joinCov (joinCov (cert 216) (joinCov (cert 217) (cert 218))) (joinCov (cert 219) (joinCov (cert 220) (cert 221))))
    (joinCov (joinCov (cert 222) (joinCov (cert 223) (cert 224))) (joinCov (cert 225) (joinCov (cert 226) (cert 227)))))

set_option maxHeartbeats 0 in
private abbrev span228 : Covered 228 240 :=
  (joinCov
    (joinCov (joinCov (cert 228) (joinCov (cert 229) (cert 230))) (joinCov (cert 231) (joinCov (cert 232) (cert 233))))
    (joinCov (joinCov (cert 234) (joinCov (cert 235) (cert 236))) (joinCov (cert 237) (joinCov (cert 238) (cert 239)))))

set_option maxHeartbeats 0 in
private abbrev span240 : Covered 240 252 :=
  (joinCov
    (joinCov (joinCov (cert 240) (joinCov (cert 241) (cert 242))) (joinCov (cert 243) (joinCov (cert 244) (cert 245))))
    (joinCov (joinCov (cert 246) (joinCov (cert 247) (cert 248))) (joinCov (cert 249) (joinCov (cert 250) (cert 251)))))

set_option maxHeartbeats 0 in
private abbrev span252 : Covered 252 264 :=
  (joinCov
    (joinCov (joinCov (cert 252) (joinCov (cert 253) (cert 254))) (joinCov (cert 255) (joinCov (cert 256) (cert 257))))
    (joinCov (joinCov (cert 258) (joinCov (cert 259) (cert 260))) (joinCov (cert 261) (joinCov (cert 262) (cert 263)))))

set_option maxHeartbeats 0 in
private abbrev span264 : Covered 264 276 :=
  (joinCov
    (joinCov (joinCov (cert 264) (joinCov (cert 265) (cert 266))) (joinCov (cert 267) (joinCov (cert 268) (cert 269))))
    (joinCov (joinCov (cert 270) (joinCov (cert 271) (cert 272))) (joinCov (cert 273) (joinCov (cert 274) (cert 275)))))

set_option maxHeartbeats 0 in
private abbrev span276 : Covered 276 288 :=
  (joinCov
    (joinCov (joinCov (cert 276) (joinCov (cert 277) (cert 278))) (joinCov (cert 279) (joinCov (cert 280) (cert 281))))
    (joinCov (joinCov (cert 282) (joinCov (cert 283) (cert 284))) (joinCov (cert 285) (joinCov (cert 286) (cert 287)))))

set_option maxHeartbeats 0 in
private abbrev span288 : Covered 288 300 :=
  (joinCov
    (joinCov (joinCov (cert 288) (joinCov (cert 289) (cert 290))) (joinCov (cert 291) (joinCov (cert 292) (cert 293))))
    (joinCov (joinCov (cert 294) (joinCov (cert 295) (cert 296))) (joinCov (cert 297) (joinCov (cert 298) (cert 299)))))

set_option maxHeartbeats 0 in
private abbrev span300 : Covered 300 312 :=
  (joinCov
    (joinCov (joinCov (cert 300) (joinCov (cert 301) (cert 302))) (joinCov (cert 303) (joinCov (cert 304) (cert 305))))
    (joinCov (joinCov (cert 306) (joinCov (cert 307) (cert 308))) (joinCov (cert 309) (joinCov (cert 310) (cert 311)))))

set_option maxHeartbeats 0 in
private abbrev span312 : Covered 312 324 :=
  (joinCov
    (joinCov (joinCov (cert 312) (joinCov (cert 313) (cert 314))) (joinCov (cert 315) (joinCov (cert 316) (cert 317))))
    (joinCov (joinCov (cert 318) (joinCov (cert 319) (cert 320))) (joinCov (cert 321) (joinCov (cert 322) (cert 323)))))

set_option maxHeartbeats 0 in
private abbrev span324 : Covered 324 336 :=
  (joinCov
    (joinCov (joinCov (cert 324) (joinCov (cert 325) (cert 326))) (joinCov (cert 327) (joinCov (cert 328) (cert 329))))
    (joinCov (joinCov (cert 330) (joinCov (cert 331) (cert 332))) (joinCov (cert 333) (joinCov (cert 334) (cert 335)))))

set_option maxHeartbeats 0 in
private abbrev span336 : Covered 336 348 :=
  (joinCov
    (joinCov (joinCov (cert 336) (joinCov (cert 337) (cert 338))) (joinCov (cert 339) (joinCov (cert 340) (cert 341))))
    (joinCov (joinCov (cert 342) (joinCov (cert 343) (cert 344))) (joinCov (cert 345) (joinCov (cert 346) (cert 347)))))

set_option maxHeartbeats 0 in
private abbrev span348 : Covered 348 360 :=
  (joinCov
    (joinCov (joinCov (cert 348) (joinCov (cert 349) (cert 350))) (joinCov (cert 351) (joinCov (cert 352) (cert 353))))
    (joinCov (joinCov (cert 354) (joinCov (cert 355) (cert 356))) (joinCov (cert 357) (joinCov (cert 358) (cert 359)))))

set_option maxHeartbeats 0 in
private abbrev span360 : Covered 360 372 :=
  (joinCov
    (joinCov (joinCov (cert 360) (joinCov (cert 361) (cert 362))) (joinCov (cert 363) (joinCov (cert 364) (cert 365))))
    (joinCov (joinCov (cert 366) (joinCov (cert 367) (cert 368))) (joinCov (cert 369) (joinCov (cert 370) (cert 371)))))

set_option maxHeartbeats 0 in
private abbrev span372 : Covered 372 384 :=
  (joinCov
    (joinCov (joinCov (cert 372) (joinCov (cert 373) (cert 374))) (joinCov (cert 375) (joinCov (cert 376) (cert 377))))
    (joinCov (joinCov (cert 378) (joinCov (cert 379) (cert 380))) (joinCov (cert 381) (joinCov (cert 382) (cert 383)))))

set_option maxHeartbeats 0 in
private abbrev span384 : Covered 384 396 :=
  (joinCov
    (joinCov (joinCov (cert 384) (joinCov (cert 385) (cert 386))) (joinCov (cert 387) (joinCov (cert 388) (cert 389))))
    (joinCov (joinCov (cert 390) (joinCov (cert 391) (cert 392))) (joinCov (cert 393) (joinCov (cert 394) (cert 395)))))

set_option maxHeartbeats 0 in
private abbrev span396 : Covered 396 408 :=
  (joinCov
    (joinCov (joinCov (cert 396) (joinCov (cert 397) (cert 398))) (joinCov (cert 399) (joinCov (cert 400) (cert 401))))
    (joinCov (joinCov (cert 402) (joinCov (cert 403) (cert 404))) (joinCov (cert 405) (joinCov (cert 406) (cert 407)))))

set_option maxHeartbeats 0 in
private abbrev span408 : Covered 408 420 :=
  (joinCov
    (joinCov (joinCov (cert 408) (joinCov (cert 409) (cert 410))) (joinCov (cert 411) (joinCov (cert 412) (cert 413))))
    (joinCov (joinCov (cert 414) (joinCov (cert 415) (cert 416))) (joinCov (cert 417) (joinCov (cert 418) (cert 419)))))

set_option maxHeartbeats 0 in
private abbrev span420 : Covered 420 432 :=
  (joinCov
    (joinCov (joinCov (cert 420) (joinCov (cert 421) (cert 422))) (joinCov (cert 423) (joinCov (cert 424) (cert 425))))
    (joinCov (joinCov (cert 426) (joinCov (cert 427) (cert 428))) (joinCov (cert 429) (joinCov (cert 430) (cert 431)))))

set_option maxHeartbeats 0 in
private abbrev span432 : Covered 432 444 :=
  (joinCov
    (joinCov (joinCov (cert 432) (joinCov (cert 433) (cert 434))) (joinCov (cert 435) (joinCov (cert 436) (cert 437))))
    (joinCov (joinCov (cert 438) (joinCov (cert 439) (cert 440))) (joinCov (cert 441) (joinCov (cert 442) (cert 443)))))

set_option maxHeartbeats 0 in
private abbrev span444 : Covered 444 456 :=
  (joinCov
    (joinCov (joinCov (cert 444) (joinCov (cert 445) (cert 446))) (joinCov (cert 447) (joinCov (cert 448) (cert 449))))
    (joinCov (joinCov (cert 450) (joinCov (cert 451) (cert 452))) (joinCov (cert 453) (joinCov (cert 454) (cert 455)))))

set_option maxHeartbeats 0 in
private abbrev span456 : Covered 456 468 :=
  (joinCov
    (joinCov (joinCov (cert 456) (joinCov (cert 457) (cert 458))) (joinCov (cert 459) (joinCov (cert 460) (cert 461))))
    (joinCov (joinCov (cert 462) (joinCov (cert 463) (cert 464))) (joinCov (cert 465) (joinCov (cert 466) (cert 467)))))

set_option maxHeartbeats 0 in
private abbrev span468 : Covered 468 480 :=
  (joinCov
    (joinCov (joinCov (cert 468) (joinCov (cert 469) (cert 470))) (joinCov (cert 471) (joinCov (cert 472) (cert 473))))
    (joinCov (joinCov (cert 474) (joinCov (cert 475) (cert 476))) (joinCov (cert 477) (joinCov (cert 478) (cert 479)))))

set_option maxHeartbeats 0 in
private abbrev span480 : Covered 480 492 :=
  (joinCov
    (joinCov (joinCov (cert 480) (joinCov (cert 481) (cert 482))) (joinCov (cert 483) (joinCov (cert 484) (cert 485))))
    (joinCov (joinCov (cert 486) (joinCov (cert 487) (cert 488))) (joinCov (cert 489) (joinCov (cert 490) (cert 491)))))

set_option maxHeartbeats 0 in
private abbrev span492 : Covered 492 504 :=
  (joinCov
    (joinCov (joinCov (cert 492) (joinCov (cert 493) (cert 494))) (joinCov (cert 495) (joinCov (cert 496) (cert 497))))
    (joinCov (joinCov (cert 498) (joinCov (cert 499) (cert 500))) (joinCov (cert 501) (joinCov (cert 502) (cert 503)))))

set_option maxHeartbeats 0 in
private abbrev span504 : Covered 504 516 :=
  (joinCov
    (joinCov (joinCov (cert 504) (joinCov (cert 505) (cert 506))) (joinCov (cert 507) (joinCov (cert 508) (cert 509))))
    (joinCov (joinCov (cert 510) (joinCov (cert 511) (cert 512))) (joinCov (cert 513) (joinCov (cert 514) (cert 515)))))

set_option maxHeartbeats 0 in
private abbrev span516 : Covered 516 528 :=
  (joinCov
    (joinCov (joinCov (cert 516) (joinCov (cert 517) (cert 518))) (joinCov (cert 519) (joinCov (cert 520) (cert 521))))
    (joinCov (joinCov (cert 522) (joinCov (cert 523) (cert 524))) (joinCov (cert 525) (joinCov (cert 526) (cert 527)))))

set_option maxHeartbeats 0 in
private abbrev span528 : Covered 528 540 :=
  (joinCov
    (joinCov (joinCov (cert 528) (joinCov (cert 529) (cert 530))) (joinCov (cert 531) (joinCov (cert 532) (cert 533))))
    (joinCov (joinCov (cert 534) (joinCov (cert 535) (cert 536))) (joinCov (cert 537) (joinCov (cert 538) (cert 539)))))

set_option maxHeartbeats 0 in
private abbrev span540 : Covered 540 552 :=
  (joinCov
    (joinCov (joinCov (cert 540) (joinCov (cert 541) (cert 542))) (joinCov (cert 543) (joinCov (cert 544) (cert 545))))
    (joinCov (joinCov (cert 546) (joinCov (cert 547) (cert 548))) (joinCov (cert 549) (joinCov (cert 550) (cert 551)))))

set_option maxHeartbeats 0 in
private abbrev span552 : Covered 552 564 :=
  (joinCov
    (joinCov (joinCov (cert 552) (joinCov (cert 553) (cert 554))) (joinCov (cert 555) (joinCov (cert 556) (cert 557))))
    (joinCov (joinCov (cert 558) (joinCov (cert 559) (cert 560))) (joinCov (cert 561) (joinCov (cert 562) (cert 563)))))

set_option maxHeartbeats 0 in
private abbrev span564 : Covered 564 576 :=
  (joinCov
    (joinCov (joinCov (cert 564) (joinCov (cert 565) (cert 566))) (joinCov (cert 567) (joinCov (cert 568) (cert 569))))
    (joinCov (joinCov (cert 570) (joinCov (cert 571) (cert 572))) (joinCov (cert 573) (joinCov (cert 574) (cert 575)))))

set_option maxHeartbeats 0 in
private abbrev span576 : Covered 576 588 :=
  (joinCov
    (joinCov (joinCov (cert 576) (joinCov (cert 577) (cert 578))) (joinCov (cert 579) (joinCov (cert 580) (cert 581))))
    (joinCov (joinCov (cert 582) (joinCov (cert 583) (cert 584))) (joinCov (cert 585) (joinCov (cert 586) (cert 587)))))

set_option maxHeartbeats 0 in
private abbrev span588 : Covered 588 600 :=
  (joinCov
    (joinCov (joinCov (cert 588) (joinCov (cert 589) (cert 590))) (joinCov (cert 591) (joinCov (cert 592) (cert 593))))
    (joinCov (joinCov (cert 594) (joinCov (cert 595) (cert 596))) (joinCov (cert 597) (joinCov (cert 598) (cert 599)))))

private abbrev covered000to600 : Covered 0 600 :=
  (joinCov (joinCov (joinCov (joinCov (joinCov span0 (joinCov span12 span24)) (joinCov span36 (joinCov span48 span60))) (joinCov (joinCov span72 (joinCov span84 span96)) (joinCov span108 (joinCov span120 span132)))) (joinCov (joinCov (joinCov span144 (joinCov span156 span168)) (joinCov span180 (joinCov span192 span204))) (joinCov (joinCov span216 (joinCov span228 span240)) (joinCov (joinCov span252 span264) (joinCov span276 span288))))) (joinCov (joinCov (joinCov (joinCov span300 (joinCov span312 span324)) (joinCov span336 (joinCov span348 span360))) (joinCov (joinCov span372 (joinCov span384 span396)) (joinCov span408 (joinCov span420 span432)))) (joinCov (joinCov (joinCov span444 (joinCov span456 span468)) (joinCov span480 (joinCov span492 span504))) (joinCov (joinCov span516 (joinCov span528 span540)) (joinCov (joinCov span552 span564) (joinCov span576 span588))))))

end MockFinite

namespace MockRatioBounds

open Finset

private abbrev geometric_partial_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (a : ℕ) :
    (∑ j ∈ Finset.range a, c^j) ≤ 1/(1-c) := by
 aesop (add norm -1000 (by
  have he (k : ℕ) : (∑ j ∈ Finset.range k, c^j) * (1-c) = 1-c^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  apply (le_div_iff₀ (sub_pos.mpr hc1)).mpr
  rw [he]
  exact sub_le_self _ (pow_nonneg hc0 _)))

abbrev partial_sum_geometric {R : ℕ → ℝ} {c : ℝ} {a : ℕ}
    (hR : 0 ≤ R 0) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ j, j+1 < a → R (j+1) ≤ c * R j) :
    (∑ j ∈ Finset.range a, R j) ≤ R 0/(1-c) := by
 aesop (add norm -1000 (by
  have hterm (j : ℕ) (hj : j < a) : R j ≤ R 0 * c^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        R (j+1) ≤ c * R j := hstep j hj
        _ ≤ c * (R 0 * c^j) := mul_le_mul_of_nonneg_left (ih (by omega)) hc0
        _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ ∑ j ∈ Finset.range a, R 0 * c^j :=
      Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.mp hj)
    _ = R 0 * ∑ j ∈ Finset.range a, c^j := (Finset.mul_sum ..).symm
    _ ≤ R 0 * (1/(1-c)) := mul_le_mul_of_nonneg_left (geometric_partial_le hc0 hc1 a) hR
    _ = _ := by ring))

abbrev value_le_max_endpoints {R : ℕ → ℝ} {a b j : ℕ}
    (hR : ∀ i < b, 0 < R i)
    (hmono : ∀ i k, a ≤ i → i ≤ k → k < b → R (i+1)/R i ≤ R (k+1)/R k)
    (haj : a ≤ j) (hjb : j ≤ b) : R j ≤ max (R a) (R b) := by
 aesop (add norm -1000 (by
  by_cases hjb' : j = b
  · subst j
    exact le_max_right _ _
  have hjlt : j < b := by omega
  by_cases hj : R (j+1)/R j ≤ 1
  · have hstep (i : ℕ) (hi : a ≤ i) (hij : i < j) : R (i+1) ≤ R i := by
      have h := (hmono i j hi hij.le hjlt).trans hj
      simpa only [one_mul] using (div_le_iff₀ (hR i (hij.trans hjlt))).mp h
    have hle (k : ℕ) (hak : a ≤ k) : k ≤ j → R k ≤ R a := by
      induction k, hak using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hai ih =>
        intro hkj
        exact (hstep i hai (by omega)).trans (ih (by omega))
    exact (hle j haj le_rfl).trans (le_max_left _ _)
  · have hstep (i : ℕ) (hji : j ≤ i) (hi : i < b) : R i ≤ R (i+1) := by
      have h := (le_of_lt (lt_of_not_ge hj)).trans (hmono j i haj hji hi)
      simpa only [one_mul] using (le_div_iff₀ (hR i hi)).mp h
    have hle (k : ℕ) (hjk : j ≤ k) : k ≤ b → R j ≤ R k := by
      induction k, hjk using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hji ih =>
        intro hkb
        exact (ih (by omega)).trans (hstep i hji (by omega))
    exact (hle b hjb le_rfl).trans (le_max_right _ _)))

abbrev three_interval_sum_bound (R : ℕ → ℝ) (a b c : ℕ) {u v : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hu₀ : 0 ≤ u) (hu₁ : u < 1) (hv₀ : 0 ≤ v) (hv₁ : v < 1)
    (hR : ∀ i < a+b+c, 0 < R i)
    (hfront : ∀ j, j+1 < a → R (j+1) ≤ u * R j)
    (hback : ∀ j, a+b ≤ j → j+1 < a+b+c → R j ≤ v * R (j+1))
    (hmono : ∀ i k, a-1 ≤ i → i ≤ k → k < a+b → R (i+1)/R i ≤ R (k+1)/R k) :
    (∑ j ∈ Finset.range (a+b+c), R j) ≤ R 0/(1-u) +
      (b : ℝ) * max (R (a-1)) (R (a+b)) + R (a+b+c-1)/(1-v) := by
 aesop (add norm -1000 (by
  have hfirst := partial_sum_geometric (hR 0 (by omega)).le hu₀ hu₁ hfront
  have hmiddle : (∑ j ∈ Finset.range b, R (a+j)) ≤
      (b : ℝ)*max (R (a-1)) (R (a+b)) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range b, max (R (a-1)) (R (a+b)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact value_le_max_endpoints (fun i hi => hR i (by omega)) hmono (by omega) (by omega)
      _ = _ := by simp
  have hlast : (∑ j ∈ Finset.range c, R (a+b+j)) ≤ R (a+b+c-1)/(1-v) := by
    rw [← Finset.sum_range_reflect (fun j => R (a+b+j))]
    have hinit : 0 ≤ R (a+b+(c-1-0)) := (hR _ (by omega)).le
    have hs (j : ℕ) (hj : j+1 < c) :
        R (a+b+(c-1-(j+1))) ≤ v * R (a+b+(c-1-j)) := by
      have hp := hback (a+b+(c-1-(j+1))) (by omega) (by omega)
      rwa [show a+b+(c-1-(j+1))+1 = a+b+(c-1-j) by omega] at hp
    simpa only [Nat.sub_zero, show a+b+(c-1) = a+b+c-1 by omega] using
      partial_sum_geometric (R := fun j => R (a+b+(c-1-j))) (a := c) hinit hv₀ hv₁ hs
  rw [Finset.sum_range_add R (a+b) c, Finset.sum_range_add R a b]
  exact add_le_add (add_le_add hfirst hmiddle) hlast))

abbrev sum_ne_zero_of_first_term (f : ℕ → ℂ) (m : ℕ)
    (h : (∑ j ∈ Finset.range m, ‖f (j+1)‖) < ‖f 0‖) :
    (∑ j ∈ Finset.range (m+1), f j) ≠ 0 := by
 aesop (add norm -1000 (by
  rw [Finset.sum_range_succ']
  have htail : ‖∑ j ∈ Finset.range m, f (j+1)‖ < ‖f 0‖ :=
    (norm_sum_le _ _).trans_lt h
  intro hz
  have he : f 0 = -(∑ j ∈ Finset.range m, f (j+1)) := by
    linear_combination hz
  rw [he, norm_neg] at htail
  exact (lt_irrefl _) htail))

end MockRatioBounds

namespace MockSixth

noncomputable def reverseRatio (x y : ℝ) : ℝ := Real.sin (y-x/2) / Real.sin (2*y)

private abbrev cos_pos {y : ℝ} (hy : 0 < y) (hu : y < Real.pi/2) : 0 < Real.cos y :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu⟩

private abbrev ratio_as_cos (x : ℝ) {y : ℝ} (hy : 0 < y) (hu : y < Real.pi/2) :
    reverseRatio x y = (Real.cos (x/2)-(Real.cos y/Real.sin y)*Real.sin (x/2))/(2*Real.cos y) := by
 aesop (add norm -1000 (by
  have hs : Real.sin y ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy (by linarith [Real.pi_pos])).ne'
  have hc := (cos_pos hy hu).ne'
  rw [reverseRatio, Real.sin_sub, Real.sin_two_mul y]
  field_simp [hs, hc] <;> ring))

abbrev ratio_monotone {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z < Real.pi/2) : reverseRatio x y ≤ reverseRatio x z := by
 aesop (add norm -1000 (by
  have hy0 : 0 < y := hx.trans_le hxy
  have hz0 : 0 < z := hy0.trans_le hyz
  have hy := hyz.trans_lt hz
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hz.le hyz
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hy0.le (by linarith [Real.pi_pos]) hyz
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hsz : 0 < Real.sin z := hsy.trans_le hsin
  have hcy := cos_pos hy0 hy
  have hcz := cos_pos hz0 hz
  have hsx : 0 < Real.sin (x/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have hcot : Real.cos z/Real.sin z ≤ Real.cos y/Real.sin y := calc
    _ ≤ Real.cos y/Real.sin z := div_le_div_of_nonneg_right hcos hsz.le
    _ ≤ _ := div_le_div_of_nonneg_left hcy.le hsy hsin
  have hyNum : 0 ≤ Real.cos (x/2)-(Real.cos y/Real.sin y)*Real.sin (x/2) := by
    have hp : 0 ≤ Real.sin (y-x/2) := (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [Real.pi_pos])).le
    rw [Real.sin_sub] at hp
    apply (sub_nonneg.mpr ?_)
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hsy).mpr
    linarith
  rw [ratio_as_cos x hy0 hy, ratio_as_cos x hz0 hz]
  calc
    _ ≤ (Real.cos (x/2)-(Real.cos y/Real.sin y)*Real.sin (x/2))/(2*Real.cos z) :=
      div_le_div_of_nonneg_left hyNum (by positivity) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hcot hsx.le) _) (by positivity)))

abbrev ratio_early {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi/6) :
    reverseRatio x y ≤ 3/5 := by
 aesop (add norm -1000 (by
  have hy0 : 0 < y := hx.trans_le hxy
  have hy1 : y < Real.pi/2 := by linarith [Real.pi_pos]
  have hcy := cos_pos hy0 hy1
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hsx : 0 ≤ Real.sin (x/2) := (Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.pi_pos])).le
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hy0.le (by linarith [Real.pi_pos]) hy
  rw [Real.cos_pi_div_six] at hcos
  have hsqrt : (5:ℝ)/3 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  rw [ratio_as_cos x hy0 hy1]
  apply (div_le_iff₀ (by positivity : 0 < 2*Real.cos y)).mpr
  have hnonneg : 0 ≤ (Real.cos y/Real.sin y)*Real.sin (x/2) :=
    mul_nonneg (div_nonneg hcy.le hsy.le) hsx
  linarith [Real.cos_le_one (x/2)]))

private abbrev cos_two_pi_over_five_le : Real.cos (2*Real.pi/5) ≤ (1:ℝ)/3 := by
 aesop (add norm -1000 (by
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hbounds : Real.sqrt 5 ≤ (7:ℝ)/3 := by
    nlinarith [Real.sqrt_nonneg (5:ℝ)]
  rw [show 2*Real.pi/5 = 2*(Real.pi/5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith))

abbrev ratio_late {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1/50)
    (hy : 2*Real.pi/5 ≤ y) (hy' : y < Real.pi/2) : 7/5 ≤ reverseRatio x y := by
 aesop (add norm -1000 (by
  have hy0 : 0 < y := by linarith [Real.pi_pos]
  have hcy := cos_pos hy0 hy'
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hsx : 0 ≤ Real.sin (x/2) := (Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.two_le_pi])).le
  have hcos₁ := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos] : y ≤ Real.pi) (show Real.pi/4 ≤ y by linarith [Real.pi_pos])
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy'.le
    (show Real.pi/4 ≤ y by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_four] at hcos₁
  rw [Real.sin_pi_div_four] at hsin
  have hcot : Real.cos y/Real.sin y ≤ 1 := (div_le_iff₀ hsy).mpr (by linarith)
  have hbound : Real.cos y ≤ (1:ℝ)/3 :=
    (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hy).trans cos_two_pi_over_five_le
  have hprod := mul_le_mul_of_nonneg_right hcot hsx
  have hsmall := Real.one_sub_sq_div_two_le_cos (x := x/2)
  have hsq : (x/2)^2 ≤ (1/100 : ℝ)^2 := by nlinarith
  have hsinSmall : Real.sin (x/2) ≤ x/2 := Real.sin_le (by positivity)
  rw [ratio_as_cos x hy0 hy']
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.cos y)).mpr
  linarith))

abbrev ratio_first {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/50) : reverseRatio x x ≤ 100/361 := by
 aesop (add norm -1000 (by
  have hπ := Real.two_le_pi
  have hcos : (19:ℝ)/20 ≤ Real.cos x := by
    have hsq : x^2 ≤ (1/50 : ℝ)^2 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hhalf : (19:ℝ)/20 ≤ Real.cos (x/2) := by
    have hsq : (x/2)^2 ≤ (1/100 : ℝ)^2 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := x/2)]
  have hsin : 0 < Real.sin (x/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hdouble : Real.sin x = 2*Real.sin (x/2)*Real.cos (x/2) := by
    conv_lhs => rw [show x = 2*(x/2) by ring, Real.sin_two_mul]
  have he : reverseRatio x x = 1/(4*Real.cos (x/2)*Real.cos x) := by
    rw [reverseRatio, show x-x/2=x/2 by ring, Real.sin_two_mul x, hdouble]
    field_simp [hsin.ne', show Real.cos x ≠ 0 by linarith, show Real.cos (x/2) ≠ 0 by linarith]
    ring
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < 4*Real.cos (x/2)*Real.cos x)).mpr
  nlinarith [mul_le_mul hhalf hcos (by norm_num : 0 ≤ (19:ℝ)/20) (by linarith : 0 ≤ Real.cos (x/2))]))

end MockSixth

namespace MockSixth

private abbrev affine_geometric_bound {u C : ℝ} {start k : ℕ}
    (hu : 0 ≤ u) (hu' : u ≤ 2/3) (hk : start ≤ k) (hs : 1 ≤ start)
    (hbase : ((start : ℝ)+1)*u^start ≤ C) : ((k : ℝ)+1)*u^k ≤ C := by
 aesop (add norm -1000 (by
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ k hsk ih =>
    have hk₁ : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (hs.trans hsk)
    have hu₁ : ((k : ℝ)+1+1)*u ≤ (k : ℝ)+1 := by
      calc
        _ ≤ ((k : ℝ)+1+1)*(2/3) := mul_le_mul_of_nonneg_left hu' (by positivity)
        _ ≤ _ := by linarith
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ = (((k : ℝ)+1+1)*u)*u^k := by ring
      _ ≤ ((k : ℝ)+1)*u^k := mul_le_mul_of_nonneg_right hu₁ (pow_nonneg hu _)
      _ ≤ C := ih))

private abbrev small_first_block {n : ℕ} (hn : 257 ≤ n) :
    (n : ℝ)*(3/5)^(n/6) ≤ 1/100 := by
 aesop (add norm -1000 (by
  let k := n/6
  have hk : 42 ≤ k := by omega
  have hc : (n : ℝ) ≤ 6*((k : ℝ)+1) := by
    exact_mod_cast (show n ≤ 6*(k+1) by omega)
  have hb := affine_geometric_bound (u := 3/5) (C := 1/600)
    (by norm_num) (by norm_num) hk (by decide) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg (by norm_num : (0:ℝ) ≤ 3/5) k)
  linarith))

private abbrev small_last_block {n : ℕ} (hn : 257 ≤ n) :
    Real.sqrt (n : ℝ)*(5/7)^(n/10) ≤ 1/100 := by
 aesop (add norm -1000 (by
  let k := n/10
  have hk : 25 ≤ k := by omega
  have hc : (n : ℝ) ≤ 10*((k : ℝ)+1) := by
    exact_mod_cast (show n ≤ 10*(k+1) by omega)
  have hb := affine_geometric_bound (u := 25/49) (C := 1/100000)
    (by norm_num) (by norm_num) hk (by decide) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg (by norm_num : (0:ℝ) ≤ 25/49) k)
  have hsq : (Real.sqrt (n : ℝ)*(5/7)^k)^2 = (n : ℝ)*(25/49)^k := by
    rw [mul_pow, Real.sq_sqrt (by positivity), pow_right_comm _ k 2]
    norm_num
  change Real.sqrt (n : ℝ)*(5/7)^k ≤ 1/100
  nlinarith))

private abbrev power_decreases {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    {j k : ℕ} (hjk : j ≤ k) : v^k ≤ v^j := by
 aesop (add norm -1000 (by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hv₀ _) hv₁).trans ih))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 500000 in
abbrev normalized_sixth_sum_bound {m n : ℕ} {R : ℕ → ℝ} (hnm : n = 2*m+1) (hn : 257 ≤ n)
    (hR : ∀ j ≤ m, 0 < R j) (hzero : R 0 = 1) (hend : R m = 1/Real.sqrt (n : ℝ))
    (hstep : ∀ j, 1 ≤ j → j ≤ m → R j / R (j-1) =
      reverseRatio (Real.pi/(n : ℝ)) ((j : ℝ)*(Real.pi/(n : ℝ)))) :
    (∑ j ∈ Finset.range m, R (j+1)) < 1 := by
 aesop (add norm -1000 (by
  let x := Real.pi/(n : ℝ)
  let a := n/6
  let d := (2*n+4)/5-1
  let b := d-1-a
  let c := m-d+1
  have hnc : (257:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : 0 < x := div_pos Real.pi_pos hn0
  have hx1 : x ≤ 1/50 := (div_le_iff₀ hn0).mpr (by linarith [Real.pi_le_four])
  have hxn : x*(n : ℝ) = Real.pi := div_mul_cancel₀ _ hn0.ne'
  have ha : 0 < a := by omega
  have hd : d ≤ m := by omega
  have hab : a+b+1 = d := by omega
  have hlen : a+b+c = m := by omega
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have harg (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) : x ≤ (j : ℝ)*x ∧ (j : ℝ)*x < Real.pi/2 := by
    have hl : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hu : 2*(j : ℝ) < n := by exact_mod_cast (show 2*j < n by omega)
    exact ⟨le_mul_of_one_le_left hx.le hl, by nlinarith only [hxn, mul_lt_mul_of_pos_right hu hx]⟩
  have hearly (j : ℕ) (hj : j < a) : R (j+1) ≤ (3/5)*R j := by
    have hxm := harg (j+1) (by omega) (by omega)
    have hjc : 6*((j+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 6*(j+1) ≤ n by omega)
    have hbound : ((j+1 : ℕ) : ℝ)*x ≤ Real.pi/6 := by
      nlinarith only [hxn, mul_le_mul_of_nonneg_right hjc hx.le]
    have hr := ratio_early hx hxm.1 hbound
    have hr' := hstep (j+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hr'
    exact (div_le_iff₀ (hR j (by omega))).mp (hr'.trans_le hr)
  have hlate (j : ℕ) (hj : d ≤ j) (hjm : j < m) : R j ≤ (5/7)*R (j+1) := by
    have hxm := harg (j+1) (by omega) (by omega)
    have hjc : 2*(n : ℝ) ≤ 5*((j+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2*n ≤ 5*(j+1) by omega)
    have hbound : 2*Real.pi/5 ≤ ((j+1 : ℕ) : ℝ)*x := by
      nlinarith only [hxn, mul_le_mul_of_nonneg_right hjc hx.le]
    have hr := ratio_late hx hx1 hbound hxm.2
    have hr' := hstep (j+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hr'
    have h := (le_div_iff₀ (hR j hjm.le)).mp (hr.trans_eq hr'.symm)
    linarith
  have hfirst : R 1 ≤ 100/361 := by
    have hr := hstep 1 (by omega) (by omega)
    simp only [Nat.cast_one, one_mul, Nat.sub_self, hzero, div_one] at hr
    exact hr.trans_le (ratio_first hx hx1)
  have haSmall (j : ℕ) (hj : j ≤ a) : R j ≤ (3/5 : ℝ)^j := by
    induction j with
    | zero => simp [hzero]
    | succ j ih =>
      calc
        _ ≤ (3/5)*R j := hearly j (by omega)
        _ ≤ (3/5)*((3/5 : ℝ)^j) := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hcSmall (j : ℕ) (hj : j ≤ m-d) : R (m-j) ≤ R m * (5/7 : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (5/7)*R (m-j) := by
          have h := hlate (m-(j+1)) (by omega) (by omega)
          rwa [show m-(j+1)+1 = m-j by omega] at h
        _ ≤ (5/7)*(R m * (5/7 : ℝ)^j) := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hmidA : (n : ℝ)*R a ≤ 1/100 :=
    (mul_le_mul_of_nonneg_left (haSmall a le_rfl) hn0.le).trans (small_first_block hn)
  have hmidD : (n : ℝ)*R d ≤ 1/100 := by
    have hterm := hcSmall (m-d) le_rfl
    rw [show m-(m-d) = d by omega] at hterm
    have hpow := power_decreases (by norm_num : (0:ℝ) ≤ 5/7)
      (by norm_num) (show n/10 ≤ m-d by omega)
    have hm' := hterm.trans (mul_le_mul_of_nonneg_left hpow (hR m le_rfl).le)
    have he : (n : ℝ)*R m = Real.sqrt (n : ℝ) := by
      rw [hend]
      field_simp [hroot.ne']
      exact (Real.sq_sqrt hn0.le).symm
    calc
      _ ≤ (n : ℝ)*(R m * (5/7 : ℝ)^(n/10)) := mul_le_mul_of_nonneg_left hm' hn0.le
      _ = Real.sqrt (n : ℝ)*(5/7 : ℝ)^(n/10) := by rw [← mul_assoc, he]
      _ ≤ _ := small_last_block hn
  have hmid : (b : ℝ)*max (R a) (R d) ≤ 1/100 := by
    have hb : (b : ℝ) ≤ n := by exact_mod_cast (show b ≤ n by omega)
    refine (mul_le_mul_of_nonneg_right hb ((hR a (by omega)).le.trans (le_max_left _ _))).trans ?_
    by_cases h : R a ≤ R d
    · simpa only [max_eq_right h] using hmidD
    · simpa only [max_eq_left (le_of_not_ge h)] using hmidA
  have hlast : R m ≤ 1/16 := by
    rw [hend]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith only [Real.sq_sqrt hn0.le, hnc, hroot]
  have hmono (i k : ℕ) (hik : i ≤ k) (hkb : k < a+b) :
      R (i+1+1)/R (i+1) ≤ R (k+1+1)/R (k+1) := by
    have hi := hstep (i+1+1) (by omega) (by omega)
    have hk := hstep (k+1+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hi hk
    rw [hi, hk]
    apply ratio_monotone hx (harg (i+1+1) (by omega) (by omega)).1
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1+1 ≤ k+1+1 by omega)) hx.le
    · exact (harg (k+1+1) (by omega) (by omega)).2
  have hsum := MockRatioBounds.three_interval_sum_bound (fun j => R (j+1)) a b c
    (u := 3/5) (v := 5/7) ha (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => hR _ (by omega)) (fun j hj => hearly _ (by omega))
    (fun j hj hj' => hlate _ (by omega) (by omega)) (fun i k _ hik hkb => hmono i k hik hkb)
  rw [hlen, show a-1+1 = a by omega, hab, show m-1+1 = m by omega] at hsum
  simp only [Nat.zero_add] at hsum
  calc
    _ ≤ R 1/(1-(3/5 : ℝ)) + (b : ℝ)*max (R a) (R d) + R m/(1-(5/7 : ℝ)) := hsum
    _ ≤ (100/361)/(1-(3/5 : ℝ)) + 1/100 + (1/16)/(1-(5/7 : ℝ)) :=
      add_le_add (add_le_add (div_le_div_of_nonneg_right hfirst (by norm_num)) hmid)
        (div_le_div_of_nonneg_right hlast (by norm_num))
    _ < 1 := by norm_num))

end MockSixth

namespace MockSigma

open Finset Polynomial

private def minusProduct {R : Type*} [CommRing R] (q : R) (k : ℕ) : R :=
  ∏ j ∈ Finset.range k, (1 - q^(j+1))

private def plusOdd {R : Type*} [CommRing R] (q : R) (k : ℕ) : R :=
  ∏ j ∈ Finset.range k, (1 + q^(2*j+1))

private abbrev minusProduct_full {R : Type*} [CommRing R] [IsDomain R]
    {q : R} {n : ℕ} (hn : 0 < n) (hq : IsPrimitiveRoot q n) : minusProduct q (n-1) = n := by
 aesop (add norm -1000 (by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa [minusProduct, Nat.succ_eq_add_one] using hq.prod_one_sub_pow_eq_order))

private abbrev plusOdd_full {R : Type*} [CommRing R] [IsDomain R]
    {q : R} {n : ℕ} (hn : Odd n) (hq : IsPrimitiveRoot q n) : plusOdd q n = 2 := by
 aesop (add norm -1000 (by
  classical
  have hcop : Nat.Coprime 2 n := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨m, hm⟩ := hn
    omega
  have hq2 := hq.pow_of_coprime 2 hcop
  letI : NeZero n := ⟨hn.pos.ne'⟩
  have hset : nthRootsFinset n (1 : R) = (Finset.range n).image (fun k => (q^2)^k) := by
    ext z
    rw [Polynomial.mem_nthRootsFinset hn.pos, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨j, hj, hjq⟩ := hq2.eq_pow_of_pow_eq_one hz
      exact ⟨j, Finset.mem_range.mpr hj, hjq⟩
    · rintro ⟨j, _, rfl⟩
      rw [← pow_mul, mul_comm j n, pow_mul, hq2.pow_eq_one, one_pow]
  have hp := hq2.pow_add_pow_eq_prod_add_mul (1 : R) q hn
  have hinj : Set.InjOn (fun k => (q^2)^k) (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    exact hq2.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  rw [hset, Finset.prod_image hinj] at hp
  calc
    plusOdd q n = ∏ i ∈ Finset.range n, (1 + (q^2)^i * q) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_mul, ← pow_succ]
    _ = 2 := by simpa only [hq.pow_eq_one, one_pow, one_add_one_eq_two] using hp.symm))

private abbrev product_prefix_reverse {R : Type*} [CommMonoid R]
    (term : ℕ → R) {n j : ℕ} (hj : j ≤ n) :
    (∏ i ∈ Finset.range (n-j), term i) * (∏ i ∈ Finset.range j, term (n-1-i)) =
      ∏ i ∈ Finset.range n, term i := by
 aesop (add norm -1000 (by
  have hrev : (∏ i ∈ Finset.range j, term (n-1-i)) =
      ∏ i ∈ Finset.range j, term ((n-j)+i) := by
    rw [← Finset.prod_range_reflect (fun i => term ((n-j)+i))]
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    have := Finset.mem_range.mp hi
    omega
  rw [hrev, ← Finset.prod_range_add, Nat.sub_add_cancel hj]))

private abbrev inverse_power_of_order {K : Type*} [Field K]
    {q : K} {n j : ℕ} (hq : q^n = 1) (h0 : q ≠ 0) (hj : j ≤ n) :
    q^(n-j) = (q⁻¹)^j := by
  rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero _ h0), ← pow_add, Nat.sub_add_cancel hj, hq]

private abbrev minusProduct_split {K : Type*} [Field K] {q : K} {n j : ℕ}
    (hn : 0 < n) (hq : IsPrimitiveRoot q n) (hj : j < n) :
    minusProduct q (n-1-j) * minusProduct q⁻¹ j = n := by
 aesop (add norm -1000 (by
  have hq0 := hq.ne_zero hn.ne'
  have hs := product_prefix_reverse (fun i => 1 - q^(i+1)) (n := n-1) (j := j) (by omega)
  have ht : (∏ i ∈ Finset.range j, (1 - q^((n-1)-1-i+1))) = minusProduct q⁻¹ j := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hc : (n-1)-1-i+1 = n-(i+1) := by omega
    rw [hc, inverse_power_of_order hq.pow_eq_one hq0 (by omega)]
  rw [ht] at hs
  change minusProduct q (n-1-j) * minusProduct q⁻¹ j = minusProduct q (n-1) at hs
  rw [hs, minusProduct_full hn hq]))

private abbrev plusOdd_split {K : Type*} [Field K] {q : K} {n j : ℕ}
    (hn : Odd n) (hq : IsPrimitiveRoot q n) (hj : j < n) :
    plusOdd q (n-1-j+1) * plusOdd q⁻¹ j = 2 := by
 aesop (add norm -1000 (by
  have hq0 := hq.ne_zero hn.pos.ne'
  have hdouble : q^(2*n) = 1 := by rw [mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  have hs := product_prefix_reverse (fun i => 1 + q^(2*i+1)) (n := n) (j := j) hj.le
  have ht : (∏ i ∈ Finset.range j, (1 + q^(2*(n-1-i)+1))) = plusOdd q⁻¹ j := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hc : 2*(n-1-i)+1 = 2*n-(2*i+1) := by omega
    rw [hc, inverse_power_of_order hdouble hq0 (by omega)]
  rw [ht] at hs
  have he : n-j = n-1-j+1 := by omega
  rw [he] at hs
  change plusOdd q (n-1-j+1) * plusOdd q⁻¹ j = plusOdd q n at hs
  rw [hs, plusOdd_full hn hq]))

private def linProd (c q : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m, (1+c*q^(j+1))

private abbrev linProd_full_minus {q : ℂ} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) : linProd (-1) q (2*m) = (2*m+1 : ℕ) := by
 aesop (add norm -1000 (by
  simpa [linProd, minusProduct, sub_eq_add_neg] using
    minusProduct_full (by omega) hq))

private abbrev primitive_square {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    IsPrimitiveRoot (q^2) (2*m+1) := by
 aesop (add norm -1000 (by
  apply hq.pow_of_coprime
  rw [Nat.prime_two.coprime_iff_not_dvd]
  omega))

private abbrev linProd_full_plus {q : ℂ} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) : linProd 1 q (2*m) = 1 := by
 aesop (add norm -1000 (by
  have he : linProd (-1) q (2*m) * linProd 1 q (2*m) =
      linProd (-1) (q^2) (2*m) := by
    unfold linProd
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [pow_right_comm q 2 (j+1), pow_two]
    ring
  rw [linProd_full_minus hq, linProd_full_minus (primitive_square hq)] at he
  have hn0 : ((2*m+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_left_cancel₀ hn0 (he.trans (mul_one _).symm)))

private abbrev norm_inverse_factor {c q : ℂ} (hc : c*c = 1) (hcn : ‖c‖ = 1)
    (hqn : ‖q‖ = 1) (k : ℕ) : ‖1+c*(q⁻¹)^k‖ = ‖1+c*q^k‖ := by
 aesop (add norm -1000 (by
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hqn]; norm_num)
  have hinv : (q⁻¹)^k*q^k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0, one_pow]
  have hfactor : 1+c*(q⁻¹)^k = (c*(q⁻¹)^k)*(1+c*q^k) := by
    linear_combination -c^2*hinv - hc
  rw [hfactor, norm_mul, norm_mul c, hcn, norm_pow, norm_inv, hqn, inv_one, one_pow,
    one_mul, one_mul]))

private abbrev linProd_half_sq {c q : ℂ} {m : ℕ}
    (hc : c*c = 1) (hcn : ‖c‖ = 1) (hq : IsPrimitiveRoot q (2*m+1)) :
    ‖linProd c q m‖^2 = ‖linProd c q (2*m)‖ := by
 aesop (add norm -1000 (by
  have hn : 2*m+1 ≠ 0 := by omega
  have hprod := product_prefix_reverse (fun j => 1+c*q^(j+1)) (n := 2*m) (j := m) (by omega)
  rw [show 2*m-m = m by omega] at hprod
  have hrev : (∏ j ∈ Finset.range m, (1+c*q^(2*m-1-j+1))) = linProd c q⁻¹ m := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show 2*m-1-j+1 = (2*m+1)-(j+1) by omega,
      inverse_power_of_order hq.pow_eq_one (hq.ne_zero hn) (by omega)]
  rw [hrev] at hprod
  have hnorm : ‖linProd c q⁻¹ m‖ = ‖linProd c q m‖ := by
    simp only [linProd, norm_prod]
    apply Finset.prod_congr rfl
    intro j _
    exact norm_inverse_factor hc hcn (hq.norm'_eq_one hn) (j+1)
  change linProd c q m * linProd c q⁻¹ m = linProd c q (2*m) at hprod
  calc
    _ = ‖linProd c q m‖ * ‖linProd c q⁻¹ m‖ := by rw [hnorm, pow_two]
    _ = _ := by rw [← norm_mul, hprod]))

abbrev linProd_half_norm_minus {q : ℂ} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) : ‖linProd (-1) q m‖ = Real.sqrt (2*m+1) := by
 aesop (add norm -1000 (by
  have he := linProd_half_sq (by norm_num : (-1 : ℂ)*(-1)=1) (by simp) hq
  rw [linProd_full_minus hq, Complex.norm_natCast, Nat.cast_add, Nat.cast_mul] at he
  norm_num at he
  rw [← he, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]))

abbrev linProd_half_norm_plus {q : ℂ} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) : ‖linProd 1 q m‖ = 1 := by
 aesop (add norm -1000 (by
  have he := linProd_half_sq (one_mul (1 : ℂ)) norm_one hq
  rw [linProd_full_plus hq, norm_one] at he
  nlinarith only [he, norm_nonneg (linProd 1 q m)]))

private abbrev oddFactors_norm_linear {c q : ℂ} {m : ℕ}
    (hc : c*c = 1) (hcn : ‖c‖ = 1) (hq : IsPrimitiveRoot q (2*m+1)) :
    ‖∏ j ∈ Finset.range m, (1+c*q^(2*j+1))‖ = ‖linProd c (q^2) m‖ := by
 aesop (add norm -1000 (by
  have hn : 2*m+1 ≠ 0 := by omega
  simp only [linProd, norm_prod]
  rw [← Finset.prod_range_reflect (fun j => ‖1+c*(q^2)^(j+1)‖)]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [← pow_mul, show 2*j+1 = (2*m+1)-2*(m-1-j+1) by omega,
    inverse_power_of_order hq.pow_eq_one (hq.ne_zero hn) (by omega)]
  exact norm_inverse_factor hc hcn (hq.norm'_eq_one hn) _))

abbrev oddProduct_half_norm_minus {q : ℂ} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) :
    ‖∏ j ∈ Finset.range m, (1-q^(2*j+1))‖ = Real.sqrt (2*m+1) := by
 aesop (add norm -1000 (by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using
    (oddFactors_norm_linear (by norm_num : (-1 : ℂ)*(-1)=1) (by simp) hq).trans
      (linProd_half_norm_minus (primitive_square hq))))

abbrev oddProduct_half_norm_plus {q : ℂ} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) : ‖plusOdd q m‖ = 1 := by
 aesop (add norm -1000 (by
  simpa only [one_mul, plusOdd] using
    (oddFactors_norm_linear (one_mul (1 : ℂ)) norm_one hq).trans
      (linProd_half_norm_plus (primitive_square hq))))

end MockSigma

namespace MockSixth

open Finset
open MockSigma (linProd)

private def oddMinus (q : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m, (1-q^(2*j+1))

private abbrev oddMinus_ne_zero {q : ℂ} {m k : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (hk : k ≤ m) : oddMinus q k ≠ 0 := by
 aesop (add norm -1000 (by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have h := Finset.mem_range.mp hj
  exact sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm))

private abbrev linearPlus_ne_zero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) (k : ℕ) :
    linProd 1 q k ≠ 0 := by
 aesop (add norm -1000 (by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  simp only [one_mul]
  intro hj
  have he : q^(j+1) = -1 := by linear_combination hj
  have hw : (q^(j+1))^(2*m+1) = 1 := by
    rw [← pow_mul, mul_comm (j+1), pow_mul, hq.pow_eq_one, one_pow]
  rw [he, (show Odd (2*m+1) from ⟨m, rfl⟩).neg_one_pow] at hw
  norm_num at hw))

private abbrev reverse_factor_norm_ratio {q : ℂ} {m k : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (hk : k < m) :
    ‖oddMinus q k / linProd 1 q k‖ / ‖oddMinus q (k+1) / linProd 1 q (k+1)‖ =
      ‖1+q^(k+1)‖ / ‖1-q^(2*k+1)‖ := by
 aesop (add norm -1000 (by
  have hp : oddMinus q (k+1) = oddMinus q k*(1-q^(2*k+1)) := by
    simp only [oddMinus, Finset.prod_range_succ]
  have hd : linProd 1 q (k+1) = linProd 1 q k*(1+q^(k+1)) := by
    simp only [linProd, Finset.prod_range_succ, one_mul]
  have hnum := norm_ne_zero_iff.mpr (oddMinus_ne_zero hq hk.le)
  have hden := norm_ne_zero_iff.mpr (linearPlus_ne_zero hq k)
  have hnumStep : ‖1-q^(2*k+1)‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm)
  have hdenStep : ‖1+q^(k+1)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro h
    exact linearPlus_ne_zero hq (k+1) (by rw [hd, h, mul_zero])
  rw [hp, hd, norm_div, norm_div, norm_mul, norm_mul]
  field_simp))

private abbrev norm_plus_exp (t : ℝ) :
    ‖1+Complex.exp (Complex.I*(t : ℂ))‖ = 2 * |Real.cos (t/2)| := by
 aesop (add norm -1000 (by
  have he : Complex.exp (Complex.I*((t+Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I*(t : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I, mul_neg_one]
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (t+Real.pi)
  rw [he, show -Complex.exp (Complex.I*(t : ℂ))-1 = -(1+Complex.exp (Complex.I*(t : ℂ))) by ring,
    norm_neg, show (t+Real.pi)/2 = t/2+Real.pi/2 by ring, Real.sin_add_pi_div_two, Real.norm_eq_abs] at h
  simpa [abs_mul] using h))

private abbrev norm_minus_exp (t : ℝ) :
    ‖1-Complex.exp (Complex.I*(t : ℂ))‖ = 2 * |Real.sin (t/2)| := by
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)< 2)]

end MockSixth

namespace MockSigma

open Real Finset

end MockSigma

namespace MockSixth
open Finset
open MockSigma (linProd)

abbrev sixth_weighted_nonzero_at_exp {m : ℕ} (hm : 257 ≤ 2*m+1) (weight : ℕ → ℂ)
    (hw : ∀ j ≤ m, ‖weight j‖ = 1) :
    let q := Complex.exp (2*(Real.pi : ℂ)*Complex.I/((2*m+1 : ℕ) : ℂ))
    (∑ j ∈ Finset.range (m+1), weight j * (oddMinus q j / linProd 1 q j)) ≠ 0 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let q := Complex.exp (2*(Real.pi : ℂ)*Complex.I/(n : ℂ))
  let x := Real.pi/(n : ℝ)
  let R := fun j => ‖oddMinus q (m-j) / linProd 1 q (m-j)‖ / Real.sqrt (n : ℝ)
  have hn : n ≠ 0 := by omega
  have hq : IsPrimitiveRoot q n := Complex.isPrimitiveRoot_exp n hn
  have hnx : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 < x := div_pos Real.pi_pos hnx
  have hxn : (n : ℝ)*x = Real.pi := by dsimp [x]; field_simp
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnx
  have hnorm : ‖oddMinus q m‖ = Real.sqrt (n : ℝ) := by
    simpa [n, oddMinus] using MockSigma.oddProduct_half_norm_minus hq
  have hden : ‖linProd 1 q m‖ = 1 := MockSigma.linProd_half_norm_plus hq
  have hR (j : ℕ) (hj : j ≤ m) : 0 < R j := by
    exact div_pos (norm_pos_iff.mpr (div_ne_zero (oddMinus_ne_zero hq (by omega))
      (linearPlus_ne_zero hq _))) hs
  have hzero : R 0 = 1 := by simp [R, hnorm, hden, hs.ne']
  have hend : R m = 1/Real.sqrt (n : ℝ) := by simp [R, oddMinus, linProd]
  have hpow (j : ℕ) : q^j = Complex.exp (Complex.I*((2*(j : ℝ)*x : ℝ) : ℂ)) := by
    unfold q x
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hstep (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      R j / R (j-1) = reverseRatio x ((j : ℝ)*x) := by
    let k := m-j
    have hkm : k < m := by omega
    have hkr : m-(j-1) = k+1 := by omega
    have he₁ : ((2*k+1 : ℕ) : ℝ)+2*(j : ℝ) = n := by
      exact_mod_cast (show (2*k+1)+2*j=n by omega)
    have he₂ : 2*((k+1 : ℕ) : ℝ)+2*(j : ℝ) = (n : ℝ)+1 := by
      exact_mod_cast (show 2*(k+1)+2*j=n+1 by omega)
    have ha : ((2*k+1 : ℕ) : ℝ)*x = Real.pi-2*((j : ℝ)*x) := by
      nlinarith only [hxn, congrArg (· * x) he₁]
    have hb : ((k+1 : ℕ) : ℝ)*x = Real.pi/2-((j : ℝ)*x-x/2) := by
      nlinarith only [hxn, congrArg (· * x) he₂]
    have hy : 0 < (j : ℝ)*x := mul_pos (by exact_mod_cast (show 0 < j by omega)) hx
    have hz : (j : ℝ)*x < Real.pi/2 := by
      have h : 2*(j : ℝ) < n := by exact_mod_cast (show 2*j< n by omega)
      nlinarith only [hxn, mul_lt_mul_of_pos_right h hx]
    have hyx : x ≤ (j : ℝ)*x := le_mul_of_one_le_left hx.le (by exact_mod_cast hj)
    have hcancel (u v : ℝ) (hv : v ≠ 0) :
        (u/Real.sqrt (n : ℝ))/(v/Real.sqrt (n : ℝ)) = u/v := by
      field_simp [hs.ne', hv]
    have hd : ‖oddMinus q (k+1)/linProd 1 q (k+1)‖ ≠ 0 := norm_ne_zero_iff.mpr
      (div_ne_zero (oddMinus_ne_zero hq (by omega)) (linearPlus_ne_zero hq _))
    change (‖oddMinus q k/linProd 1 q k‖/Real.sqrt (n : ℝ)) /
      (‖oddMinus q (m-(j-1))/linProd 1 q (m-(j-1))‖/Real.sqrt (n : ℝ)) = _
    rw [hkr, hcancel _ _ hd, reverse_factor_norm_ratio hq hkm,
      hpow (k+1), hpow (2*k+1), norm_plus_exp, norm_minus_exp]
    rw [show 2*((k+1 : ℕ) : ℝ)*x/2 = ((k+1 : ℕ) : ℝ)*x by ring,
      show 2*((2*k+1 : ℕ) : ℝ)*x/2 = ((2*k+1 : ℕ) : ℝ)*x by ring,
      hb, ha, Real.cos_pi_div_two_sub, Real.sin_pi_sub]
    rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])),
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)),
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), reverseRatio]
  have hsum := normalized_sixth_sum_bound (n := n) rfl hm hR hzero hend hstep
  change (∑ j ∈ Finset.range (m+1), weight j*(oddMinus q j/linProd 1 q j)) ≠ 0
  rw [← Finset.sum_range_reflect (fun j => weight j*(oddMinus q j/linProd 1 q j)),
    show m+1-1=m by omega]
  apply MockRatioBounds.sum_ne_zero_of_first_term
  have hweight (j : ℕ) (hj : j ≤ m) :
      ‖weight (m-j)*(oddMinus q (m-j)/linProd 1 q (m-j))‖ = Real.sqrt (n : ℝ)*R j := by
    rw [norm_mul, hw _ (by omega), one_mul]
    dsimp [R]
    field_simp [hs.ne']
  rw [hweight 0 (by omega), hzero, mul_one]
  calc
    _ = Real.sqrt (n : ℝ) * ∑ j ∈ Finset.range m, R (j+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact hweight (j+1) (Finset.mem_range.mp hj)
    _ < _ := by simpa using mul_lt_mul_of_pos_left hsum hs))

end MockSixth

namespace MockGauss

open Finset

private def factors {K : Type*} [CommRing K] (q : K) (j : ℕ) : K :=
  ∏ i ∈ Finset.range j, (1 - q^(i+1))

private abbrev factors_succ {K : Type*} [CommRing K] (q : K) (j : ℕ) :
    factors q (j+1) = factors q j * (1 - q^(j+1)) := by
  simp only [factors, Finset.prod_range_succ]

private abbrev factors_nonzero {K : Type*} [Field K] {q : K} {n j : ℕ}
    (hq : IsPrimitiveRoot q n) (hj : j < n) : factors q j ≠ 0 := by
 aesop (add norm -1000 (by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  intro h
  have hdiv := hq.dvd_of_pow_eq_one (i+1) (sub_eq_zero.mp h).symm
  have hle : n ≤ i+1 := Nat.le_of_dvd (by omega) hdiv
  omega))

private def gaussBin {K : Type*} [Field K] (q : K) (j k : ℕ) : K :=
  factors q j / (factors q k * factors q (j-k))

private abbrev gaussBin_reflect {K : Type*} [Field K] (q : K) {j k : ℕ} (hk : k ≤ j) :
    gaussBin q j (j-k) = gaussBin q j k := by
  simp [gaussBin, Nat.sub_sub_self hk, mul_comm]

private abbrev gaussBin_reduce {K : Type*} [Field K] {q : K} {n j k : ℕ}
    (hq : IsPrimitiveRoot q n) (hj : j+1 < n) (hk : k ≤ j) :
    (1 - q^(k+1)) * gaussBin q (j+1) (k+1) = (1 - q^(j+1)) * gaussBin q j k := by
 aesop (add norm -1000 (by
  have h₁ := factors_nonzero hq (show k < n by omega)
  have h₂ := factors_nonzero hq (show j-k < n by omega)
  have h₃ := factors_nonzero hq (show k+1 < n by omega)
  have h₄ : 1 - q^(k+1) ≠ 0 := by
    intro h
    exact h₃ (by rw [factors_succ, h, mul_zero])
  unfold gaussBin
  rw [factors_succ q k, factors_succ q j, show j+1-(k+1) = j-k by omega]
  field_simp [h₁, h₂, h₄] <;> ring))

private def exponent (j : ℕ) (t : ℤ) (k : ℕ) : ℤ := (k : ℤ)^2 + (t - (j : ℤ)) * (k : ℤ)

def balancedSum {K : Type*} [Field K] (q : K) (j : ℕ) (t : ℤ) : K :=
  ∑ k ∈ Finset.range (j+1), q ^ exponent j t k * gaussBin q j k

private abbrev balancedSum_reflect {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (j : ℕ) (t : ℤ) : balancedSum q j t = q^((j : ℤ)*t) * balancedSum q j (-t) := by
 aesop (add norm -1000 (by
  unfold balancedSum
  rw [Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => q^exponent j t k * gaussBin q j k)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ j := by have := Finset.mem_range.mp hk; omega
  have he : exponent j t (j-k) = (j : ℤ)*t + exponent j (-t) k := by
    unfold exponent
    push_cast [Int.ofNat_sub hk']
    ring
  rw [show j+1-1-k = j-k by omega, gaussBin_reflect q hk', he, zpow_add₀ hq]
  ring))

private abbrev balancedSum_period {K : Type*} [Field K] {q : K} {n : ℕ}
    (hn : 0 < n) (hq : IsPrimitiveRoot q n) (j : ℕ) (t : ℤ) :
    balancedSum q j (t + (n : ℤ)) = balancedSum q j t := by
 aesop (add norm -1000 (by
  apply Finset.sum_congr rfl
  intro k _
  have he : exponent j (t + (n : ℤ)) k = exponent j t k + (n : ℤ)*(k : ℤ) := by
    unfold exponent
    ring
  rw [he, zpow_add₀ (hq.ne_zero hn.ne'), zpow_mul, hq.zpow_eq_one, one_zpow, mul_one]))

private abbrev balancedSum_step {K : Type*} [Field K] {q : K} {n j : ℕ}
    (hq : IsPrimitiveRoot q n) (hj : j+1 < n) (t : ℤ) :
    balancedSum q (j+1) t - balancedSum q (j+1) (t+1) =
      q^(t-(j : ℤ)) * (1-q^(j+1)) * balancedSum q j (t+1) := by
 aesop (add norm -1000 (by
  have hq0 := hq.ne_zero (by omega : n ≠ 0)
  have h₁ : balancedSum q (j+1) t - balancedSum q (j+1) (t+1) =
      ∑ k ∈ Finset.range (j+2), q^exponent (j+1) t k *
        ((1-q^k)*gaussBin q (j+1) k) := by
    unfold balancedSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have he : exponent (j+1) (t+1) k = exponent (j+1) t k + (k : ℤ) := by
      unfold exponent
      ring
    rw [he, zpow_add₀ hq0, zpow_natCast]
    ring
  rw [h₁, Finset.sum_range_succ', balancedSum, Finset.mul_sum]
  simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ j := by have := Finset.mem_range.mp hk; omega
  have he : exponent (j+1) t (k+1) = (t-(j : ℤ)) + exponent j (t+1) k := by
    unfold exponent
    push_cast
    ring
  rw [gaussBin_reduce hq hj hk', he, zpow_add₀ hq0]
  ring))

abbrev center_nonzero {K : Type*} [Field K] {q : K} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) {j : ℕ} (hj : j ≤ m) :
    balancedSum q j (m : ℤ) ≠ 0 ∧ balancedSum q j ((m : ℤ)+1) ≠ 0 := by
 aesop (add norm -1000 (by
  have hq0 := hq.ne_zero (by omega : 2*m+1 ≠ 0)
  have hreflect (k : ℕ) : balancedSum q k (m : ℤ) =
      q^((k : ℤ)*(m : ℤ)) * balancedSum q k ((m : ℤ)+1) := by
    have h := balancedSum_period (by omega : 0 < 2*m+1) hq k (-(m : ℤ))
    have he : -(m : ℤ) + ((2*m+1 : ℕ) : ℤ) = (m : ℤ)+1 := by push_cast; ring
    rw [he] at h
    rw [balancedSum_reflect hq0 k (m : ℤ), ← h]
  induction j with
  | zero => simp [balancedSum, exponent, gaussBin, factors]
  | succ j ih =>
    have hprevious := (ih (by omega)).2
    have hdiff := balancedSum_step hq (by omega : j+1 < 2*m+1) (m : ℤ)
    have hunit : 1-q^(j+1) ≠ 0 := by
      intro h
      have hd := hq.dvd_of_pow_eq_one (j+1) (sub_eq_zero.mp h).symm
      have hle : 2*m+1 ≤ j+1 := Nat.le_of_dvd (by positivity) hd
      omega
    have hnonzero : q^((m : ℤ)-(j : ℤ)) * (1-q^(j+1)) * balancedSum q j ((m : ℤ)+1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hunit) hprevious
    have hright : balancedSum q (j+1) ((m : ℤ)+1) ≠ 0 := by
      intro h
      have hz := hreflect (j+1)
      rw [h, mul_zero] at hz
      rw [h, hz, sub_zero] at hdiff
      exact hnonzero hdiff.symm
    exact ⟨by rw [hreflect]; exact mul_ne_zero (zpow_ne_zero _ hq0) hright, hright⟩))

private def oddNumerator {K : Type*} [CommRing K] (q : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, (1-q^(2*j+1))

private def evenDenom {K : Type*} [CommRing K] (q : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, (1+q^(2*j+2))

private abbrev oddNumerator_reverse {K : Type*} [Field K] {q : K} {m k : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (hk : k ≤ m) :
    (-q)^k^2 * oddNumerator q k = (q^2)^k^2 *
      ∏ j ∈ Finset.range k, (1 - (q^2)^(m-j)) := by
 aesop (add norm -1000 (by
  induction k with
  | zero => simp [oddNumerator]
  | succ k ih =>
    have hmul : (q^2)^(m-k) * q^(2*k+1) = 1 := by
      rw [← pow_mul, ← pow_add, show 2*(m-k)+(2*k+1) = 2*m+1 by omega, hq.pow_eq_one]
    have hodd : Odd (2*k+1) := ⟨k, by omega⟩
    have hs : (-q)^(2*k+1) * (1 - q^(2*k+1)) =
        (q^2)^(2*k+1) * (1 - (q^2)^(m-k)) := by
      rw [hodd.neg_pow, pow_right_comm q 2 (2*k+1), pow_two]
      have hmul' : (q^2)^(m-k) * q^(2*k+1) = 1 := hmul
      linear_combination q^(2*k+1) * hmul'
    have he : (k+1)^2 = k^2 + (2*k+1) := by ring
    have hnum : oddNumerator q (k+1) = oddNumerator q k * (1 - q^(2*k+1)) := by
      simp only [oddNumerator, Finset.prod_range_succ]
    rw [he, pow_add, pow_add, hnum, Finset.prod_range_succ]
    calc
      _ = ((-q)^k^2 * oddNumerator q k) * ((-q)^(2*k+1) * (1-q^(2*k+1))) := by ring
      _ = _ := by rw [ih (by omega), hs]; ring))

private abbrev reverse_factor_product {K : Type*} [Field K] {q : K} {n m k : ℕ}
    (hq : IsPrimitiveRoot q n) (hm : m < n) (hk : k ≤ m) :
    (∏ j ∈ Finset.range k, (1 - q^(m-j))) = factors q m / factors q (m-k) := by
 aesop (add norm -1000 (by
  have he : (∏ j ∈ Finset.range k, (1 - q^(m-j))) =
      ∏ j ∈ Finset.range k, (1 - q^((m-k)+j+1)) := by
    rw [← Finset.prod_range_reflect (fun j => 1 - q^((m-k)+j+1))]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show m-j = (m-k)+(k-1-j)+1 by omega]
  have hdiv : factors q (m-k) ≠ 0 := factors_nonzero hq (by omega)
  have hn : factors q m = factors q (m-k) *
      ∏ j ∈ Finset.range k, (1 - q^((m-k)+j+1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    exact Finset.prod_range_add (fun j => 1 - q^(j+1)) (m-k) k
  rw [he, hn, mul_comm, mul_div_cancel_right₀ _ hdiv]))

private abbrev q_square_primitive {K : Type*} [Field K] {q : K} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) : IsPrimitiveRoot (q^2) (2*m+1) := by
 aesop (add norm -1000 (by
  apply hq.pow_of_coprime 2
  rw [Nat.prime_two.coprime_iff_not_dvd]
  omega))

private abbrev evenDenom_char_two {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (q : K) (k : ℕ) : evenDenom q k = factors (q^2) k := by
 aesop (add norm -1000 (by
  apply Finset.prod_congr rfl
  intro j _
  rw [← pow_mul, show 2*(j+1) = 2*j+2 by omega]
  linear_combination (q^(2*j+2)) * h2))

private abbrev S_sum_balanced {K : Type*} [Field K] {q : K} {m : ℕ}
    (h2 : (2 : K) = 0) (hq : IsPrimitiveRoot q (2*m+1)) (s : ℕ) :
    (∑ k ∈ Finset.range (m+1), (-q)^(k^2+2*s*k) * oddNumerator q k / evenDenom q k) =
      balancedSum (q^2) m ((m : ℤ)+(s : ℤ)) := by
 aesop (add norm -1000 (by
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
  have hq2 := q_square_primitive hq
  have hq02 := hq2.ne_zero (by omega : 2*m+1 ≠ 0)
  have he : (-q)^(2*s*k) = (q^2)^(s*k) := by
    rw [show 2*s*k = 2*(s*k) by ring, pow_mul, neg_sq]
  have hexp : exponent m ((m : ℤ)+(s : ℤ)) k = ((k^2 : ℕ) : ℤ) + ((s*k : ℕ) : ℤ) := by
    unfold exponent
    push_cast
    ring
  rw [pow_add, evenDenom_char_two h2, mul_right_comm ((-q)^k^2) ((-q)^(2*s*k)),
    oddNumerator_reverse hq hkm, he,
    reverse_factor_product hq2 (by omega : m < 2*m+1) hkm,
    hexp, zpow_add₀ hq02, zpow_natCast, zpow_natCast, gaussBin]
  field_simp [factors_nonzero hq2 (show k < 2*m+1 by omega),
    factors_nonzero hq2 (show m-k < 2*m+1 by omega)] <;> ring))

abbrev S_values_char_two {K : Type*} [Field K] {q : K} {m : ℕ}
    (h2 : (2 : K) = 0) (hq : IsPrimitiveRoot q (2*m+1)) :
    (∑ k ∈ Finset.range (m+1), (-q)^(k^2) * oddNumerator q k / evenDenom q k) ≠ 0 ∧
    (∑ k ∈ Finset.range (m+1), (-q)^(k*(k+2)) * oddNumerator q k / evenDenom q k) ≠ 0 := by
 aesop (add norm -1000 (by
  have hcenter := center_nonzero (q_square_primitive hq) (show m ≤ m from le_rfl)
  constructor
  · have h := S_sum_balanced h2 hq 0
    simp only [mul_zero, zero_mul, add_zero, Nat.cast_zero] at h
    rw [h]
    exact hcenter.1
  · have h := S_sum_balanced h2 hq 1
    simp only [Nat.cast_one] at h
    have h' : (∑ k ∈ Finset.range (m+1), (-q)^(k*(k+2)) * oddNumerator q k / evenDenom q k) =
        balancedSum (q^2) m ((m : ℤ)+1) := by
      rw [← h]
      apply Finset.sum_congr rfl
      intro k _
      rw [show k*(k+2) = k^2+2*1*k by ring]
    rw [h']
    exact hcenter.2))

private def clearedS {R : Type*} [CommRing R] (q : R) (m : ℕ) (weight : ℕ → ℕ) (power : ℕ := 1) : R :=
  ∑ k ∈ Finset.range (m+1), (-q)^(weight k) * oddNumerator q k *
    (∏ i ∈ Finset.range (m-k), (1+q^(2*(k+i)+2)))^power

private abbrev eval_clearedS {R : Type*} [CommRing R] (q : R) (m : ℕ) (weight : ℕ → ℕ) (power : ℕ) :
    (clearedS (Polynomial.X : Polynomial ℤ) m weight power).eval₂ (Int.castRingHom R) q =
      clearedS q m weight power := by
 aesop (add norm -1000 (by
  let f := Polynomial.eval₂RingHom (Int.castRingHom R) q
  change f (clearedS (Polynomial.X : Polynomial ℤ) m weight power) = _
  have hf : f Polynomial.X = q := Polynomial.eval₂_X _ _
  simp only [clearedS, oddNumerator, map_sum, map_prod, map_mul, map_pow, map_neg,
    map_add, map_sub, map_one, hf]))

private abbrev clearedS_spec {K : Type*} [Field K] (q : K) (m : ℕ) (weight : ℕ → ℕ) (power : ℕ)
    (hDen : ∀ k ≤ m, evenDenom q k ≠ 0) :
    clearedS q m weight power =
      (∑ k ∈ Finset.range (m+1), (-q)^(weight k) * oddNumerator q k / (evenDenom q k)^power) *
        (evenDenom q m)^power := by
 aesop (add norm -1000 (by
  unfold clearedS
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
  have hprod : evenDenom q m = evenDenom q k *
      ∏ i ∈ Finset.range (m-k), (1+q^(2*(k+i)+2)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkm]
    exact Finset.prod_range_add (fun j => 1+q^(2*j+2)) k (m-k)
  rw [hprod, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hDen k hkm))]))

private abbrev transfer_integral_polynomial_zero {K F : Type*} [Field K] [CharZero K] [Field F]
    {n : ℕ} (hn : 0 < n) {x : K} (hx : IsPrimitiveRoot x n) {y : F}
    (hy : IsPrimitiveRoot y n) (P : Polynomial ℤ)
    (h : P.eval₂ (Int.castRingHom K) x = 0) : P.eval₂ (Int.castRingHom F) y = 0 := by
 aesop (add norm -1000 (by
  have hd : Polynomial.cyclotomic n ℤ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly hx hn]
    apply minpoly.isIntegrallyClosed_dvd (hx.isIntegral hn)
    rw [Polynomial.aeval_def, show algebraMap ℤ K = Int.castRingHom K from Subsingleton.elim _ _]
    exact h
  obtain ⟨R, hR⟩ := hd
  have hroot : (Polynomial.cyclotomic n ℤ).eval₂ (Int.castRingHom F) y = 0 := by
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic_int]
    exact hy.isRoot_cyclotomic hn
  rw [hR, Polynomial.eval₂_mul, hroot, zero_mul]))

private abbrev evenDenom_ne_zero_complex {q : ℂ} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (k : ℕ) : evenDenom q k ≠ 0 := by
 aesop (add norm -1000 (by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j _ h
  have hn : Odd (2*m+1) := ⟨m, by omega⟩
  have he : q^(2*j+2) = -1 := by linear_combination h
  have hp : (q^(2*j+2))^(2*m+1) = 1 := by
    rw [pow_right_comm, hq.pow_eq_one, one_pow]
  rw [he, hn.neg_one_pow] at hp
  exact (by norm_num : (-1 : ℂ) ≠ 1) hp))

private abbrev S_power_transfer_from_char_two {F : Type*} [Field F] {x : F} {q : ℂ} {m : ℕ}
    (h2 : (2 : F) = 0) (hx : IsPrimitiveRoot x (2*m+1)) (hq : IsPrimitiveRoot q (2*m+1))
    (weight : ℕ → ℕ) (power : ℕ)
    (hnz : (∑ k ∈ Finset.range (m+1), (-x)^(weight k) * oddNumerator x k / (evenDenom x k)^power) ≠ 0) :
    (∑ k ∈ Finset.range (m+1), (-q)^(weight k) * oddNumerator q k / (evenDenom q k)^power) ≠ 0 := by
 aesop (add norm -1000 (by
  intro hq0
  have hqclear := clearedS_spec q m weight power (fun k _ => evenDenom_ne_zero_complex hq k)
  rw [hq0, zero_mul] at hqclear
  have hz := transfer_integral_polynomial_zero (by omega : 0 < 2*m+1) hq hx _
    ((eval_clearedS q m weight power).trans hqclear)
  rw [eval_clearedS, clearedS_spec] at hz
  · apply hnz ((mul_eq_zero.mp hz).resolve_right ?_)
    apply pow_ne_zero
    rw [evenDenom_char_two h2]
    exact factors_nonzero (q_square_primitive hx) (by omega)
  · intro k hk
    rw [evenDenom_char_two h2]
    exact factors_nonzero (q_square_primitive hx) (by omega)))

private abbrev S_transfer_from_char_two {F : Type*} [Field F] {x : F} {q : ℂ} {m : ℕ}
    (h2 : (2 : F) = 0) (hx : IsPrimitiveRoot x (2*m+1)) (hq : IsPrimitiveRoot q (2*m+1))
    (weight : ℕ → ℕ)
    (hnz : (∑ k ∈ Finset.range (m+1), (-x)^(weight k) * oddNumerator x k / evenDenom x k) ≠ 0) :
    (∑ k ∈ Finset.range (m+1), (-q)^(weight k) * oddNumerator q k / evenDenom q k) ≠ 0 := by
  simpa only [pow_one] using S_power_transfer_from_char_two h2 hx hq weight 1 (by simpa only [pow_one] using hnz)

private abbrev primitive_root_char_two (m : ℕ) :
    (2 : CyclotomicField (2*m+1) (ZMod 2)) = 0 ∧
    ∃ x : CyclotomicField (2*m+1) (ZMod 2), IsPrimitiveRoot x (2*m+1) := by
 aesop (add norm -1000 (by
  let F := CyclotomicField (2*m+1) (ZMod 2)
  have hzero : (2 : ZMod 2) = 0 := by decide
  letI : NeZero (2*m+1) := ⟨by omega⟩
  letI : NeZero ((2*m+1 : ℕ) : ZMod 2) := ⟨by push_cast; simp [hzero]⟩
  have h2 : (2 : F) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) F) hzero
  exact ⟨h2, IsCyclotomicExtension.exists_isPrimitiveRoot (ZMod 2) F
    (Set.mem_singleton (2*m+1)) (by omega)⟩))

abbrev S_values_complex {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (∑ k ∈ Finset.range (m+1), (-q)^(k^2) * oddNumerator q k / evenDenom q k) ≠ 0 ∧
    (∑ k ∈ Finset.range (m+1), (-q)^(k*(k+2)) * oddNumerator q k / evenDenom q k) ≠ 0 := by
 aesop (add norm -1000 (by
  obtain ⟨h2, x, hx⟩ := primitive_root_char_two m
  obtain ⟨hfirst, hsecond⟩ := S_values_char_two h2 hx
  exact ⟨S_transfer_from_char_two h2 hx hq (fun k => k^2) hfirst,
    S_transfer_from_char_two h2 hx hq (fun k => k*(k+2)) hsecond⟩))

private abbrev balancedSum_zero_char_two {K : Type*} [Field K] {q : K} {n j : ℕ}
    (h2 : (2 : K) = 0) (hq : IsPrimitiveRoot q n) (hj : j < n) :
    balancedSum q j 0 ≠ 0 ↔ Even j := by
 aesop (add norm -1000 (by
  let f : ℕ → K := fun k => q^exponent j 0 k * gaussBin q j k
  let idx := Finset.range (j+1)
  have hflip {k : ℕ} (hk : k ≤ j) : f (j-k) = f k := by
    have he : exponent j 0 (j-k) = exponent j 0 k := by
      unfold exponent
      push_cast [Int.ofNat_sub hk]
      ring
    simp only [f, he, gaussBin_reflect q hk]
  have hoff : ∑ k ∈ idx.filter (fun k => ¬ 2*k=j), f k = 0 := by
    refine Finset.sum_involution (fun k _ => j-k) ?_ ?_ ?_ ?_
    · intro k hk
      have hkm : k ≤ j := by simpa [idx, Nat.lt_succ_iff] using (Finset.mem_filter.mp hk).1
      rw [hflip hkm, ← two_mul, h2, zero_mul]
    · intro k hk _
      have hkm : k ≤ j := by simpa [idx, Nat.lt_succ_iff] using (Finset.mem_filter.mp hk).1
      have hne := (Finset.mem_filter.mp hk).2
      omega
    · intro k hk
      have hkm : k ≤ j := by simpa [idx, Nat.lt_succ_iff] using (Finset.mem_filter.mp hk).1
      have hne := (Finset.mem_filter.mp hk).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have hkm : k ≤ j := by simpa [idx, Nat.lt_succ_iff] using (Finset.mem_filter.mp hk).1
      exact Nat.sub_sub_self hkm
  have hsum := Finset.sum_filter_add_sum_filter_not idx (fun k => 2*k=j) f
  rw [hoff, add_zero] at hsum
  change (∑ k ∈ idx.filter (fun k => 2*k=j), f k) = balancedSum q j 0 at hsum
  rw [← hsum]
  by_cases he : Even j
  · refine iff_of_true ?_ he
    obtain ⟨k, hk⟩ := he
    have hz : idx.filter (fun t => 2*t=j) = {k} := by
      ext t
      simp only [idx, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [hz, Finset.sum_singleton]
    have hq0 := hq.ne_zero (by omega : n ≠ 0)
    apply mul_ne_zero (zpow_ne_zero _ hq0)
    unfold gaussBin
    exact div_ne_zero (factors_nonzero hq hj)
      (mul_ne_zero (factors_nonzero hq (by omega)) (factors_nonzero hq (by omega)))
  · refine iff_of_false ?_ he
    have hz : idx.filter (fun t => 2*t=j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hh := (Finset.mem_filter.mp ht).2
      exact he ⟨t, by omega⟩
    rw [hz, Finset.sum_empty]
    simp))

private abbrev balancedSum_neg_one_char_two {K : Type*} [Field K] {q : K} {m : ℕ}
    (h2 : (2 : K) = 0) (hq : IsPrimitiveRoot q (2*m+1)) : balancedSum q m (-1) ≠ 0 := by
 aesop (add norm -1000 (by
  cases m with
  | zero => simp [balancedSum, exponent, gaussBin, factors]
  | succ m =>
    have hm : m+1 < 2*(m+1)+1 := by omega
    have hprevious : balancedSum q m 0 ≠ 0 ↔ Even m :=
      balancedSum_zero_char_two h2 hq (by omega)
    have hcenter : balancedSum q (m+1) 0 ≠ 0 ↔ Even (m+1) :=
      balancedSum_zero_char_two h2 hq hm
    have hstep := balancedSum_step hq hm (-1)
    norm_num at hstep
    have hparity : Even (m+1) ↔ ¬ Even m := by
      rw [Nat.even_iff, Nat.even_iff]
      omega
    intro hz
    rw [hz, zero_sub] at hstep
    by_cases he : Even m
    · have hcenter0 : balancedSum q (m+1) 0 = 0 := by
        by_contra hnz
        exact (hparity.mp (hcenter.mp hnz)) he
      have hq0 := hq.ne_zero (by omega : 2*(m+1)+1 ≠ 0)
      have hfactor : 1-q^(m+1) ≠ 0 := by
        intro h
        have hd := hq.dvd_of_pow_eq_one (m+1) (sub_eq_zero.mp h).symm
        have hb := Nat.le_of_dvd (by omega : 0 < m+1) hd
        omega
      apply mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hfactor) (hprevious.mpr he)
      simpa [hcenter0] using hstep.symm
    · have hprevious0 : balancedSum q m 0 = 0 := by
        by_contra hnz
        exact he (hprevious.mp hnz)
      apply hcenter.mpr (hparity.mpr he)
      exact neg_eq_zero.mp (by simpa [hprevious0] using hstep)))

private abbrev neg_pow_order {K : Type*} [Field K] {q : K} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) : (-q)^(2*m+1) = -1 := by
 aesop (add norm -1000 (by
  have hn : Odd (2*m+1) := ⟨m, by omega⟩
  rw [hn.neg_pow, hq.pow_eq_one]))

private abbrev S_prime_one_char_two {K : Type*} [Field K] {q : K} {m : ℕ}
    (h2 : (2 : K) = 0) (hq : IsPrimitiveRoot q (2*m+1)) :
    (∑ k ∈ Finset.range (m+1), (-q)^(k*(k-1)+(2*m+1)*k) *
      oddNumerator q k / evenDenom q k) ≠ 0 := by
 aesop (add norm -1000 (by
  have hq0 := hq.ne_zero (by omega : 2*m+1 ≠ 0)
  have hq2 := q_square_primitive hq
  have hq02 := hq2.ne_zero (by omega : 2*m+1 ≠ 0)
  have hqm : (q^2)^m = q⁻¹ := by
    rw [← one_div, eq_div_iff hq0, ← pow_mul, ← pow_succ, hq.pow_eq_one]
  have hneg : (-q) = q := by linear_combination -q*h2
  have heq : (∑ k ∈ Finset.range (m+1), (-q)^(k*(k-1)+(2*m+1)*k) *
      oddNumerator q k / evenDenom q k) = balancedSum (q^2) m (2*(m : ℤ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
    have hExp : k^2 = k*(k-1)+k := by
      cases k <;> simp <;> ring
    have hprod := oddNumerator_reverse hq hkm
    conv_lhs at hprod => rw [hExp, pow_add, mul_right_comm, hneg]
    have hmul : q^(k*(k-1)) * oddNumerator q k =
        ((q^2)^k^2 * ∏ i ∈ Finset.range k, (1 - (q^2)^(m-i))) * (q^2)^(m*k) := by
      rw [pow_mul (q^2) m k, hqm, inv_pow, ← hprod, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]
    have hexp : exponent m (2*(m : ℤ)) k = ((k^2 : ℕ) : ℤ) + ((m*k : ℕ) : ℤ) := by
      unfold exponent
      push_cast
      ring
    rw [hneg, pow_add, pow_mul q (2*m+1), hq.pow_eq_one, one_pow, mul_one, hmul,
      evenDenom_char_two h2, reverse_factor_product hq2 (by omega : m < 2*m+1) hkm,
      hexp, zpow_add₀ hq02, zpow_natCast, zpow_natCast, gaussBin]
    field_simp [factors_nonzero hq2 (show k < 2*m+1 by omega),
      factors_nonzero hq2 (show m-k < 2*m+1 by omega)] <;> ring
  have hp := balancedSum_period (by omega : 0 < 2*m+1) hq2 m (-1)
  rw [show (-1 : ℤ) + ((2*m+1 : ℕ) : ℤ) = 2*(m : ℤ) by push_cast; ring] at hp
  rw [heq, hp]
  exact balancedSum_neg_one_char_two h2 hq2))

abbrev S_prime_one_complex {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (∑ k ∈ Finset.range (m+1), (-1 : ℂ)^k * (-q)^(k*(k-1)) *
      oddNumerator q k / evenDenom q k) ≠ 0 := by
 aesop (add norm -1000 (by
  obtain ⟨h2, x, hx⟩ := primitive_root_char_two m
  have h := S_transfer_from_char_two h2 hx hq (fun k => k*(k-1)+(2*m+1)*k)
    (S_prime_one_char_two h2 hx)
  apply (congrArg (· ≠ 0) ?_).mp h
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add, pow_mul (-q) (2*m+1) k, neg_pow_order hq, mul_comm ((-q)^(k*(k-1)))]))

private abbrev gaussBin_zero {K : Type*} [Field K] {q : K} {n m : ℕ}
    (hq : IsPrimitiveRoot q n) (hm : m < n) : gaussBin q m 0 = 1 := by
 aesop (add norm -1000 (by
  have h0 : factors q 0 = 1 := by simp [factors]
  simp only [gaussBin, h0, Nat.sub_zero, one_mul, div_self (factors_nonzero hq hm)]))

private abbrev gaussBin_end {K : Type*} [Field K] {q : K} {n m : ℕ}
    (hq : IsPrimitiveRoot q n) (hm : m < n) : gaussBin q m m = 1 := by
 aesop (add norm -1000 (by
  have h := gaussBin_reflect q (show 0 ≤ m from Nat.zero_le m)
  rw [Nat.sub_zero] at h
  exact h.trans (gaussBin_zero hq hm)))

private def supportedChoose {K : Type*} [Field K] (q : K) (m k : ℕ) : K :=
  if k ≤ m then gaussBin q m k else 0

private abbrev factor_of_power_nonzero {K : Type*} [Field K] {q : K} {n k : ℕ}
    (hq : IsPrimitiveRoot q n) (hk0 : 0 < k) (hk : k < n) : 1-q^k ≠ 0 :=
  sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt hk0.ne' hk).symm

private abbrev gaussBin_pascal {K : Type*} [Field K] {q : K} {n m k : ℕ}
    (hq : IsPrimitiveRoot q n) (hm : m+1 < n) (hk : k ≤ m) :
    gaussBin q (m+1) (k+1) =
      supportedChoose q m (k+1) + q^(m-k) * gaussBin q m k := by
 aesop (add norm -1000 (by
  by_cases heq : k = m
  · subst k
    rw [gaussBin_end hq hm, gaussBin_end hq (by omega : m < n)]
    simp [supportedChoose]
  have hkm : k+1 ≤ m := by omega
  rw [supportedChoose, if_pos hkm]
  unfold gaussBin
  rw [show m+1-(k+1) = m-k by omega, factors_succ q m, factors_succ q k]
  have hstep : factors q (m-k) = factors q (m-(k+1)) * (1-q^(m-k)) := by
    simpa only [show m-(k+1)+1 = m-k by omega] using factors_succ q (m-(k+1))
  rw [hstep]
  have he : q^(m+1) = q^(m-k) * q^(k+1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  field_simp [factors_nonzero hq (show k < n by omega),
    factors_nonzero hq (show m-(k+1) < n by omega),
    factor_of_power_nonzero hq (show 0 < k+1 by omega) (show k+1 < n by omega),
    factor_of_power_nonzero hq (show 0 < m-k by omega) (show m-k < n by omega)] <;> ring))

private def durfeeTerm {K : Type*} [Field K] (q : K) (m s k : ℕ) : K :=
  q^(k*(k+s)) * gaussBin q m k / factors q (k+s)

private def durfeeSum {K : Type*} [Field K] (q : K) (m s : ℕ) : K :=
  ∑ k ∈ Finset.range (m+1), durfeeTerm q m s k

private abbrev durfeeSum_succ {K : Type*} [Field K] {q : K} {n m s : ℕ}
    (hq : IsPrimitiveRoot q n) (hm : m+1 < n) :
    durfeeSum q (m+1) s = durfeeSum q m s + q^(m+s+1) * durfeeSum q m (s+1) := by
 aesop (add norm -1000 (by
  let left : ℕ → K := fun k => q^(k*(k+s)) * supportedChoose q m k / factors q (k+s)
  let right : ℕ → K := fun k => match k with
    | 0 => 0
    | i+1 => q^(m+s+1) * durfeeTerm q m (s+1) i
  have h₁ : durfeeSum q (m+1) s = ∑ k ∈ Finset.range (m+2), (left k + right k) := by
    apply Finset.sum_congr rfl
    intro k hk
    cases k with
    | zero =>
      simp [left, right, durfeeTerm, supportedChoose, gaussBin_zero hq hm,
        gaussBin_zero hq (show m < n by omega)]
    | succ k =>
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      have he : (k+1)*(k+1+s) + (m-k) = (m+s+1) + k*(k+(s+1)) := by
        have h : ((k+1 : ℕ) : ℤ) * ((k+1+s : ℕ) : ℤ) + ((m-k : ℕ) : ℤ) =
            ((m+s+1 : ℕ) : ℤ) + (k : ℤ)*((k+(s+1) : ℕ) : ℤ) := by
          push_cast [Int.ofNat_sub hkm]
          ring
        exact_mod_cast h
      have hw : q^((k+1)*(k+1+s)) * q^(m-k) = q^(m+s+1) * q^(k*(k+(s+1))) := by
        rw [← pow_add, ← pow_add, he]
      simp only [left, right, durfeeTerm, gaussBin_pascal hq hm hkm]
      rw [mul_add (q^((k+1)*(k+1+s))), add_div, ← mul_assoc _ (q^(m-k)), hw,
        show k+1+s = k+(s+1) by omega]
      ring
  have hl : (∑ k ∈ Finset.range (m+2), left k) = durfeeSum q m s := by
    rw [Finset.sum_range_succ, durfeeSum]
    have hz : left (m+1) = 0 := by simp [left, supportedChoose]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
    simp [left, supportedChoose, if_pos hkm, durfeeTerm]
  have hr : (∑ k ∈ Finset.range (m+2), right k) = q^(m+s+1) * durfeeSum q m (s+1) := by
    rw [Finset.sum_range_succ', durfeeSum, Finset.mul_sum]
    simp [right]
  rw [h₁, Finset.sum_add_distrib, hl, hr]))

abbrev durfee_rectangle {K : Type*} [Field K] {q : K} {n m s : ℕ}
    (hq : IsPrimitiveRoot q n) (hm : m+s < n) : durfeeSum q m s = (factors q (m+s))⁻¹ := by
 aesop (add norm -1000 (by
  induction m generalizing s with
  | zero =>
    simp [durfeeSum, durfeeTerm, gaussBin_zero hq (show 0 < n by omega), one_div]
  | succ m ih =>
    rw [durfeeSum_succ hq (by omega : m+1 < n), ih (by omega : m+s < n), ih (by omega : m+(s+1) < n)]
    rw [show m+1+s = m+s+1 by omega, show m+(s+1) = m+s+1 by omega, factors_succ]
    field_simp [factors_nonzero hq (show m+s < n by omega),
      factor_of_power_nonzero hq (show 0 < m+s+1 by omega) (show m+s+1 < n by omega)] <;> ring))

private abbrev U_second_char_two {K : Type*} [Field K] {q : K} {m : ℕ}
    (h2 : (2 : K) = 0) (hq : IsPrimitiveRoot q (2*m+1)) :
    (∑ k ∈ Finset.range (m+1), (-q)^(k^2) * oddNumerator q k / (evenDenom q k)^2) ≠ 0 := by
 aesop (add norm -1000 (by
  have hq2 := q_square_primitive hq
  have hEq : (∑ k ∈ Finset.range (m+1), (-q)^(k^2) * oddNumerator q k / (evenDenom q k)^2) =
      durfeeSum (q^2) m 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
    rw [oddNumerator_reverse hq hkm, evenDenom_char_two h2,
      reverse_factor_product hq2 (by omega : m < 2*m+1) hkm]
    simp only [durfeeTerm, add_zero, ← pow_two k, gaussBin]
    field_simp [factors_nonzero hq2 (show k < 2*m+1 by omega),
      factors_nonzero hq2 (show m-k < 2*m+1 by omega)] <;> ring
  rw [hEq, durfee_rectangle hq2 (by omega : m+0 < 2*m+1), add_zero]
  exact inv_ne_zero (factors_nonzero hq2 (by omega))))

abbrev U_second_complex {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (∑ k ∈ Finset.range (m+1), (-1 : ℂ)^k * q^(k^2) * oddNumerator q k / (evenDenom q k)^2) ≠ 0 := by
 aesop (add norm -1000 (by
  obtain ⟨h2, x, hx⟩ := primitive_root_char_two m
  have h := S_power_transfer_from_char_two h2 hx hq (fun k => k^2) 2 (U_second_char_two h2 hx)
  apply (congrArg (· ≠ 0) ?_).mp h
  apply Finset.sum_congr rfl
  intro k _
  have hp : (-1 : ℂ)^(k^2) = (-1 : ℂ)^k := by
    rw [pow_two k, pow_mul]
    by_cases he : Even k
    · rw [he.neg_one_pow, one_pow]
    · have ho : Odd k := by rw [Nat.even_iff] at he; exact Nat.odd_iff.mpr (by omega)
      simp only [ho.neg_one_pow]
  rw [show -q = (-1 : ℂ)*q by ring, mul_pow, hp]))

private abbrev reduce_weighted_tail {K : Type*} [Field K] {q : K} {m j : ℕ}
    (h2 : (2 : K) = 0) (hq : IsPrimitiveRoot q (2*m+1)) (hj : j ≤ m) :
    q^((m+j+1).choose 2) * factors q (m+j) =
      q^((m+1).choose 2+j^2) * factors q m *
        ∏ i ∈ Finset.range j, (1-q^(m-i)) := by
 aesop (add norm -1000 (by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpair : q^(m+j+1) * q^(m-j) = 1 := by
      rw [← pow_add, show m+j+1+(m-j) = 2*m+1 by omega, hq.pow_eq_one]
    have htwice : q^(2*(m+j+1)) = q^(2*j+1) := by
      rw [show 2*(m+j+1) = (2*m+1)+(2*j+1) by omega, pow_add, hq.pow_eq_one, one_mul]
    have hstep : q^(m+j+1) * (1-q^(m+j+1)) = q^(2*j+1) * (1-q^(m-j)) := by
      rw [← htwice, two_mul, pow_add]
      linear_combination q^(m+j+1) * hpair + (q^(m+j+1)-q^(m+j+1)*q^(m+j+1)) * h2
    have htri : (m+(j+1)+1).choose 2 = (m+j+1).choose 2+(m+j+1) := by
      rw [show m+(j+1)+1 = (m+j+1)+1 by omega]
      simpa only [Nat.choose_two_right] using Nat.triangle_succ (m+j+1)
    have hexp : (m+1).choose 2+(j+1)^2 = ((m+1).choose 2+j^2)+(2*j+1) := by ring
    rw [htri, hexp, show m+(j+1) = (m+j)+1 by omega,
      factors_succ, Finset.prod_range_succ, pow_add q ((m+j+1).choose 2),
      pow_add q ((m+1).choose 2+j^2)]
    calc
      _ = (q^((m+j+1).choose 2)*factors q (m+j)) *
          (q^(m+j+1)*(1-q^(m+j+1))) := by ring
      _ = _ := by rw [ih (by omega), hstep]; ring))

abbrev rho_tail_char_two {K : Type*} [Field K] {q : K} {m : ℕ}
    (h2 : (2 : K) = 0) (hq : IsPrimitiveRoot q (2*m+1)) :
    (∑ j ∈ Finset.range (m+1), q^((m+j+1).choose 2) * factors q (m+j) / factors q j^2) =
      q^((m+1).choose 2) := by
 aesop (add norm -1000 (by
  have hm : m < 2*m+1 := by omega
  have he : (∑ j ∈ Finset.range (m+1), q^((m+j+1).choose 2) * factors q (m+j) / factors q j^2) =
      (q^((m+1).choose 2)*factors q m) * durfeeSum q m 0 := by
    rw [durfeeSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
    rw [reduce_weighted_tail h2 hq hjm, reverse_factor_product hq hm hjm, pow_add]
    simp only [durfeeTerm, add_zero, ← pow_two j, gaussBin]
    field_simp [factors_nonzero hq (show j < 2*m+1 by omega),
      factors_nonzero hq (show m-j < 2*m+1 by omega)] <;> ring
  rw [he, durfee_rectangle hq (by omega : m+0 < 2*m+1), add_zero, mul_assoc,
    mul_inv_cancel₀ (factors_nonzero hq hm), mul_one]))

private abbrev factors_inv_sq {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (j : ℕ) :
    factors q j ^ 2 = q^(j^2+j) * factors q⁻¹ j ^ 2 := by
 aesop (add norm -1000 (by
  induction j with
  | zero => simp [factors]
  | succ j ih =>
    have he : (j+1)^2+(j+1) = (j^2+j)+2*(j+1) := by ring
    have hinv : (q⁻¹)^(j+1) * q^(j+1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
    have hz : 1-q^(j+1) = -(1-(q⁻¹)^(j+1))*q^(j+1) := by
      linear_combination -hinv
    have hw : (1-q^(j+1))^2 = q^(2*(j+1)) * (1-(q⁻¹)^(j+1))^2 := by
      conv_lhs => rw [hz]
      rw [pow_mul, pow_right_comm q 2 (j+1)]
      ring
    rw [factors_succ q j, factors_succ q⁻¹ j, mul_pow, ih, hw, he, pow_add]
    ring))

private abbrev factors_split_inv {K : Type*} [Field K] {q : K} {m j : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (hj : j ≤ m) :
    factors q (m+j) = factors q m * (factors q⁻¹ m / factors q⁻¹ (m-j)) := by
 aesop (add norm -1000 (by
  rw [← reverse_factor_product hq.inv (by omega : m < 2*m+1) hj]
  unfold factors
  rw [Finset.prod_range_add (fun i => 1-q^(i+1)) m j]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have him : i < m := by have := Finset.mem_range.mp hi; omega
  have he : q^(m+i+1) * q^(m-i) = 1 := by
    rw [← pow_add, show m+i+1+(m-i) = 2*m+1 by omega, hq.pow_eq_one]
  rw [inv_pow, eq_inv_of_mul_eq_one_left he]))

abbrev rho_prime_tail {K : Type*} [Field K] {q : K} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) :
    (∑ j ∈ Finset.range (m+1), q^(m+j+1) * factors q (m+j) / factors q j^2) =
      q^(m+1) * factors q m / factors q⁻¹ m := by
 aesop (add norm -1000 (by
  have hm : m < 2*m+1 := by omega
  have hq0 := hq.ne_zero (by omega : 2*m+1 ≠ 0)
  have he : (∑ j ∈ Finset.range (m+1), q^(m+j+1) * factors q (m+j) / factors q j^2) =
      (q^(m+1)*factors q m) * durfeeSum q⁻¹ m 0 := by
    rw [durfeeSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
    rw [factors_split_inv hq hjm, factors_inv_sq hq0, pow_add q (j^2) j,
      show m+j+1 = (m+1)+j by omega, pow_add q (m+1) j]
    simp only [durfeeTerm, add_zero, ← pow_two j, gaussBin, inv_pow]
    field_simp [factors_nonzero hq.inv (show j < 2*m+1 by omega),
      factors_nonzero hq.inv (show m-j < 2*m+1 by omega), pow_ne_zero _ hq0] <;> ring
  rw [he, durfee_rectangle hq.inv (by omega : m+0 < 2*m+1), add_zero, div_eq_mul_inv]))

end MockGauss

namespace MockFinite
open Polynomial

private abbrev weightedPrefix_product {R : Type*} [CommSemiring R]
    (weight num den : ℕ → R) (n : ℕ) :
    (weightedPrefix weight num den n).2 = ∏ j ∈ Finset.range n, num j := by
 aesop (add norm -1000 (by
  induction n with
  | zero => simp [weightedPrefix]
  | succ n ih => simp [weightedPrefix, Finset.prod_range_succ, ih]))

private abbrev shiftedDoubleDen_step {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    shiftedDoubleDen.step q k = (1+q^(2*k+2)) * (1+q^(2*k+3)) := by
 aesop (add norm -1000 (by
  simp [Denominator.step, shiftedDoubleDen, Denominator.factor, Denominator.index,
    Finset.prod_range_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  congr 3 <;> omega))

private abbrev shiftedDouble_scaled_nonzero {F : Type*} [Field F] {a : F} {m : ℕ}
    (h2 : (2 : F) = 0) (ha : IsPrimitiveRoot a (2*(m+1)+1)) (parity index : ℕ → ℕ) :
    (shortSeries parity index shiftedDoubleDen).scaled (2*(m+1)+1) a ≠ 0 := by
 aesop (add norm -1000 (by
  let n := 2*(m+1)+1
  let s := shortSeries parity index shiftedDoubleDen
  have hlen : s.length n = m+2 := by simp [s, shortSeries, shortLength, n]; omega
  have ha0 := ha.ne_zero (by omega : n ≠ 0)
  have hzero : s.denominator.step a m = 0 := by
    change shiftedDoubleDen.step a m = 0
    rw [shiftedDoubleDen_step, show 2*m+3 = n by dsimp [n]; omega, ha.pow_eq_one, one_add_one_eq_two,
      h2, mul_zero]
  have hplus (j : ℕ) (hj : 0 < j) (hjn : j < n) : 1+a^j ≠ 0 := by
    intro he
    apply ha.pow_ne_one_of_pos_of_lt hj.ne' hjn
    linear_combination he - h2
  have hnext : s.denominator.step a (m+1) ≠ 0 := by
    change shiftedDoubleDen.step a (m+1) ≠ 0
    have hpow (j : ℕ) : a^(n+j) = a^j := by rw [pow_add, ha.pow_eq_one, one_mul]
    rw [shiftedDoubleDen_step, show 2*(m+1)+2 = n+1 by omega,
      show 2*(m+1)+3 = n+2 by omega, hpow 1, hpow 2]
    exact mul_ne_zero (hplus 1 (by decide) (by omega)) (hplus 2 (by decide) (by omega))
  have hprod : (∏ j ∈ Finset.range (m+1), s.numeratorStep a j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : s.numeratorStep a j = 1-a^(2*j+1) := by
      simp [s, shortSeries, Series.numeratorStep, Nat.add_comm]
    rw [he]
    exact sub_ne_zero.mpr (ha.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  have hw : s.weight n a (m+1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ ha0)
  let W := weightedPrefix (s.weight n a) (s.numeratorStep a) (s.denominator.step a)
  have hreset : (W (m+1)).1 = 0 := by
    unfold W
    simp only [weightedPrefix, hzero, mul_zero]
  change (W (s.length n)).1 ≠ 0
  rw [hlen]
  change (((W (m+1)).1 + s.weight n a (m+1)*(W (m+1)).2) * s.denominator.step a (m+1)) ≠ 0
  have hW : (W (m+1)).2 = ∏ j ∈ Finset.range (m+1), s.numeratorStep a j :=
    weightedPrefix_product _ _ _ _
  rw [hreset, zero_add, hW]
  exact mul_ne_zero (mul_ne_zero hw hprod) hnext))

abbrev shiftedDouble_series_nonzero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (parity index : ℕ → ℕ) : (shortSeries parity index shiftedDoubleDen).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  cases m with
  | zero =>
    have he : q = 1 := by simpa using hq.pow_eq_one
    subst q
    simp [Series.value, Series.weight, shortSeries, shortLength, Denominator.initialProduct,
      Denominator.index, Denominator.factor, shiftedDoubleDen]
  | succ m =>
    let n := 2*(m+1)+1
    let F := CyclotomicField n (ZMod 2)
    have htwo : (2 : ZMod 2) = 0 := by decide
    letI : NeZero n := ⟨by dsimp [n]; omega⟩
    letI : NeZero (n : ZMod 2) := ⟨by dsimp [n]; push_cast; simp [htwo]⟩
    obtain ⟨a, ha⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (ZMod 2) F
      (Set.mem_singleton n) (NeZero.ne n)
    have h2 : (2 : F) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) F) htwo
    have hn : Odd n := ⟨m+1, rfl⟩
    exact (shortSeries parity index shiftedDoubleDen).value_ne_zero_of_scaled hn hq ha
      (shiftedDouble_scaled_nonzero h2 ha parity index)))

open MockGauss (factors factors_succ factors_nonzero primitive_root_char_two)

private def shiftedLongSeries (parity index : ℕ → ℕ) (alternating : ℕ) : Series :=
  ⟨id, parity, fun _ => index, 1, alternating, oddShiftedDen⟩

private abbrev oddShiftedDen_step {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    oddShiftedDen.step q k = 1+q^(2*k+3) := by
 aesop (add norm -1000 (by
  change (∏ j ∈ Finset.range 1, (1+q^(1+2*(1*k+1+j))))^1 = _
  simp only [Finset.prod_range_one, pow_one, one_mul, add_zero]
  rw [show 1+2*(k+1) = 2*k+3 by omega]))

private abbrev shiftedLong_scaled_tail {F : Type*} [Field F] {a : F} {m : ℕ}
    (h2 : (2 : F) = 0) (ha : IsPrimitiveRoot a (2*m+1)) (hm : 0 < m)
    (parity index : ℕ → ℕ) (alternating : ℕ) :
    let s := shiftedLongSeries parity index alternating
    s.scaled (2*m+1) a = factors a (m+1)^2 * ∑ j ∈ Finset.range (m+1),
      s.weight (2*m+1) a (m+j) * factors a (m+j) / factors a j^2 := by
 aesop (add norm -1000 (by
  let s := shiftedLongSeries parity index alternating
  let n := 2*m+1
  let W := weightedPrefix (s.weight n a) (s.numeratorStep a) (s.denominator.step a)
  have hneg : (-1 : F) = 1 := by linear_combination -h2
  have hnprod (j : ℕ) : (W j).2 = factors a j := by
    unfold W
    rw [weightedPrefix_product, factors]
    apply Finset.prod_congr rfl
    intro i _
    simp [s, Series.numeratorStep, shiftedLongSeries, hneg, Nat.add_comm]
  have hzero : s.denominator.step a (m-1) = 0 := by
    change oddShiftedDen.step a (m-1) = 0
    rw [oddShiftedDen_step, show 2*(m-1)+3 = n by omega,
      ha.pow_eq_one, one_add_one_eq_two, h2]
  have hreset : (W m).1 = 0 := by
    have hw : (W (m-1+1)).1 = 0 := by simp only [W, weightedPrefix, hzero, mul_zero]
    simpa only [Nat.sub_add_cancel hm] using hw
  have hstep (j : ℕ) : s.denominator.step a (m+j) = (1-a^(j+1))^2 := by
    change oddShiftedDen.step a (m+j) = (1-a^(j+1))^2
    rw [oddShiftedDen_step, show 2*(m+j)+3 = n+(j+1)*2 by omega,
      pow_add a n, ha.pow_eq_one, one_mul, pow_mul a (j+1) 2]
    linear_combination a^(j+1)*h2
  have heval (j : ℕ) (hj : j ≤ m+1) : (W (m+j)).1 = factors a j^2 *
      ∑ i ∈ Finset.range j, s.weight n a (m+i) * factors a (m+i) / factors a i^2 := by
    induction j with
    | zero => simp [hreset]
    | succ j ih =>
      change ((W (m+j)).1 + s.weight n a (m+j) * (W (m+j)).2) *
        s.denominator.step a (m+j) = factors a (j+1)^2 *
          ∑ i ∈ Finset.range (j+1), s.weight n a (m+i) * factors a (m+i) / factors a i^2
      rw [ih (by omega), hnprod, hstep, Finset.sum_range_succ, factors_succ, mul_pow]
      field_simp [factors_nonzero ha (show j < n by omega)] <;> ring
  change (W n).1 = _
  conv_lhs => rw [show n = m+(m+1) by omega]
  exact heval (m+1) le_rfl))

private abbrev shiftedLong_nonzero_from_tail {q : ℂ} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (parity index : ℕ → ℕ) (alternating : ℕ)
    (htail : ∀ {F : Type} [Field F] {a : F}, (2 : F) = 0 → IsPrimitiveRoot a (2*m+1) →
      (∑ j ∈ Finset.range (m+1), a^index (m+j) * factors a (m+j) / factors a j^2) ≠ 0) :
    (shiftedLongSeries parity index alternating).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  by_cases hm : m = 0
  · subst m
    have he : q = 1 := by simpa using hq.pow_eq_one
    subst q
    simp [Series.value, Series.weight, shiftedLongSeries, Denominator.initialProduct,
      Denominator.index, Denominator.factor, oddShiftedDen]
  obtain ⟨h2, a, ha⟩ := primitive_root_char_two m
  have hneg : (-1 : CyclotomicField (2*m+1) (ZMod 2)) = 1 := by linear_combination -h2
  apply (shiftedLongSeries parity index alternating).value_ne_zero_of_scaled
    (show Odd (2*m+1) from ⟨m, rfl⟩) hq ha
  rw [shiftedLong_scaled_tail h2 ha (by omega)]
  have hsum : (∑ j ∈ Finset.range (m+1), (shiftedLongSeries parity index alternating).weight
      (2*m+1) a (m+j) * factors a (m+j) / factors a j^2) ≠ 0 := by
    simpa only [Series.weight, shiftedLongSeries, hneg, one_pow, one_mul] using htail h2 ha
  exact mul_ne_zero (pow_ne_zero _ (factors_nonzero ha (by omega))) hsum))

abbrev rho_values_nonzero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (alternatingSeries (fun k => triangularIndex (k+1))).value (2*m+1) q ≠ 0 ∧
      (longSeries (fun k => k+1)).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  constructor
  · change (shiftedLongSeries (fun k => triangularIndex (k+1))
      (fun k => triangularIndex (k+1)) 1).value (2*m+1) q ≠ 0
    apply shiftedLong_nonzero_from_tail hq
    intro F _ a h2 ha
    simp only [triangularIndex, ← Nat.choose_two_right]
    rw [MockGauss.rho_tail_char_two h2 ha]
    exact pow_ne_zero _ (ha.ne_zero (by omega))
  · change (shiftedLongSeries id (fun k => k+1) 0).value (2*m+1) q ≠ 0
    apply shiftedLong_nonzero_from_tail hq
    intro F _ a _ ha
    rw [MockGauss.rho_prime_tail ha]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (ha.ne_zero (by omega)))
      (factors_nonzero ha (by omega))) (factors_nonzero ha.inv (by omega))))

end MockFinite


namespace MockGauss

private def fourthDenom {R : Type*} [CommRing R] (q : R) (k : ℕ) : R :=
  ∏ j ∈ Finset.range k, (1+q^(4*j+4))

private abbrev fourthDenom_char_two {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (q : K) (k : ℕ) : fourthDenom q k = (evenDenom q k)^2 := by
 aesop (add norm -1000 (by
  rw [evenDenom, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [show 4*j+4 = (2*j+2)*2 by omega, pow_mul]
  linear_combination -(q^(2*j+2))*h2))

private def clearedUZero {R : Type*} [CommRing R] (q : R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m+1), (-q)^(k^2) * oddNumerator q k *
    ∏ j ∈ Finset.range (m-k), (1+q^(4*(k+j)+4))

private abbrev eval_clearedUZero {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (clearedUZero (Polynomial.X : Polynomial ℤ) m).eval₂ (Int.castRingHom R) q = clearedUZero q m := by
 aesop (add norm -1000 (by
  let f := Polynomial.eval₂RingHom (Int.castRingHom R) q
  change f (clearedUZero Polynomial.X m) = _
  have hf : f Polynomial.X = q := Polynomial.eval₂_X _ _
  simp only [clearedUZero, oddNumerator, map_sum, map_prod, map_mul, map_pow,
    map_neg, map_add, map_sub, map_one, hf]))

private abbrev clearedUZero_spec {K : Type*} [Field K] (q : K) (m : ℕ)
    (hDen : ∀ k ≤ m, fourthDenom q k ≠ 0) :
    clearedUZero q m =
      (∑ k ∈ Finset.range (m+1), (-q)^(k^2) * oddNumerator q k / fourthDenom q k) *
        fourthDenom q m := by
 aesop (add norm -1000 (by
  unfold clearedUZero
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
  have hprod : fourthDenom q m = fourthDenom q k *
      ∏ j ∈ Finset.range (m-k), (1+q^(4*(k+j)+4)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkm]
    exact Finset.prod_range_add (fun j => 1+q^(4*j+4)) k (m-k)
  rw [hprod, ← mul_assoc, div_mul_cancel₀ _ (hDen k hkm)]))

abbrev U_zero_complex {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (∑ k ∈ Finset.range (m+1), (-q)^(k^2) * oddNumerator q k / fourthDenom q k) ≠ 0 := by
 aesop (add norm -1000 (by
  obtain ⟨h2, x, hx⟩ := primitive_root_char_two m
  have hqDen (k : ℕ) (_ : k ≤ m) : fourthDenom q k ≠ 0 := by
    have he : fourthDenom q k = evenDenom (q^2) k := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← pow_mul, show 4*j+4 = 2*(2*j+2) by omega]
    rw [he]
    exact evenDenom_ne_zero_complex (q_square_primitive hq) k
  have hxDen (k : ℕ) (hk : k ≤ m) : fourthDenom x k ≠ 0 := by
    rw [fourthDenom_char_two h2, evenDenom_char_two h2]
    exact pow_ne_zero _ (factors_nonzero (q_square_primitive hx) (by omega))
  have hxSum := U_second_char_two h2 hx
  intro hz
  have hclear : clearedUZero q m = 0 := by rw [clearedUZero_spec q m hqDen, hz, zero_mul]
  have han := transfer_integral_polynomial_zero (by omega : 0 < 2*m+1) hq hx _
    ((eval_clearedUZero q m).trans hclear)
  rw [eval_clearedUZero, clearedUZero_spec x m hxDen] at han
  apply hxSum
  simpa only [fourthDenom_char_two h2] using (mul_eq_zero.mp han).resolve_right (hxDen m le_rfl)))

end MockGauss

namespace MockFinite

abbrev linear_short_series_nonzero {q : ℂ} {m : ℕ} (hm : 257 ≤ 2*m+1)
    (hq : IsPrimitiveRoot q (2*m+1)) (parity : ℕ → ℕ) (index : ℕ → ℕ → ℕ) :
    (⟨shortLength, parity, index, 2, 0, linearDen⟩ : Series).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let s : Series := ⟨shortLength, parity, index, 2, 0, linearDen⟩
  let a := Complex.exp (2*(Real.pi : ℂ)*Complex.I/(n : ℂ))
  have hn : Odd n := ⟨m, rfl⟩
  have ha : IsPrimitiveRoot a n := Complex.isPrimitiveRoot_exp n hn.pos.ne'
  have hw (j : ℕ) (_ : j ≤ m) : ‖s.weight n a j‖ = 1 := by
    simp [Series.weight, norm_mul, norm_pow, ha.norm'_eq_one hn.pos.ne']
  have he : s.value n a = ∑ j ∈ Finset.range (m+1), s.weight n a j *
      (MockSixth.oddMinus a j / MockSigma.linProd 1 a j) := by
    have hlen : s.length n = m+1 := by
      change (2*m+1+1)/2 = m+1
      omega
    rw [Series.value, hlen]
    apply Finset.sum_congr rfl
    intro j _
    simp [Series.numeratorStep, s, Denominator.initialProduct, Denominator.index, Denominator.factor,
      linearDen, MockSixth.oddMinus, MockSigma.linProd,
      Nat.add_comm, mul_div_assoc]
  have hnonzero : s.value n a ≠ 0 := by
    rw [he]
    exact MockSixth.sixth_weighted_nonzero_at_exp hm (s.weight n a) hw
  apply s.value_ne_zero_of_scaled hn hq ha
  intro hz
  exact hnonzero (by rw [← s.scaled_quotient hn ha.pow_eq_one (by norm_num), hz, zero_div])))

abbrev sixth_linear_values_nonzero {q : ℂ} {m : ℕ} (hm : 257 ≤ 2*m+1)
    (hq : IsPrimitiveRoot q (2*m+1)) :
    (shortSeries id id linearDen).value (2*m+1) q ≠ 0 ∧
    (shortSeries id (fun _ => 0) linearDen).value (2*m+1) q ≠ 0 ∧
    (reciprocalSeries lowerIndex).value (2*m+1) q ≠ 0 ∧
    (reciprocalSeries triangularIndex).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  exact ⟨linear_short_series_nonzero hm hq _ _, linear_short_series_nonzero hm hq _ _,
    linear_short_series_nonzero hm hq _ _, linear_short_series_nonzero hm hq _ _⟩))

end MockFinite

namespace MockEighthPairs

open Real Finset

noncomputable def oddRatio (a x : ℝ) : ℝ := sin (2*x-a) / cos x

noncomputable def evenRatio (a x : ℝ) : ℝ := sin (2*x-a) / sin x

noncomputable def pairRatio (a y : ℝ) : ℝ := oddRatio a (y-a) * evenRatio a y

private abbrev cos_pos_quarter {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/4) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

private abbrev sin_mono_quarter {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π/2) :
    sin x ≤ sin y := by
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy hxy

private abbrev den_pair_eq (a y : ℝ) :
    2*(cos (y-a)*sin y) = sin (2*y-a)+sin a := by
 aesop (add norm -1000 (by
  calc
    _ = sin (y+(y-a))+sin (y-(y-a)) := by
      rw [sin_add y (y-a), sin_sub y (y-a)]
      ring
    _ = _ := by
      rw [show y+(y-a) = 2*y-a by ring, show y-(y-a) = a by ring]))

private abbrev pairRatio_factor {a y : ℝ} (ha : 0 < a) (hy : 2*a ≤ y) (hy' : y ≤ π/4) :
    pairRatio a y = 2*sin (2*y-3*a)*(sin (2*y-a)/(sin (2*y-a)+sin a)) := by
 aesop (add norm -1000 (by
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc := cos_pos_quarter (x := y-a) (by linarith) (by linarith)
  have hden := den_pair_eq a y
  have hsum : 0 < sin (2*y-a)+sin a := by rw [← hden]; positivity
  unfold pairRatio oddRatio evenRatio
  rw [show 2*(y-a)-a = 2*y-3*a by ring]
  field_simp [hs.ne', hc.ne', hsum.ne']
  linear_combination -sin (2*y-3*a)*sin (2*y-a)*hden))

abbrev pairRatio_mono {a x y : ℝ} (ha : 0 < a) (hx : 2*a ≤ x) (hxy : x ≤ y) (hy : y ≤ π/4) :
    pairRatio a x ≤ pairRatio a y := by
 aesop (add norm -1000 (by
  have hs₀ : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hs₁ : 0 ≤ sin (2*x-a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hs₂ : 0 ≤ sin (2*y-a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hs₃ : 0 ≤ sin (2*x-3*a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hs : sin (2*x-a) ≤ sin (2*y-a) := sin_mono_quarter (by linarith) (by linarith) (by linarith)
  have hq : sin (2*x-a)/(sin (2*x-a)+sin a) ≤ sin (2*y-a)/(sin (2*y-a)+sin a) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hs hs₀.le]
  have hf : 2*sin (2*x-3*a) ≤ 2*sin (2*y-3*a) :=
    mul_le_mul_of_nonneg_left (sin_mono_quarter (by linarith) (by linarith) (by linarith)) (by norm_num)
  have hs₄ : 0 ≤ sin (2*y-3*a) := hs₃.trans (sin_mono_quarter (by linarith) (by linarith) (by linarith))
  rw [pairRatio_factor ha hx (hxy.trans hy), pairRatio_factor ha (hx.trans hxy) hy]
  exact mul_le_mul hf hq (by positivity) (by positivity)))

abbrev pairRatio_early {a y : ℝ} (ha : 0 < a) (hy : 2*a ≤ y) (hy' : y ≤ π/16) : pairRatio a y ≤ 4/5 := by
 aesop (add norm -1000 (by
  have hp : 0 ≤ sin (2*y-3*a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hs : 0 ≤ sin (2*y-a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hu : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hr : sin (2*y-a)/(sin (2*y-a)+sin a) ≤ 1 :=
    (div_le_one (add_pos_of_nonneg_of_pos hs hu)).mpr (by linarith)
  rw [pairRatio_factor ha hy (by linarith [pi_pos])]
  calc
    _ ≤ 2*sin (2*y-3*a) := mul_le_of_le_one_right (by positivity) hr
    _ ≤ _ := by linarith [sin_le (x := 2*y-3*a) (by linarith), pi_lt_d2]))

abbrev pairRatio_late {a y : ℝ} (ha : 0 < a) (ha' : a ≤ π/72) (ha'' : a ≤ 1/50)
    (hy : 3*π/16 ≤ y) (hy' : y ≤ π/4) : 7/5 ≤ pairRatio a y := by
 aesop (add norm -1000 (by
  have hc := cos_pos_quarter (x := y-a) (by linarith [pi_pos]) (by linarith)
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hden : cos (y-a)*sin y ≤ 51/100 := by
    linarith [den_pair_eq a y, sin_le_one (2*y-a), sin_le ha.le]
  have hh : sin (π/3) ≤ sin (2*(y-a)-a) := sin_mono_quarter
    (by positivity) (by linarith) (by linarith)
  have hk : sin (π/3) ≤ sin (2*y-a) := sin_mono_quarter
    (by positivity) (by linarith) (by linarith)
  rw [sin_pi_div_three] at hh hk
  have hsq : (sqrt 3/2)^2 = 3/4 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hn : 3/4 ≤ sin (2*(y-a)-a)*sin (2*y-a) := by
    rw [← hsq, pow_two]
    exact mul_le_mul hh hk (by positivity) ((by positivity : 0 ≤ sqrt 3/2).trans hh)
  unfold pairRatio oddRatio evenRatio
  rw [div_mul_div_comm]
  apply (le_div_iff₀ (mul_pos hc hs)).mpr
  linarith))

abbrev oddRatio_le_sin {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hx' : x ≤ π/4) :
    oddRatio a x ≤ 2*sin x := by
 aesop (add norm -1000 (by
  have hc := cos_pos_quarter (ha.trans hx) hx'
  apply (div_le_iff₀ hc).mpr
  rw [← sin_two_mul]
  exact sin_mono_quarter (by linarith) (by linarith) (by linarith)))

abbrev evenRatio_bounds {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (hx' : x ≤ π/4) :
    1 ≤ evenRatio a x ∧ evenRatio a x ≤ 2 := by
 aesop (add norm -1000 (by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (ha.trans_le hx) (by linarith [pi_pos])
  constructor
  · apply (le_div_iff₀ hs).mpr
    rw [one_mul]
    exact sin_mono_quarter (by linarith) (by linarith) (by linarith)
  · apply (div_le_iff₀ hs).mpr
    have h := sin_mono_quarter (show 0 ≤ 2*x-a by linarith) (show 2*x-a ≤ 2*x by linarith)
      (show 2*x ≤ π/2 by linarith)
    rw [sin_two_mul] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (cos_le_one x))))

private abbrev sum_pairs (R : ℕ → ℝ) (L : ℕ) :
    (∑ j ∈ range (2*L), R (j+1)) = ∑ j ∈ range L, (R (2*j+1)+R (2*j+2)) := by
 aesop (add norm -1000 (by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2*(L+1) = 2*L+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ (fun j => R (2*j+1)+R (2*j+2)), ih]
    ring))

private abbrev pair_middle_number {n : ℕ} (hn : 257 ≤ n) :
    sqrt (n : ℝ)*(5/7 : ℝ)^(n/16-1) ≤ 1/5 := by
 aesop (add norm -1000 (by
  let k := n/16-1
  have hk : 15 ≤ k := by omega
  have hnc : (n : ℝ) ≤ 17*((k : ℝ)+1) := by
    exact_mod_cast (show n ≤ 17*(k+1) by omega)
  have hf := MockSixth.affine_geometric_bound (u := 25/49) (C := 1/425)
    (by norm_num) (by norm_num) hk (by decide) (by norm_num)
  have hg := mul_le_mul_of_nonneg_right hnc (pow_nonneg (by norm_num : (0:ℝ) ≤ 25/49) k)
  have hs : (sqrt (n : ℝ)*(5/7 : ℝ)^k)^2 = (n : ℝ)*(25/49 : ℝ)^k := by
    rw [mul_pow, sq_sqrt (by positivity), pow_right_comm _ k 2]
    norm_num
  change sqrt (n : ℝ)*(5/7 : ℝ)^k ≤ 1/5
  nlinarith [show 0 ≤ sqrt (n : ℝ)*(5/7 : ℝ)^k by positivity]))

set_option maxRecDepth 2500 in
set_option maxHeartbeats 900000 in
abbrev normalized_eighth_pair_bound {n m : ℕ} {R : ℕ → ℝ} (hnm : n = 2*m+1) (hn : 257 ≤ n)
    (hR : ∀ j ≤ m, 0 < R j) (hzero : R 0 = 1) (hend : R m = 1/sqrt (n : ℝ))
    (hodd : ∀ j, 1 ≤ j → j ≤ m → Odd j → R j / R (j-1) =
      oddRatio (π/(2*(n : ℝ))) ((j : ℝ)*(π/(2*(n : ℝ)))))
    (heven : ∀ j, 1 ≤ j → j ≤ m → Even j → R j / R (j-1) =
      evenRatio (π/(2*(n : ℝ))) ((j : ℝ)*(π/(2*(n : ℝ))))) :
    (∑ j ∈ range m, R (j+1)) < 1 := by
 aesop (add norm -1000 (by
  let a := π/(2*(n : ℝ))
  let L := m/2
  let J := n/16
  let d := (3*n+15)/16-1
  let E := fun j => R (2*j)
  let P := fun j => R (2*j+1)+E (j+1)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnc : (257 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; positivity
  have han : 2*(n : ℝ)*a = π := by dsimp [a]; field_simp
  have ha72 : a ≤ π/72 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).mpr
    have hz : 0 ≤ (n : ℝ)-36 := by linarith
    nlinarith only [mul_nonneg hz pi_pos.le]
  have ha50 : a ≤ 1/50 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).mpr
    linarith [pi_le_four]
  have hJ : 16 ≤ J := by omega
  have hJd : J ≤ d := by omega
  have hdL : d < L := by omega
  have hdgap : J-1 ≤ L-d := by omega
  have hroot : 0 < sqrt (n : ℝ) := sqrt_pos.2 hn0
  have hroot16 : (16 : ℝ) ≤ sqrt (n : ℝ) := by nlinarith [sq_sqrt hn0.le]
  have harg (j : ℕ) (hj : j ≤ m) : (j : ℝ)*a ≤ π/4 := by
    have hc : 2*(j : ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    nlinarith only [han, mul_le_mul_of_nonneg_right hc ha.le]
  have harg0 (j : ℕ) (hj : 1 ≤ j) : a ≤ (j : ℝ)*a := by
    have hc : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc ha.le
  have hargE (j : ℕ) (hj : j ≤ 2*J) : (j : ℝ)*a ≤ π/16 := by
    have hc : 8*(j : ℝ) ≤ n := by exact_mod_cast (show 8*j ≤ n by omega)
    nlinarith only [han, mul_le_mul_of_nonneg_right hc ha.le]
  have hargD (j : ℕ) (hj : d < j) : 3*π/16 ≤ (2*(j : ℝ))*a := by
    have hc : 3*(n : ℝ) ≤ 16*(j : ℝ) := by exact_mod_cast (show 3*n ≤ 16*j by omega)
    nlinarith only [han, mul_le_mul_of_nonneg_right hc ha.le]
  have hE (j : ℕ) (hj : j ≤ L) : 0 < E j := hR _ (by omega)
  have ho (i : ℕ) (hi : 2*i+1 ≤ m) : R (2*i+1)/E i = oddRatio a ((2*(i : ℝ)+1)*a) := by
    simpa [E, a] using hodd (2*i+1) (by omega) hi ⟨i, by omega⟩
  have he (i : ℕ) (hi : i < L) : E (i+1)/R (2*i+1) = evenRatio a ((2*((i : ℝ)+1))*a) := by
    have hj := heven (2*(i+1)) (by omega) (by omega) ⟨i+1, by omega⟩
    rw [show 2*(i+1)-1 = 2*i+1 by omega] at hj
    simpa [E, a] using hj
  have hEratio (i : ℕ) (hi : i < L) : E (i+1)/E i = pairRatio a (2*((i : ℝ)+1)*a) := by
    have hmid := (hR (2*i+1) (by omega)).ne'
    calc
      _ = (R (2*i+1) / E i) * (E (i+1) / R (2*i+1)) := by
        field_simp [hmid, (hE i (by omega)).ne']
      _ = _ := by
        rw [ho i (by omega), he i hi, pairRatio, show 2*((i : ℝ)+1)*a-a = (2*(i : ℝ)+1)*a by ring]
  have hElate (i : ℕ) (hi : d ≤ i) (hi' : i < L) : E i ≤ (5/7)*E (i+1) := by
    have hu : 2*((i : ℝ)+1)*a ≤ π/4 := by
      simpa using harg (2*(i+1)) (by omega)
    have hl : 3*π/16 ≤ 2*((i : ℝ)+1)*a := by simpa using hargD (i+1) (by omega)
    have hb := pairRatio_late ha ha72 ha50 hl hu
    rw [← hEratio i hi'] at hb
    have hc := (le_div_iff₀ (hE i (by omega))).mp hb
    linarith
  have hEearly (i : ℕ) (hi : i < J) : E (i+1) ≤ (4/5)*E i := by
    have hx : 2*a ≤ 2*((i : ℝ)+1)*a := by nlinarith [show 0 ≤ (i : ℝ) by positivity]
    have hu : 2*((i : ℝ)+1)*a ≤ π/16 := by
      simpa using hargE (2*(i+1)) (by omega)
    have hb := pairRatio_early ha hx hu
    rw [← hEratio i (by omega)] at hb
    exact (div_le_iff₀ (hE i (by omega))).mp hb
  have hEmono (i k : ℕ) (hik : i ≤ k) (hk : k < L) :
      E (i+1)/E i ≤ E (k+1)/E k := by
    rw [hEratio i (by omega), hEratio k hk]
    have hcast : (i : ℝ) ≤ k := by exact_mod_cast hik
    apply pairRatio_mono ha (by nlinarith [show 0 ≤ (i : ℝ) by positivity])
      (by gcongr)
    simpa using harg (2*(k+1)) (by omega)
  have hpair (i : ℕ) (hi : i < L) : P i ≤ 2*E (i+1) := by
    have hr := (evenRatio_bounds ha (harg0 (2*(i+1)) (by omega)) (harg (2*(i+1)) (by omega))).1
    have htr := he i hi
    rw [show ((2*(i+1) : ℕ) : ℝ)*a = 2*((i : ℝ)+1)*a by push_cast; ring] at hr
    rw [← htr] at hr
    have ht := (le_div_iff₀ (hR (2*i+1) (by omega))).mp hr
    dsimp [P]
    linarith
  have hR1 : R 1 ≤ 2/(n : ℝ) := by
    have hr := ho 0 (by omega)
    norm_num [E, hzero] at hr
    rw [hr]
    change sin (2*a-a)/cos a ≤ 2/(n : ℝ)
    rw [show 2*a-a = a by ring]
    have hca := cos_pos_quarter ha.le (by linarith)
    have hca' : (4/5 : ℝ) ≤ cos a := by
      have ht := one_sub_sq_div_two_le_cos (x := a)
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha50)]
    have hx : a ≤ (8/5)/(n : ℝ) := by
      apply (le_div_iff₀ hn0).mpr
      nlinarith only [han, pi_lt_d2]
    calc
      _ ≤ a / cos a := div_le_div_of_nonneg_right (sin_le ha.le) hca.le
      _ ≤ ((8/5)/(n : ℝ))/(4/5) :=
        (div_le_div_of_nonneg_left ha.le (by norm_num) hca').trans
          (div_le_div_of_nonneg_right hx (by norm_num))
      _ = _ := by ring
  have hE1 : E 1 ≤ 4/(n : ℝ) := by
    have h := (evenRatio_bounds ha (harg0 2 (by omega)) (harg 2 (by omega))).2
    have heq := he 0 (by omega)
    norm_num at heq h
    have hf := (div_le_iff₀ (hR 1 (by omega))).mp (heq.trans_le h)
    calc
      _ ≤ 2*R 1 := hf
      _ ≤ 2*(2/(n : ℝ)) := mul_le_mul_of_nonneg_left hR1 (by norm_num)
      _ = _ := by ring
  have hEL : E L ≤ 1/sqrt (n : ℝ) := by
    rw [← hend]
    by_cases hz : 2*L = m
    · simp [E, hz]
    · have hm : 2*L+1 = m := by omega
      have hr := ho L (by omega)
      rw [hm] at hr
      have hc := cos_pos_quarter (by positivity : 0 ≤ (m : ℝ)*a) (harg m le_rfl)
      have hsin : cos ((m : ℝ)*a) ≤ sin (2*((m : ℝ)*a)-a) := by
        rw [← sin_pi_div_two_sub]
        apply sin_mono_quarter (by linarith [harg m le_rfl]) _ (by linarith [harg m le_rfl])
        have hnm' : (n : ℝ) ≤ 3*(m : ℝ)-1 := by
          have ht : n+1 ≤ 3*m := by omega
          have hh : (n : ℝ)+1 ≤ 3*(m : ℝ) := by exact_mod_cast ht
          linarith
        nlinarith only [han, mul_le_mul_of_nonneg_right hnm' ha.le]
      have hM : oddRatio a ((2*(L : ℝ)+1)*a) = oddRatio a ((m : ℝ)*a) := by
        rw [← hm]
        push_cast
        rfl
      rw [hM] at hr
      have h : 1 ≤ R m/E L := by
        rw [hr]
        apply (le_div_iff₀ hc).mpr
        simpa only [one_mul] using hsin
      simpa only [one_mul] using (le_div_iff₀ (hE L le_rfl)).mp h
  have hElast (j : ℕ) (hj : j ≤ L-d) : E (L-j) ≤ E L*(5/7 : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (5/7)*E (L-j) := by
          have hj' := hElate (L-(j+1)) (by omega) (by omega)
          rwa [show L-(j+1)+1 = L-j by omega] at hj'
        _ ≤ (5/7)*(E L*(5/7 : ℝ)^j) := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hEfirst (j : ℕ) (hj : j < J) : E (j+1) ≤ E 1*(4/5 : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (4/5)*E (j+1) := hEearly (j+1) (by omega)
        _ ≤ (4/5)*(E 1*(4/5 : ℝ)^j) := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hmidJ : (n : ℝ)*E J ≤ 1/5 := by
    have hp := hEfirst (J-1) (by omega)
    rw [show J-1+1=J by omega] at hp
    have hpow := MockSixth.power_decreases (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
      (show 15 ≤ J-1 by omega)
    calc
      _ ≤ (n : ℝ)*(E 1*(4/5 : ℝ)^(J-1)) := mul_le_mul_of_nonneg_left hp hn0.le
      _ ≤ (n : ℝ)*((4/(n : ℝ))*(4/5 : ℝ)^15) := mul_le_mul_of_nonneg_left
        (mul_le_mul hE1 hpow (pow_nonneg (by norm_num) _) (by positivity)) hn0.le
      _ = 4*(4/5 : ℝ)^15 := by field_simp
      _ ≤ _ := by norm_num
  have hmidD : (n : ℝ)*E d ≤ 1/5 := by
    have hp := hElast (L-d) le_rfl
    rw [show L-(L-d)=d by omega] at hp
    have hpow := MockSixth.power_decreases (by norm_num : (0:ℝ) ≤ 5/7) (by norm_num) hdgap
    have heq : (n : ℝ)*(1/sqrt (n : ℝ)) = sqrt (n : ℝ) := by field_simp [hroot.ne']; exact (sq_sqrt hn0.le).symm
    calc
      _ ≤ (n : ℝ)*(E L*(5/7 : ℝ)^(L-d)) := mul_le_mul_of_nonneg_left hp hn0.le
      _ ≤ (n : ℝ)*((1/sqrt (n : ℝ))*(5/7 : ℝ)^(J-1)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hEL hpow (pow_nonneg (by norm_num) _) (by positivity)) hn0.le
      _ = sqrt (n : ℝ)*(5/7 : ℝ)^(J-1) := by rw [← mul_assoc, heq]
      _ ≤ _ := pair_middle_number hn
  have hfront : (∑ i ∈ range J, P i) ≤ 32/(n : ℝ) := by
    have hpair' (i : ℕ) (hi : i < J-1) : P (i+1) ≤ (6/5)*E (i+1) := by
      have hh : oddRatio a ((2*((i+1 : ℕ) : ℝ)+1)*a) ≤ 2/5 := by
        have hx : (2*((i+1 : ℕ) : ℝ)+1)*a ≤ π/16 := by simpa using hargE (2*(i+1)+1) (by omega)
        have hy : a ≤ (2*((i+1 : ℕ) : ℝ)+1)*a := by simpa using harg0 (2*(i+1)+1) (by omega)
        have ht := oddRatio_le_sin ha.le hy (by linarith [pi_pos])
        linarith [sin_le (x := (2*((i+1 : ℕ) : ℝ)+1)*a) (by positivity), pi_lt_d2]
      rw [← ho (i+1) (by omega)] at hh
      have ho' := (div_le_iff₀ (hE (i+1) (by omega))).mp hh
      have he' := hEearly (i+1) (by omega)
      dsimp [P]
      linarith
    have hgeom := MockRatioBounds.partial_sum_geometric (R := fun i => E (i+1)) (a := J-1)
      (hE 1 (by omega)).le (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num) (fun i hi => hEearly (i+1) (by omega))
    have hsum := sum_le_sum (fun i hi => hpair' i (mem_range.mp hi))
    rw [← mul_sum] at hsum
    have hf : P 0 ≤ 2*E 1 := hpair 0 (by omega)
    have hjEq : J = J-1+1 := by omega
    conv_lhs => rw [hjEq, sum_range_succ']
    calc
      _ ≤ (6/5)*(E 1/(1-(4/5 : ℝ)))+2*E 1 := add_le_add
        (hsum.trans (mul_le_mul_of_nonneg_left hgeom (by norm_num))) hf
      _ = 8*E 1 := by ring
      _ ≤ 8*(4/(n : ℝ)) := mul_le_mul_of_nonneg_left hE1 (by norm_num)
      _ = _ := by ring
  have hmid : (∑ i ∈ range (d-J), P (J+i)) ≤ 1/5 := by
    have hterm (i : ℕ) (hi : i < d-J) : P (J+i) ≤ 2*max (E J) (E d) :=
      (hpair _ (by omega)).trans (mul_le_mul_of_nonneg_left
        (MockRatioBounds.value_le_max_endpoints (fun k hk => hE k (by omega))
          (fun k l _ hkl hl => hEmono k l hkl (by omega)) (by omega) (by omega)) (by norm_num))
    have hle := sum_le_sum (fun i hi => hterm i (mem_range.mp hi))
    rw [sum_const, card_range, nsmul_eq_mul] at hle
    have hnum : 2*((d-J : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2*(d-J) ≤ n by omega)
    have hm' : (n : ℝ)*max (E J) (E d) ≤ 1/5 := by
      by_cases hz : E J ≤ E d
      · simpa [max_eq_right hz] using hmidD
      · simpa [max_eq_left (le_of_not_ge hz)] using hmidJ
    exact hle.trans (by
      rw [← mul_assoc, mul_comm ((d-J : ℕ) : ℝ) (2 : ℝ)]
      exact (mul_le_mul_of_nonneg_right hnum ((hE J (by omega)).le.trans (le_max_left _ _))).trans hm')
  have hback : (∑ i ∈ range (L-d), P (d+i)) ≤ 7/sqrt (n : ℝ) := by
    have hsum : (∑ i ∈ range (L-d), E (d+i+1)) ≤ E L/(1-(5/7 : ℝ)) := by
      rw [← sum_range_reflect (fun i => E (d+i+1))]
      have hh := MockRatioBounds.partial_sum_geometric (R := fun i => E (L-i)) (a := L-d)
        (by simpa only [Nat.sub_zero] using (hE L le_rfl).le) (by norm_num : (0:ℝ) ≤ 5/7) (by norm_num)
        (fun i hi => by
          have he' := hElate (L-(i+1)) (by omega) (by omega)
          rwa [show L-(i+1)+1=L-i by omega] at he')
      have heq : (∑ i ∈ range (L-d), E (d+((L-d)-1-i)+1)) = ∑ i ∈ range (L-d), E (L-i) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        congr 1
        omega
      rw [heq]
      simpa only [Nat.sub_zero] using hh
    have hpart := sum_le_sum (fun i (hi : i ∈ range (L-d)) => hpair (d+i) (by have := mem_range.mp hi; omega))
    rw [← mul_sum] at hpart
    have ht : 2*(E L/(1-(5/7 : ℝ))) ≤ 7/sqrt (n : ℝ) := by
      calc
        _ = 7*E L := by ring
        _ ≤ 7*(1/sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hEL (by norm_num)
        _ = _ := by ring
    exact hpart.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans ht)
  have hsum : (∑ j ∈ range (2*L), R (j+1)) ≤ 32/(n : ℝ)+1/5+7/sqrt (n : ℝ) := by
    rw [sum_pairs]
    change (∑ i ∈ range L, P i) ≤ _
    conv_lhs => rw [show L = J+(d-J)+(L-d) by omega]
    rw [sum_range_add P (J+(d-J)), sum_range_add P J, show J+(d-J)=d by omega]
    exact add_le_add (add_le_add hfront hmid) hback
  have hlast : (∑ j ∈ range m, R (j+1)) ≤ 32/(n : ℝ)+1/5+8/sqrt (n : ℝ) := by
    have hs : 32/(n : ℝ)+1/5+7/sqrt (n : ℝ)+1/sqrt (n : ℝ) =
        32/(n : ℝ)+1/5+8/sqrt (n : ℝ) := by
      rw [add_assoc, ← add_div]
      norm_num
    rw [← hs]
    by_cases heq : m = 2*L
    · rw [heq]
      exact hsum.trans (le_add_of_nonneg_right (by positivity))
    · rw [show m=2*L+1 by omega, sum_range_succ, show 2*L+1=m by omega, hend]
      exact add_le_add hsum le_rfl
  have hfr : 32/(n : ℝ) ≤ 32/257 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnc
  have hba : 8/sqrt (n : ℝ) ≤ 8/16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hroot16
  linarith only [hlast, hfr, hba]))

end MockEighthPairs

namespace MockEighthPairs

open Real Finset
open MockSigma (linProd)
open MockSixth (oddMinus)
open MockGauss (fourthDenom)

private abbrev outer_coprime (m : ℕ) : m.Coprime (2*m+1) := by
 aesop (add norm -1000 (by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h : (2*m+1)-2*m=1 := by omega
  simpa only [h] using Nat.dvd_sub (Nat.gcd_dvd_right m (2*m+1))
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left m (2*m+1)) 2)))

private abbrev inner_coprime (m : ℕ) : (m+1).Coprime (2*m+1) := by
 aesop (add norm -1000 (by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h : 2*(m+1)-(2*m+1)=1 := by omega
  simpa only [h] using Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left (m+1) (2*m+1)) 2)
    (Nat.gcd_dvd_right (m+1) (2*m+1))))

private noncomputable def alternatingRoot (m : ℕ) : ℂ :=
  (Complex.exp (2*(Real.pi : ℂ)*Complex.I/((2*m+1 : ℕ) : ℂ))^m)^(m+1)

private abbrev alternatingRoot_spec (m : ℕ) :
    IsPrimitiveRoot (alternatingRoot m) (2*m+1) :=
  (((Complex.isPrimitiveRoot_exp (2*m+1) (by omega)).pow_of_coprime m
    (outer_coprime m)).pow_of_coprime (m+1) (inner_coprime m))

private abbrev fourth_as_linear {q Q : ℂ} (hq : q^2 = Q) (k : ℕ) :
    fourthDenom q k = linProd 1 (Q^2) k := by
 aesop (add norm -1000 (by
  apply Finset.prod_congr rfl
  intro i _
  simp only [one_mul]
  rw [← hq, ← pow_mul, ← pow_mul, show 2*(2*(i+1)) = 4*i+4 by omega]))

private abbrev fourth_ne_zero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) (k : ℕ) :
    fourthDenom q k ≠ 0 := by
 aesop (add norm -1000 (by
  rw [fourth_as_linear (Q := q^2) rfl]
  exact MockSixth.linearPlus_ne_zero
    (MockSigma.primitive_square (MockSigma.primitive_square hq)) k))

private abbrev reverse_u_norm_ratio {q : ℂ} {m k : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (hk : k < m) :
    ‖oddMinus q k / fourthDenom q k‖ / ‖oddMinus q (k+1) / fourthDenom q (k+1)‖ =
      ‖1+q^(4*k+4)‖ / ‖1-q^(2*k+1)‖ := by
 aesop (add norm -1000 (by
  have hp : oddMinus q (k+1) = oddMinus q k*(1-q^(2*k+1)) := by
    simp only [oddMinus, Finset.prod_range_succ]
  have hd : fourthDenom q (k+1) = fourthDenom q k*(1+q^(4*k+4)) := by
    simp only [fourthDenom, Finset.prod_range_succ]
  have hnum := norm_ne_zero_iff.mpr (MockSixth.oddMinus_ne_zero hq hk.le)
  have hden := norm_ne_zero_iff.mpr (fourth_ne_zero hq k)
  have hnumStep : ‖1-q^(2*k+1)‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm)
  have hdenStep : ‖1+q^(4*k+4)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro h
    exact fourth_ne_zero hq (k+1) (by rw [hd, h, mul_zero])
  rw [hp, hd, norm_div, norm_div, norm_mul, norm_mul]
  field_simp))

private abbrev alternating_phase_powers {Q : ℂ} {a : ℝ}
    (hQ : Q = -Complex.exp (Complex.I*((-2*a : ℝ) : ℂ))) (j : ℕ) :
    Q^j = (-1 : ℂ)^j * Complex.exp (Complex.I*((-2*(j : ℝ)*a : ℝ) : ℂ)) := by
 aesop (add norm -1000 (by
  rw [hQ, neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  congr 2 <;> ring))

private abbrev phase_at_order (m : ℕ) :
    (alternatingRoot m)^2 = -Complex.exp
      (Complex.I*((-2*(π/(2*((2*m+1 : ℕ) : ℝ))) : ℝ) : ℂ)) := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let a := π/(2*(n : ℝ))
  let b := Complex.exp (2*(π : ℂ)*Complex.I/(n : ℂ))
  let Q := b^m
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hQ : IsPrimitiveRoot Q n := (Complex.isPrimitiveRoot_exp n (by omega)).pow_of_coprime m (outer_coprime m)
  have hsq : (alternatingRoot m)^2 = Q := by
    change (Q^(m+1))^2 = Q
    rw [← pow_mul, show (m+1)*2=n+1 by omega, pow_succ, hQ.pow_eq_one, one_mul]
  have hpow (j : ℕ) : b^j = Complex.exp (Complex.I*((4*(j : ℝ)*a : ℝ) : ℂ)) := by
    unfold b a
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hna : 2*(n : ℝ)*a = π := by dsimp [a]; field_simp
  have hcn : (n : ℝ) = 2*(m : ℝ)+1 := by simp [n]
  change (alternatingRoot m)^2 = -Complex.exp (Complex.I*((-2*a : ℝ) : ℂ))
  rw [hsq, show Q=b^m by rfl, hpow,
    show 4*(m : ℝ)*a = -2*a+π by nlinarith only [hna, congrArg (· * (2*a)) hcn],
    Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (π : ℂ), Complex.exp_pi_mul_I, mul_neg_one]))

set_option maxHeartbeats 600000 in
abbrev eighth_weighted_nonzero_at_alternating {m : ℕ} (hm : 257 ≤ 2*m+1) (weight : ℕ → ℂ)
    (hw : ∀ j ≤ m, ‖weight j‖ = 1) :
    (∑ j ∈ Finset.range (m+1), weight j *
      (oddMinus (alternatingRoot m) j / fourthDenom (alternatingRoot m) j)) ≠ 0 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let a := π/(2*(n : ℝ))
  let q := alternatingRoot m
  let Q := q^2
  let R := fun j => ‖oddMinus q (m-j) / fourthDenom q (m-j)‖ / sqrt (n : ℝ)
  have hn : n ≠ 0 := by omega
  have ha : 0 < a := by dsimp [a, n]; positivity
  have hna : 2*(n : ℝ)*a = π := by dsimp [a]; field_simp
  have hq : IsPrimitiveRoot q n := alternatingRoot_spec m
  have hQ : IsPrimitiveRoot Q n := MockSigma.primitive_square hq
  have hqphase : Q = -Complex.exp (Complex.I*((-2*a : ℝ) : ℂ)) := phase_at_order m
  have hs : 0 < sqrt (n : ℝ) := sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hnorm : ‖oddMinus q m‖ = sqrt (n : ℝ) := by
    simpa [n, oddMinus] using MockSigma.oddProduct_half_norm_minus hq
  have hden : ‖fourthDenom q m‖ = 1 := by
    rw [fourth_as_linear (Q := Q) rfl]
    exact MockSigma.linProd_half_norm_plus (MockSigma.primitive_square hQ)
  have hR (j : ℕ) (hj : j ≤ m) : 0 < R j := by
    exact div_pos (norm_pos_iff.mpr (div_ne_zero (MockSixth.oddMinus_ne_zero hq (by omega))
      (fourth_ne_zero hq _))) hs
  have hzero : R 0 = 1 := by simp [R, hnorm, hden, hs.ne']
  have hend : R m = 1/sqrt (n : ℝ) := by simp [R, oddMinus, fourthDenom]
  have hstep (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      R j / R (j-1) = ‖1+Q^(2*j-1)‖ / ‖1-Q^j‖ := by
    let k := m-j
    have hkm : k < m := by omega
    have hkr : m-(j-1) = k+1 := by omega
    have hd : ‖oddMinus q (k+1)/fourthDenom q (k+1)‖ ≠ 0 := norm_ne_zero_iff.mpr
      (div_ne_zero (MockSixth.oddMinus_ne_zero hq (by omega)) (fourth_ne_zero hq _))
    have hcancel (u v : ℝ) (hv : v ≠ 0) :
        (u/sqrt (n : ℝ))/(v/sqrt (n : ℝ)) = u/v := by
      field_simp [hs.ne', hv]
    change (‖oddMinus q k/fourthDenom q k‖/sqrt (n : ℝ)) /
      (‖oddMinus q (m-(j-1))/fourthDenom q (m-(j-1))‖/sqrt (n : ℝ)) = _
    rw [hkr, hcancel _ _ hd, reverse_u_norm_ratio hq hkm]
    have hu : q^(4*k+4) = (Q⁻¹)^(2*j-1) := by
      rw [show q^(4*k+4) = Q^(2*(k+1)) by
        change q^(4*k+4) = (q^2)^(2*(k+1))
        rw [← pow_mul, show 2*(2*(k+1)) = 4*k+4 by omega],
        show 2*(k+1) = n-(2*j-1) by omega,
        MockSigma.inverse_power_of_order hQ.pow_eq_one (hQ.ne_zero hn) (by omega)]
    have hv : q^(2*k+1) = (q⁻¹)^(2*j) := by
      rw [show 2*k+1 = n-2*j by omega,
        MockSigma.inverse_power_of_order hq.pow_eq_one (hq.ne_zero hn) (by omega)]
    have hu' := MockSigma.norm_inverse_factor (one_mul (1 : ℂ)) norm_one (hQ.norm'_eq_one hn) (2*j-1)
    have hv' := MockSigma.norm_inverse_factor (by norm_num : (-1 : ℂ)*(-1)=1) (by simp) (hq.norm'_eq_one hn) (2*j)
    simp only [one_mul] at hu'
    simp only [neg_one_mul, ← sub_eq_add_neg] at hv'
    rw [hu, hv, show Q^j = q^(2*j) from (pow_mul q 2 j).symm, hu', hv']
  have hangle (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      a ≤ (j : ℝ)*a ∧ (j : ℝ)*a ≤ π/4 := by
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h2 : 2*(j : ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    exact ⟨by simpa using mul_le_mul_of_nonneg_right h1 ha.le,
      by nlinarith only [hna, mul_le_mul_of_nonneg_right h2 ha.le]⟩
  have hplus (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      ‖1+Q^(2*j-1)‖ = 2*sin (2*((j : ℝ)*a)-a) := by
    obtain ⟨hl, hu⟩ := hangle j hj hjm
    have hp : Odd (2*j-1) := ⟨j-1, by omega⟩
    have ht : ((2*j-1 : ℕ) : ℝ)*a = 2*((j : ℝ)*a)-a := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [alternating_phase_powers hqphase, hp.neg_one_pow, neg_one_mul, ← sub_eq_add_neg,
      MockSixth.norm_minus_exp, show -2*((2*j-1 : ℕ) : ℝ)*a/2 = -(((2*j-1 : ℕ) : ℝ)*a) by ring,
      sin_neg, abs_neg, ht, abs_of_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))]
  have hodd (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (hp : Odd j) :
      R j / R (j-1) = oddRatio a ((j : ℝ)*a) := by
    obtain ⟨hl, hu⟩ := hangle j hj hjm
    rw [hstep j hj hjm, hplus j hj hjm, alternating_phase_powers hqphase,
      hp.neg_one_pow, neg_one_mul, sub_neg_eq_add, MockSixth.norm_plus_exp,
      show -2*(j : ℝ)*a/2 = -((j : ℝ)*a) by ring, cos_neg,
      abs_of_pos (cos_pos_quarter (ha.le.trans hl) hu), mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), oddRatio]
  have heven (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (hp : Even j) :
      R j / R (j-1) = evenRatio a ((j : ℝ)*a) := by
    obtain ⟨hl, hu⟩ := hangle j hj hjm
    rw [hstep j hj hjm, hplus j hj hjm, alternating_phase_powers hqphase,
      hp.neg_one_pow, one_mul, MockSixth.norm_minus_exp,
      show -2*(j : ℝ)*a/2 = -((j : ℝ)*a) by ring, sin_neg, abs_neg,
      abs_of_pos (sin_pos_of_pos_of_lt_pi (ha.trans_le hl) (by linarith [pi_pos])),
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), evenRatio]
  have hsum := normalized_eighth_pair_bound (n := n) rfl hm hR hzero hend hodd heven
  change (∑ j ∈ Finset.range (m+1), weight j*(oddMinus q j/fourthDenom q j)) ≠ 0
  rw [← Finset.sum_range_reflect (fun j => weight j*(oddMinus q j/fourthDenom q j)),
    show m+1-1=m by omega]
  apply MockRatioBounds.sum_ne_zero_of_first_term
  have hweight (j : ℕ) (hj : j ≤ m) :
      ‖weight (m-j)*(oddMinus q (m-j)/fourthDenom q (m-j))‖ = sqrt (n : ℝ)*R j := by
    rw [norm_mul, hw _ (by omega), one_mul]
    dsimp [R]
    field_simp [hs.ne']
  rw [hweight 0 (by omega), hzero, mul_one]
  calc
    _ = sqrt (n : ℝ) * ∑ j ∈ Finset.range m, R (j+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact hweight (j+1) (Finset.mem_range.mp hj)
    _ < _ := by simpa using mul_lt_mul_of_pos_left hsum hs))

end MockEighthPairs

namespace MockFinite

abbrev fourth_short_series_nonzero {q : ℂ} {m : ℕ} (hm : 257 ≤ 2*m+1)
    (hq : IsPrimitiveRoot q (2*m+1)) (parity : ℕ → ℕ) (index : ℕ → ℕ → ℕ) :
    (⟨shortLength, parity, index, 2, 0, fourthDen⟩ : Series).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let s : Series := ⟨shortLength, parity, index, 2, 0, fourthDen⟩
  let a := MockEighthPairs.alternatingRoot m
  have hn : Odd n := ⟨m, rfl⟩
  have ha : IsPrimitiveRoot a n := MockEighthPairs.alternatingRoot_spec m
  have hw (j : ℕ) (_ : j ≤ m) : ‖s.weight n a j‖ = 1 := by
    simp [Series.weight, norm_mul, norm_pow, ha.norm'_eq_one hn.pos.ne']
  have he : s.value n a = ∑ j ∈ Finset.range (m+1), s.weight n a j *
      (MockSixth.oddMinus a j / MockGauss.fourthDenom a j) := by
    have hlen : s.length n = m+1 := by
      change (2*m+1+1)/2 = m+1
      omega
    rw [Series.value, hlen]
    apply Finset.sum_congr rfl
    intro j _
    simp [Series.numeratorStep, s, Denominator.initialProduct, Denominator.index, Denominator.factor,
      fourthDen, MockSixth.oddMinus, MockGauss.fourthDenom,
      Nat.add_comm, mul_div_assoc]
  have hnonzero : s.value n a ≠ 0 := by
    rw [he]
    exact MockEighthPairs.eighth_weighted_nonzero_at_alternating hm (s.weight n a) hw
  apply s.value_ne_zero_of_scaled hn hq ha
  intro hz
  exact hnonzero (by rw [← s.scaled_quotient hn ha.pow_eq_one (by norm_num), hz, zero_div])))

abbrev U_zero_primed_nonzero {q : ℂ} {m : ℕ} (hm : 257 ≤ 2*m+1)
    (hq : IsPrimitiveRoot q (2*m+1)) :
    (shortSeries (fun k => k+2*k*(k+1)) (fun k => 2*k*(k+1)) fourthDen).value (2*m+1) q ≠ 0 :=
  fourth_short_series_nonzero hm hq _ _

end MockFinite

namespace MockEighthS

open Finset
open MockGauss (factors factors_succ factors_nonzero reverse_factor_product
  factor_of_power_nonzero oddNumerator evenDenom)
open MockSigma (linProd)

private noncomputable def e (B : ℂ) (j : ℕ) : ℂ := 1/factors B j

private noncomputable def g (B : ℂ) (j : ℕ) : ℂ := (-1 : ℂ)^j/linProd 1 B j

private noncomputable def convolution (B : ℂ) (j : ℕ) : ℂ :=
  ∑ k ∈ range (j+1), e B (j-k)*g B k

private noncomputable def shiftedConvolution (B : ℂ) (j : ℕ) : ℂ :=
  ∑ k ∈ range (j+1), (B^(j-k)*e B (j-k))*g B k

private noncomputable def normalized (B : ℂ) (j : ℕ) : ℂ :=
  convolution B j * factors B j / 2

private noncomputable def recurrenceA (B : ℂ) (j : ℕ) : ℂ :=
  ((1-B^(j-1))*(1-B^j))/(1+B^j)

private noncomputable def recurrenceD (B : ℂ) (j : ℕ) : ℂ :=
  B^j/(1+B^j)

private abbrev g_zero (B : ℂ) : g B 0 = 1 := by simp [g, linProd]

private abbrev plus_step {B : ℂ} {m : ℕ} (hB : IsPrimitiveRoot B (2*m+1)) (j : ℕ) :
    1+B^j ≠ 0 := by
 aesop (add norm -1000 (by
  intro hz
  have he : B^j = -1 := by linear_combination hz
  have hw : (B^j)^(2*m+1)=1 := by rw [pow_right_comm, hB.pow_eq_one, one_pow]
  rw [he, (show Odd (2*m+1) from ⟨m, rfl⟩).neg_one_pow] at hw
  norm_num at hw))

private abbrev e_step {B : ℂ} {m j : ℕ} (hB : IsPrimitiveRoot B (2*m+1)) (hj : j+1 ≤ m) :
    B^(j+1)*e B (j+1) = e B (j+1)-e B j := by
 aesop (add norm -1000 (by
  have hd := factors_nonzero hB (show j < 2*m+1 by omega)
  have hs := factor_of_power_nonzero hB (k := j+1) (by omega) (by omega)
  unfold e
  rw [factors_succ]
  field_simp [hd, hs]
  ring))

private abbrev g_step {B : ℂ} {m : ℕ} (hB : IsPrimitiveRoot B (2*m+1)) (j : ℕ) :
    B^(j+1)*g B (j+1) + g B (j+1) = -g B j := by
 aesop (add norm -1000 (by
  have hd := MockSixth.linearPlus_ne_zero hB j
  have hs := plus_step hB (j+1)
  unfold g
  rw [show linProd 1 B (j+1) = linProd 1 B j*(1+B^(j+1)) by
    simp only [linProd, prod_range_succ, one_mul], pow_succ (-1 : ℂ)]
  field_simp [hd, hs]
  ring))

private abbrev shifted_eq {B : ℂ} {m j : ℕ} (hB : IsPrimitiveRoot B (2*m+1)) (hj : j+1 ≤ m) :
    shiftedConvolution B (j+1) = convolution B (j+1)-convolution B j := by
 aesop (add norm -1000 (by
  unfold shiftedConvolution convolution
  rw [sum_range_succ (fun k => B^(j+1-k)*e B (j+1-k)*g B k),
    sum_range_succ (fun k => e B (j+1-k)*g B k), Nat.sub_self, pow_zero, one_mul,
    add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k hk
  have h : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show j+1-k=j-k+1 by omega, e_step hB (by omega), sub_mul]))

private abbrev convolution_shift_relation {B : ℂ} {m : ℕ}
    (hB : IsPrimitiveRoot B (2*m+1)) (j : ℕ) :
    B^(j+1)*convolution B (j+1)+shiftedConvolution B (j+1) =
      2*B^(j+1)*e B (j+1)-shiftedConvolution B j := by
 aesop (add norm -1000 (by
  let U := fun k => B^(j+1-k)*e B (j+1-k)
  have hp : B^(j+1)*convolution B (j+1) =
      ∑ k ∈ range (j+1+1), U k*(B^k*g B k) := by
    rw [convolution, mul_sum]
    apply sum_congr rfl
    intro k hk
    have h : k ≤ j+1 := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [show B^(j+1) = B^(j+1-k)*B^k by rw [← pow_add, Nat.sub_add_cancel h]]
    dsimp [U]
    ring
  change _ + (∑ k ∈ range (j+1+1), U k*g B k) = _
  rw [hp, ← sum_add_distrib, sum_range_succ']
  have htail :
      (∑ k ∈ range (j+1), (U (k+1)*(B^(k+1)*g B (k+1))+U (k+1)*g B (k+1))) =
        -shiftedConvolution B j := by
    unfold shiftedConvolution
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [← mul_add, g_step hB, mul_neg]
    simp only [U, show j+1-(k+1)=j-k by omega]
  rw [htail, g_zero, pow_zero, one_mul, mul_one]
  dsimp [U]
  ring))

private abbrev rec_raw {B : ℂ} {m j : ℕ} (hB : IsPrimitiveRoot B (2*m+1)) (hj : j+2 ≤ m) :
    (1+B^(j+2))*convolution B (j+2) =
      2*B^(j+2)*e B (j+2)+convolution B j := by
 aesop (add norm -1000 (by
  have h := convolution_shift_relation hB (j+1)
  rw [shifted_eq hB hj, shifted_eq hB (show j+1 ≤ m by omega)] at h
  linear_combination h))

private abbrev normalized_base {B : ℂ} {m : ℕ} (hB : IsPrimitiveRoot B (2*m+1))
    (hm : 1 ≤ m) : normalized B 1 = recurrenceD B 1 := by
 aesop (add norm -1000 (by
  have h := convolution_shift_relation hB 0
  rw [shifted_eq hB hm] at h
  have h0 : shiftedConvolution B 0 = convolution B 0 := by simp [shiftedConvolution, convolution]
  rw [h0] at h
  have ht : (1+B^1)*convolution B 1 = 2*B^1*e B 1 := by linear_combination h
  have hz := factors_nonzero hB (show 1 < 2*m+1 by omega)
  unfold normalized recurrenceD
  apply (eq_div_iff (plus_step hB 1)).mpr
  calc
    _ = ((1+B^1)*convolution B 1)*factors B 1/2 := by ring
    _ = _ := by rw [ht, e]; field_simp [hz]))

private abbrev normalized_step {B : ℂ} {m j : ℕ} (hB : IsPrimitiveRoot B (2*m+1))
    (hj : j+2 ≤ m) :
    normalized B (j+2) = recurrenceA B (j+2)*normalized B j+recurrenceD B (j+2) := by
 aesop (add norm -1000 (by
  have h := rec_raw hB hj
  have hz := factors_nonzero hB (show j+2 < 2*m+1 by omega)
  have hb : (1+B^(j+2))*normalized B (j+2) = B^(j+2)+convolution B j*factors B (j+2)/2 := by
    have hh : (2*B^(j+2)*e B (j+2))*factors B (j+2)/2 = B^(j+2) := by
      rw [e]
      field_simp [hz]
    calc
      _ = ((1+B^(j+2))*convolution B (j+2))*factors B (j+2)/2 := by unfold normalized; ring
      _ = _ := by rw [h, add_mul, add_div, hh]
  have hp : factors B (j+2) = factors B j*((1-B^(j+1))*(1-B^(j+2))) := by
    rw [factors_succ B (j+1), factors_succ B j]
    ring
  apply (mul_left_cancel₀ (plus_step hB (j+2)))
  rw [hb, hp, recurrenceA, recurrenceD, normalized, show j+2-1=j+1 by omega]
  field_simp [plus_step hB (j+2)] <;> ring))

private abbrev even_step_product (k : ℕ) : Even (k*(k+1)) := by
 aesop (add norm -1000 (by
  rcases Nat.even_or_odd k with h | h
  · exact h.mul_right _
  · exact (h.add_odd (show Odd (1 : ℕ) from ⟨0, rfl⟩)).mul_left _))

private abbrev s_zero_rewrite {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    let B := (q⁻¹)^2
    (∑ k ∈ range (m+1), (-1 : ℂ)^k*(-q)^(k*(k+1))*oddNumerator q k/evenDenom q k) =
       factors B m*convolution B m := by
 aesop (add norm -1000 (by
  let B := (q⁻¹)^2
  have hq0 := hq.ne_zero (by omega : 2*m+1 ≠ 0)
  have hB : IsPrimitiveRoot B (2*m+1) := MockGauss.q_square_primitive hq.inv
  have hden (k : ℕ) : evenDenom q k = q^(k*(k+1))*linProd 1 B k := by
    induction k with
    | zero => simp [evenDenom, linProd]
    | succ k ih =>
      have hp : q^(2*k+2)*B^(k+1)=1 := by
        unfold B
        rw [← pow_mul, show 2*(k+1)=2*k+2 by omega, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hq0)]
      have he : (1+q^(2*k+2)) = q^(2*k+2)*(1+B^(k+1)) := by linear_combination -hp
      simp only [evenDenom, linProd, prod_range_succ, one_mul] at ih ⊢
      rw [ih, he, show (k+1)*(k+1+1)=k*(k+1)+(2*k+2) by ring, pow_add]
      ring
  change (∑ k ∈ range (m+1), (-1 : ℂ)^k*(-q)^(k*(k+1))*oddNumerator q k/evenDenom q k) =
    factors B m*convolution B m
  rw [convolution, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have hnum : oddNumerator q k = factors B m/factors B (m-k) := by
    rw [← reverse_factor_product hB (by omega : m < 2*m+1) hkm]
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : q^(2*i+1) = B^(m-i) := by
      unfold B
      rw [← pow_mul, show 2*i+1 = (2*m+1)-2*(m-i) by omega,
        MockSigma.inverse_power_of_order hq.pow_eq_one hq0 (by omega)]
    rw [he]
  rw [(even_step_product k).neg_pow, hden, hnum, e, g]
  field_simp [pow_ne_zero (k*(k+1)) hq0, MockSixth.linearPlus_ne_zero hB k,
    factors_nonzero hB (show m-k < 2*m+1 by omega)] <;> ring))

open Real
open MockGauss (q_square_primitive balancedSum_zero_char_two exponent neg_pow_order
  oddNumerator_reverse evenDenom_char_two gaussBin)

set_option maxHeartbeats 800000 in
private abbrev s_zero_alternating_nonzero {m : ℕ} (hm : Odd m) (hn : 11 ≤ 2*m+1) :
    convolution ((MockEighthPairs.alternatingRoot m)^2) m ≠ 0 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let B := (MockEighthPairs.alternatingRoot m)^2
  let a := π/(2*(n : ℝ))
  let W := fun k => recurrenceD B 1 * ∏ i ∈ range k, recurrenceA B (2*i+3)
  let D := fun k => recurrenceD B (2*k+1)/W k
  obtain ⟨t, ht⟩ := hm
  have hB : IsPrimitiveRoot B (2*m+1) := MockSigma.primitive_square (MockEighthPairs.alternatingRoot_spec m)
  have hB0 : B ≠ 0 := hB.ne_zero (by omega)
  have hphase : B = -Complex.exp (Complex.I*((-2*a : ℝ) : ℂ)) := MockEighthPairs.phase_at_order m
  have ha : 0 < a := by dsimp [a, n]; positivity
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hna : 2*(n : ℝ)*a = π := by dsimp [a]; field_simp
  have ha7 : a ≤ 1/7 := by
    have hc : (11:ℝ) ≤ n := by exact_mod_cast hn
    apply (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).mpr
    linarith [pi_lt_d4]
  have hangle (j : ℕ) (hj : j ≤ m) : (j : ℝ)*a ≤ π/4 := by
    have h : 2*(j : ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    nlinarith only [hna, mul_le_mul_of_nonneg_right h ha.le]
  have hD0 (j : ℕ) : recurrenceD B j ≠ 0 := div_ne_zero (pow_ne_zero _ hB0) (plus_step hB _)
  have hA0 (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ m) : recurrenceA B j ≠ 0 :=
    div_ne_zero (mul_ne_zero (factor_of_power_nonzero hB (by omega) (by omega))
      (factor_of_power_nonzero hB (by omega) (by omega))) (plus_step hB _)
  have hW (k : ℕ) (hk : k ≤ t) : W k ≠ 0 :=
    mul_ne_zero (hD0 1) (prod_ne_zero_iff.mpr (fun i hi =>
      hA0 _ (by omega) (by have := mem_range.mp hi; omega)))
  have hWs (k : ℕ) : W (k+1) = W k*recurrenceA B (2*k+3) := by
    simp only [W, prod_range_succ, mul_assoc]
  have hDs (k : ℕ) (hk : k ≤ t) : D k ≠ 0 := div_ne_zero (hD0 _) (hW k hk)
  have hsum (k : ℕ) (hk : k ≤ t) :
      normalized B (2*k+1)/W k = 1 + ∑ i ∈ range k, D (i+1) := by
    induction k with
    | zero =>
      have hb : normalized B 1 = recurrenceD B 1 := normalized_base hB (by omega)
      simp [W, hb, hD0]
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, normalized_step hB (by omega), hWs, sum_range_succ]
      rw [← add_assoc, ← ih (by omega), add_div]
      simp only [D, hWs, show 2*(k+1)+1=2*k+3 by omega]
      field_simp [hW _ (by omega), hA0 (2*k+3) (by omega) (by omega)] <;> ring
  have hDnorm (j : ℕ) : ‖recurrenceD B j‖ = 1/‖1+B^j‖ := by
    rw [recurrenceD, norm_div, norm_pow, hB.norm'_eq_one (by omega), one_pow]
  have hAnorm (j : ℕ) : ‖recurrenceA B j‖ = ‖1-B^(j-1)‖*‖1-B^j‖/‖1+B^j‖ := by
    rw [recurrenceA, norm_div, norm_mul]
  have hnormp (j : ℕ) (hj : j ≤ m) (hp : Odd j) : ‖1+B^j‖ = 2*sin ((j : ℝ)*a) := by
    rw [MockEighthPairs.alternating_phase_powers hphase, hp.neg_one_pow, neg_one_mul, ← sub_eq_add_neg,
      MockSixth.norm_minus_exp, show -2*(j : ℝ)*a/2 = -((j : ℝ)*a) by ring,
      sin_neg, abs_neg, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hangle j hj, pi_pos]))]
  have hnormo (j : ℕ) (hj : j ≤ m) (hp : Odd j) : ‖1-B^j‖ = 2*cos ((j : ℝ)*a) := by
    rw [MockEighthPairs.alternating_phase_powers hphase, hp.neg_one_pow, neg_one_mul, sub_neg_eq_add,
      MockSixth.norm_plus_exp, show -2*(j : ℝ)*a/2 = -((j : ℝ)*a) by ring, cos_neg,
      abs_of_pos (MockEighthPairs.cos_pos_quarter (by positivity) (hangle j hj))]
  have hnorme (j : ℕ) (hj : j ≤ m) (hp : Even j) : ‖1-B^j‖ = 2*sin ((j : ℝ)*a) := by
    rw [MockEighthPairs.alternating_phase_powers hphase, hp.neg_one_pow, one_mul,
      MockSixth.norm_minus_exp, show -2*(j : ℝ)*a/2 = -((j : ℝ)*a) by ring,
      sin_neg, abs_neg, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hangle j hj, pi_pos]))]
  have hratio (k : ℕ) (hk : k < t) :
      ‖D (k+1)‖/‖D k‖ = sin ((2*(k : ℝ)+1)*a) /
        (2*sin ((2*(k : ℝ)+2)*a)*cos ((2*(k : ℝ)+3)*a)) := by
    have hu : 2*k+3 ≤ m := by omega
    have hp₁ : ‖1+B^(2*k+1)‖ ≠ 0 := norm_ne_zero_iff.mpr (plus_step hB (2*k+1))
    have hp₃ : ‖1+B^(2*k+3)‖ ≠ 0 := norm_ne_zero_iff.mpr (plus_step hB (2*k+3))
    have hm₂ : ‖1-B^(2*k+2)‖ ≠ 0 := norm_ne_zero_iff.mpr (factor_of_power_nonzero hB (by omega) (by omega))
    have hm₃ : ‖1-B^(2*k+3)‖ ≠ 0 := norm_ne_zero_iff.mpr (factor_of_power_nonzero hB (by omega) (by omega))
    have h := norm_ne_zero_iff.mpr (hW k (by omega))
    calc
      _ = ‖1+B^(2*k+1)‖/(‖1-B^(2*k+2)‖*‖1-B^(2*k+3)‖) := by
        simp only [D, hWs, norm_div, norm_mul, hAnorm, hDnorm,
          show 2*(k+1)+1=2*k+3 by omega, show 2*k+3-1=2*k+2 by omega]
        field_simp [hp₁, hp₃, hm₂, hm₃, h]
      _ = _ := by
        rw [hnormp _ (by omega) ⟨k, by omega⟩, hnorme _ (by omega) ⟨k+1, by omega⟩,
          hnormo _ hu ⟨k+1, by omega⟩]
        push_cast
        rw [show 2*sin ((2*(k : ℝ)+2)*a)*(2*cos ((2*(k : ℝ)+3)*a)) =
          2*(2*sin ((2*(k : ℝ)+2)*a)*cos ((2*(k : ℝ)+3)*a)) by ring]
        exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
  have hratioGen (k : ℕ) (hk : k < t) : ‖D (k+1)‖ ≤ (5/7)*‖D k‖ := by
    let y := (2*(k : ℝ)+1)*a
    let z := (2*(k : ℝ)+2)*a
    let w := (2*(k : ℝ)+3)*a
    have hw : w ≤ π/4 := by simpa [w] using hangle (2*k+3) (by omega)
    have hzw : z ≤ w := by dsimp [z, w]; linarith
    have hsin : sin y ≤ sin z := MockEighthPairs.sin_mono_quarter
      (by dsimp [y]; positivity) (by dsimp [y, z]; linarith) (by linarith [pi_pos])
    have hzn : 0 < sin z := sin_pos_of_pos_of_lt_pi (by dsimp [z]; positivity)
      (by linarith [pi_pos])
    have hcos : (7:ℝ)/10 ≤ cos w := by
      have hc := cos_le_cos_of_nonneg_of_le_pi (x := w) (y := π/4)
        (by dsimp [w]; positivity) (by linarith [pi_pos]) hw
      rw [cos_pi_div_four] at hc
      exact (by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg (2:ℝ)] : (7:ℝ)/10 ≤ sqrt 2/2).trans hc
    apply (div_le_iff₀ (norm_pos_iff.mpr (hDs k (by omega)))).mp
    rw [hratio k hk]
    change sin y/(2*sin z*cos w) ≤ 5/7
    apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hzn) (by linarith))).mpr
    nlinarith only [hsin, mul_le_mul_of_nonneg_left hcos hzn.le]
  have ht0 : 0 < t := by omega
  have hfirst : ‖D 1‖ ≤ 49/176 := by
    have hx : ‖D 0‖=1 := by simp [D, W, hD0]
    have hh := hratio 0 (by omega)
    norm_num [hx] at hh
    have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_gt_three])
    have haSq : a^2 ≤ (1/7 : ℝ)^2 := by rw [pow_two, pow_two]; gcongr
    have hca : (97:ℝ)/98 ≤ cos a := by nlinarith only [haSq, one_sub_sq_div_two_le_cos (x := a)]
    have hc3 : (89:ℝ)/98 ≤ cos (3*a) := by nlinarith only [haSq, one_sub_sq_div_two_le_cos (x := 3*a)]
    have hprod : (44:ℝ)/49 ≤ cos a*cos (3*a) := by
      exact (by norm_num : (44:ℝ)/49 ≤ (97/98)*(89/98)).trans
        (mul_le_mul hca hc3 (by norm_num) (by linarith))
    have heq : sin a/(2*sin (2*a)*cos (3*a)) = 1/(4*cos a*cos (3*a)) := by
      rw [sin_two_mul]
      field_simp [hs.ne', show cos a ≠ 0 by linarith, show cos (3*a) ≠ 0 by linarith] <;> ring
    rw [hh, heq]
    apply (div_le_iff₀ (by nlinarith only [hprod] : 0 < 4*cos a*cos (3*a))).mpr
    nlinarith only [hprod]
  have hs := MockRatioBounds.partial_sum_geometric (R := fun i => ‖D (i+1)‖) (a := t)
    (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 5/7) (by norm_num) (fun i hi => hratioGen (i+1) (by omega))
  have hsmall : (∑ i ∈ range t, ‖D (i+1)‖) < 1 := by
    apply hs.trans_lt
    have h := div_le_div_of_nonneg_right hfirst (by norm_num : 0 ≤ (1:ℝ)-5/7)
    exact h.trans_lt (by norm_num)
  have hfinal := hsum t le_rfl
  rw [← ht] at hfinal
  intro hz
  change convolution B m = 0 at hz
  have hsumneg : (∑ i ∈ range t, D (i+1)) = -1 := by
    simp only [normalized, hz, zero_mul, zero_div] at hfinal
    linear_combination -hfinal
  have hs' := norm_sum_le (range t) (fun i => D (i+1))
  rw [hsumneg, norm_neg, norm_one] at hs'
  exact (not_lt_of_ge hs') hsmall))

private abbrev s_zero_char_two {F : Type*} [Field F] {x : F} {m : ℕ}
    (h2 : (2:F)=0) (hx : IsPrimitiveRoot x (2*m+1)) (hm : Even m) :
    (∑ k ∈ range (m+1), (-x)^(k*(k+1)+(2*m+1)*k) * oddNumerator x k / evenDenom x k) ≠ 0 := by
 aesop (add norm -1000 (by
  have hQ := q_square_primitive hx
  have hx0 := hx.ne_zero (by omega : 2*m+1 ≠ 0)
  have hQ0 := hQ.ne_zero (by omega : 2*m+1 ≠ 0)
  have hqm : (x^2)^m=x⁻¹ := by
    rw [← one_div, eq_div_iff hx0, ← pow_mul, ← pow_succ, hx.pow_eq_one]
  have hneg : -x=x := by linear_combination -x*h2
  have hnegone : (-1 : F)=1 := by linear_combination -h2
  have h := (balancedSum_zero_char_two h2 hQ (show m < 2*m+1 by omega)).mpr hm
  apply (congrArg (· ≠ 0) ?_).mpr h
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have hphase : (x^2)^exponent m 0 k = (x^2)^(k^2)*x^k := by
    rw [show exponent m 0 k = ((k^2 : ℕ) : ℤ)-((m*k : ℕ) : ℤ) by unfold exponent; push_cast; ring,
      zpow_sub₀ hQ0, zpow_natCast, zpow_natCast, pow_mul (x^2) m k, hqm, inv_pow, div_inv_eq_mul]
  rw [show k*(k+1)=k^2+k by ring, pow_add, pow_add,
    pow_mul (-x) (2*m+1) k, neg_pow_order hx, hnegone, one_pow, mul_one,
    mul_right_comm ((-x)^(k^2)) ((-x)^k), oddNumerator_reverse hx hkm, hneg,
    evenDenom_char_two h2, reverse_factor_product hQ (by omega : m < 2*m+1) hkm,
    hphase, gaussBin]
  field_simp [factors_nonzero hQ (show k < 2*m+1 by omega),
    factors_nonzero hQ (show m-k < 2*m+1 by omega)] <;> ring))

private abbrev s_zero_at_conjugate {m : ℕ} (hn : 11 ≤ 2*m+1) :
    let q := (MockEighthPairs.alternatingRoot m)⁻¹
    (∑ k ∈ range (m+1), (-1 : ℂ)^k*(-q)^(k*(k+1))*oddNumerator q k/evenDenom q k) ≠ 0 := by
 aesop (add norm -1000 (by
  let q := (MockEighthPairs.alternatingRoot m)⁻¹
  have hq : IsPrimitiveRoot q (2*m+1) := (MockEighthPairs.alternatingRoot_spec m).inv
  change (∑ k ∈ range (m+1), (-1 : ℂ)^k*(-q)^(k*(k+1))*oddNumerator q k/evenDenom q k) ≠ 0
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨h2, x, hx⟩ := MockGauss.primitive_root_char_two m
    have h := MockGauss.S_transfer_from_char_two h2 hx hq
      (fun k => k*(k+1)+(2*m+1)*k) (s_zero_char_two h2 hx hm)
    apply (congrArg (· ≠ 0) ?_).mp h
    apply sum_congr rfl
    intro k _
    rw [pow_add, pow_mul (-q) (2*m+1) k, MockGauss.neg_pow_order hq, mul_comm ((-q)^(k*(k+1)))]
  · rw [s_zero_rewrite hq]
    dsimp only [q]
    rw [inv_inv]
    exact mul_ne_zero (factors_nonzero (MockSigma.primitive_square (MockEighthPairs.alternatingRoot_spec m))
      (show m < 2*m+1 by omega)) (s_zero_alternating_nonzero hm hn)))

end MockEighthS

namespace MockFinite

abbrev S_zero_primed_nonzero {q : ℂ} {m : ℕ} (hm : 11 ≤ 2*m+1)
    (hq : IsPrimitiveRoot q (2*m+1)) :
    (shortSeries (fun k => k+k*(k+1)) (fun k => k*(k+1)) evenDen).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let s := shortSeries (fun k => k+k*(k+1)) (fun k => k*(k+1)) evenDen
  let a := (MockEighthPairs.alternatingRoot m)⁻¹
  have hn : Odd n := ⟨m, rfl⟩
  have ha : IsPrimitiveRoot a n := (MockEighthPairs.alternatingRoot_spec m).inv
  have he : s.value n a = ∑ k ∈ Finset.range (m+1), (-1 : ℂ)^k*(-a)^(k*(k+1))*
      MockGauss.oddNumerator a k / MockGauss.evenDenom a k := by
    have hlen : s.length n = m+1 := by
      change (2*m+1+1)/2 = m+1
      omega
    rw [Series.value, hlen]
    apply Finset.sum_congr rfl
    intro k _
    have hw : s.weight n a k = (-1 : ℂ)^k*(-a)^(k*(k+1)) := by
      change (-1 : ℂ)^(k+k*(k+1))*a^(k*(k+1)) = _
      rw [pow_add (-1 : ℂ) k (k*(k+1)), neg_power_rule a (k*(k+1)), mul_assoc]
    have hnum : (∏ j ∈ Finset.range k, s.numeratorStep a j) = MockGauss.oddNumerator a k := by
      apply Finset.prod_congr rfl
      intro j _
      change 1-(-1 : ℂ)^(0*j)*a^(1+2*j) = 1-a^(2*j+1)
      rw [zero_mul, pow_zero, one_mul, Nat.add_comm 1]
    have hden : s.denominator.initialProduct a k = MockGauss.evenDenom a k := by
      simp only [s, shortSeries, evenDen, Denominator.initialProduct, Denominator.index, Denominator.factor,
        MockGauss.evenDenom, one_mul, add_zero, pow_one, Nat.add_comm 2]
    rw [hw, hnum, hden]
  have hnonzero : s.value n a ≠ 0 := by
    rw [he]
    exact MockEighthS.s_zero_at_conjugate hm
  apply s.value_ne_zero_of_scaled hn hq ha
  intro hz
  exact hnonzero (by rw [← s.scaled_quotient hn ha.pow_eq_one (by norm_num), hz, zero_div])))

end MockFinite
namespace MockUOne

open Real

private abbrev cos_07 {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/4) : 7/10 ≤ cos x := by
 aesop (add norm -1000 (by
  have h := cos_le_cos_of_nonneg_of_le_pi hx (by linarith [pi_pos] : π/4 ≤ π) hx'
  rw [cos_pi_div_four] at h
  exact (by nlinarith [sqrt_nonneg (2:ℝ), sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)] :
    (7:ℝ)/10 ≤ sqrt 2/2).trans h))

private abbrev sum_cos_product (x y : ℝ) :
    cos (x-y)-cos (x+y) = 2*sin x*sin y := by
 aesop (add norm -1000 (by
  rw [cos_sub, cos_add]
  ring))

private abbrev sum_sin_product (x y : ℝ) :
    sin (x+y)-sin (x-y) = 2*cos x*sin y := by
 aesop (add norm -1000 (by
  rw [sin_add, sin_sub]
  ring))

private noncomputable def rising (a x : ℝ) : ℝ :=
  sin (2*(x-a))-sin (2*a)

private noncomputable def cosShift (a x : ℝ) : ℝ :=
  cos (x-2*a)

private noncomputable def risingCorrection (a e x : ℝ) : ℝ :=
  (rising a x)*(cosShift a x)/(cosShift a x-e*sin a)

private noncomputable def sineCorrection (a x : ℝ) : ℝ :=
  sin (x/2-a)/sin (x/2)

private noncomputable def squareCorrection (a x : ℝ) : ℝ :=
  1-(sin a)^2/(sin (x-2*a))^2

noncomputable def blockRatio (a e x : ℝ) : ℝ :=
  (sin (x-3*a)*cos (x-2*a)*sin (x-a)*cos x) /
    (sin (π/4+e*(x-3*a)/2)*cos ((x-2*a)/2)*sin (π/4-e*(x-a)/2)*sin (x/2))

private abbrev product_split {a e x : ℝ} (he : e=1 ∨ e= -1) :
    2*(sin (π/4+e*(x-3*a)/2)*sin (π/4-e*(x-a)/2)) = cos (x-2*a)-e*sin a := by
 aesop (add norm -1000 (by
  let u := π/4+e*(x-3*a)/2
  let v := π/4-e*(x-a)/2
  change 2*(sin u*sin v) = cos (x-2*a)-e*sin a
  have h₁ : u-v=e*(x-2*a) := by dsimp [u,v]; ring
  have h₂ : u+v=π/2-e*a := by dsimp [u,v]; ring
  calc
    _ = cos (u-v)-cos (u+v) := by linear_combination -(sum_cos_product u v)
    _ = _ := by
      rw [h₁,h₂,cos_pi_div_two_sub]
      rcases he with rfl | rfl <;> simp only [one_mul, neg_one_mul, cos_neg, sin_neg]))

private abbrev shift_pos {a x : ℝ} (ha : 0 ≤ a) (hx : 4*a ≤ x) (hx' : x ≤ π/4) :
    7/10 ≤ cosShift a x := cos_07 (by linarith) (by linarith)

private abbrev shift_den_pos {a e x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/380) (he : e = 1 ∨ e = -1)
    (hx : 4*a ≤ x) (hx' : x ≤ π/4) : 0 < cosShift a x-e*sin a := by
 aesop (add norm -1000 (by
  have h := shift_pos ha hx hx'
  have hs := sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])
  rcases he with rfl | rfl <;> linarith [sin_le ha]))

private abbrev sine_correction_nonneg {a x : ℝ} (ha : 0 < a) (hx : 4*a ≤ x) (hx' : x ≤ π/4) :
    0 ≤ sineCorrection a x := by
 aesop (add norm -1000 (by
  exact div_nonneg
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]))
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]))))

private abbrev square_correction_nonneg {a x : ℝ} (ha : 0 < a) (hx : 4*a ≤ x) (hx' : x ≤ π/4) :
    0 ≤ squareCorrection a x := by
 aesop (add norm -1000 (by
  have hpos : 0 < sin (x-2*a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have h : sin a ≤ sin (x-2*a) := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [pi_pos]) (by linarith)
  have hs : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith [pi_pos])
  unfold squareCorrection
  exact sub_nonneg.mpr ((div_le_one (pow_pos hpos 2)).mpr (by gcongr))))

abbrev blockRatio_factor {a e x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380) (he : e = 1 ∨ e = -1)
    (hx : 4*a ≤ x) (hx' : x ≤ π/4) :
    blockRatio a e x = 2*risingCorrection a e x*sineCorrection a x*squareCorrection a x := by
 aesop (add norm -1000 (by
  have hsn : 0 < sin (x-2*a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsm : 0 < sin (x/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hco : 0 < cos ((x-2*a)/2) := (by norm_num : (0:ℝ) < 7/10).trans_le
    (cos_07 (by linarith) (by linarith [pi_pos]))
  have hP : sin (x-3*a)*sin (x-a) = sin (x-2*a)^2-sin a^2 := by
    rw [show x-3*a = (x-2*a)-a by ring, show x-a = (x-2*a)+a by ring,
      sin_sub (x-2*a) a, sin_add (x-2*a) a]
    nlinarith only [sin_sq_add_cos_sq (x-2*a), sin_sq_add_cos_sq a,
      congrArg (· * sin (x-2*a)^2) (sin_sq_add_cos_sq a),
      congrArg (· * sin a^2) (sin_sq_add_cos_sq (x-2*a))]
  have hRise : rising a x = 2*sin (x-2*a)*cos x := by
    unfold rising
    have h := sum_sin_product x (x-2*a)
    rw [show x+(x-2*a)=2*(x-a) by ring, show x-(x-2*a)=2*a by ring] at h
    linear_combination h
  have hDouble : sin (x-2*a)=2*sin (x/2-a)*cos ((x-2*a)/2) := by
    conv_lhs => rw [show x-2*a=2*(x/2-a) by ring, sin_two_mul]
    rw [show (x-2*a)/2=x/2-a by ring]
  have hdiv : sin (x/2-a) = sin (x-2*a)/(2*cos ((x-2*a)/2)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hco.ne')).mpr
    linear_combination -hDouble
  have hden := shift_den_pos ha.le ha' he hx hx'
  have hprod :
      sin (π/4+e*(x-3*a)/2)*cos ((x-2*a)/2)*sin (π/4-e*(x-a)/2)*sin (x/2) =
        ((cosShift a x-e*sin a)/2)*cos ((x-2*a)/2)*sin (x/2) := by
    unfold cosShift
    linear_combination (cos ((x-2*a)/2)*sin (x/2)/2)*product_split (a := a) (x := x) he
  have hnum : sin (x-3*a)*cos (x-2*a)*sin (x-a)*cos x =
      (sin (x-2*a)^2-sin a^2)*cos (x-2*a)*cos x := by
    linear_combination (cos (x-2*a)*cos x)*hP
  rw [blockRatio, hnum, hprod, risingCorrection, sineCorrection, squareCorrection, hRise, hdiv]
  unfold cosShift at hden ⊢
  field_simp [hden.ne', hco.ne', hsm.ne', hsn.ne'] <;> ring))

private abbrev sin_delta {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π/2) :
    sin y - sin x ≤ y-x := by
 aesop (add norm -1000 (by
  have h₁ : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  have h₂ : 0 ≤ sin (y-x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have h₃ := sin_add x (y-x)
  rw [show x+(y-x)=y by ring] at h₃
  have h₄ := mul_le_of_le_one_right h₁ (cos_le_one (y-x))
  have h₅ := mul_le_of_le_one_left h₂ (cos_le_one x)
  linarith only [h₃, h₄, h₅, sin_le (x := y-x) (sub_nonneg.mpr hxy)]))

private noncomputable def cosQuotient (a e x : ℝ) : ℝ :=
  cosShift a x / (cosShift a x-e*sin a)

private abbrev cos_quotient_bounds {a e x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380)
    (he : e = 1 ∨ e = -1) (hx : 4*a ≤ x) (hx' : x ≤ π/4) :
    49/50 ≤ cosQuotient a e x ∧ cosQuotient a e x ≤ 1/(1-2*a) := by
 aesop (add norm -1000 (by
  have hden := shift_den_pos ha.le ha' he hx hx'
  have hc := shift_pos ha.le hx hx'
  have hsn : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith [pi_pos])
  have hshift : -a ≤ e*sin a ∧ e*sin a ≤ a := by
    rcases he with rfl | rfl <;> constructor <;> linarith [sin_le ha.le]
  constructor
  · apply (le_div_iff₀ hden).mpr
    linarith only [hshift.1, hc, ha']
  · apply (div_le_div_iff₀ hden (by linarith : 0 < 1-2*a)).mpr
    nlinarith only [hshift.2, mul_le_mul_of_nonneg_left hc ha.le, ha.le]))

private abbrev blockRatio_group {a e x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380) (he : e=1 ∨ e= -1)
    (hx : 4*a ≤ x) (hx' : x ≤ π/4) :
    blockRatio a e x =
      (4*(sin (x-2*a)*cos x))*cosQuotient a e x*sineCorrection a x*squareCorrection a x := by
 aesop (add norm -1000 (by
  have h := sum_sin_product x (x-2*a)
  rw [show x+(x-2*a)=2*(x-a) by ring, show x-(x-2*a)=2*a by ring] at h
  have h' : rising a x = 2*sin (x-2*a)*cos x := by unfold rising; linear_combination h
  rw [blockRatio_factor ha ha' he hx hx', risingCorrection, h', cosQuotient]
  ring))

abbrev blockRatio_front {a e x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380) (he : e=1 ∨ e= -1)
    (hx : 4*a ≤ x) (hx' : x ≤ π/4) : blockRatio a e x ≤ 4*sin x/(1-2*a) := by
 aesop (add norm -1000 (by
  have hy : sin (x-2*a) ≤ sin x :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
  have hs : 0 ≤ sin (x-2*a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hxsin : 0 ≤ sin x := hs.trans hy
  have hbase : 4*(sin (x-2*a)*cos x) ≤ 4*sin x := by
    linarith only [hy, mul_le_of_le_one_right hs (cos_le_one x)]
  have hcos := cos_quotient_bounds ha ha' he hx hx'
  have hsin : sineCorrection a x ≤ 1 := by
    apply (div_le_one (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))).mpr
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
  have hsq : squareCorrection a x ≤ 1 :=
    sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [blockRatio_group ha ha' he hx hx']
  calc
    _ ≤ 4*sin x*(1/(1-2*a))*1*1 := mul_le_mul
      (mul_le_mul (mul_le_mul hbase hcos.2 (by linarith [hcos.1]) (by positivity)) hsin
        (sine_correction_nonneg ha hx hx') (by
          have : 0 < 1-2*a := by linarith
          positivity))
      hsq (square_correction_nonneg ha hx hx') (by
        have : 0 < 1-2*a := by linarith
        positivity)
    _ = _ := by ring))

abbrev blockRatio_small {a e x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380) (he : e=1 ∨ e= -1)
    (hx : 4*a ≤ x) (hx' : x ≤ π/16) : blockRatio a e x ≤ 5/6 := by
 aesop (add norm -1000 (by
  apply (blockRatio_front ha ha' he hx (by linarith [pi_pos])).trans
  apply (div_le_iff₀ (by linarith : 0 < 1-2*a)).mpr
  linarith only [sin_le (x := x) (by linarith), hx', ha', pi_lt_d2]))

abbrev blockRatio_second {a e : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380) (he : e=1 ∨ e= -1) :
    blockRatio a e (8*a) ≤ 33*a := by
 aesop (add norm -1000 (by
  have h := blockRatio_front ha ha' he (x := 8*a) (by linarith) (by linarith [pi_gt_three])
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1-2*a)).mpr
  have hh := mul_nonneg ha.le (sub_nonneg.mpr ha')
  nlinarith only [sin_le (x := 8*a) (by positivity), hh, ha.le]))

abbrev blockRatio_first {a e : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380) (he : e=1 ∨ e= -1) :
    blockRatio a e (4*a) ≤ 4*a := by
 aesop (add norm -1000 (by
  have hdom : 4*a ≤ π/4 := by linarith [pi_gt_three]
  have hs₂ : 0 < sin (2*a) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_gt_three])
  have hs₁ : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_gt_three])
  have hc := cos_quotient_bounds ha ha' he (x := 4*a) le_rfl hdom
  have hc' : cosQuotient a e (4*a) ≤ 4/3 := hc.2.trans (by
    apply (div_le_iff₀ (by linarith : 0 < 1-2*a)).mpr
    linarith only [ha'])
  have heq : (4*(sin (4*a-2*a)*cos (4*a)))*cosQuotient a e (4*a)*sineCorrection a (4*a) =
      (4*(sin a*cos (4*a)))*cosQuotient a e (4*a) := by
    rw [sineCorrection, show 4*a-2*a=2*a by ring, show 4*a/2=2*a by ring, show 2*a-a=a by ring]
    field_simp [hs₂.ne']
  have hs : squareCorrection a (4*a) ≤ 3/4 := by
    unfold squareCorrection
    rw [show 4*a-2*a=2*a by ring]
    have hh : (1:ℝ)/4 ≤ sin a^2/sin (2*a)^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hs₂)).mpr
      have h₃ : sin (2*a) ≤ 2*sin a := by
        rw [sin_two_mul]
        exact mul_le_of_le_one_right (by positivity) (cos_le_one a)
      have h₄ : sin (2*a)^2 ≤ (2*sin a)^2 := by gcongr
      nlinarith only [h₄]
    linarith only [hh]
  have hsin : 4*(sin a*cos (4*a)) ≤ 4*a :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hs₁.le (cos_le_one (4*a))).trans
      (sin_le ha.le)) (by norm_num)
  rw [blockRatio_group ha ha' he le_rfl hdom, heq]
  calc
    _ ≤ (4*a*(4/3))*(3/4) := mul_le_mul
      (mul_le_mul hsin hc' (by linarith [hc.1]) (by positivity))
      hs (square_correction_nonneg ha le_rfl hdom) (by positivity)
    _ = _ := by ring))

noncomputable def oddStep (e x : ℝ) : ℝ := sin x/sin (π/4+e*x/2)

noncomputable def secondStep (x : ℝ) : ℝ := cos x/cos (x/2)

noncomputable def fourthStep (x : ℝ) : ℝ := cos x/sin (x/2)

private abbrev odd_den_pos {e x : ℝ} (he : e=1 ∨ e= -1) (hx : 0 ≤ x) (hx' : x ≤ π/4) :
    0 < sin (π/4+e*x/2) := by
 aesop (add norm -1000 (by
  apply sin_pos_of_pos_of_lt_pi
  · rcases he with rfl | rfl <;> linarith [pi_pos]
  · rcases he with rfl | rfl <;> linarith [pi_pos]))

abbrev steps_multiply {a e x : ℝ} :
    oddStep e (x-3*a)*secondStep (x-2*a)*oddStep (-e) (x-a)*fourthStep x =
      blockRatio a e x := by
 aesop (add norm -1000 (by
  unfold oddStep secondStep fourthStep blockRatio
  simp only [div_mul_div_comm, neg_mul]
  rw [show π/4+ -(e*(x-a))/2 = π/4-e*(x-a)/2 by ring]))

abbrev oddStep_small_le_one {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/4) :
    oddStep 1 x ≤ 1 := by
 aesop (add norm -1000 (by
  apply (div_le_one (odd_den_pos (Or.inl rfl) hx hx')).mpr
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
    (by linarith [pi_pos])))

abbrev oddStep_le_two {e x : ℝ} (he : e=1 ∨ e= -1) (hx : 0 ≤ x) (hx' : x ≤ π/4) :
    oddStep e x ≤ 2 := by
 aesop (add norm -1000 (by
  apply (div_le_iff₀ (odd_den_pos he hx hx')).mpr
  have h₁ : sin x ≤ sin (π/4) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hx'
  have h₂ : sin (π/8) ≤ sin (π/4+e*x/2) := by
    rcases he with rfl | rfl <;>
      apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_pos]
  have h₃ := sin_two_mul (π/8)
  rw [show 2*(π/8)=π/4 by ring] at h₃
  have hz : 0 ≤ 2*sin (π/8) := by
    have hs : 0 ≤ sin (π/8) := sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    positivity
  linarith only [h₁, h₂, h₃, mul_le_of_le_one_right hz (cos_le_one (π/8))]))

abbrev secondStep_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/4) :
    7/10 ≤ secondStep x ∧ secondStep x ≤ 1 := by
 aesop (add norm -1000 (by
  have hy : 0 < cos (x/2) := (by norm_num : (0:ℝ) < 7/10).trans_le
    (cos_07 (by linarith) (by linarith [pi_pos]))
  constructor
  · apply (le_div_iff₀ hy).mpr
    linarith only [cos_07 hx hx', cos_le_one (x/2)]
  · apply (div_le_one hy).mpr
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)))

abbrev fourthStep_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/4) :
    7/4 ≤ fourthStep x := by
 aesop (add norm -1000 (by
  apply (le_div_iff₀ (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))).mpr
  linarith only [sin_le (x := x/2) (by linarith), hx', pi_lt_d2, cos_07 hx.le hx']))

abbrev oddStep_initial {a e : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380) (he : e=1 ∨ e= -1) :
    oddStep e a ≤ 3*a/2 := by
 aesop (add norm -1000 (by
  have hπ : a ≤ π/4 := by linarith [pi_gt_three]
  have hl : (7:ℝ)/10 ≤ sin (π/4) := by
    rw [sin_pi_div_four]
    nlinarith [sqrt_nonneg (2:ℝ), sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hd := sin_delta (x := π/4-a/2) (y := π/4) (by linarith [pi_gt_three])
    (by linarith) (by linarith [pi_pos])
  have harg : sin (π/4-a/2) ≤ sin (π/4+e*a/2) := by
    rcases he with rfl | rfl <;> apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_gt_three]
  have hden : (2:ℝ)/3 ≤ sin (π/4+e*a/2) := by linarith only [hl, hd, harg, ha']
  apply (div_le_iff₀ (odd_den_pos he ha.le hπ)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hden ha.le, sin_le ha.le]))

abbrev oddStep_late {a e x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380) (he : e=1 ∨ e= -1)
    (hx : 3*π/16-a ≤ x) (hx' : x ≤ π/4) : 1/2 ≤ oddStep e x := by
 aesop (add norm -1000 (by
  have hsin : (1:ℝ)/2 ≤ sin x := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      (by linarith [pi_gt_three])
  apply (le_div_iff₀ (odd_den_pos he (by linarith [pi_gt_three]) hx')).mpr
  linarith only [hsin, sin_le_one (π/4+e*x/2)]))

private abbrev near_end_sine {a x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380)
    (hx : π/4-(5/2)*a ≤ x) (hx' : x ≤ π/4) : (7:ℝ)/10 ≤ sin x := by
 aesop (add norm -1000 (by
  have h := sin_delta (x := x) (y := π/4) (by linarith [pi_gt_three]) hx' (by linarith [pi_pos])
  have hs : (707:ℝ)/1000 ≤ sin (π/4) := by
    rw [sin_pi_div_four]
    nlinarith [sqrt_nonneg (2:ℝ), sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  linarith only [h, hs, hx, ha']))

abbrev oddStep_end_large {a x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380)
    (hx : π/4-(5/2)*a ≤ x) (hx' : x ≤ π/4) : 7/4 ≤ oddStep (-1) x := by
 aesop (add norm -1000 (by
  have hsin := near_end_sine ha ha' hx hx'
  have hd := sin_le (x := π/4+(-1)*x/2) (by linarith [pi_pos])
  apply (le_div_iff₀ (odd_den_pos (Or.inr rfl) (by linarith [pi_gt_three]) hx')).mpr
  linarith only [hd, hsin, hx, ha', pi_lt_d2]))

abbrev oddStep_end_small {a x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380)
    (hx : π/4-(5/2)*a ≤ x) (hx' : x ≤ π/4) : 3/4 ≤ oddStep 1 x := by
 aesop (add norm -1000 (by
  have hsin := near_end_sine ha ha' hx hx'
  have hco₀ : cos (π/4) ≤ (71:ℝ)/100 := by
    rw [cos_pi_div_four]
    nlinarith [sqrt_nonneg (2:ℝ), sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hcs : cos (π/8)^2 ≤ (14/15 : ℝ)^2 := by
    have h := cos_two_mul (π/8)
    rw [show 2*(π/8)=π/4 by ring] at h
    nlinarith only [h, hco₀]
  have hco : cos (π/8) ≤ 14/15 := by
    nlinarith only [hcs]
  have hs : sin (3*π/8) ≤ 14/15 := by
    rw [show 3*π/8=π/2-π/8 by ring, sin_pi_div_two_sub]
    exact hco
  have ht : sin (π/4+1*x/2) ≤ sin (3*π/8) := by
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) (by linarith [pi_pos])
      (by linarith)
  apply (le_div_iff₀ (odd_den_pos (Or.inl rfl) (by linarith [pi_gt_three]) hx')).mpr
  linarith only [hsin, hs, ht]))

end MockUOne

namespace MockUOne

open Real Finset

private abbrev transition_front {a e x : ℝ} (ha : 0< a) (ha' : a≤ 1/380) (he : e=1 ∨ e= -1)
    (hx : 4*a≤ x) (hx' : x≤ 3*π/32) : blockRatio a e x≤ 6/5 := by
 aesop (add norm -1000 (by
  refine (blockRatio_front ha ha' he hx (by linarith [pi_pos])).trans ?_
  apply (div_le_iff₀ (by linarith : 0< 1-2*a)).mpr
  linarith only [sin_le (x := x) (by linarith),hx',ha',pi_lt_d2]))

private abbrev transition_third {a e : ℝ} (ha : 0< a) (ha' : a≤ 1/380) (he : e=1 ∨ e= -1) :
    blockRatio a e (12*a)≤ 49*a := by
 aesop (add norm -1000 (by
  refine (blockRatio_front ha ha' he (by linarith) (by linarith [pi_gt_three])).trans ?_
  apply (div_le_iff₀ (by linarith : 0< 1-2*a)).mpr
  have h := mul_nonneg ha.le (sub_nonneg.mpr ha')
  nlinarith only [sin_le (x := 12*a) (by positivity),h,ha.le]))

private abbrev transition_base_lower {a e x : ℝ} (ha : 0< a) (ha' : a≤ 1/380) (he : e=1 ∨ e= -1)
    (hx : 3*π/32≤ x) (hx' : x≤ π/4) : (49/50)^4*(2*sin (2*x))≤ blockRatio a e x := by
 aesop (add norm -1000 (by
  have hdom : 4*a≤ x := by linarith [pi_gt_three]
  have hxsin : (27:ℝ)/100≤ sin x := by
    calc
      _ ≤ sin (9/32) := by linarith only [sin_ge_sub_cube (show (0:ℝ)≤ 9/32 by norm_num)]
      _ ≤ sin x := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
        (by linarith [pi_gt_three])
  have hy := sin_delta (x := x-2*a) (y := x) (by linarith) (by linarith) (by linarith [pi_pos])
  have hys : (49/50)*sin x≤ sin (x-2*a) := by linarith only [hxsin,hy,ha']
  have hypos : (1:ℝ)/5≤ sin (x-2*a) := by linarith only [hxsin,hy,ha']
  have hsc : (49:ℝ)/50≤ sineCorrection a x := by
    have h := sin_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at h
    have hsin : (27:ℝ)/200≤ sin (x/2) := by
      have hh := mul_le_of_le_one_right
        (show 0≤ 2*sin (x/2) by
          have hg : 0≤ sin (x/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
          positivity) (cos_le_one (x/2))
      linarith only [h,hh,hxsin]
    have hd := sin_delta (x := x/2-a) (y := x/2) (by linarith) (by linarith) (by linarith [pi_pos])
    apply (le_div_iff₀ (by linarith : 0< sin (x/2))).mpr
    linarith only [hsin,hd,ha']
  have hsq : (49:ℝ)/50≤ squareCorrection a x := by
    have haSq : sin a^2≤(1/380:ℝ)^2 := by
      have ht := (sin_le ha.le).trans ha'
      have hz := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith [pi_gt_three])
      gcongr
    have hySq : (1/5:ℝ)^2≤ sin (x-2*a)^2 := by gcongr
    have hd : sin a^2/sin (x-2*a)^2≤ 1/50 := by
      apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0< sin (x-2*a)))).mpr
      linarith only [haSq,hySq]
    unfold squareCorrection
    linarith only [hd]
  have hc := (cos_quotient_bounds ha ha' he hdom hx').1
  have hcos := cos_07 (show 0≤ x by linarith) hx'
  have hsin : 0≤ sin (2*x) := sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hbase : (49/50)*(2*sin (2*x))≤ 4*(sin (x-2*a)*cos x) := by
    rw [sin_two_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hys (show 0≤ cos x by linarith only [hcos])]
  rw [blockRatio_group ha ha' he hdom hx']
  calc
    _ = ((49/50)*(2*sin (2*x)))*(49/50)*(49/50)*(49/50) := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul (mul_le_mul hbase hc (by norm_num) (by positivity)) hsc (by norm_num) (by positivity))
      hsq (by norm_num) (by positivity)))

private abbrev transition_back {a e x : ℝ} (ha : 0< a) (ha' : a≤ 1/380) (he : e=1 ∨ e= -1)
    (hx : 3*π/32≤ x) (hx' : x≤ π/4) : 1≤ blockRatio a e x := by
 aesop (add norm -1000 (by
  have h := sin_le_sin_of_le_of_le_pi_div_two (x := 7/12) (y := 2*x)
    (by linarith [pi_pos]) (by linarith) (by linarith [pi_gt_d2])
  have h₁ := sin_ge_sub_cube (show (0:ℝ)≤ 7/12 by norm_num)
  exact (by linarith only [h,h₁] : 1≤(49/50)^4*(2*sin (2*x))).trans (transition_base_lower ha ha' he hx hx')))

private abbrev transition_gain {J t : ℕ} (hJ : 18≤ J) (ht : t≤(J-2)/2+2) :
    (5/6:ℝ)^(J-3)*(6/5:ℝ)^t ≤ (5/6:ℝ)^5 := by
 aesop (add norm -1000 (by
  have hK : 5≤ J-3-t := by omega
  have hMul : (5/6:ℝ)^t*(6/5:ℝ)^t=1 := by rw [← mul_pow,show (5/6:ℝ)*(6/5)=1 by norm_num,one_pow]
  calc
    _ = (5/6:ℝ)^(J-3-t) := by
      conv_lhs => rw [show J-3=t+(J-3-t) by omega,pow_add]
      linear_combination ((5/6:ℝ)^(J-3-t))*hMul
    _ ≤ _ := MockSixth.power_decreases (by norm_num) (by norm_num) hK))

private abbrev transition_late {a e x : ℝ} (ha : 0< a) (ha' : a≤ 1/380) (he : e=1 ∨ e= -1)
    (hx : 3*π/16≤ x) (hx' : x≤ π/4) : 3/2≤ blockRatio a e x := by
 aesop (add norm -1000 (by
  have hs : sin (π/3)≤ sin (2*x) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith [pi_pos])
  rw [sin_pi_div_three] at hs
  refine (show (3/2:ℝ)≤(49/50)^4*(2*sin (2*x)) by
    nlinarith only [hs, sq_sqrt (by norm_num : (0:ℝ)≤ 3), sqrt_nonneg (3:ℝ)]).trans ?_
  exact transition_base_lower ha ha' he (by linarith [pi_pos]) hx'))

private abbrev transition_envelope {E : ℕ → ℝ} {J K d j : ℕ} (hJ : 0 ≤ E J)
    (hJK : J ≤ K) (hJj : J ≤ j) (hjd : j ≤ d)
    (hGrow : ∀ i, J ≤ i → i < K → E (i+1) ≤ (6/5)*E i)
    (hBack : ∀ i, K ≤ i → i < d → E i ≤ E (i+1)) : E j ≤ max (E J*(6/5:ℝ)^(K-J)) (E d) := by
 aesop (add norm -1000 (by
  by_cases h : j≤ K
  · have hg (k : ℕ) (hk : J≤ k) (hk' : k≤ K) : E k≤ E J*(6/5:ℝ)^(k-J) := by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        calc
          _ ≤ (6/5)*E k := hGrow k hk (by omega)
          _ ≤ (6/5)*(E J*(6/5:ℝ)^(k-J)) := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
          _ = _ := by rw [show k+1-J=k-J+1 by omega,pow_succ]; ring
    exact (hg j hJj h).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega : j-J≤ K-J)) hJ).trans (le_max_left _ _))
  · have hb (k : ℕ) (hk : j≤ k) (hk' : k≤ d) : E j≤ E k := by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (ih (by omega)).trans (hBack k (by omega) (by omega))
    exact (hb d hjd le_rfl).trans (le_max_right _ _)))

end MockUOne


namespace MockUOne

open Real Finset

private def fourBlock (R : ℕ → ℝ) (i : ℕ) : ℝ :=
  R (4*i+1)+R (4*i+2)+R (4*i+3)+R (4*i+4)

private abbrev sum_four_blocks (R : ℕ → ℝ) (L : ℕ) :
    (∑ j ∈ range (4*L), R (j+1)) = ∑ i ∈ range L, fourBlock R i := by
 aesop (add norm -1000 (by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 4*(L+1) = 4*L+1+1+1+1 by omega, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ (fourBlock R), ih, fourBlock]
    ring))

private abbrev fourth_middle_number {n : ℕ} (hn : 601 ≤ n) :
    sqrt (n : ℝ)*(2/3 : ℝ)^(n/32-1) ≤ 3/100 := by
 aesop (add norm -1000 (by
  let k := n/32-1
  have hk : 17 ≤ k := by omega
  have hnc : (n : ℝ) ≤ 34*((k : ℝ)+1) := by
    exact_mod_cast (show n ≤ 34*(k+1) by omega)
  have hf := MockSixth.affine_geometric_bound (u := 4/9) (C := 9/340000)
    (by norm_num) (by norm_num) hk (by decide) (by norm_num)
  have hg := mul_le_mul_of_nonneg_right hnc (pow_nonneg (by norm_num : (0:ℝ) ≤ 4/9) k)
  have hs : (sqrt (n : ℝ)*(2/3 : ℝ)^k)^2 = (n : ℝ)*(4/9 : ℝ)^k := by
    rw [mul_pow, sq_sqrt (by positivity), pow_right_comm _ k 2]
    norm_num
  change sqrt (n : ℝ)*(2/3 : ℝ)^k ≤ 3/100
  nlinarith [show 0 ≤ sqrt (n : ℝ)*(2/3 : ℝ)^k by positivity]))

set_option maxRecDepth 2500 in
set_option maxHeartbeats 900000 in
abbrev normalized_u_one_bound {n m : ℕ} {R : ℕ → ℝ} (hnm : n = 2*m+1) (hn : 601 ≤ n)
    (hR : ∀ j ≤ m, 0 < R j) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/380) (hna : (n : ℝ)*a ≤ 8/5) :
    let L := m/4
    let J := n/32
    let K := (3*n+63)/64-1
    let d := (3*n+31)/32-1
    let E := fun j => R (4*j)
    R 1+R 2+R 3 ≤ 6*a →
    E 1 ≤ 4*a →
    E 2 ≤ 33*a*E 1 →
    E 3 ≤ 49*a*E 2 →
    (∀ i < J, E (i+1) ≤ (5/6)*E i) →
    (∀ i, J ≤ i → i < K → E (i+1) ≤ (6/5)*E i) →
    (∀ i, K ≤ i → i < d → E i ≤ E (i+1)) →
    (∀ i, d ≤ i → i < L → E i ≤ (2/3)*E (i+1)) →
    (∀ i < L, R (4*i+1)+R (4*i+2)+R (4*i+3) ≤ 6*E i) →
    (∀ i, d ≤ i → i < L → fourBlock R i ≤ (22/5)*E (i+1)) →
    E L ≤ 4/(3*sqrt (n : ℝ)) →
    (∑ j ∈ range (m-4*L), R (4*L+j+1)) ≤ 5/(2*sqrt (n : ℝ)) →
    (∑ j ∈ range m, R (j+1)) < 1 := by
 aesop (add norm -1000 (by
  dsimp only
  intro hf₀ hf₁ hf₂ hf₃ hearly hGrow hBack hlate hinside hlast hEL htail
  let L := m/4
  let J := n/32
  let K := (3*n+63)/64-1
  let d := (3*n+31)/32-1
  let E := fun j => R (4*j)
  let P := fourBlock R
  have hJ : 18 ≤ J := by omega
  have hJd : J ≤ d := by omega
  have hdL : d < L := by omega
  have hdgap : J-1 ≤ L-d := by omega
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsn : 0 < sqrt (n : ℝ) := sqrt_pos.2 hpos
  have hsn24 : (24:ℝ) ≤ sqrt (n : ℝ) := by
    have h : (601:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_sqrt hpos.le]
  have hE (j : ℕ) (hj : j ≤ L) : 0 < E j := hR _ (by omega)
  have hE2 : E 2 ≤ 132*a^2 := by
    exact hf₂.trans (by
      have h := mul_le_mul_of_nonneg_left hf₁ (by positivity : 0 ≤ 33*a)
      nlinarith only [h])
  have hP (i : ℕ) (hi : i < L) : P i ≤ 6*E i+E (i+1) := by
    dsimp [P, fourBlock, E]
    rw [show 4*i+4=4*(i+1) by omega]
    exact add_le_add (hinside i hi) le_rfl
  have hfront : (∑ i ∈ range J, P i) ≤ 38*a+5544*a^2 := by
    have ht₀ : P 0 ≤ 10*a := by
      change R 1+R 2+R 3+E 1 ≤ _
      linarith only [hf₀, hf₁]
    have ht (i : ℕ) (hi : i < J-1) : P (i+1) ≤ 7*E (i+1) := by
      have hg := hP (i+1) (by omega)
      have hh := hearly (i+1) (by omega)
      linarith only [hg, hh, (hE (i+1) (by omega)).le]
    have hp := sum_le_sum (fun i hi => ht i (mem_range.mp hi))
    rw [← mul_sum] at hp
    have hge := MockRatioBounds.partial_sum_geometric (R := fun i => E (i+2)) (a := J-2)
      (hE 2 (by omega)).le (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num)
      (fun i _ => hearly (i+2) (by omega))
    have hges : (∑ i ∈ range (J-2), E (i+2)) ≤ 792*a^2 := by
      calc
        _ ≤ E 2/(1-(5/6:ℝ)) := hge
        _ = 6*E 2 := by ring
        _ ≤ _ := by nlinarith only [hE2]
    have hs : (∑ i ∈ range (J-1), E (i+1)) ≤ 792*a^2+4*a := by
      rw [show J-1=(J-2)+1 by omega, sum_range_succ']
      exact add_le_add hges hf₁
    rw [show J=(J-1)+1 by omega, sum_range_succ']
    have hk := hp.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 7))
    nlinarith only [ht₀, hk]
  have hE3 : E 3 ≤ 6468*a^3 := by
    refine hf₃.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hE2 (by positivity : 0≤ 49*a)]
  have hEfirst (j : ℕ) (hj : j+3 ≤ J) : E (j+3) ≤ E 3*(5/6 : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (5/6)*E (j+3) := hearly (j+3) (by omega)
        _ ≤ (5/6)*(E 3*(5/6 : ℝ)^j) := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hElast (j : ℕ) (hj : j ≤ L-d) : E (L-j) ≤ E L*(2/3 : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (2/3)*E (L-j) := by
          have hw := hlate (L-(j+1)) (by omega) (by omega)
          rwa [show L-(j+1)+1=L-j by omega] at hw
        _ ≤ (2/3)*(E L*(2/3 : ℝ)^j) := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hKJ : J≤ K := by omega
  have hGain := transition_gain hJ (show K-J≤(J-2)/2+2 by omega)
  let M := E J*(6/5:ℝ)^(K-J)
  have hmidJ : (n : ℝ)/2*M≤ 1/50 := by
    have he := hEfirst (J-3) (by omega)
    rw [show J-3+3=J by omega] at he
    have hBound : M≤ 6468*a^3*(5/6:ℝ)^5 := by
      unfold M
      calc
        _ ≤ (E 3*(5/6:ℝ)^(J-3))*(6/5:ℝ)^(K-J) := mul_le_mul_of_nonneg_right he (by positivity)
        _ = E 3*((5/6:ℝ)^(J-3)*(6/5:ℝ)^(K-J)) := by ring
        _ ≤ _ := mul_le_mul hE3 hGain (by positivity) (by positivity)
    calc
      _ ≤ (n:ℝ)/2*(6468*a^3*(5/6:ℝ)^5) := mul_le_mul_of_nonneg_left hBound (by positivity)
      _ = (3234*((n:ℝ)*a)*a^2)*(5/6:ℝ)^5 := by ring
      _ ≤ (3234*(8/5)*(1/380)^2)*(5/6:ℝ)^5 := by gcongr
      _ ≤ _ := by norm_num
  have hmidD : (n : ℝ)/2*E d ≤ 1/50 := by
    have hp := hElast (L-d) le_rfl
    rw [show L-(L-d)=d by omega] at hp
    have hpow := MockSixth.power_decreases (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hdgap
    have heq : (n : ℝ)/2*(4/(3*sqrt (n : ℝ))) = (2/3)*sqrt (n : ℝ) := by
      field_simp [hsn.ne']
      nlinarith only [sq_sqrt hpos.le]
    calc
      _ ≤ (n : ℝ)/2*(E L*(2/3 : ℝ)^(L-d)) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ (n : ℝ)/2*((4/(3*sqrt (n : ℝ)))*(2/3 : ℝ)^(J-1)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hEL hpow (by positivity) (by positivity)) (by positivity)
      _ = (2/3)*(sqrt (n : ℝ)*(2/3 : ℝ)^(J-1)) := by rw [← mul_assoc, heq, mul_assoc]
      _ ≤ (2/3)*(3/100) := mul_le_mul_of_nonneg_left (fourth_middle_number hn) (by norm_num)
      _ = _ := by norm_num
  have hmid : (∑ i ∈ range (d-J), P (J+i)) ≤ 1/50 := by
    have hbound (j : ℕ) (hj₀ : J ≤ j) (hj₁ : j ≤ d) : E j ≤ max M (E d) :=
      transition_envelope (hE J (by omega)).le hKJ hj₀ hj₁ hGrow hBack
    have hterm (i : ℕ) (hi : i < d-J) : P (J+i) ≤ 7*max M (E d) := by
      have hp := hP (J+i) (by omega)
      have hl := hbound (J+i) (by omega) (by omega)
      have hr := hbound (J+i+1) (by omega) (by omega)
      linarith only [hp, hl, hr]
    have hle := sum_le_sum (fun i hi => hterm i (mem_range.mp hi))
    rw [sum_const, card_range, nsmul_eq_mul] at hle
    have hcount : 7*((d-J : ℕ) : ℝ) ≤ (n : ℝ)/2 := by
      have h₀ : 14*((d-J : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 14*(d-J) ≤ n by omega)
      linarith only [h₀]
    have hm' : (n : ℝ)/2*max M (E d) ≤ 1/50 := by
      by_cases hz : M ≤ E d
      · simpa [max_eq_right hz] using hmidD
      · simpa [max_eq_left (le_of_not_ge hz)] using hmidJ
    apply hle.trans
    rw [← mul_assoc, mul_comm ((d-J : ℕ) : ℝ) (7 : ℝ)]
    exact (mul_le_mul_of_nonneg_right hcount ((hE d (by omega)).le.trans (le_max_right _ _))).trans hm'
  have hback : (∑ i ∈ range (L-d), P (d+i)) ≤ 88/(5*sqrt (n : ℝ)) := by
    have hsum : (∑ i ∈ range (L-d), E (d+i+1)) ≤ E L/(1-(2/3 : ℝ)) := by
      rw [← sum_range_reflect (fun i => E (d+i+1))]
      have hh := MockRatioBounds.partial_sum_geometric (R := fun i => E (L-i)) (a := L-d)
        (by simpa only [Nat.sub_zero] using (hE L le_rfl).le) (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
        (fun i hi => by
          have he' := hlate (L-(i+1)) (by omega) (by omega)
          rwa [show L-(i+1)+1=L-i by omega] at he')
      have heq : (∑ i ∈ range (L-d), E (d+((L-d)-1-i)+1)) = ∑ i ∈ range (L-d), E (L-i) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        congr 1
        omega
      rw [heq]
      simpa only [Nat.sub_zero] using hh
    have hpart := sum_le_sum (fun i (hi : i ∈ range (L-d)) =>
      hlast (d+i) (by omega) (by have := mem_range.mp hi; omega))
    rw [← mul_sum] at hpart
    calc
      _ ≤ (22/5)*(∑ i ∈ range (L-d), E (d+i+1)) := hpart
      _ ≤ (22/5)*(E L/(1-(2/3 : ℝ))) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (66/5)*E L := by ring
      _ ≤ (66/5)*(4/(3*sqrt (n : ℝ))) := mul_le_mul_of_nonneg_left hEL (by norm_num)
      _ = _ := by ring
  have hsum : (∑ j ∈ range (4*L), R (j+1)) ≤ 38*a+5544*a^2+1/50+88/(5*sqrt (n : ℝ)) := by
    rw [sum_four_blocks]
    change (∑ i ∈ range L, P i) ≤ _
    conv_lhs => rw [show L=J+(d-J)+(L-d) by omega]
    rw [sum_range_add P (J+(d-J)), sum_range_add P J, show J+(d-J)=d by omega]
    exact add_le_add (add_le_add hfront hmid) hback
  have ht : (∑ j ∈ range m, R (j+1)) ≤ 38*a+5544*a^2+1/50+(201/10)/sqrt (n : ℝ) := by
    conv_lhs => rw [show m=4*L+(m-4*L) by omega, sum_range_add]
    calc
      _ ≤ 38*a+5544*a^2+1/50+88/(5*sqrt (n : ℝ))+5/(2*sqrt (n : ℝ)) := add_le_add hsum htail
      _ = _ := by ring
  have haSq : a^2 ≤ (1/380 : ℝ)^2 := by rw [pow_two, pow_two]; gcongr
  have hs : (201/10)/sqrt (n : ℝ) ≤ (201/10)/24 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsn24
  linarith only [ht, ha', haSq, hs]))

end MockUOne

namespace MockUOne

open Real Finset
open MockSixth (oddMinus)
open MockSigma (linProd plusOdd)

private noncomputable def quarterSign (m : ℕ) : ℝ := if Even m then -1 else 1

private def quarterIndex (m : ℕ) : ℕ := if Even m then m/2 else (m+1)/2

private abbrev quarter_data (m : ℕ) :
    (Even m ∧ quarterSign m = -1 ∧ 4*quarterIndex m=2*m) ∨
    (Odd m ∧ quarterSign m = 1 ∧ 4*quarterIndex m=2*m+2) := by
 aesop (add norm -1000 (by
  rcases Nat.even_or_odd m with hm | hm
  · refine Or.inl ⟨hm, by simp [quarterSign, hm], ?_⟩
    rw [quarterIndex, if_pos hm]
    obtain ⟨k, hk⟩ := hm
    omega
  · have he : ¬Even m := by
      rintro ⟨i, hi⟩
      obtain ⟨k, hk⟩ := hm
      omega
    refine Or.inr ⟨hm, by simp [quarterSign, he], ?_⟩
    rw [quarterIndex, if_neg he]
    obtain ⟨k, hk⟩ := hm
    omega))

private abbrev quarter_coprime (m : ℕ) : (quarterIndex m).Coprime (2*m+1) := by
 aesop (add norm -1000 (by
  let i := quarterIndex m
  change i.Coprime (2*m+1)
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h₁ := Nat.gcd_dvd_right i (2*m+1)
  have h₂ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left i (2*m+1)) 4
  rcases quarter_data m with ⟨_, _, hi⟩ | ⟨_, _, hi⟩
  · have h : 2*m+1-4*i=1 := by dsimp [i]; omega
    simpa only [h] using Nat.dvd_sub h₁ h₂
  · have h : 4*i-(2*m+1)=1 := by dsimp [i]; omega
    simpa only [h] using Nat.dvd_sub h₂ h₁))

private noncomputable def quarterRoot (m : ℕ) : ℂ :=
  (Complex.exp (2*(π : ℂ)*Complex.I/((2*m+1 : ℕ) : ℂ))^(quarterIndex m))^(m+1)

private abbrev quarterRoot_spec (m : ℕ) : IsPrimitiveRoot (quarterRoot m) (2*m+1) :=
  (((Complex.isPrimitiveRoot_exp (2*m+1) (by omega)).pow_of_coprime (quarterIndex m)
    (quarter_coprime m)).pow_of_coprime (m+1) (MockEighthPairs.inner_coprime m))

private abbrev quarter_phase (m : ℕ) :
    (quarterRoot m)^2 = Complex.exp
      (Complex.I*((π/2+quarterSign m*(π/(2*((2*m+1 : ℕ) : ℝ))) : ℝ) : ℂ)) := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let a := π/(2*(n : ℝ))
  let b := Complex.exp (2*(π : ℂ)*Complex.I/(n : ℂ))
  let i := quarterIndex m
  let Q := b^i
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hQ : IsPrimitiveRoot Q n := (Complex.isPrimitiveRoot_exp n (by omega)).pow_of_coprime i (quarter_coprime m)
  have hsq : (quarterRoot m)^2 = Q := by
    change (Q^(m+1))^2 = Q
    rw [← pow_mul, show (m+1)*2=n+1 by omega, pow_succ, hQ.pow_eq_one, one_mul]
  have hpow : b^i = Complex.exp (Complex.I*((4*(i : ℝ)*a : ℝ) : ℂ)) := by
    unfold b a
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hna : 2*(n : ℝ)*a=π := by dsimp [a]; field_simp
  have hcn : (n : ℝ)=2*(m : ℝ)+1 := by simp [n]
  have he : 4*(i : ℝ)*a=π/2+quarterSign m*a := by
    rcases quarter_data m with ⟨_, he, hi⟩ | ⟨_, he, hi⟩
    · rw [he]
      have hi' : 4*(i:ℝ)=2*(m:ℝ) := by exact_mod_cast hi
      nlinarith only [hna, congrArg (· * a) hcn, congrArg (· * a) hi']
    · rw [he]
      have hi' : 4*(i:ℝ)=2*(m:ℝ)+2 := by exact_mod_cast hi
      nlinarith only [hna, congrArg (· * a) hcn, congrArg (· * a) hi']
  change (quarterRoot m)^2 = Complex.exp (Complex.I*((π/2+quarterSign m*a : ℝ) : ℂ))
  rw [hsq, show Q=b^i by rfl, hpow, he]))

private abbrev abs_sin_shift (i : ℕ) (x : ℝ) : |sin ((i:ℝ)*π+x)| = |sin x| := by
 aesop (add norm -1000 (by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show ((i+1:ℕ):ℝ)*π+x=((i:ℝ)*π+x)+π by push_cast; ring, sin_add_pi, abs_neg, ih]))

private abbrev abs_cos_shift (i : ℕ) (x : ℝ) : |cos ((i:ℝ)*π+x)| = |cos x| := by
 aesop (add norm -1000 (by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show ((i+1:ℕ):ℝ)*π+x=((i:ℝ)*π+x)+π by push_cast; ring, cos_add_pi, abs_neg, ih]))

private abbrev quarter_pow {Q : ℂ} {e a : ℝ}
    (hQ : Q = Complex.exp (Complex.I*((π/2+e*a : ℝ) : ℂ))) (j : ℕ) :
    Q^j = Complex.exp (Complex.I*(((j:ℝ)*(π/2+e*a) : ℝ) : ℂ)) := by
 aesop (add norm -1000 (by
  rw [hQ, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring))

private abbrev quarter_numerator_odd {Q : ℂ} {e a : ℝ}
    (hQ : Q = Complex.exp (Complex.I*((π/2+e*a : ℝ) : ℂ))) (he : e=1 ∨ e= -1)
    {j : ℕ} (hj : Odd j) (hx : 0 ≤ (j:ℝ)*a) (hx' : (j:ℝ)*a ≤ π/4) :
    ‖1+Q^(2*j)‖ = 2*sin ((j:ℝ)*a) := by
 aesop (add norm -1000 (by
  obtain ⟨i, hi⟩ := hj
  have hi' : (j:ℝ)=2*(i:ℝ)+1 := by exact_mod_cast hi
  have hang : (((2*j : ℕ):ℝ)*(π/2+e*a))/2 = (i:ℝ)*π+(π/2+e*((j:ℝ)*a)) := by
    push_cast
    nlinarith only [congrArg (· * π) hi']
  have hs := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  rw [quarter_pow hQ, MockSixth.norm_plus_exp, hang, abs_cos_shift,
    add_comm (π/2), cos_add_pi_div_two, abs_neg]
  rcases he with rfl | rfl <;> simp only [one_mul, neg_one_mul, sin_neg, abs_neg, abs_of_nonneg hs]))

private abbrev quarter_numerator_even {Q : ℂ} {e a : ℝ}
    (hQ : Q = Complex.exp (Complex.I*((π/2+e*a : ℝ) : ℂ))) (he : e=1 ∨ e= -1)
    {j : ℕ} (hj : Even j) (hx : 0 ≤ (j:ℝ)*a) (hx' : (j:ℝ)*a ≤ π/4) :
    ‖1+Q^(2*j)‖ = 2*cos ((j:ℝ)*a) := by
 aesop (add norm -1000 (by
  obtain ⟨i, hi⟩ := hj
  have hi' : (j:ℝ)=2*(i:ℝ) := by
    have hc : (j:ℝ)=(i:ℝ)+(i:ℝ) := by exact_mod_cast hi
    linarith
  have hang : (((2*j : ℕ):ℝ)*(π/2+e*a))/2 = (i:ℝ)*π+e*((j:ℝ)*a) := by
    push_cast
    nlinarith only [congrArg (· * π) hi']
  have hc := MockEighthPairs.cos_pos_quarter hx hx'
  rw [quarter_pow hQ, MockSixth.norm_plus_exp, hang, abs_cos_shift]
  rcases he with rfl | rfl <;> simp only [one_mul, neg_one_mul, cos_neg, abs_of_pos hc]))

private abbrev quarter_denominator {Q : ℂ} {e a : ℝ}
    (hQ : Q = Complex.exp (Complex.I*((π/2+e*a : ℝ) : ℂ))) {j i r : ℕ} (hj : j=4*i+r) :
    ‖1-Q^j‖ = 2*|sin ((r:ℝ)*π/4+e*((j:ℝ)*a)/2)| := by
 aesop (add norm -1000 (by
  have hi' : (j:ℝ)=4*(i:ℝ)+(r:ℝ) := by exact_mod_cast hj
  have hang : (j:ℝ)*(π/2+e*a)/2 = (i:ℝ)*π+((r:ℝ)*π/4+e*((j:ℝ)*a)/2) := by
    nlinarith only [congrArg (· * π) hi']
  rw [quarter_pow hQ, MockSixth.norm_minus_exp, hang, abs_sin_shift]))

private def secondFourthProduct (q : ℂ) (k : ℕ) : ℂ :=
  ∏ i ∈ range k, (1+q^(4*i+2))

private abbrev secondFourthProduct_eq {q Q : ℂ} (hQ : q^2=Q) (k : ℕ) :
    secondFourthProduct q k = plusOdd Q k := by
 aesop (add norm -1000 (by
  apply prod_congr rfl
  intro j _
  rw [← hQ, ← pow_mul, show 2*(2*j+1)=4*j+2 by omega]))

private abbrev secondFourth_ne_zero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) (k : ℕ) :
    secondFourthProduct q k ≠ 0 := by
 aesop (add norm -1000 (by
  apply prod_ne_zero_iff.mpr
  intro i _
  exact MockFinite.one_add_pow_ne_zero (show Odd (2*m+1) from ⟨m, rfl⟩) hq.pow_eq_one (by norm_num) _))

private abbrev reverse_u_one_norm_ratio {q : ℂ} {m k : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (hk : k < m) :
    ‖oddMinus q k / secondFourthProduct q k‖ /
      ‖oddMinus q (k+1) / secondFourthProduct q (k+1)‖ =
      ‖1+q^(4*k+2)‖ / ‖1-q^(2*k+1)‖ := by
 aesop (add norm -1000 (by
  have hp : oddMinus q (k+1) = oddMinus q k*(1-q^(2*k+1)) := by
    simp only [oddMinus, prod_range_succ]
  have hd : secondFourthProduct q (k+1) = secondFourthProduct q k*(1+q^(4*k+2)) := by
    simp only [secondFourthProduct, prod_range_succ]
  have hnum := norm_ne_zero_iff.mpr (MockSixth.oddMinus_ne_zero hq hk.le)
  have hden := norm_ne_zero_iff.mpr (secondFourth_ne_zero hq k)
  have hnumStep : ‖1-q^(2*k+1)‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm)
  have hdenStep : ‖1+q^(4*k+2)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro h
    exact secondFourth_ne_zero hq (k+1) (by rw [hd, h, mul_zero])
  rw [hp, hd, norm_div, norm_div, norm_mul, norm_mul]
  field_simp))

private abbrev reverse_u_one_step {q Q : ℂ} {m j : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (hQ : q^2=Q) (hj : 1 ≤ j) (hjm : j ≤ m) :
    let k := m-j
    ‖oddMinus q k / secondFourthProduct q k‖ /
      ‖oddMinus q (k+1) / secondFourthProduct q (k+1)‖ =
      ‖1+Q^(2*j)‖ / ‖1-Q^j‖ := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let k := m-j
  have hn : n ≠ 0 := by omega
  have hprimQ : IsPrimitiveRoot Q n := by
    rw [← hQ]
    exact MockSigma.primitive_square hq
  change ‖oddMinus q k / secondFourthProduct q k‖ /
      ‖oddMinus q (k+1) / secondFourthProduct q (k+1)‖ = _
  rw [reverse_u_one_norm_ratio hq (by omega)]
  have hu : q^(4*k+2) = (Q⁻¹)^(2*j) := by
    rw [show q^(4*k+2)=Q^(2*k+1) by rw [← hQ, ← pow_mul, show 2*(2*k+1)=4*k+2 by omega],
      show 2*k+1=n-2*j by omega,
      MockSigma.inverse_power_of_order hprimQ.pow_eq_one (hprimQ.ne_zero hn) (by omega)]
  have hv : q^(2*k+1) = (q⁻¹)^(2*j) := by
    rw [show 2*k+1=n-2*j by omega,
      MockSigma.inverse_power_of_order hq.pow_eq_one (hq.ne_zero hn) (by omega)]
  have hu' := MockSigma.norm_inverse_factor (one_mul (1 : ℂ)) norm_one (hprimQ.norm'_eq_one hn) (2*j)
  have hv' := MockSigma.norm_inverse_factor (by norm_num : (-1 : ℂ)*(-1)=1) (by simp) (hq.norm'_eq_one hn) (2*j)
  simp only [one_mul] at hu'
  simp only [neg_one_mul, ← sub_eq_add_neg] at hv'
  rw [hu, hv, hu', hv', show Q^j=q^(2*j) by rw [← hQ, ← pow_mul]]))

private abbrev residue_one_formula {Q : ℂ} {a e : ℝ}
    (hQ : Q = Complex.exp (Complex.I*((π/2+e*a : ℝ) : ℂ))) (he : e=1 ∨ e= -1)
    (i : ℕ) (hx : 0 < ((4*i+1 : ℕ):ℝ)*a) (hx' : ((4*i+1 : ℕ):ℝ)*a ≤ π/4) :
    ‖1+Q^(2*(4*i+1))‖ / ‖1-Q^(4*i+1)‖ = oddStep e (((4*i+1 : ℕ):ℝ)*a) := by
 aesop (add norm -1000 (by
  let j := 4*i+1
  let x := (j:ℝ)*a
  have hu := quarter_numerator_odd hQ he (j := j) ⟨2*i, by omega⟩ hx.le hx'
  have hv := quarter_denominator hQ (j := j) (i := i) (r := 1) rfl
  simp only [Nat.cast_one, one_mul] at hv
  change ‖1-Q^j‖ = 2*|sin (π/4+e*x/2)| at hv
  rw [abs_of_pos (odd_den_pos he hx.le hx')] at hv
  change ‖1+Q^(2*j)‖ / ‖1-Q^j‖ = oddStep e x
  rw [hu, hv, oddStep, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]))

private abbrev residue_two_formula {Q : ℂ} {a e : ℝ}
    (hQ : Q = Complex.exp (Complex.I*((π/2+e*a : ℝ) : ℂ))) (he : e=1 ∨ e= -1)
    (i : ℕ) (hx : 0 < ((4*i+2 : ℕ):ℝ)*a) (hx' : ((4*i+2 : ℕ):ℝ)*a ≤ π/4) :
    ‖1+Q^(2*(4*i+2))‖ / ‖1-Q^(4*i+2)‖ = secondStep (((4*i+2 : ℕ):ℝ)*a) := by
 aesop (add norm -1000 (by
  let j := 4*i+2
  let x := (j:ℝ)*a
  have hu := quarter_numerator_even hQ he (j := j) ⟨2*i+1, by omega⟩ hx.le hx'
  have hv := quarter_denominator hQ (j := j) (i := i) (r := 2) rfl
  simp only [Nat.cast_ofNat] at hv
  change ‖1-Q^j‖ = 2*|sin (2*π/4+e*x/2)| at hv
  rw [show 2*π/4+e*x/2=e*x/2+π/2 by ring, sin_add_pi_div_two] at hv
  have hx₂ : 0 < cos (x/2) := MockEighthPairs.cos_pos_quarter (by linarith) (by linarith [pi_pos])
  have hv' : ‖1-Q^j‖=2*cos (x/2) := by
    rcases he with h | h <;> rw [h] at hv
    · simpa only [one_mul, abs_of_pos hx₂] using hv
    · simpa only [neg_one_mul, neg_div, cos_neg, abs_of_pos hx₂] using hv
  change ‖1+Q^(2*j)‖ / ‖1-Q^j‖ = secondStep x
  rw [hu, hv', secondStep, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]))

private abbrev residue_three_formula {Q : ℂ} {a e : ℝ}
    (hQ : Q = Complex.exp (Complex.I*((π/2+e*a : ℝ) : ℂ))) (he : e=1 ∨ e= -1)
    (i : ℕ) (hx : 0 < ((4*i+3 : ℕ):ℝ)*a) (hx' : ((4*i+3 : ℕ):ℝ)*a ≤ π/4) :
    ‖1+Q^(2*(4*i+3))‖ / ‖1-Q^(4*i+3)‖ = oddStep (-e) (((4*i+3 : ℕ):ℝ)*a) := by
 aesop (add norm -1000 (by
  let j := 4*i+3
  let x := (j:ℝ)*a
  have hu := quarter_numerator_odd hQ he (j := j) ⟨2*i+1, by omega⟩ hx.le hx'
  have hv := quarter_denominator hQ (j := j) (i := i) (r := 3) rfl
  simp only [Nat.cast_ofNat] at hv
  change ‖1-Q^j‖ = 2*|sin (3*π/4+e*x/2)| at hv
  have he' : -e=1 ∨ -e= -1 := by rcases he with rfl | rfl <;> norm_num
  rw [show 3*π/4+e*x/2=π-(π/4+(-e)*x/2) by ring, sin_pi_sub,
    abs_of_pos (odd_den_pos he' hx.le hx')] at hv
  change ‖1+Q^(2*j)‖ / ‖1-Q^j‖ = oddStep (-e) x
  rw [hu, hv, oddStep, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]))

private abbrev residue_zero_formula {Q : ℂ} {a e : ℝ}
    (hQ : Q = Complex.exp (Complex.I*((π/2+e*a : ℝ) : ℂ))) (he : e=1 ∨ e= -1)
    (i : ℕ) (hx : 0 < ((4*i+4 : ℕ):ℝ)*a) (hx' : ((4*i+4 : ℕ):ℝ)*a ≤ π/4) :
    ‖1+Q^(2*(4*i+4))‖ / ‖1-Q^(4*i+4)‖ = fourthStep (((4*i+4 : ℕ):ℝ)*a) := by
 aesop (add norm -1000 (by
  let j := 4*i+4
  let x := (j:ℝ)*a
  have hu := quarter_numerator_even hQ he (j := j) ⟨2*i+2, by omega⟩ hx.le hx'
  have hv := quarter_denominator hQ (j := j) (i := i+1) (r := 0) (by omega)
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add] at hv
  change ‖1-Q^j‖ = 2*|sin (e*x/2)| at hv
  have hx₂ : 0 < sin (x/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hv' : ‖1-Q^j‖=2*sin (x/2) := by
    rcases he with h | h <;> rw [h] at hv
    · simpa only [one_mul, abs_of_pos hx₂] using hv
    · simpa only [neg_one_mul, neg_div, sin_neg, abs_neg, abs_of_pos hx₂] using hv
  change ‖1+Q^(2*j)‖ / ‖1-Q^j‖ = fourthStep x
  rw [hu, hv', fourthStep, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]))

end MockUOne

namespace MockUOne

open Real Finset
open MockSixth (oddMinus)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1300000 in
private abbrev ratio_inputs {n m : ℕ} {R : ℕ → ℝ} (hnm : n=2*m+1) (hn : 601 ≤ n)
    (hR : ∀ j ≤ m, 0 < R j) (hzero : R 0=1) (hend : R m=1/sqrt (n:ℝ))
    {a e : ℝ} (ha : 0 < a) (han : 2*(n:ℝ)*a=π)
    (hepar : (Even m ∧ e= -1) ∨ (Odd m ∧ e=1))
    (hr₁ : ∀ i, 4*i+1 ≤ m → R (4*i+1)/R (4*i) = oddStep e (((4*i+1:ℕ):ℝ)*a))
    (hr₂ : ∀ i, 4*i+2 ≤ m → R (4*i+2)/R (4*i+1) = secondStep (((4*i+2:ℕ):ℝ)*a))
    (hr₃ : ∀ i, 4*i+3 ≤ m → R (4*i+3)/R (4*i+2) = oddStep (-e) (((4*i+3:ℕ):ℝ)*a))
    (hr₄ : ∀ i, 4*i+4 ≤ m → R (4*i+4)/R (4*i+3) = fourthStep (((4*i+4:ℕ):ℝ)*a)) :
    (∑ j ∈ range m, R (j+1)) < 1 := by
 aesop (add norm -1000 (by
  let L := m/4
  let J := n/32
  let K := (3*n+63)/64-1
  let d := (3*n+31)/32-1
  let E := fun j => R (4*j)
  let x := fun j : ℕ => (j:ℝ)*a
  have he : e=1 ∨ e= -1 := by
    rcases hepar with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have he' : -e=1 ∨ -e= -1 := by rcases he with rfl | rfl <;> norm_num
  have heEven (hm : Even m) : e= -1 := by
    rcases hepar with h | h
    · exact h.2
    · exfalso
      obtain ⟨i, hi⟩ := hm
      obtain ⟨k, hk⟩ := h.1
      omega
  have heOdd (hm : Odd m) : e=1 := by
    rcases hepar with h | h
    · exfalso
      obtain ⟨i, hi⟩ := hm
      obtain ⟨k, hk⟩ := h.1
      omega
    · exact h.2
  have hnc : (601:ℝ) ≤ n := by exact_mod_cast hn
  have ha' : a ≤ 1/380 := by
    nlinarith only [han, mul_le_mul_of_nonneg_right hnc ha.le, pi_lt_d2]
  have hna : (n:ℝ)*a ≤ 8/5 := by linarith only [han, pi_lt_d2]
  have hsn : 0 < sqrt (n:ℝ) := sqrt_pos.2 (by linarith)
  have hx₀ (j : ℕ) : 0 ≤ x j := by dsimp [x]; positivity
  have hxpos (j : ℕ) (hj : 1 ≤ j) : 0 < x j :=
    mul_pos (by exact_mod_cast (show 0 < j by omega)) ha
  have hx₁ (j : ℕ) (hj : j ≤ m) : x j ≤ π/4 := by
    have hc : 2*(j:ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    dsimp [x]
    nlinarith only [han, mul_le_mul_of_nonneg_right hc ha.le]
  have hxend (j : ℕ) (hj : m-2 ≤ j) : π/4-(5/2)*a ≤ x j := by
    have hc : (n:ℝ) ≤ 2*(j:ℝ)+5 := by exact_mod_cast (show n ≤ 2*j+5 by omega)
    dsimp [x]
    nlinarith only [han, mul_le_mul_of_nonneg_right hc ha.le]
  have hEpos (i : ℕ) (hi : i ≤ L) : 0 < E i := hR _ (by omega)
  have hxblock : ∀ i < L, 4*a ≤ x (4*i+4) := by
    intro i _
    dsimp [x]
    push_cast
    nlinarith only [mul_nonneg (show 0 ≤ (i:ℝ) by positivity) ha.le]
  have hearlypos (i : ℕ) (hi : i < J) : x (4*i+4) ≤ π/16 := by
    have hc : 32*((i:ℝ)+1) ≤ n := by exact_mod_cast (show 32*(i+1) ≤ n by omega)
    dsimp [x]
    push_cast
    nlinarith only [han, mul_le_mul_of_nonneg_right hc ha.le]
  have hlatepos (i : ℕ) (hi : d ≤ i) : 3*π/16 ≤ x (4*i+4) := by
    have hc : 3*(n:ℝ) ≤ 32*((i:ℝ)+1) := by exact_mod_cast (show 3*n ≤ 32*(i+1) by omega)
    dsimp [x]
    push_cast
    nlinarith only [han, mul_le_mul_of_nonneg_right hc ha.le]
  have hblock (i : ℕ) (hi : i < L) : E (i+1)/E i = blockRatio a e (x (4*i+4)) := by
    have ht : E (i+1)=R (4*i+4) := by
      change R (4*(i+1))=R (4*i+4)
      rw [show 4*(i+1)=4*i+4 by omega]
    have hx1 : x (4*i+1)=x (4*i+4)-3*a := by dsimp [x]; push_cast; ring
    have hx2 : x (4*i+2)=x (4*i+4)-2*a := by dsimp [x]; push_cast; ring
    have hx3 : x (4*i+3)=x (4*i+4)-a := by dsimp [x]; push_cast; ring
    calc
      _ = (R (4*i+1)/R (4*i))*(R (4*i+2)/R (4*i+1))*(R (4*i+3)/R (4*i+2))*
          (R (4*i+4)/R (4*i+3)) := by
        rw [ht]
        change _ / R (4*i) = _
        field_simp [(hR (4*i) (by omega)).ne', (hR (4*i+1) (by omega)).ne',
          (hR (4*i+2) (by omega)).ne', (hR (4*i+3) (by omega)).ne']
      _ = _ := by
        rw [hr₁ i (by omega), hr₂ i (by omega), hr₃ i (by omega), hr₄ i (by omega)]
        change oddStep e (x (4*i+1))*secondStep (x (4*i+2))*oddStep (-e) (x (4*i+3))*
          fourthStep (x (4*i+4)) = _
        rw [hx1, hx2, hx3, steps_multiply]
  have hf₁ : E 1 ≤ 4*a := by
    have hh := hblock 0 (by omega)
    norm_num [E, x, hzero] at hh
    exact hh.trans_le (blockRatio_first ha ha' he)
  have hf₂ : E 2 ≤ 33*a*E 1 := by
    have hh := hblock 1 (by omega)
    norm_num [x] at hh
    exact (div_le_iff₀ (hEpos 1 (by omega))).mp (hh.trans_le (blockRatio_second ha ha' he))
  have hearly (i : ℕ) (hi : i < J) : E (i+1) ≤ (5/6)*E i := by
    have h := blockRatio_small ha ha' he (hxblock i (by omega)) (hearlypos i hi)
    exact (div_le_iff₀ (hEpos i (by omega))).mp ((hblock i (by omega)).trans_le h)
  have hf₃ : E 3 ≤ 49*a*E 2 := by
    have hh := hblock 2 (by omega)
    norm_num [x] at hh
    exact (div_le_iff₀ (hEpos 2 (by omega))).mp (hh.trans_le (transition_third ha ha' he))
  have hGrow (i : ℕ) (_ : J ≤ i) (hi : i < K) : E (i+1) ≤ (6/5)*E i := by
    have hc : 64*((i:ℝ)+1)≤ 3*(n:ℝ) := by exact_mod_cast (show 64*(i+1)≤ 3*n by omega)
    have hxMax : x (4*i+4)≤ 3*π/32 := by
      dsimp [x]
      push_cast
      nlinarith only [han,mul_le_mul_of_nonneg_right hc ha.le]
    have hu := transition_front ha ha' he (hxblock i (by omega)) hxMax
    exact (div_le_iff₀ (hEpos i (by omega))).mp ((hblock i (by omega)).trans_le hu)
  have hBack (i : ℕ) (hi : K ≤ i) (hi' : i < d) : E i ≤ E (i+1) := by
    have hc : 3*(n:ℝ)≤ 64*((i:ℝ)+1) := by exact_mod_cast (show 3*n≤ 64*(i+1) by omega)
    have hxMin : 3*π/32≤ x (4*i+4) := by
      dsimp [x]
      push_cast
      nlinarith only [han,mul_le_mul_of_nonneg_right hc ha.le]
    have hu := transition_back ha ha' he hxMin (hx₁ (4*i+4) (by omega))
    have he := (le_div_iff₀ (hEpos i (by omega))).mp (hu.trans_eq (hblock i (by omega)).symm)
    simpa only [one_mul] using he
  have hlate (i : ℕ) (hi : d ≤ i) (hi' : i < L) : E i ≤ (2/3)*E (i+1) := by
    have h := transition_late ha ha' he (hlatepos i hi) (hx₁ (4*i+4) (by omega))
    rw [← hblock i hi'] at h
    linarith only [(le_div_iff₀ (hEpos i (by omega))).mp h]
  have hf₀ : R 1+R 2+R 3 ≤ 6*a := by
    have h1 := oddStep_initial ha ha' he
    have h2 := (secondStep_bounds (hx₀ 2) (hx₁ 2 (by omega))).2
    have h3 := oddStep_le_two he' (hx₀ 3) (hx₁ 3 (by omega))
    have hh₁ := hr₁ 0 (by omega)
    norm_num [hzero] at hh₁
    have ht1 : R 1 ≤ 3*a/2 := hh₁.trans_le h1
    have ht2 : R 2 ≤ R 1 := by
      rw [← hr₂ 0 (by omega)] at h2
      simpa only [one_mul] using (div_le_iff₀ (hR 1 (by omega))).mp h2
    have ht3 : R 3 ≤ 2*R 2 := by
      rw [← hr₃ 0 (by omega)] at h3
      exact (div_le_iff₀ (hR 2 (by omega))).mp h3
    linarith only [ht1, ht2, ht3]
  have hinside (i : ℕ) (hi : i < L) :
      R (4*i+1)+R (4*i+2)+R (4*i+3) ≤ 6*E i := by
    have hu := (secondStep_bounds (hx₀ (4*i+2)) (hx₁ (4*i+2) (by omega))).2
    have hr1 := hr₁ i (by omega)
    have hr3 := hr₃ i (by omega)
    rw [← hr₂ i (by omega)] at hu
    have h2 := (div_le_iff₀ (hR (4*i+1) (by omega))).mp hu
    have hp := (hEpos i (by omega)).le
    change 0 ≤ R (4*i) at hp
    rcases he with h | h
    · rw [h] at hr1 hr3
      have h1 := (div_le_iff₀ (hR (4*i) (by omega))).mp
        (hr1.trans_le (oddStep_small_le_one (hx₀ _) (hx₁ _ (by omega))))
      have h3 := (div_le_iff₀ (hR (4*i+2) (by omega))).mp
        (hr3.trans_le (oddStep_le_two (Or.inr rfl) (hx₀ _) (hx₁ _ (by omega))))
      dsimp [E]
      linarith only [h1, h2, h3, hp]
    · simp only [h, neg_neg] at hr1 hr3
      have h1 := (div_le_iff₀ (hR (4*i) (by omega))).mp
        (hr1.trans_le (oddStep_le_two (Or.inr rfl) (hx₀ _) (hx₁ _ (by omega))))
      have h3 := (div_le_iff₀ (hR (4*i+2) (by omega))).mp
        (hr3.trans_le (oddStep_small_le_one (hx₀ _) (hx₁ _ (by omega))))
      dsimp [E]
      linarith only [h1, h2, h3]
  have hlast (i : ℕ) (hi : d ≤ i) (hi' : i < L) : fourBlock R i ≤ (22/5)*E (i+1) := by
    have ht := (secondStep_bounds (hx₀ (4*i+2)) (hx₁ (4*i+2) (by omega))).1
    have x3 : 3*π/16-a ≤ x (4*i+3) := by
      have h : x (4*i+3) = x (4*i+4)-a := by dsimp [x]; push_cast; ring
      linarith only [h, hlatepos i hi]
    have hh := oddStep_late ha ha' he' x3 (hx₁ _ (by omega))
    have hf := fourthStep_lower (hxpos (4*i+4) (by omega)) (hx₁ (4*i+4) (by omega))
    rw [← hr₂ i (by omega)] at ht
    rw [← hr₃ i (by omega)] at hh
    rw [← hr₄ i (by omega)] at hf
    have h2 := (le_div_iff₀ (hR (4*i+1) (by omega))).mp ht
    have h3 := (le_div_iff₀ (hR (4*i+2) (by omega))).mp hh
    have h4 := (le_div_iff₀ (hR (4*i+3) (by omega))).mp hf
    dsimp [fourBlock, E]
    rw [show 4*(i+1)=4*i+4 by omega]
    linarith only [h2, h3, h4, (hR (4*i+4) (by omega)).le]
  have hlast_cases : E L ≤ (4/3)*R m ∧
      (∑ j ∈ range (m-4*L), R (4*L+j+1)) ≤ (5/2)*R m := by
    have hbound : m-4*L=0 ∨ m-4*L=1 ∨ m-4*L=2 ∨ m-4*L=3 := by omega
    have hMpos := (hR m le_rfl).le
    have hl1large (hm : 1 ≤ m-4*L) (heq : e= -1) : (7/4)*R (4*L) ≤ R (4*L+1) := by
      have h := oddStep_end_large ha ha' (hxend (4*L+1) (by omega)) (hx₁ (4*L+1) (by omega))
      have h' := hr₁ L (by omega)
      rw [heq] at h'
      rw [← h'] at h
      exact (le_div_iff₀ (hR (4*L) (by omega))).mp h
    have hl1small (hm : 1 ≤ m-4*L) (heq : e=1) : (3/4)*R (4*L) ≤ R (4*L+1) := by
      have h := oddStep_end_small ha ha' (hxend (4*L+1) (by omega)) (hx₁ (4*L+1) (by omega))
      have h' := hr₁ L (by omega)
      rw [heq] at h'
      rw [← h'] at h
      exact (le_div_iff₀ (hR (4*L) (by omega))).mp h
    have hl2 (hm : 2 ≤ m-4*L) : (7/10)*R (4*L+1) ≤ R (4*L+2) := by
      have h := (secondStep_bounds (hx₀ (4*L+2)) (hx₁ (4*L+2) (by omega))).1
      rw [← hr₂ L (by omega)] at h
      exact (le_div_iff₀ (hR (4*L+1) (by omega))).mp h
    have hl3 (hm : 3 ≤ m-4*L) (heq : e=1) : (7/4)*R (4*L+2) ≤ R (4*L+3) := by
      have h := oddStep_end_large ha ha' (hxend (4*L+3) (by omega)) (hx₁ (4*L+3) (by omega))
      have h' := hr₃ L (by omega)
      rw [heq] at h'
      rw [← h'] at h
      exact (le_div_iff₀ (hR (4*L+2) (by omega))).mp h
    rcases hbound with h | h | h | h
    · rw [h]
      dsimp [E]
      rw [show 4*L=m by omega]
      constructor <;> linarith only [hMpos]
    · have hOdd : Odd m := ⟨2*L, by omega⟩
      have ht₁ := hl1small (by omega) (heOdd hOdd)
      rw [h]
      dsimp [E]
      norm_num [sum_range_succ]
      rw [show 4*L+1=m by omega] at ht₁ ⊢
      constructor <;> linarith only [ht₁, hMpos]
    · have hEven : Even m := ⟨2*L+1, by omega⟩
      have ht₁ := hl1large (by omega) (heEven hEven)
      have ht₂ := hl2 (by omega)
      have he₀ := (hEpos L le_rfl).le
      change 0 ≤ R (4*L) at he₀
      rw [h]
      dsimp [E]
      norm_num [sum_range_succ]
      rw [show 4*L+2=m by omega] at ht₂ ⊢
      constructor <;> linarith only [ht₁, ht₂, he₀, hMpos]
    · have hOdd : Odd m := ⟨2*L+1, by omega⟩
      have ht₁ := hl1small (by omega) (heOdd hOdd)
      have ht₂ := hl2 (by omega)
      have ht₃ := hl3 (by omega) (heOdd hOdd)
      have he₀ := (hEpos L le_rfl).le
      change 0 ≤ R (4*L) at he₀
      rw [h]
      dsimp [E]
      norm_num [sum_range_succ]
      rw [show 4*L+3=m by omega] at ht₃ ⊢
      constructor <;> linarith only [ht₁, ht₂, ht₃, he₀, hMpos]
  have hEL : E L ≤ 4/(3*sqrt (n:ℝ)) := by
    calc
      _ ≤ (4/3)*R m := hlast_cases.1
      _ = _ := by rw [hend]; ring
  have htail : (∑ j ∈ range (m-4*L), R (4*L+j+1)) ≤ 5/(2*sqrt (n:ℝ)) := by
    calc
      _ ≤ (5/2)*R m := hlast_cases.2
      _ = _ := by rw [hend]; ring
  exact normalized_u_one_bound hnm hn hR ha ha' hna hf₀ hf₁ hf₂ hf₃ hearly hGrow hBack hlate hinside hlast hEL htail))

set_option maxRecDepth 3500 in
set_option maxHeartbeats 950000 in
abbrev weighted_u_one_nonzero {m : ℕ} (hm : 601 ≤ 2*m+1) (weight : ℕ → ℂ)
    (hw : ∀ j ≤ m, ‖weight j‖=1) :
    (∑ j ∈ range (m+1), weight j*(oddMinus (quarterRoot m) j / secondFourthProduct (quarterRoot m) j)) ≠ 0 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let a := π/(2*(n:ℝ))
  let e := quarterSign m
  let q := quarterRoot m
  let Q := q^2
  let R := fun j => ‖oddMinus q (m-j)/secondFourthProduct q (m-j)‖/sqrt (n:ℝ)
  have hn : n ≠ 0 := by omega
  have ha : 0 < a := by dsimp [a,n]; positivity
  have han : 2*(n:ℝ)*a=π := by dsimp [a]; field_simp
  have hepar : (Even m ∧ e= -1) ∨ (Odd m ∧ e=1) := by
    rcases quarter_data m with ⟨h,h',_⟩ | ⟨h,h',_⟩
    · exact Or.inl ⟨h,h'⟩
    · exact Or.inr ⟨h,h'⟩
  have he : e=1 ∨ e= -1 := by
    rcases hepar with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have hq : IsPrimitiveRoot q n := quarterRoot_spec m
  have hQ : IsPrimitiveRoot Q n := MockSigma.primitive_square hq
  have hphase : Q=Complex.exp (Complex.I*((π/2+e*a : ℝ):ℂ)) := quarter_phase m
  have hsn : 0 < sqrt (n:ℝ) := sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hnum : ‖oddMinus q m‖=sqrt (n:ℝ) := by
    simpa [n, oddMinus] using MockSigma.oddProduct_half_norm_minus hq
  have hden : ‖secondFourthProduct q m‖=1 := by
    rw [secondFourthProduct_eq (Q := Q) rfl]
    exact MockSigma.oddProduct_half_norm_plus hQ
  have hR (j : ℕ) (hj : j ≤ m) : 0 < R j :=
    div_pos (norm_pos_iff.mpr (div_ne_zero (MockSixth.oddMinus_ne_zero hq (by omega))
      (secondFourth_ne_zero hq _))) hsn
  have hzero : R 0=1 := by simp [R,hnum,hden,hsn.ne']
  have hend : R m=1/sqrt (n:ℝ) := by simp [R,oddMinus, secondFourthProduct]
  have hstep (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      R j/R (j-1) = ‖1+Q^(2*j)‖/‖1-Q^j‖ := by
    let k := m-j
    have hkr : m-(j-1)=k+1 := by omega
    have hd : ‖oddMinus q (k+1)/secondFourthProduct q (k+1)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (div_ne_zero (MockSixth.oddMinus_ne_zero hq (by omega))
        (secondFourth_ne_zero hq _))
    have hcancel (u v : ℝ) (hv : v ≠ 0) : (u/sqrt (n:ℝ))/(v/sqrt (n:ℝ))=u/v := by
      field_simp [hsn.ne', hv]
    change (‖oddMinus q k/secondFourthProduct q k‖/sqrt (n:ℝ)) /
      (‖oddMinus q (m-(j-1))/secondFourthProduct q (m-(j-1))‖/sqrt (n:ℝ)) = _
    rw [hkr, hcancel _ _ hd]
    exact reverse_u_one_step hq rfl hj hjm
  have hangle (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      0 < (j:ℝ)*a ∧ (j:ℝ)*a ≤ π/4 := by
    have hc : 2*(j:ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    exact ⟨mul_pos (by exact_mod_cast (show 0 < j by omega)) ha,
      by nlinarith only [han, mul_le_mul_of_nonneg_right hc ha.le]⟩
  have hr₁ (i : ℕ) (hi : 4*i+1 ≤ m) :
      R (4*i+1)/R (4*i) = oddStep e (((4*i+1:ℕ):ℝ)*a) := by
    obtain ⟨hx, hx'⟩ := hangle (4*i+1) (by omega) hi
    have ht := hstep (4*i+1) (by omega) hi
    rw [show 4*i+1-1=4*i by omega] at ht
    exact ht.trans (residue_one_formula hphase he i hx hx')
  have hr₂ (i : ℕ) (hi : 4*i+2 ≤ m) :
      R (4*i+2)/R (4*i+1) = secondStep (((4*i+2:ℕ):ℝ)*a) := by
    obtain ⟨hx, hx'⟩ := hangle (4*i+2) (by omega) hi
    have ht := hstep (4*i+2) (by omega) hi
    rw [show 4*i+2-1=4*i+1 by omega] at ht
    exact ht.trans (residue_two_formula hphase he i hx hx')
  have hr₃ (i : ℕ) (hi : 4*i+3 ≤ m) :
      R (4*i+3)/R (4*i+2) = oddStep (-e) (((4*i+3:ℕ):ℝ)*a) := by
    obtain ⟨hx, hx'⟩ := hangle (4*i+3) (by omega) hi
    have ht := hstep (4*i+3) (by omega) hi
    rw [show 4*i+3-1=4*i+2 by omega] at ht
    exact ht.trans (residue_three_formula hphase he i hx hx')
  have hr₄ (i : ℕ) (hi : 4*i+4 ≤ m) :
      R (4*i+4)/R (4*i+3) = fourthStep (((4*i+4:ℕ):ℝ)*a) := by
    obtain ⟨hx, hx'⟩ := hangle (4*i+4) (by omega) hi
    have ht := hstep (4*i+4) (by omega) hi
    rw [show 4*i+4-1=4*i+3 by omega] at ht
    exact ht.trans (residue_zero_formula hphase he i hx hx')
  have hsum := ratio_inputs (n := n) rfl hm hR hzero hend ha han hepar hr₁ hr₂ hr₃ hr₄
  change (∑ j ∈ range (m+1), weight j*(oddMinus q j/secondFourthProduct q j)) ≠ 0
  rw [← sum_range_reflect (fun j => weight j*(oddMinus q j/secondFourthProduct q j)),
    show m+1-1=m by omega]
  apply MockRatioBounds.sum_ne_zero_of_first_term
  have hweight (j : ℕ) (hj : j ≤ m) :
      ‖weight (m-j)*(oddMinus q (m-j)/secondFourthProduct q (m-j))‖=sqrt (n:ℝ)*R j := by
    rw [norm_mul, hw _ (by omega), one_mul]
    dsimp [R]
    field_simp [hsn.ne']
  rw [hweight 0 (by omega), hzero, mul_one]
  calc
    _ = sqrt (n:ℝ)*∑ j ∈ range m, R (j+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      exact hweight (j+1) (mem_range.mp hj)
    _ < _ := by simpa using mul_lt_mul_of_pos_left hsum hsn))

end MockUOne

namespace MockFinite

abbrev second_fourth_short_nonzero {q : ℂ} {m : ℕ} (hm : 601 ≤ 2*m+1)
    (hq : IsPrimitiveRoot q (2*m+1)) (parity : ℕ → ℕ) (index : ℕ → ℕ) :
    (shortSeries parity index secondFourthDen).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let s := shortSeries parity index secondFourthDen
  let a := MockUOne.quarterRoot m
  have hn : Odd n := ⟨m,rfl⟩
  have ha : IsPrimitiveRoot a n := MockUOne.quarterRoot_spec m
  have hw (j : ℕ) (_ : j ≤ m) : ‖s.weight n a j‖=1 := by
    simp [Series.weight, norm_mul, norm_pow, ha.norm'_eq_one hn.pos.ne']
  have he : s.value n a = ∑ j ∈ Finset.range (m+1), s.weight n a j *
      (MockSixth.oddMinus a j / MockUOne.secondFourthProduct a j) := by
    have hlen : s.length n = m+1 := by
      change (2*m+1+1)/2 = m+1
      omega
    rw [Series.value, hlen]
    apply Finset.sum_congr rfl
    intro j _
    simp [Series.numeratorStep, s, shortSeries, Denominator.initialProduct, Denominator.index, Denominator.factor,
      secondFourthDen, MockSixth.oddMinus, MockUOne.secondFourthProduct,
      Nat.add_comm, mul_div_assoc]
  have hnonzero : s.value n a ≠ 0 := by
    rw [he]
    exact MockUOne.weighted_u_one_nonzero hm (s.weight n a) hw
  apply s.value_ne_zero_of_scaled hn hq ha
  intro hz
  exact hnonzero (by rw [← s.scaled_quotient hn ha.pow_eq_one (by norm_num), hz, zero_div])))

abbrev U_one_values_nonzero {q : ℂ} {m : ℕ} (hm : 601 ≤ 2*m+1)
    (hq : IsPrimitiveRoot q (2*m+1)) :
    (shortSeries raisedSquareIndex raisedSquareIndex secondFourthDen).value (2*m+1) q ≠ 0 ∧
    (shortSeries (fun k => (k+1)+(2*k*(k+1)+1)) (fun k => 2*k*(k+1)+1) secondFourthDen).value
      (2*m+1) q ≠ 0 :=
  ⟨second_fourth_short_nonzero hm hq _ _, second_fourth_short_nonzero hm hq _ _⟩

end MockFinite

namespace MockSixth

open Finset
open MockSigma (linProd)

private abbrev odd_minus_inv_mul {q : ℂ} (hq : q ≠ 0) (k : ℕ) :
    oddMinus q⁻¹ k * q^(k^2) = (-1 : ℂ)^k * oddMinus q k := by
 aesop (add norm -1000 (by
  induction k with
  | zero => simp [oddMinus]
  | succ k ih =>
    have hstep : (1-(q⁻¹)^(2*k+1))*q^(2*k+1) = -(1-q^(2*k+1)) := by
      rw [inv_pow, sub_mul, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hq)]
      ring
    simp only [oddMinus, prod_range_succ] at ih ⊢
    rw [show (k+1)^2 = k^2+(2*k+1) by ring, pow_add, pow_succ (-1 : ℂ)]
    calc
      _ = ((∏ j ∈ range k, (1-(q⁻¹)^(2*j+1)))*q^(k^2))*((1-(q⁻¹)^(2*k+1))*q^(2*k+1)) := by ring
      _ = _ := by rw [ih, hstep]; ring))

private abbrev linear_plus_inv_mul {q : ℂ} (hq : q ≠ 0) (k : ℕ) :
    linProd 1 q⁻¹ k * q^((k+1).choose 2) = linProd 1 q k := by
 aesop (add norm -1000 (by
  induction k with
  | zero => simp [linProd]
  | succ k ih =>
    have hstep : (1+(q⁻¹)^(k+1))*q^(k+1) = 1+q^(k+1) := by
      rw [inv_pow, add_mul, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hq), add_comm]
    have hexp : (k+1+1).choose 2 = (k+1).choose 2+(k+1) := by
      have h := Nat.choose_succ_succ (k+1) 1
      change (k+1+1).choose 2 = (k+1).choose 1+(k+1).choose 2 at h
      rw [Nat.choose_one_right] at h
      exact h.trans (Nat.add_comm _ _)
    simp only [linProd, prod_range_succ, one_mul] at ih ⊢
    rw [hexp, pow_add]
    calc
      _ = ((∏ j ∈ range k, (1+(q⁻¹)^(j+1)))*q^((k+1).choose 2))*((1+(q⁻¹)^(k+1))*q^(k+1)) := by ring
      _ = _ := by rw [ih,hstep]))

end MockSixth

namespace MockFinite

open Finset
open MockSixth (oddMinus)
open MockSigma (linProd)

private abbrev double_short_spec (n : ℕ) (q : ℂ) (parity index : ℕ → ℕ) :
    (shortSeries parity index doubleDen).value n q =
      ∑ k ∈ range ((n+1)/2), (-1 : ℂ)^(parity k)*q^(index k)*
        oddMinus q k/linProd 1 q (2*k) := by
 aesop (add norm -1000 (by
  simp [Series.value, Series.weight, Series.numeratorStep, shortSeries, shortLength,
    Denominator.initialProduct, Denominator.index, Denominator.factor, doubleDen, oddMinus,
    linProd, Nat.add_comm]))

abbrev phi_inverse {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (shortSeries id squareIndex doubleDen).value (2*m+1) q⁻¹ =
    (shortSeries zeroParity id doubleDen).value (2*m+1) q := by
 aesop (add norm -1000 (by
  have hq0 := hq.ne_zero (by omega : 2*m+1 ≠ 0)
  rw [double_short_spec, double_short_spec]
  apply sum_congr rfl
  intro k _
  have hp : oddMinus q⁻¹ k = (-1 : ℂ)^k*oddMinus q k/q^(k^2) :=
    (eq_div_iff (pow_ne_zero _ hq0)).mpr (MockSixth.odd_minus_inv_mul hq0 k)
  have hd : linProd 1 q⁻¹ (2*k) = linProd 1 q (2*k)/q^((2*k+1).choose 2) :=
    (eq_div_iff (pow_ne_zero _ hq0)).mpr (MockSixth.linear_plus_inv_mul hq0 (2*k))
  have he : (2*k+1).choose 2 = k^2+k^2+k := by
    rw [Nat.choose_two_right, show 2*k+1-1=2*k by omega,
      show (2*k+1)*(2*k)=(k^2+k^2+k)*2 by ring, Nat.mul_div_cancel _ (by norm_num)]
  change (-1 : ℂ)^k*(q⁻¹)^(k^2)*oddMinus q⁻¹ k/linProd 1 q⁻¹ (2*k) =
    (-1 : ℂ)^0*q^k*oddMinus q k/linProd 1 q (2*k)
  rw [hp,hd,he, inv_pow, pow_add q (k^2+k^2) k, pow_add q (k^2) (k^2), pow_zero, one_mul]
  have hsign : (-1 : ℂ)^k*((-1 : ℂ)^k)=1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hn : (-1 : ℂ)^k*(q^(k^2))⁻¹*((-1 : ℂ)^k*oddMinus q k/q^(k^2)) =
      oddMinus q k/(q^(k^2)*q^(k^2)) := by
    field_simp [pow_ne_zero (k^2) hq0]
    calc
      _ = ((-1 : ℂ)^k*((-1 : ℂ)^k))*oddMinus q k := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [hn]
  field_simp [pow_ne_zero k hq0, pow_ne_zero (k^2) hq0, MockSixth.linearPlus_ne_zero hq (2*k)] <;> ring))

private abbrev mu_numerator {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) (k : ℕ) (hk : k ≤ m) :
    (-1 : ℂ)^k*oddMinus q k = q^(k^2)*∏ j ∈ range k, (1-(q^2)^(m-j)) := by
 aesop (add norm -1000 (by
  induction k with
  | zero => simp [oddMinus]
  | succ k ih =>
    have he : q^(2*k+1)*(q^2)^(m-k)=1 := by
      rw [← pow_mul, ← pow_add, show 2*k+1+2*(m-k)=2*m+1 by omega, hq.pow_eq_one]
    have hf : (-1 : ℂ)*(1-q^(2*k+1))=q^(2*k+1)*(1-(q^2)^(m-k)) := by
      linear_combination he
    simp only [oddMinus, prod_range_succ] at ih ⊢
    rw [show (k+1)^2=k^2+(2*k+1) by ring, pow_add, pow_succ (-1 : ℂ)]
    calc
      _ = ((-1 : ℂ)^k*(∏ j ∈ range k, (1-q^(2*j+1))))*((-1 : ℂ)*(1-q^(2*k+1))) := by ring
      _ = _ := by rw [ih (by omega), hf]; ring))

private abbrev paired_prefix_products (q : ℂ) (k : ℕ) :
    linProd 1 q k*MockGauss.factors q k=MockGauss.factors (q^2) k := by
 aesop (add norm -1000 (by
  unfold linProd MockGauss.factors
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [one_mul, pow_right_comm q 2 (j+1), pow_two]
  ring))

abbrev mu_gaussian {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (shortSeries id (fun _ => 0) linearDen).value (2*m+1) q =
      ∑ k ∈ range (m+1), q^(k^2)*MockGauss.gaussBin (q^2) m k*
        MockGauss.factors q k := by
 aesop (add norm -1000 (by
  let s := shortSeries id (fun _ => 0) linearDen
  have hlen : s.length (2*m+1)=m+1 := by
    change (2*m+1+1)/2 = m+1
    omega
  have hQ := MockGauss.q_square_primitive hq
  change s.value (2*m+1) q = _
  rw [Series.value, hlen]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have hn : (∏ j ∈ range k, s.numeratorStep q j)=oddMinus q k := by
    apply prod_congr rfl
    intro j _
    change 1-(-1 : ℂ)^(0*j)*q^(1+2*j)=1-q^(2*j+1)
    rw [zero_mul, pow_zero, one_mul, Nat.add_comm 1]
  have hd : s.denominator.initialProduct q k=linProd 1 q k := by
    simp only [s, shortSeries, Denominator.initialProduct, Denominator.index, Denominator.factor, linearDen,
      linProd, one_mul, add_zero, pow_one, Nat.add_comm 1]
  rw [hn, hd]
  change ((-1:ℂ)^k*q^0)*oddMinus q k/linProd 1 q k = _
  rw [pow_zero, mul_one, mu_numerator hq k hk',
    MockGauss.reverse_factor_product hQ (by omega : m < 2*m+1) hk',
    MockGauss.gaussBin, ← paired_prefix_products q k]
  field_simp [MockSixth.linearPlus_ne_zero hq k,
    MockGauss.factors_nonzero hq (by omega : k < 2*m+1),
    MockGauss.factors_nonzero hQ (by omega : m-k < 2*m+1)] <;> ring))

end MockFinite

namespace MockSixthTransform

open Finset PowerSeries
open MockGauss (factors factors_succ factor_of_power_nonzero gaussBin)

private def NoZeroFactor (q : ℂ) (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → 1-q^k ≠ 0

private abbrev noZeroFactor_of_primitive {q : ℂ} {n : ℕ} (hq : IsPrimitiveRoot q n) :
    NoZeroFactor q n := fun _ hk₀ hk₁ => factor_of_power_nonzero hq hk₀ hk₁

private abbrev factors_ne_zero {q : ℂ} {n k : ℕ} (hq : NoZeroFactor q n) (hk : k < n) :
    factors q k ≠ 0 := by
 aesop (add norm -1000 (by
  unfold factors
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hh := mem_range.mp hj
  exact hq (j+1) (by omega) (by omega)))

private def sameCoefficients (n : ℕ) (f g : PowerSeries ℂ) : Prop := trunc n f = trunc n g

private abbrev sameCoefficients_of_coeff {n : ℕ} {f g : PowerSeries ℂ}
    (h : ∀ k < n, coeff k f = coeff k g) : sameCoefficients n f g := by
 aesop (add norm -1000 (by
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · simpa only [coeff_trunc, if_pos hk] using h k hk
  · simp only [coeff_trunc, if_neg hk]))

private abbrev sameCoefficients_coeff {n k : ℕ} {f g : PowerSeries ℂ}
    (h : sameCoefficients n f g) (hk : k < n) : coeff k f = coeff k g := by
  simpa only [coeff_trunc, if_pos hk] using congrArg (fun p : Polynomial ℂ => p.coeff k) h

private abbrev sameCoefficients_mul {n : ℕ} {f g F G : PowerSeries ℂ}
    (h₁ : sameCoefficients n f F) (h₂ : sameCoefficients n g G) :
    sameCoefficients n (f*g) (F*G) := by
 aesop (add norm -1000 (by
  unfold sameCoefficients at *
  calc
    _ = trunc n (↑(trunc n f) * ↑(trunc n g) : PowerSeries ℂ) := by
      symm
      exact trunc_trunc_mul_trunc (n := n) f g
    _ = trunc n (↑(trunc n F) * ↑(trunc n G) : PowerSeries ℂ) := by rw [h₁,h₂]
    _ = _ := trunc_trunc_mul_trunc (n := n) F G))

private abbrev sameCoefficients_rescale {n : ℕ} {f g : PowerSeries ℂ} (a : ℂ)
    (h : sameCoefficients n f g) : sameCoefficients n (rescale a f) (rescale a g) := by
 aesop (add norm -1000 (by
  apply sameCoefficients_of_coeff
  intro k hk
  simp only [coeff_rescale, sameCoefficients_coeff h hk]))

private noncomputable def linearTerm (a : ℂ) : PowerSeries ℂ := 1-C a*X

private abbrev linearTerm_coeff_zero (a : ℂ) (f : PowerSeries ℂ) :
    coeff 0 (linearTerm a*f) = coeff 0 f := by
 aesop (add norm -1000 (by
  rw [linearTerm, sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_zero_X_mul]
  ring))

private abbrev linearTerm_coeff_succ (a : ℂ) (f : PowerSeries ℂ) (k : ℕ) :
    coeff (k+1) (linearTerm a*f) = coeff (k+1) f-a*coeff k f := by
  rw [linearTerm, sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

private abbrev rescale_linearTerm (a b : ℂ) : rescale b (linearTerm a) = linearTerm (a*b) := by
 aesop (add norm -1000 (by
  have h : rescale b (C a) = C a := by
    ext k
    cases k <;> simp [coeff_rescale]
  simp only [linearTerm, map_sub, map_one, map_mul, rescale_X, h]
  rw [← mul_assoc, ← map_mul]))

private abbrev choose_two_succ (k : ℕ) : (k+1).choose 2 = k.choose 2+k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private noncomputable def eulerProd (q : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => (-1 : ℂ)^k*q^(k.choose 2)/factors q k)

private noncomputable def eulerReciprocal (q : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => 1/factors q k)

private abbrev euler_step_arithmetic (u b a c d : ℂ) (hu : 1-u ≠ 0) (hd : d ≠ 0) :
    (a*(-1))*(c*b)/(d*(1-u)) = u*((a*(-1))*(c*b)/(d*(1-u))) - b*(a*c/d) := by
 aesop (add norm -1000 (by
  field_simp [hu,hd]
  ring))

private abbrev eulerProd_step {q : ℂ} {n : ℕ} (h : NoZeroFactor q n) :
    sameCoefficients n (eulerProd q) (linearTerm 1 * rescale q (eulerProd q)) := by
 aesop (add norm -1000 (by
  apply sameCoefficients_of_coeff
  intro k hk
  cases k with
  | zero => simp only [linearTerm_coeff_zero, coeff_rescale, pow_zero, one_mul]
  | succ k =>
    rw [linearTerm_coeff_succ, coeff_rescale, coeff_rescale, one_mul]
    simp only [eulerProd, coeff_mk, factors_succ q k, choose_two_succ,
      pow_add q (k.choose 2) k, pow_succ (-1 : ℂ)]
    exact euler_step_arithmetic _ _ _ _ _ (h (k+1) (by omega) hk)
      (factors_ne_zero h (by omega : k < n))))

private abbrev eulerReciprocal_step {q : ℂ} {n : ℕ} (h : NoZeroFactor q n) :
    sameCoefficients n (rescale q (eulerReciprocal q)) (linearTerm 1 * eulerReciprocal q) := by
 aesop (add norm -1000 (by
  apply sameCoefficients_of_coeff
  intro k hk
  cases k with
  | zero => simp only [linearTerm_coeff_zero, coeff_rescale, pow_zero, one_mul]
  | succ k =>
    rw [linearTerm_coeff_succ, coeff_rescale, one_mul]
    simp only [eulerReciprocal, coeff_mk, factors_succ q k]
    field_simp [h (k+1) (by omega) hk, factors_ne_zero h (by omega : k < n)]
    ring))

private abbrev eulerProd_mul_reciprocal {q : ℂ} {n : ℕ} (h : NoZeroFactor q n) :
    sameCoefficients n (eulerProd q * eulerReciprocal q) 1 := by
 aesop (add norm -1000 (by
  let p := eulerProd q
  let e := eulerReciprocal q
  have h₀ : sameCoefficients n (p*e) (rescale q (p*e)) := by
    rw [map_mul]
    calc
      _ = trunc n ((linearTerm 1 * rescale q p)*e) :=
        sameCoefficients_mul (eulerProd_step h) rfl
      _ = trunc n (rescale q p*(linearTerm 1*e)) := by congr 1; ring
      _ = _ := sameCoefficients_mul rfl (eulerReciprocal_step h).symm
  apply sameCoefficients_of_coeff
  intro k hk
  cases k with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, p, e, eulerProd, eulerReciprocal, factors]
  | succ k =>
    have he := sameCoefficients_coeff h₀ hk
    rw [coeff_rescale] at he
    rw [coeff_one, if_neg (Nat.succ_ne_zero _)]
    apply (mul_eq_zero.mp (show (1-q^(k+1))*coeff (k+1) (p*e)=0 by linear_combination he)).resolve_left
    exact h (k+1) (by omega) hk))

private abbrev eulerProd_unique {q : ℂ} {n : ℕ} (h : NoZeroFactor q n) {f g : PowerSeries ℂ}
    (h₀ : coeff 0 f=coeff 0 g)
    (hf : sameCoefficients n f (linearTerm 1*rescale q f))
    (hg : sameCoefficients n g (linearTerm 1*rescale q g)) : sameCoefficients n f g := by
 aesop (add norm -1000 (by
  apply sameCoefficients_of_coeff
  intro k hk
  induction k with
  | zero => exact h₀
  | succ k ih =>
    have he := ih (by omega)
    have hf' := sameCoefficients_coeff hf hk
    have hg' := sameCoefficients_coeff hg hk
    simp only [linearTerm_coeff_succ, coeff_rescale, one_mul] at hf' hg'
    apply mul_left_cancel₀ (h (k+1) (by omega) hk)
    linear_combination hf' - hg' - q^k * he))

private abbrev eulerProd_square_base {q : ℂ} {n : ℕ}
    (h : NoZeroFactor q n) (h₂ : NoZeroFactor (q^2) n) :
    sameCoefficients n (eulerProd (q^2) * rescale q (eulerProd (q^2))) (eulerProd q) := by
 aesop (add norm -1000 (by
  let p := eulerProd (q^2)
  apply eulerProd_unique h _ _ (eulerProd_step h)
  · have hzero : constantCoeff (rescale q p) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
      simp [p, eulerProd, factors]
    change coeff 0 (p*rescale q p) = coeff 0 (eulerProd q)
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, hzero, mul_one]
    simp [p, coeff_zero_eq_constantCoeff, eulerProd, factors]
  · calc
      trunc n (p*rescale q p) = trunc n ((linearTerm 1*rescale (q^2) p)*rescale q p) :=
        sameCoefficients_mul (eulerProd_step h₂) rfl
      _ = trunc n (linearTerm 1*rescale q (p*rescale q p)) := by
        simp only [map_mul, rescale_rescale, ← pow_two]
        congr 1
        ring))

private abbrev eulerReciprocal_square_base {q : ℂ} {n : ℕ}
    (h : NoZeroFactor q n) (h₂ : NoZeroFactor (q^2) n) :
    sameCoefficients n (eulerReciprocal (q^2) * rescale q (eulerReciprocal (q^2))) (eulerReciprocal q) := by
 aesop (add norm -1000 (by
  let e := eulerReciprocal (q^2) * rescale q (eulerReciprocal (q^2))
  let p := eulerProd (q^2) * rescale q (eulerProd (q^2))
  have he : sameCoefficients n (e*p) 1 := by
    calc
      _ = trunc n ((eulerProd (q^2)*eulerReciprocal (q^2))*
            rescale q (eulerProd (q^2)*eulerReciprocal (q^2))) := by
          simp only [map_mul]; dsimp [e,p]; congr 1; ring
      _ = trunc n ((1 : PowerSeries ℂ)*rescale q 1) := sameCoefficients_mul
        (eulerProd_mul_reciprocal h₂) (sameCoefficients_rescale q (eulerProd_mul_reciprocal h₂))
      _ = _ := by simp
  calc
    trunc n e = trunc n (e*1) := by rw [mul_one]
    _ = trunc n (e*(eulerProd q*eulerReciprocal q)) :=
      sameCoefficients_mul rfl (eulerProd_mul_reciprocal h).symm
    _ = trunc n (eulerProd q*(e*eulerReciprocal q)) := by congr 1; ring
    _ = trunc n (p*(e*eulerReciprocal q)) := sameCoefficients_mul (eulerProd_square_base h h₂).symm rfl
    _ = trunc n ((e*p)*eulerReciprocal q) := by congr 1; ring
    _ = trunc n (1*eulerReciprocal q) := sameCoefficients_mul he rfl
    _ = _ := by rw [one_mul]))

private noncomputable def finiteProduct (q a : ℂ) (m : ℕ) : PowerSeries ℂ :=
  ∏ j ∈ range m, linearTerm (a*q^j)

private abbrev finiteProduct_succ (q a : ℂ) (m : ℕ) :
    finiteProduct q a (m+1) = linearTerm (a*q^m)*finiteProduct q a m := by
 aesop (add norm -1000 (by
  rw [finiteProduct,prod_range_succ, mul_comm]
  rfl))

private abbrev finiteProduct_mul_euler {q : ℂ} {n : ℕ} (hq : NoZeroFactor q n) (a : ℂ) (m : ℕ) :
    sameCoefficients n (finiteProduct q a m*rescale (a*q^m) (eulerProd q))
      (rescale a (eulerProd q)) := by
 aesop (add norm -1000 (by
  induction m with
  | zero => simp [sameCoefficients, finiteProduct]
  | succ m ih =>
    have hs := sameCoefficients_rescale (a*q^m) (eulerProd_step hq)
    rw [map_mul, rescale_linearTerm, one_mul, rescale_rescale, mul_comm q (a*q^m),
      mul_assoc a (q^m) q, ← pow_succ] at hs
    rw [finiteProduct_succ]
    calc
      _ = trunc n (finiteProduct q a m*(linearTerm (a*q^m)*rescale (a*q^(m+1)) (eulerProd q))) := by
        congr 1
        ring
      _ = trunc n (finiteProduct q a m*rescale (a*q^m) (eulerProd q)) := sameCoefficients_mul rfl hs.symm
      _ = _ := ih))

private abbrev finiteProduct_as_euler {q : ℂ} {n : ℕ} (hq : NoZeroFactor q n) (a : ℂ) (m : ℕ) :
    sameCoefficients n (finiteProduct q a m)
      (rescale a (eulerProd q)*rescale (a*q^m) (eulerReciprocal q)) := by
 aesop (add norm -1000 (by
  let u := rescale (a*q^m) (eulerProd q)
  let v := rescale (a*q^m) (eulerReciprocal q)
  have huv : sameCoefficients n (u*v) 1 := by
    have h := sameCoefficients_rescale (a*q^m) (eulerProd_mul_reciprocal hq)
    simpa only [map_mul, map_one] using h
  calc
    _ = trunc n (finiteProduct q a m*1) := by rw [mul_one]
    _ = trunc n (finiteProduct q a m*(u*v)) := sameCoefficients_mul rfl huv.symm
    _ = trunc n ((finiteProduct q a m*u)*v) := by rw [mul_assoc]
    _ = _ := sameCoefficients_mul (finiteProduct_mul_euler hq a m) rfl))

private abbrev finiteProduct_coeff {q : ℂ} {n m : ℕ} (hq : IsPrimitiveRoot q n) (hm : m < n)
    (a : ℂ) (k : ℕ) : coeff k (finiteProduct q a m) =
      (-a)^k*q^(k.choose 2)*MockGauss.supportedChoose q m k := by
 aesop (add norm -1000 (by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [finiteProduct, MockGauss.supportedChoose,
        MockGauss.gaussBin_zero hq hm]
    | succ k => simp [finiteProduct, MockGauss.supportedChoose, coeff_one]
  | succ m ih =>
    rw [finiteProduct_succ]
    cases k with
    | zero =>
      rw [linearTerm_coeff_zero, ih (by omega) 0]
      simp [MockGauss.supportedChoose,
        MockGauss.gaussBin_zero hq hm,
        MockGauss.gaussBin_zero hq (show m < n by omega)]
    | succ k =>
      have hml : m < n := by omega
      rw [linearTerm_coeff_succ, ih hml (k+1), ih hml k]
      by_cases hkm : k ≤ m
      · have hr : MockGauss.supportedChoose q (m+1) (k+1) = gaussBin q (m+1) (k+1) := by
          simp [MockGauss.supportedChoose, hkm]
        have hl : MockGauss.supportedChoose q m k = gaussBin q m k := by
          simp [MockGauss.supportedChoose, hkm]
        rw [hr, hl, MockGauss.gaussBin_pascal hq hm hkm,
          choose_two_succ, pow_add, pow_succ (-a)]
        have he : q^k*q^(m-k) = q^m := by rw [← pow_add, show k+(m-k)=m by omega]
        calc
          _ = (-a)^k*(-a)*(q^(k.choose 2)*q^k)*MockGauss.supportedChoose q m (k+1) +
              (-a)^k*(-a)*q^(k.choose 2)*(q^k*q^(m-k))*gaussBin q m k := by
            rw [he]
            ring
          _ = _ := by ring
      · simp [MockGauss.supportedChoose, hkm,
          show ¬ k+1 ≤ m by omega, show ¬ k+1 ≤ m+1 by omega]))

private abbrev finiteProduct_coeff_sum {q : ℂ} {n m : ℕ} (hq : IsPrimitiveRoot q n) (hm : m < n)
    (a : ℂ) : (∑ k ∈ range (m+1), coeff k (finiteProduct q a m)) =
      ∏ j ∈ range m, (1-a*q^j) := by
 aesop (add norm -1000 (by
  induction m with
  | zero => simp [finiteProduct]
  | succ m ih =>
    let p := finiteProduct q a m
    have hnext : coeff (m+1) p=0 := by
      simp [p, finiteProduct_coeff hq (show m < n by omega), MockGauss.supportedChoose]
    rw [prod_range_succ, ← ih (by omega), sum_range_succ', finiteProduct_succ, linearTerm_coeff_zero]
    simp only [linearTerm_coeff_succ, sum_sub_distrib, ← mul_sum]
    have hs : (∑ k ∈ range (m+1), coeff (k+1) p)+coeff 0 p =
        ∑ k ∈ range (m+1), coeff k p := by
      have h := (sum_range_succ' (fun k => coeff k p) (m+1)).symm
      rw [sum_range_succ (fun k => coeff k p), hnext, add_zero] at h
      exact h
    dsimp [p] at hs
    linear_combination hs))

private abbrev opposite_root_power {q : ℂ} {n u v : ℕ} (hq : IsPrimitiveRoot q n) (hn : 0 < n)
    (h : u+v=n) : q^u = (q⁻¹)^v := by
 aesop (add norm -1000 (by
  rw [inv_pow, ← one_div]
  apply (eq_div_iff (pow_ne_zero _ (hq.ne_zero hn.ne'))).2
  rw [← pow_add,h,hq.pow_eq_one]))

private abbrev factors_shift (q : ℂ) (k j : ℕ) :
    factors q (k+j) = factors q k*(∏ i ∈ range j, (1-q^(k+i+1))) := by
 aesop (add norm -1000 (by
  unfold factors
  exact prod_range_add (fun i => 1-q^(i+1)) k j))

private abbrev factors_inverse (q : ℂ) (hq : q ≠ 0) (k : ℕ) :
    factors q⁻¹ k*q^((k+1).choose 2) = (-1 : ℂ)^k*factors q k := by
 aesop (add norm -1000 (by
  induction k with
  | zero => simp [factors]
  | succ k ih =>
    have hstep : (1-(q⁻¹)^(k+1))*q^(k+1)=-(1-q^(k+1)) := by
      rw [inv_pow, sub_mul, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hq), neg_sub]
    rw [factors_succ, factors_succ, choose_two_succ, pow_add, pow_succ (-1 : ℂ)]
    calc
      _ = (factors q⁻¹ k*q^((k+1).choose 2))*((1-(q⁻¹)^(k+1))*q^(k+1)) := by ring
      _ = _ := by rw [ih,hstep]; ring))

private abbrev factors_reflected_prefix {q : ℂ} {n k d j : ℕ} (hq : IsPrimitiveRoot q n)
    (hnd : k+1+d=n) (hjd : j ≤ d) :
    factors q (k+j) = factors q k * (factors q⁻¹ d / factors q⁻¹ (d-j)) := by
 aesop (add norm -1000 (by
  rw [factors_shift, ← MockGauss.reverse_factor_product hq.inv (by omega : d < n) hjd]
  congr 1
  apply prod_congr rfl
  intro i hi
  congr 1
  have hi' := mem_range.mp hi
  exact opposite_root_power hq (by omega) (by omega : k+i+1+(d-i)=n)))

private abbrev finite_binomial_at_root {q a : ℂ} {n k d : ℕ} (hq : IsPrimitiveRoot q n)
    (hnd : k+1+d=n) :
    (∑ j ∈ range (d+1), (∏ i ∈ range j, (1-q^(k+i+1)))*a^j / factors q j) =
      ∏ i ∈ range d, (1-a*q^(k+i+1)) := by
 aesop (add norm -1000 (by
  have hd : d < n := by omega
  have he := finiteProduct_coeff_sum hq hd (a*q^(k+1))
  have hprod : (∏ i ∈ range d, (1-a*q^(k+i+1))) =
      ∏ i ∈ range d, (1-(a*q^(k+1))*q^i) := by
    apply prod_congr rfl
    intro i _
    rw [show k+i+1=(k+1)+i by omega, pow_add, mul_assoc]
  rw [hprod, ← he]
  apply sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by have := mem_range.mp hj; omega
  rw [finiteProduct_coeff hq hd, MockGauss.supportedChoose, if_pos hjd]
  have hprod' : (∏ i ∈ range j, (1-q^(k+i+1))) =
      (-1 : ℂ)^j * q^(j*(k+1)+(j.choose 2)) * (∏ i ∈ range j, (1-q^(d-i))) := by
    clear hj
    induction j with
    | zero => simp
    | succ j ih =>
      have he₀ : q^(k+j+1)*q^(d-j)=1 := by
        rw [← pow_add, show k+j+1+(d-j)=n by omega, hq.pow_eq_one]
      have he₁ : 1-q^(k+j+1)=(-1)*q^(k+j+1)*(1-q^(d-j)) := by
        linear_combination -he₀
      have hexp : (j+1)*(k+1)+(j+1).choose 2=j*(k+1)+j.choose 2+(k+j+1) := by
        rw [choose_two_succ]
        ring
      rw [prod_range_succ, prod_range_succ, hexp, pow_add q (j*(k+1)+j.choose 2) (k+j+1),
        pow_succ (-1 : ℂ), ih (by omega),he₁]
      ring
  have hsign : (-(a*q^(k+1)))^j = (-1 : ℂ)^j*a^j*q^(j*(k+1)) := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm j (k+1)]
    ring
  rw [hprod', MockGauss.reverse_factor_product hq hd hjd,
    gaussBin, hsign, pow_add]
  field_simp [MockGauss.factors_nonzero hq (by omega : j < n),
    MockGauss.factors_nonzero hq (by omega : d-j < n)] <;> ring))

private abbrev sum_triangle (f : ℕ → ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ range n, ∑ i ∈ range (k+1), f i (k-i)) =
      ∑ i ∈ range n, ∑ j ∈ range (n-i), f i j := by
 aesop (add norm -1000 (by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (∑ i ∈ range n, ∑ j ∈ range (n+1-i), f i j) =
        (∑ i ∈ range n, ∑ j ∈ range (n-i), f i j) + ∑ i ∈ range n, f i (n-i) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have hil := mem_range.mp hi
      rw [show n+1-i=(n-i)+1 by omega, sum_range_succ]
    rw [sum_range_succ (fun k => ∑ i ∈ range (k+1), f i (k-i)), ih,
      sum_range_succ (fun i => f i (n-i)),
      sum_range_succ (fun i => ∑ j ∈ range (n+1-i), f i j), he,
      show n+1-n=1 by omega, sum_range_one, Nat.sub_self]
    abel))

private noncomputable def rootTransform (q : ℂ) (n : ℕ) (f : PowerSeries ℂ) : ℂ :=
  ∑ k ∈ range n, factors q k * coeff k f

private abbrev rootTransform_congr {q : ℂ} {n : ℕ} {f g : PowerSeries ℂ}
    (h : sameCoefficients n f g) : rootTransform q n f=rootTransform q n g := by
 aesop (add norm -1000 (by
  unfold rootTransform
  apply sum_congr rfl
  intro k hk
  rw [sameCoefficients_coeff h (mem_range.mp hk)]))

private abbrev rootTransform_mul (q : ℂ) (n : ℕ) (f g : PowerSeries ℂ) :
    rootTransform q n (f*g) =
      ∑ i ∈ range n, coeff i f * (∑ j ∈ range (n-i), factors q (i+j)*coeff j g) := by
 aesop (add norm -1000 (by
  let term := fun i j : ℕ => factors q (i+j)*coeff i f*coeff j g
  calc
    _ = ∑ k ∈ range n, ∑ i ∈ range (k+1), term i (k-i) := by
      unfold rootTransform
      apply sum_congr rfl
      intro k _
      rw [coeff_mul, mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl
      intro i hi
      have hil := mem_range.mp hi
      dsimp [term]
      rw [show i+(k-i)=k by omega]
      ring
    _ = ∑ i ∈ range n, ∑ j ∈ range (n-i), term i j := sum_triangle term n
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [term]
      ring))

private abbrev rogersSzego_specialization {t : ℂ} {n d : ℕ}
    (ht : NoZeroFactor t n) (hQ : NoZeroFactor (t^2) n) (hd : d < n) :
    (∑ j ∈ range (d+1), gaussBin (t^2) d j * t^j) = MockSigma.linProd 1 t d := by
 aesop (add norm -1000 (by
  have h := sameCoefficients_coeff (eulerReciprocal_square_base ht hQ) hd
  rw [mul_comm (eulerReciprocal (t^2)), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeff_rescale, eulerReciprocal, coeff_mk] at h
  calc
    _ = factors (t^2) d * ∑ j ∈ range (d+1),
        (t^j*(1/factors (t^2) j))*(1/factors (t^2) (d-j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold gaussBin
      ring
    _ = factors (t^2) d * (1/factors t d) := by rw [h]
    _ = _ := by
      rw [← MockFinite.paired_prefix_products t d]
      field_simp [factors_ne_zero ht hd]))

private abbrev plusProduct_full {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    MockSigma.linProd 1 q (2*m) = 1 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  have hn : 0 < n := by dsimp [n]; omega
  have hq' := MockGauss.q_square_primitive hq
  have hf : factors q (2*m) = (n:ℂ) := by
    simpa [n, factors, MockSigma.minusProduct] using MockSigma.minusProduct_full hn hq
  have hg : factors (q^2) (2*m) = (n:ℂ) := by
    simpa [n, factors, MockSigma.minusProduct] using MockSigma.minusProduct_full hn hq'
  have h := MockFinite.paired_prefix_products q (2*m)
  rw [hf,hg] at h
  apply mul_right_cancel₀ (show (n:ℂ)≠0 by exact_mod_cast hn.ne')
  simpa only [one_mul] using h))

private abbrev plusProduct_reflected {q : ℂ} {m k d : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (hkd : k+d=2*m) :
    MockSigma.linProd 1 q k*MockSigma.linProd 1 q⁻¹ d=1 := by
 aesop (add norm -1000 (by
  have h := MockSigma.product_prefix_reverse (fun i => 1+q^(i+1))
    (n := 2*m) (j := d) (by omega : d ≤ 2*m)
  rw [show 2*m-d=k by omega] at h
  have he : (∏ i ∈ range d, (1+q^(2*m-1-i+1))) = ∏ i ∈ range d, (1+(q⁻¹)^(i+1)) := by
    apply prod_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    congr 1
    exact opposite_root_power hq (by omega) (by omega : (2*m-1-i+1)+(i+1)=2*m+1)
  rw [he] at h
  have hf := plusProduct_full hq
  simpa only [MockSigma.linProd, one_mul, h] using hf))

private abbrev coeff_euler_as_inverse {t : ℂ} {n j : ℕ} (ht : IsPrimitiveRoot t n) (hj : j < n) :
    coeff j (eulerProd t) = (t⁻¹)^j/factors t⁻¹ j := by
 aesop (add norm -1000 (by
  have ht₀ := ht.ne_zero (by omega : n ≠ 0)
  have h := factors_inverse t ht₀ j
  rw [choose_two_succ, pow_add] at h
  have hs : (-1 : ℂ)^j*((-1 : ℂ)^j)=1 := by rw [← mul_pow]; norm_num
  have hp : ((-1 : ℂ)^j*t^(j.choose 2))*factors t⁻¹ j*t^j=factors t j := by
    calc
      _ = (-1 : ℂ)^j * (factors t⁻¹ j*(t^(j.choose 2)*t^j)) := by ring
      _ = _ := by rw [h, ← mul_assoc,hs,one_mul]
  rw [eulerProd, coeff_mk, inv_pow]
  apply (div_eq_div_iff (MockGauss.factors_nonzero ht hj)
    (MockGauss.factors_nonzero ht.inv hj)).2
  rw [mul_comm (t^j)⁻¹, ← div_eq_mul_inv]
  exact (eq_div_iff (pow_ne_zero _ ht₀)).2 hp))

private abbrev transform_euler_inner {t : ℂ} {n k d : ℕ} (ht : IsPrimitiveRoot t n)
    (hkd : k+1+d=n) (a : ℂ) :
    (∑ j ∈ range (d+1), factors t (k+j)*coeff j (rescale a (eulerProd t))) =
      factors t k * (∑ j ∈ range (d+1), gaussBin t⁻¹ d j*(a*t⁻¹)^j) := by
 aesop (add norm -1000 (by
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [factors_reflected_prefix ht hkd (by omega : j ≤ d), coeff_rescale,
    coeff_euler_as_inverse ht (by omega : j < n), gaussBin, mul_pow]
  ring))

private abbrev gaussian_power_reflect {t : ℂ} {d : ℕ} (ht : t ≠ 0) (B : ℂ) :
    (∑ j ∈ range (d+1), gaussBin B d j*t^j) =
      t^d*(∑ j ∈ range (d+1), gaussBin B d j*(t⁻¹)^j) := by
 aesop (add norm -1000 (by
  rw [← sum_range_reflect (fun j => gaussBin B d j*t^j), mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ d := by have := mem_range.mp hj; omega
  rw [show d+1-1-j=d-j by omega, MockGauss.gaussBin_reflect B hj']
  have hp : t^(d-j) = t^d * (t⁻¹)^j := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (eq_div_iff (pow_ne_zero _ ht)).2
    rw [←pow_add, show d-j+j=d by omega]
  rw [hp]
  ring))

private abbrev transform_euler_both {q : ℂ} {m k d : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (hkd : k+d=2*m) :
    (∑ j ∈ range (d+1), factors (q^2) (k+j)*coeff j (rescale q (eulerProd (q^2)))) = factors q k ∧
    (∑ j ∈ range (d+1), factors (q^2) (k+j)*coeff j (rescale (q^3) (eulerProd (q^2)))) = q^d*factors q k := by
 aesop (add norm -1000 (by
  have hq₀ := hq.ne_zero (by omega : 2*m+1 ≠ 0)
  have hQ := MockGauss.q_square_primitive hq
  have hQ' : IsPrimitiveRoot ((q⁻¹)^2) (2*m+1) := by simpa only [inv_pow] using hQ.inv
  have hS := rogersSzego_specialization (noZeroFactor_of_primitive hq.inv) (noZeroFactor_of_primitive hQ')
    (by omega : d < 2*m+1)
  rw [inv_pow] at hS
  have he₀ : q*(q^2)⁻¹=q⁻¹ := by field_simp [hq₀]
  have he₁ : q^3*(q^2)⁻¹=q := by field_simp [hq₀]
  have hP : factors (q^2) k*MockSigma.linProd 1 q⁻¹ d=factors q k := by
    rw [← MockFinite.paired_prefix_products q k, mul_comm (MockSigma.linProd 1 q k),
      mul_assoc, plusProduct_reflected hq hkd, mul_one]
  constructor
  · rw [transform_euler_inner hQ (by omega : k+1+d=2*m+1), he₀, hS, hP]
  · rw [transform_euler_inner hQ (by omega : k+1+d=2*m+1), he₁, gaussian_power_reflect hq₀, hS,
      ← mul_left_comm, hP]))

private abbrev transform_reciprocal_inner {t : ℂ} {n k d : ℕ} (ht : IsPrimitiveRoot t n)
    (hkd : k+1+d=n) (a : ℂ) :
    (∑ j ∈ range (d+1), factors t (k+j)*coeff j (rescale a (eulerReciprocal t))) =
      factors t k*(∏ i ∈ range d, (1-a*t^(k+i+1))) := by
 aesop (add norm -1000 (by
  rw [← finite_binomial_at_root ht (a := a) hkd, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [factors_shift, coeff_rescale, eulerReciprocal, coeff_mk]
  ring))

private abbrev plus_suffix {q : ℂ} {m k d : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (hkd : k+d=2*m) :
    (∏ i ∈ range d, (1+q^(k+i+1))) = 1/MockSigma.linProd 1 q k := by
 aesop (add norm -1000 (by
  have he := prod_range_add (fun i => 1+q^(i+1)) k d
  rw [hkd] at he
  have h := plusProduct_full hq
  apply (eq_div_iff (MockSixth.linearPlus_ne_zero hq k)).2
  have hh : (∏ i ∈ range k, (1+q^(i+1)))*(∏ i ∈ range d, (1+q^(k+i+1))) = 1 := by
    rw [← he]
    simpa only [MockSigma.linProd,one_mul] using h
  simpa only [MockSigma.linProd,one_mul,mul_comm] using hh))

private abbrev odd_plus_suffix {q : ℂ} {m k d : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (hkd : k+d=2*m) :
    (∏ i ∈ range d, (1+q*(q^2)^(k+i+1))) = 2/MockSigma.plusOdd q (k+1) := by
 aesop (add norm -1000 (by
  have he := prod_range_add (fun i => 1+q*(q^2)^i) (k+1) d
  rw [show k+1+d=2*m+1 by omega] at he
  have heq (l : ℕ) : (∏ i ∈ range l, (1+q*(q^2)^i)) = MockSigma.plusOdd q l := by
    apply prod_congr rfl
    intro i _
    rw [← pow_mul, ← pow_succ']
  rw [heq,heq] at he
  have hOdd : Odd (2*m+1) := ⟨m, rfl⟩
  rw [MockSigma.plusOdd_full hOdd hq] at he
  have hz : MockSigma.plusOdd q (k+1) ≠ 0 := by
    intro hzero
    rw [hzero,zero_mul] at he
    norm_num at he
  apply (eq_div_iff hz).2
  have h₂ : (∏ i ∈ range d, (1+q*(q^2)^(k+i+1))) = ∏ i ∈ range d, (1+q*(q^2)^(k+1+i)) := by
    apply prod_congr rfl
    intro i _
    rw [show k+i+1=k+1+i by omega]
  rw [h₂, mul_comm]
  exact he.symm))

private abbrev euler_plus_minus_step {t : ℂ} {n : ℕ} (ht : NoZeroFactor t n) :
    sameCoefficients n (eulerProd t*rescale (-1) (eulerProd t))
      ((1-X^2)*rescale t (eulerProd t*rescale (-1) (eulerProd t))) := by
 aesop (add norm -1000 (by
  let p := eulerProd t
  have hp := eulerProd_step ht
  have hneg := sameCoefficients_rescale (-1) hp
  simp only [map_mul, rescale_linearTerm, one_mul, rescale_rescale] at hneg
  have hlin : linearTerm 1*linearTerm (-1) = (1:PowerSeries ℂ)-X^2 := by
    simp only [linearTerm, map_one, map_neg, one_mul, neg_mul, sub_neg_eq_add]
    ring
  calc
    trunc n (p*rescale (-1) p) = trunc n ((linearTerm 1*rescale t p)*
        (linearTerm (-1)*rescale (t*(-1)) p)) := sameCoefficients_mul hp hneg
    _ = trunc n ((linearTerm 1*linearTerm (-1))*(rescale t p*rescale (t*(-1)) p)) := by congr 1; ring
    _ = trunc n ((1-X^2)*rescale t (p*rescale (-1) p)) := by
      simp only [hlin,map_mul,rescale_rescale]
      rw [mul_comm t (-1)]))

private abbrev quadratic_coeff_add_two (f : PowerSeries ℂ) (k : ℕ) :
    coeff (k+2) ((1-X^2)*f)=coeff (k+2) f-coeff k f := by
 aesop (add norm -1000 (by
  rw [sub_mul, one_mul, map_sub, pow_two, mul_assoc]
  rw [show k+2=(k+1)+1 by omega, coeff_succ_X_mul, coeff_succ_X_mul]))

private abbrev coeff_euler_even {t : ℂ} {n k : ℕ} (ht : NoZeroFactor t n)
    (h₂ : NoZeroFactor (t^2) n) (hk : 2*k < n) :
    coeff (2*k) (eulerProd t*rescale (-1) (eulerProd t)) = coeff k (eulerProd (t^2)) := by
 aesop (add norm -1000 (by
  let p := eulerProd t*rescale (-1) (eulerProd t)
  let p₂ := eulerProd (t^2)
  change coeff (2*k) p=coeff k p₂
  induction k with
  | zero =>
    have hp0 : constantCoeff (rescale (-1) (eulerProd t))=1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
      simp [eulerProd,factors]
    rw [Nat.mul_zero, coeff_zero_eq_constantCoeff_apply, show p = _ by rfl, map_mul, hp0, mul_one]
    simp [p₂, coeff_zero_eq_constantCoeff, eulerProd, factors]
  | succ k ih =>
    have hi := ih (by omega)
    have hP := sameCoefficients_coeff (euler_plus_minus_step ht) hk
    change coeff (2*(k+1)) p=coeff (2*(k+1)) ((1-X^2)*rescale t p) at hP
    rw [show 2*(k+1)=2*k+2 by omega,quadratic_coeff_add_two,coeff_rescale,coeff_rescale] at hP
    have hP₂ := sameCoefficients_coeff (eulerProd_step h₂) (show k+1 < n by omega)
    change coeff (k+1) p₂=coeff (k+1) (linearTerm 1*rescale (t^2) p₂) at hP₂
    rw [linearTerm_coeff_succ,coeff_rescale,coeff_rescale,one_mul, ← pow_mul, ← pow_mul,
      show 2*(k+1)=2*k+2 by omega] at hP₂
    rw [show 2*(k+1)=2*k+2 by omega]
    apply mul_left_cancel₀ (ht (2*k+2) (by omega) (by omega))
    linear_combination hP - hP₂ - t^(2*k)*hi))

private abbrev coeff_euler_odd {t : ℂ} {n k : ℕ} (ht : NoZeroFactor t n) (hk : 2*k+1 < n) :
    coeff (2*k+1) (eulerProd t*rescale (-1) (eulerProd t)) = 0 := by
 aesop (add norm -1000 (by
  let p := eulerProd t
  induction k with
  | zero =>
    have he : constantCoeff (rescale (-1) p) = constantCoeff p := by
      rw [← coeff_zero_eq_constantCoeff_apply (rescale (-1) p),
        ← coeff_zero_eq_constantCoeff_apply p, coeff_rescale,pow_zero,one_mul]
    change coeff 1 (p*rescale (-1) p)=0
    rw [coeff_one_mul, he, coeff_rescale, pow_one]
    ring
  | succ k ih =>
    have hi := ih (by omega)
    have hs := sameCoefficients_coeff (euler_plus_minus_step ht) hk
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, quadratic_coeff_add_two,
      coeff_rescale, coeff_rescale, hi, mul_zero, sub_zero] at hs
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega]
    apply (mul_eq_zero.mp (show (1-t^(2*k+1+2))*coeff (2*k+1+2) (p*rescale (-1) p)=0 by
      dsimp [p]; linear_combination hs)).resolve_left
    exact ht _ (by omega) (by omega)))

private abbrev noZeroFactor_neg_root {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    NoZeroFactor (-q) (2*m+1) := by
 aesop (add norm -1000 (by
  intro k hk hk' he
  have hp := congrArg (fun z : ℂ => z^2) (sub_eq_zero.mp he).symm
  change ((-q)^k)^2=(1:ℂ)^2 at hp
  rw [pow_right_comm (-q) k 2, neg_sq, one_pow] at hp
  exact (MockGauss.q_square_primitive hq).pow_ne_one_of_pos_of_lt hk.ne' hk' hp))

private abbrev phi_transform_series {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    sameCoefficients (2*m+1) (finiteProduct (q^2) (-q) m*rescale q (eulerProd (q^2)))
      (rescale q (eulerProd (q^2)*rescale (-1) (eulerProd (q^2)))*rescale (-1) (eulerReciprocal (q^2))) := by
 aesop (add norm -1000 (by
  have hp := finiteProduct_as_euler (noZeroFactor_of_primitive (MockGauss.q_square_primitive hq)) (-q) m
  have hqpow : -q*(q^2)^m=(-1:ℂ) := by
    rw [neg_mul, ←pow_mul,←pow_succ', show 2*m+1=2*m+1 by rfl,hq.pow_eq_one]
  rw [hqpow] at hp
  calc
    _ = trunc (2*m+1) ((rescale (-q) (eulerProd (q^2))*rescale (-1) (eulerReciprocal (q^2)))*
        rescale q (eulerProd (q^2))) := sameCoefficients_mul hp rfl
    _ = _ := by
      simp only [map_mul,rescale_rescale,neg_one_mul]
      congr 1
      ring))

set_option maxHeartbeats 1000000 in
private abbrev sigma_transform_series {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    sameCoefficients (2*m+1) (rescale q (finiteProduct (q^2) (-q) m)*rescale (q^3) (eulerProd (q^2)))
      (rescale (-(q^2)) (eulerProd (-q))*rescale (-q) (eulerReciprocal (q^2))) := by
 aesop (add norm -1000 (by
  have hQ := noZeroFactor_of_primitive (MockGauss.q_square_primitive hq)
  have hneg := noZeroFactor_neg_root hq
  have hQ' : NoZeroFactor ((-q)^2) (2*m+1) := by simpa only [neg_sq] using hQ
  have hqpow : -q*(q^2)^m=(-1:ℂ) := by
    rw [neg_mul, ← pow_mul, ← pow_succ', hq.pow_eq_one]
  have hA₀ := finiteProduct_as_euler hQ (-q) m
  rw [hqpow] at hA₀
  have hA := sameCoefficients_rescale q hA₀
  have hqa : (-q)*q= -(q^2) := by ring
  simp only [map_mul,rescale_rescale,hqa,neg_one_mul] at hA
  have hB := sameCoefficients_rescale (-(q^2)) (eulerProd_square_base hneg hQ')
  have harg : (-q)*(-(q^2))=q^3 := by ring
  simp only [map_mul,rescale_rescale,neg_sq,harg] at hB
  calc
    _ = trunc (2*m+1) ((rescale (-(q^2)) (eulerProd (q^2))*rescale (-q) (eulerReciprocal (q^2)))*
        rescale (q^3) (eulerProd (q^2))) := sameCoefficients_mul hA rfl
    _ = trunc (2*m+1) ((rescale (-(q^2)) (eulerProd (q^2))*rescale (q^3) (eulerProd (q^2)))*
        rescale (-q) (eulerReciprocal (q^2))) := by congr 1; ring
    _ = _ := sameCoefficients_mul hB rfl))

private abbrev choose_two_double (k : ℕ) : k+2*(k.choose 2)=k^2 := by
 aesop (add norm -1000 (by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [choose_two_succ, show k+1+2*(k.choose 2+k)=(k+2*(k.choose 2))+(2*k+1) by ring,ih]
    ring))

private abbrev factors_even_odd (t : ℂ) (k : ℕ) :
    factors t (2*k)=factors (t^2) k*MockSixth.oddMinus t k := by
 aesop (add norm -1000 (by
  induction k with
  | zero => simp [factors,MockSixth.oddMinus]
  | succ k ih =>
    conv_lhs => rw [show 2*(k+1)=(2*k+1)+1 by omega]
    rw [factors_succ, factors_succ t (2*k), ih, factors_succ (t^2) k]
    simp only [MockSixth.oddMinus, prod_range_succ]
    rw [← pow_mul, show 2*(k+1)=2*k+1+1 by omega]
    ring))

private abbrev factors_neg_pair (q : ℂ) (k : ℕ) :
    factors (q^2) k=factors (-q) k*MockFinite.poch q (-q) k := by
 aesop (add norm -1000 (by
  unfold factors MockFinite.poch
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hQ : (q^2)^(j+1)=((-q)^(j+1))^2 := by
    rw [← neg_sq q, pow_right_comm (-q) 2 (j+1)]
  have hm : q*(-q)^j= -((-q)^(j+1)) := by rw [pow_succ' (-q)]; ring
  rw [hQ,hm]
  ring))

private abbrev sum_even_indices (f : ℕ → ℂ) (m : ℕ) (h : ∀ k < m, f (2*k+1)=0) :
    (∑ j ∈ range (2*m+1), f j) = ∑ k ∈ range (m+1), f (2*k) := by
 aesop (add norm -1000 (by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1=((2*m+1)+1)+1 by omega, sum_range_succ f, sum_range_succ f,
      h m (by omega), add_zero, ih (fun k hk => h k (by omega)), sum_range_succ (fun k => f (2*k)) (m+1)]
    rw [show 2*m+1+1=2*(m+1) by omega]))

private abbrev phi_transform_eval {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    rootTransform (q^2) (2*m+1)
      (rescale q (eulerProd (q^2)*rescale (-1) (eulerProd (q^2)))*rescale (-1) (eulerReciprocal (q^2))) =
      ∑ k ∈ range (m+1), (-1 : ℂ)^k*(q^2)^(k^2)*MockSixth.oddMinus (q^2) k/
        MockSigma.linProd 1 (q^2) (2*k) := by
 aesop (add norm -1000 (by
  let Q := q^2
  let p := eulerProd Q*rescale (-1) (eulerProd Q)
  have hQ : IsPrimitiveRoot Q (2*m+1) := MockGauss.q_square_primitive hq
  have hQ₂ := MockGauss.q_square_primitive hQ
  rw [rootTransform_mul]
  change (∑ i ∈ range (2*m+1), coeff i (rescale q p)*
    (∑ j ∈ range (2*m+1-i), factors Q (i+j)*coeff j (rescale (-1) (eulerReciprocal Q)))) = _
  rw [sum_even_indices _ m (fun k hk => by
    rw [coeff_rescale, coeff_euler_odd (noZeroFactor_of_primitive hQ) (by omega), mul_zero, zero_mul])]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  let d := 2*m-2*k
  have hdk : 2*k+d=2*m := by dsimp [d]; omega
  have htail : (∏ i ∈ range d, (1-(-1:ℂ)*Q^(2*k+i+1))) =
      1/MockSigma.linProd 1 Q (2*k) := by
    simpa only [neg_one_mul,sub_neg_eq_add] using plus_suffix hQ hdk
  have hw : q^(2*k)*((-1:ℂ)^k*(Q^2)^(k.choose 2))=(-1:ℂ)^k*Q^(k^2) := by
    calc
      _ = (-1:ℂ)^k*Q^(k+2*(k.choose 2)) := by
        rw [pow_mul q 2 k, pow_add Q k _, pow_mul Q 2 _]
        change Q^k*((-1:ℂ)^k*(Q^2)^(k.choose 2)) = _
        ring
      _ = _ := by rw [choose_two_double]
  have hD := MockGauss.factors_nonzero hQ₂ (show k < 2*m+1 by omega)
  rw [coeff_rescale, coeff_euler_even (noZeroFactor_of_primitive hQ) (noZeroFactor_of_primitive hQ₂) (by omega),
    eulerProd, coeff_mk, show 2*m+1-2*k=d+1 by omega,
    transform_reciprocal_inner hQ (by omega : 2*k+1+d=2*m+1), htail, factors_even_odd]
  change q^(2*k)*(((-1:ℂ)^k*(Q^2)^(k.choose 2))/factors (Q^2) k)*
      ((factors (Q^2) k*MockSixth.oddMinus Q k)*(1/MockSigma.linProd 1 Q (2*k))) = _
  calc
    _ = (q^(2*k)*((-1:ℂ)^k*(Q^2)^(k.choose 2)))*MockSixth.oddMinus Q k/
          MockSigma.linProd 1 Q (2*k) := by
      field_simp [hD,MockSixth.linearPlus_ne_zero hQ (2*k)] <;> ring
    _ = _ := by rw [hw]))

private abbrev sigma_transform_eval {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    q*rootTransform (q^2) (2*m+1) (rescale (-(q^2)) (eulerProd (-q))*rescale (-q) (eulerReciprocal (q^2))) =
      -2*(∑ k ∈ range (2*m+1), (-q)^((k+2).choose 2)*MockFinite.poch q (-q) k/
        MockSigma.plusOdd q (k+1)) := by
 aesop (add norm -1000 (by
  let Q := q^2
  have hQ : IsPrimitiveRoot Q (2*m+1) := MockGauss.q_square_primitive hq
  rw [rootTransform_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  let d := 2*m-k
  have hkd : k+d=2*m := by dsimp [d]; omega
  have htail : (∏ i ∈ range d, (1-(-q)*Q^(k+i+1))) =
      2/MockSigma.plusOdd q (k+1) := by
    simpa only [neg_mul,sub_neg_eq_add] using odd_plus_suffix hq hkd
  have hs : (-(q^2))^k * (-1:ℂ)^k=(q^2)^k := by rw [← mul_pow]; congr 1; ring
  have hw : q*(q^2)^k*(-q)^(k.choose 2)= -((-q)^((k+2).choose 2)) := by
    have hN : (k+2).choose 2=k.choose 2+2*k+1 := by
      rw [show k+2=k+1+1 by omega,choose_two_succ,choose_two_succ]
      omega
    rw [hN,pow_add,pow_add,pow_one, ← neg_sq q, ← pow_mul]
    ring
  rw [coeff_rescale,eulerProd,coeff_mk,show 2*m+1-k=d+1 by omega,
    transform_reciprocal_inner hQ (by omega : k+1+d=2*m+1), htail, factors_neg_pair]
  have hnz := factors_ne_zero (noZeroFactor_neg_root hq) hk'
  calc
    _ = (q* ((-(q^2))^k * (-1:ℂ)^k)*(-q)^(k.choose 2))*
        MockFinite.poch q (-q) k*(2/MockSigma.plusOdd q (k+1)) := by
      rw [div_eq_mul_inv]
      have hcancel : (factors (-q) k)⁻¹*factors (-q) k=1 := inv_mul_cancel₀ hnz
      linear_combination
        (q*(-(q^2))^k*(-1:ℂ)^k*(-q)^(k.choose 2)*MockFinite.poch q (-q) k*
          (2/MockSigma.plusOdd q (k+1)))*hcancel
    _ = _ := by rw [hs,hw]; ring))

private abbrev finiteProduct_mu_coeff {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) (k : ℕ) :
    coeff k (finiteProduct (q^2) (-q) m) = q^(k^2)*MockGauss.supportedChoose (q^2) m k := by
 aesop (add norm -1000 (by
  rw [finiteProduct_coeff (MockGauss.q_square_primitive hq) (by omega : m < 2*m+1),
    neg_neg, ← pow_mul, ← pow_add, choose_two_double]))

private abbrev mu_transform_evals {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    rootTransform (q^2) (2*m+1) (finiteProduct (q^2) (-q) m*rescale q (eulerProd (q^2))) =
        (MockFinite.shortSeries id (fun _ => 0) MockFinite.linearDen).value (2*m+1) q ∧
    q*rootTransform (q^2) (2*m+1) (rescale q (finiteProduct (q^2) (-q) m)*rescale (q^3) (eulerProd (q^2))) =
        (MockFinite.shortSeries id (fun _ => 0) MockFinite.linearDen).value (2*m+1) q := by
 aesop (add norm -1000 (by
  let P := finiteProduct (q^2) (-q) m
  let A := fun k => coeff k P*factors q k
  have hsum : (∑ k ∈ range (2*m+1), A k) =
      (MockFinite.shortSeries id (fun _ => 0) MockFinite.linearDen).value (2*m+1) q := by
    have hA : (∑ k ∈ range (m+1), A k) = ∑ k ∈ range (2*m+1), A k := by
      apply sum_subset (range_subset_range.mpr (by omega))
      intro k _ hk
      have hkm : ¬ k ≤ m := by simpa only [mem_range, Nat.lt_succ_iff] using hk
      simp [A,P,finiteProduct_mu_coeff hq,MockGauss.supportedChoose,hkm]
    rw [← hA, MockFinite.mu_gaussian hq]
    apply sum_congr rfl
    intro k hk
    have hkm := Nat.le_of_lt_succ (mem_range.mp hk)
    simp [A,P,finiteProduct_mu_coeff hq,MockGauss.supportedChoose,hkm]
  constructor
  · rw [rootTransform_mul, ← hsum]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    let d := 2*m-k
    have hkd : k+d=2*m := by dsimp [d]; omega
    rw [show 2*m+1-k=d+1 by omega, (transform_euler_both hq hkd).1]
  · rw [rootTransform_mul, mul_sum, ← hsum]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    let d := 2*m-k
    have hkd : k+d=2*m := by dsimp [d]; omega
    rw [show 2*m+1-k=d+1 by omega, (transform_euler_both hq hkd).2,coeff_rescale]
    have hp : q*q^k*q^d=1 := by rw [← pow_succ', ← pow_add, show k+1+d=2*m+1 by omega, hq.pow_eq_one]
    change q*(q^k*coeff k P*(q^d*factors q k))=coeff k P*factors q k
    linear_combination (coeff k P*factors q k)*hp))

private abbrev sigma_literal (n : ℕ) (q : ℂ) :
    (MockFinite.alternatingSeries (fun k => MockFinite.triangularIndex (k+2))).value n q =
      ∑ k ∈ range n, (-q)^((k+2).choose 2)*MockFinite.poch q (-q) k/
        MockSigma.plusOdd q (k+1) := by
 aesop (add norm -1000 (by
  let s := MockFinite.alternatingSeries (fun k => MockFinite.triangularIndex (k+2))
  change s.value n q = _
  rw [MockFinite.Series.value]
  change (∑ k ∈ range n, s.weight n q k*(∏ j ∈ range k, s.numeratorStep q j)/
    s.denominator.initialProduct q k) = _
  apply sum_congr rfl
  intro k _
  have hw : s.weight n q k=(-q)^((k+2).choose 2) := by
    change (-1:ℂ)^(MockFinite.triangularIndex (k+2))*q^(MockFinite.triangularIndex (k+2)) = _
    rw [MockFinite.triangularIndex, ← Nat.choose_two_right, neg_eq_neg_one_mul q, mul_pow]
  have hn : (∏ j ∈ range k, s.numeratorStep q j)=MockFinite.poch q (-q) k := by
    unfold MockFinite.poch
    apply prod_congr rfl
    intro j _
    change 1-(-1:ℂ)^(1*j)*q^(1+1*j)=1-q*(-q)^j
    simp only [one_mul]
    rw [show 1+j=j+1 by omega, pow_succ' q, neg_eq_neg_one_mul q, mul_pow]
    ring
  have hd : s.denominator.initialProduct q k=MockSigma.plusOdd q (k+1) := by
    simp [s, MockFinite.alternatingSeries, MockFinite.oddShiftedDen, MockFinite.Denominator.initialProduct,
      MockFinite.Denominator.index, MockFinite.Denominator.factor, MockSigma.plusOdd, Nat.add_comm 1]
  rw [hw, hn, hd]))

abbrev phi_at_square {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (MockFinite.shortSeries id MockFinite.squareIndex MockFinite.doubleDen).value (2*m+1) (q^2) =
      (MockFinite.shortSeries id (fun _ => 0) MockFinite.linearDen).value (2*m+1) q := by
 aesop (add norm -1000 (by
  have h := rootTransform_congr (q := q^2) (phi_transform_series hq)
  rw [phi_transform_eval hq, (mu_transform_evals hq).1] at h
  rw [MockFinite.double_short_spec, show (2*m+1+1)/2=m+1 by omega]
  simpa only [id_eq,MockFinite.squareIndex] using h.symm))

abbrev sigma_at_root {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (MockFinite.shortSeries id (fun _ => 0) MockFinite.linearDen).value (2*m+1) q =
      -2*(MockFinite.alternatingSeries (fun k => MockFinite.triangularIndex (k+2))).value (2*m+1) q := by
 aesop (add norm -1000 (by
  rw [sigma_literal, ← (mu_transform_evals hq).2, ← sigma_transform_eval hq,
    rootTransform_congr (q := q^2) (sigma_transform_series hq)]))

abbrev phi_sigma_values_nonzero {q : ℂ} {m : ℕ} (hm : 257 ≤ 2*m+1)
    (hq : IsPrimitiveRoot q (2*m+1)) :
    (MockFinite.shortSeries id MockFinite.squareIndex MockFinite.doubleDen).value (2*m+1) q ≠ 0 ∧
    (MockFinite.shortSeries MockFinite.zeroParity id MockFinite.doubleDen).value (2*m+1) q ≠ 0 ∧
    (MockFinite.alternatingSeries (fun k => MockFinite.triangularIndex (k+2))).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  have hphi {x : ℂ} (hx : IsPrimitiveRoot x (2*m+1)) :
      (MockFinite.shortSeries id MockFinite.squareIndex MockFinite.doubleDen).value (2*m+1) x ≠ 0 := by
    let y := x^(m+1)
    have hY : y^2=x := by
      dsimp [y]
      rw [← pow_mul, show (m+1)*2=(2*m+1)+1 by omega, pow_succ, hx.pow_eq_one, one_mul]
    have hy : IsPrimitiveRoot y (2*m+1) := by
      constructor
      · dsimp [y]
        rw [← pow_mul, Nat.mul_comm (m+1) (2*m+1), pow_mul,hx.pow_eq_one,one_pow]
      · intro k hk
        apply hx.dvd_of_pow_eq_one k
        rw [← hY, pow_right_comm y 2 k, hk,one_pow]
    rw [← hY, phi_at_square hy]
    exact (MockFinite.sixth_linear_values_nonzero hm hy).2.1
  refine ⟨hphi hq, ?_, ?_⟩
  · rw [← MockFinite.phi_inverse hq]
    exact hphi hq.inv
  · intro hzero
    apply (MockFinite.sixth_linear_values_nonzero hm hq).2.1
    rw [sigma_at_root hq, hzero, mul_zero]))

end MockSixthTransform

namespace MockSigma

open Complex
open scoped ComplexConjugate

private noncomputable def literalTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ)^k * minusProduct q k / plusOdd q (k+1)

private abbrev conjugate_literalTerm {q : ℂ} (hq : ‖q‖ = 1) (k : ℕ) :
    conj (literalTerm q k) = literalTerm q⁻¹ k := by
  simp [literalTerm, minusProduct, plusOdd, map_prod, ← Complex.inv_eq_conj hq]

abbrev literalTerm_antidiagonal {q : ℂ} {n k : ℕ} (hn : Odd n)
    (hq : IsPrimitiveRoot q n) (hk : k < n) :
    (1 + (q⁻¹)^(2*k+1)) * (literalTerm q (n-1-k) * conj (literalTerm q k)) = (n : ℂ) / 2 := by
 aesop (add norm -1000 (by
  have hs := minusProduct_split hn.pos hq hk
  have hd := plusOdd_split hn hq hk
  have hf : 1+(q⁻¹)^(2*k+1) ≠ 0 := by
    intro h
    have he : (q⁻¹)^(2*k+1) = -1 := by linear_combination h
    have hpower := congrArg (fun x : ℂ => x^n) he
    change ((q⁻¹)^(2*k+1))^n = (-1 : ℂ)^n at hpower
    rw [← pow_mul, mul_comm (2*k+1) n, pow_mul, hq.inv.pow_eq_one, one_pow, hn.neg_one_pow] at hpower
    norm_num at hpower
  have hp : plusOdd q⁻¹ (k+1) = plusOdd q⁻¹ k * (1+(q⁻¹)^(2*k+1)) := by
    unfold plusOdd
    rw [Finset.prod_range_succ]
  have he : Even (n-1-k+k) := by
    obtain ⟨m,hm⟩ := hn
    exact ⟨m,by omega⟩
  rw [conjugate_literalTerm (hq.norm'_eq_one hn.pos.ne'), literalTerm, literalTerm, hp]
  rw [div_mul_div_comm, mul_mul_mul_comm, ← pow_add, he.neg_one_pow, one_mul, hs, ← mul_assoc, hd]
  rw [← mul_div_assoc, mul_comm (1+(q⁻¹)^(2*k+1)) (n:ℂ), mul_div_mul_right _ _ hf]))

end MockSigma
namespace MockSigma

open Finset Complex
open scoped ComplexConjugate

private noncomputable def diagonalTerm (q t : ℂ) (l : ℕ) : ℂ :=
  (∏ i ∈ range l, (1-q^(i+1)*t)) / (∏ i ∈ range (l+1), (1+q^(2*i+1)*t^2))

private noncomputable def numeratorCoeff (q : ℂ) (l j : ℕ) : ℂ :=
  (-1:ℂ)^j*q^(j+j.choose 2)*
    (∏ i ∈ range j, (1-q^(l-j+i+1))/(1-q^(i+1)))

private noncomputable def complementCoeff (q : ℂ) (l d : ℕ) : ℂ :=
  (-q)^d * (∏ i ∈ range d, (1-(q^2)^(l+i+1))/(1-(q^2)^(i+1)))

private abbrev numCoeff_expand {q : ℂ} {n l : ℕ} (hq : IsPrimitiveRoot q n) (hl : l< n) (t : ℂ) :
    (∏ i ∈ range l, (1-q^(i+1)*t)) = ∑ j ∈ range (l+1), numeratorCoeff q l j*t^j := by
 aesop (add norm -1000 (by
  have hp := MockSixthTransform.finiteProduct_coeff_sum hq hl (q*t)
  have hprod : (∏ i ∈ range l, (1-q^(i+1)*t)) = ∏ i ∈ range l, (1-(q*t)*q^i) :=
    prod_congr rfl fun i _ => by rw [pow_succ]; ring
  rw [hprod,← hp]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [MockSixthTransform.finiteProduct_coeff hq hl, MockGauss.supportedChoose, if_pos (by omega : j≤ l),
    numeratorCoeff, neg_eq_neg_one_mul, mul_pow, mul_pow, pow_add q]
  have H := MockSixthTransform.factors_shift q (l-j) j
  rw [Nat.sub_add_cancel (by omega : j≤ l)] at H
  rw [MockGauss.gaussBin,H,Finset.prod_div_distrib]
  rw [show (∏ i ∈ range j, (1-q^(i+1)))=MockGauss.factors q j by rfl]
  field_simp [MockGauss.factors_nonzero hq (by omega : l-j< n),
    MockGauss.factors_nonzero hq (by omega : j< n)] <;> ring))

private abbrev complement_expand {q : ℂ} {m l : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (hl : l< 2*m+1) (t : ℂ) :
    (∏ i ∈ range (2*m-l), (1+q^(2*(l+i+1)+1)*t^2)) =
      ∑ d ∈ range (2*m+1-l), complementCoeff q l d*t^(2*d) := by
 aesop (add norm -1000 (by
  have hq2 := hq.pow_of_coprime 2 (by rw [Nat.prime_two.coprime_iff_not_dvd]; omega)
  have h := MockSixthTransform.finite_binomial_at_root (a := -q*t^2) hq2 (d := 2*m-l)
    (k := l) (by omega)
  have he : (∏ i ∈ range (2*m-l), (1+q^(2*(l+i+1)+1)*t^2)) =
      ∏ i ∈ range (2*m-l), (1-(-q*t^2)*(q^2)^(l+i+1)) :=
    prod_congr rfl fun i _ => by rw [pow_succ, pow_mul]; ring
  rw [he,show 2*m+1-l=2*m-l+1 by omega,← h]
  apply sum_congr rfl
  intro d _
  rw [complementCoeff,Finset.prod_div_distrib,mul_pow,pow_mul,MockGauss.factors]
  ring))

private abbrev full_diagonal_product {q t : ℂ} {m : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (ht : t^(2*m+1)=1) :
    (∏ i ∈ range (2*m+1), (1+q^(2*i+1)*t^2))=2 := by
 aesop (add norm -1000 (by
  classical
  let n := 2*m+1
  have hn : Odd n := ⟨m, by rfl⟩
  have hq2 := hq.pow_of_coprime 2 (by rw [Nat.prime_two.coprime_iff_not_dvd]; omega)
  letI : NeZero n := ⟨hn.pos.ne'⟩
  have hset : Polynomial.nthRootsFinset n (1:ℂ)=(range n).image (fun k => (q^2)^k) := by
    ext z
    rw [Polynomial.mem_nthRootsFinset hn.pos,mem_image]
    constructor
    · intro hz
      obtain ⟨j,hj,hjq⟩ := hq2.eq_pow_of_pow_eq_one hz
      exact ⟨j,mem_range.mpr hj,hjq⟩
    · rintro ⟨j,_,rfl⟩
      rw [← pow_mul,mul_comm j n,pow_mul,hq2.pow_eq_one,one_pow]
  have h := hq2.pow_add_pow_eq_prod_add_mul (1:ℂ) (q*t^2) hn
  rw [hset,prod_image (fun i hi j hj h => hq2.pow_inj (mem_range.mp hi) (mem_range.mp hj) h),
    one_pow,mul_pow,hq.pow_eq_one,pow_right_comm t 2,ht,one_pow,mul_one,one_add_one_eq_two] at h
  rw [h]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul,pow_succ q]
  ring))

private abbrev diagonalTerm_expand {q t : ℂ} {m l : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (ht : t^(2*m+1)=1) (hl : l< 2*m+1) :
    2*diagonalTerm q t l =
      (∑ j ∈ range (l+1), numeratorCoeff q l j*t^j)*
      (∑ d ∈ range (2*m+1-l), complementCoeff q l d*t^(2*d)) := by
 aesop (add norm -1000 (by
  have hfull := full_diagonal_product hq ht
  rw [show 2*m+1=l+1+(2*m-l) by omega,prod_range_add] at hfull
  have he : (∏ i ∈ range (2*m-l), (1+q^(2*(l+1+i)+1)*t^2)) =
      ∏ i ∈ range (2*m-l), (1+q^(2*(l+i+1)+1)*t^2) := by
    apply prod_congr rfl
    intro i _
    rw [show l+1+i=l+i+1 by omega]
  rw [he] at hfull
  rw [← numCoeff_expand hq hl,← complement_expand hq hl,diagonalTerm]
  have hne : (∏ i ∈ range (l+1), (1+q^(2*i+1)*t^2))≠0 := by
    intro hh
    rw [hh,zero_mul] at hfull
    norm_num at hfull
  rw [← hfull]
  generalize (∏ i ∈ range (l+1), (1+q^(2*i+1)*t^2))=b at hne ⊢
  field_simp [hne] <;> ring))

private abbrev geom_sum_twice_range {q : ℂ} {n e : ℕ} (hq : IsPrimitiveRoot q n)
    (hn : 0< n) (he : e< 2*n) :
    (∑ b ∈ range n, (q^b)^e) = if e=0 ∨ e=n then (n:ℂ) else 0 := by
 aesop (add norm -1000 (by
  by_cases h : e=0 ∨ e=n
  · rw [if_pos h]
    rcases h with h|h
    · subst e
      simp
    · subst e
      simp_rw [pow_right_comm q _ n,hq.pow_eq_one,one_pow]
      simp
  rw [if_neg h]
  have ht : q^e≠1 := by
    by_cases hel : e< n
    · exact hq.pow_ne_one_of_pos_of_lt (by omega) hel
    have hek : 0< e-n := by omega
    have hek' : e-n< n := by omega
    rw [show e=n+(e-n) by omega,pow_add,hq.pow_eq_one,one_mul]
    exact hq.pow_ne_one_of_pos_of_lt hek.ne' hek'
  simp_rw [pow_right_comm q _ e]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr ht)
  rw [geom_sum_mul,pow_right_comm,hq.pow_eq_one,one_pow,sub_self]))

abbrev diagonalSum_expansion {q : ℂ} {m l : ℕ}
    (hq : IsPrimitiveRoot q (2*m+1)) (hl : l< 2*m+1) :
    (∑ b ∈ range (2*m+1), diagonalTerm q (q^b) l) = ((2*m+1:ℕ):ℂ)/2 *
      (∑ j ∈ range (l+1), ∑ d ∈ range (2*m+1-l),
        if j+2*d=0 ∨ j+2*d=2*m+1 then numeratorCoeff q l j*complementCoeff q l d else 0) := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  have ht (b : ℕ) : (q^b)^n=1 := by rw [pow_right_comm,hq.pow_eq_one,one_pow]
  have hsum : 2*(∑ b ∈ range n, diagonalTerm q (q^b) l) =
      ∑ b ∈ range n,
        (∑ j ∈ range (l+1), numeratorCoeff q l j*(q^b)^j)*
        (∑ d ∈ range (n-l), complementCoeff q l d*(q^b)^(2*d)) := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => diagonalTerm_expand hq (ht b) hl
  apply (mul_left_cancel₀ (by norm_num : (2:ℂ)≠0))
  rw [hsum,← mul_assoc,show (2:ℂ)*((n:ℂ)/2)=(n:ℂ) by ring]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [2, j]
    rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  refine sum_congr rfl fun d hd => ?_
  have he : j+2*d< 2*n := by have := mem_range.mp hj; have := mem_range.mp hd; dsimp [n] at *; omega
  calc
    _ = ∑ b ∈ range n, numeratorCoeff q l j*complementCoeff q l d*(q^b)^(j+2*d) := by
      refine sum_congr rfl fun b _ => ?_
      rw [pow_add]
      ring
    _ = _ := by
      rw [← mul_sum,geom_sum_twice_range hq (by omega : 0< n) he]
      split <;> ring))

end MockSigma


namespace MockSigma

open Finset Complex

private noncomputable def halfPrincipal (n : ℕ) : ℂ :=
  exp ((Real.pi:ℂ)*I/(n:ℂ))

private noncomputable def diagSine (n k : ℕ) : ℝ :=
  Real.sin (Real.pi*(k:ℝ)/(n:ℝ))

private abbrev halfPrincipal_pow (n k : ℕ) :
    halfPrincipal n^k=exp (((Real.pi*(k:ℝ)/(n:ℝ):ℝ):ℂ)*I) := by
 aesop (add norm -1000 (by
  unfold halfPrincipal
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring))

private abbrev halfPrincipal_order {n : ℕ} (hn : 0< n) : halfPrincipal n^n=(-1:ℂ) := by
  rw [halfPrincipal_pow,mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne'),exp_pi_mul_I]

private abbrev diagSine_pos {n k : ℕ} (hk : 0< k) (hkn : k< n) : 0< diagSine n k := by
 aesop (add norm -1000 (by
  have hn : (0:ℝ)< n := by exact_mod_cast (show 0< n by omega)
  have he : (k:ℝ)< n := by exact_mod_cast hkn
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · exact (div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left he Real.pi_pos)))

private abbrev diagSine_add_order {n k : ℕ} (hn : 0< n) :
    diagSine n (n+k)= -diagSine n k := by
 aesop (add norm -1000 (by
  unfold diagSine
  rw [Nat.cast_add,mul_add,add_div,mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne'),Real.sin_add,Real.sin_pi,Real.cos_pi]
  ring))

private abbrev diagSine_neg {n k : ℕ} (hk : n< k) (hkn : k< 2*n) : diagSine n k< 0 := by
  rw [show k=n+(k-n) by omega,diagSine_add_order (by omega : 0< n)]
  exact neg_neg_of_pos (diagSine_pos (by omega) (by omega))

private abbrev factor_diagSine (n k : ℕ) :
    1-(halfPrincipal n)^(2*k)=(-2:ℂ)*I*halfPrincipal n^k*(diagSine n k:ℂ) := by
 aesop (add norm -1000 (by
  let x : ℝ := Real.pi*(k:ℝ)/(n:ℝ)
  rw [mul_comm 2 k,pow_mul,halfPrincipal_pow,exp_mul_I]
  change 1-((Complex.cos (x:ℂ))+Complex.sin (x:ℂ)*I)^2 =
    (-2:ℂ)*I*(Complex.cos (x:ℂ)+Complex.sin (x:ℂ)*I)*(Real.sin x:ℂ)
  rw [← ofReal_cos,← ofReal_sin]
  have h : (↑(Real.cos x):ℂ)^2+(↑(Real.sin x):ℂ)^2=1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq x
  linear_combination -h + (↑(Real.sin x):ℂ)^2 * Complex.I_sq))

private abbrev phase_ratio (n a b : ℕ) (hb : diagSine n b≠0) :
    (1-(halfPrincipal n)^(2*(a+b)))/(1-(halfPrincipal n)^(2*b)) =
      (halfPrincipal n)^a*((diagSine n (a+b)/diagSine n b:ℝ):ℂ) := by
 aesop (add norm -1000 (by
  have hz : halfPrincipal n≠0 := exp_ne_zero _
  have hbs : (diagSine n b:ℂ)≠0 := by exact_mod_cast hb
  rw [factor_diagSine,factor_diagSine,pow_add,ofReal_div]
  field_simp [hbs,pow_ne_zero _ hz,I_ne_zero] <;> ring))

private abbrev phase_product {n a b r : ℕ}
    (h : ∀ i< r, diagSine n (b*(i+1))≠0) :
    (∏ i ∈ range r, (1-((halfPrincipal n)^2)^ (b*(a+i+1)))/
      (1-((halfPrincipal n)^2)^(b*(i+1)))) =
    (halfPrincipal n)^(a*b*r) *
      ((∏ i ∈ range r, diagSine n (b*(a+i+1))/diagSine n (b*(i+1)) : ℝ):ℂ) := by
 aesop (add norm -1000 (by
  have he (i : ℕ) : b*(a+i+1)=a*b+b*(i+1) := by ring
  simp_rw [← pow_mul,he]
  have hprod := prod_congr (rfl : range r=range r) (fun i hi =>
    phase_ratio n (a*b) (b*(i+1)) (h i (mem_range.mp hi)))
  rw [hprod,prod_mul_distrib,prod_const,card_range,← pow_mul,ofReal_prod]))

private noncomputable def sineCoeff (n l j d : ℕ) : ℝ :=
  (∏ i ∈ range j, diagSine n (l-j+i+1)/diagSine n (i+1)) *
    (∏ i ∈ range d, |diagSine n (2*(l+i+1))|/diagSine n (2*(i+1)))

private abbrev sineCoeff_nonneg {m l j d : ℕ} (hj : j≤ l) (hl : l< 2*m+1) (hd : d≤ m) :
    0≤ sineCoeff (2*m+1) l j d := by
 aesop (add norm -1000 (by
  apply mul_nonneg
  · exact prod_nonneg fun i hi => div_nonneg
      (diagSine_pos (by omega) (by have := mem_range.mp hi; omega)).le
      (diagSine_pos (by omega) (by have := mem_range.mp hi; omega)).le
  · exact prod_nonneg fun i hi => div_nonneg (abs_nonneg _)
      (diagSine_pos (by omega) (by have := mem_range.mp hi; omega)).le))

private abbrev signed_even_product {m l d : ℕ} (hd : d≤ m) (hl : l+d< 2*m+1)
    (hr : m-l≤ d) :
    (∏ i ∈ range d, diagSine (2*m+1) (2*(l+i+1))/diagSine (2*m+1) (2*(i+1))) =
      (-1:ℝ)^(d-(m-l)) *
      (∏ i ∈ range d, |diagSine (2*m+1) (2*(l+i+1))|/diagSine (2*m+1) (2*(i+1))) := by
 aesop (add norm -1000 (by
  let r := m-l
  let f := fun i => diagSine (2*m+1) (2*(l+i+1))/diagSine (2*m+1) (2*(i+1))
  let F := fun i => |diagSine (2*m+1) (2*(l+i+1))|/diagSine (2*m+1) (2*(i+1))
  have h₁ : (∏ i ∈ range r, f i) = ∏ i ∈ range r, F i := by
    apply prod_congr rfl
    intro i hi
    have hb := mem_range.mp hi
    dsimp [r] at hb
    dsimp only [f,F]
    rw [abs_of_pos (diagSine_pos (by omega) (by omega))]
  have h₂ : (∏ i ∈ range (d-r), f (r+i)) = ∏ i ∈ range (d-r), (-1:ℝ)*F (r+i) := by
    apply prod_congr rfl
    intro i hi
    have hb := mem_range.mp hi
    dsimp [r] at hb
    dsimp [f,F,r]
    rw [abs_of_neg (diagSine_neg (by omega) (by omega)),neg_div,neg_one_mul,neg_neg]
  change (∏ i ∈ range d, f i) = (-1:ℝ)^(d-r)*(∏ i ∈ range d, F i)
  rw [← Nat.add_sub_of_le hr,prod_range_add f,prod_range_add F,h₁]
  rw [show r+(d-r)-r=d-r by omega,h₂,prod_mul_distrib,prod_const,card_range]
  ring))

private abbrev diagonal_coeff_phase {m l j d : ℕ} (hj : j≤ l)
    (hd : l+d< 2*m+1) (he : j+2*d=2*m+1) :
    let q := halfPrincipal (2*m+1)^2
    (-1:ℂ)^l*(numeratorCoeff q l j*complementCoeff q l d) =
      (((if l≤ m then (-1:ℝ)^(m+l) else 1)*sineCoeff (2*m+1) l j d : ℝ):ℂ) := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let h := halfPrincipal n
  have hd' : d≤ m := by omega
  have h₁ := phase_product (n := n) (a := l-j) (b := 1) (r := j) (fun i hi =>
    (diagSine_pos (by omega) (by dsimp [n]; omega : 1*(i+1)< n)).ne')
  have h₂ := phase_product (n := n) (a := l) (b := 2) (r := d) (fun i hi =>
    (diagSine_pos (by omega) (by dsimp [n]; omega : 2*(i+1)< n)).ne')
  simp only [one_mul,mul_one,show ∀ i : ℕ, l-j+i+1=l-j+(i+1) by omega] at h₁
  have h₂' : (∏ i ∈ range d, (1-((h^2)^2)^(l+i+1))/(1-((h^2)^2)^(i+1))) =
      h^(l*2*d) *
        ((∏ i ∈ range d, diagSine n (2*(l+i+1))/diagSine n (2*(i+1)) : ℝ):ℂ) := by
    simpa only [h,pow_mul] using h₂
  dsimp only
  change (-1:ℂ)^l*(numeratorCoeff (h^2) l j*complementCoeff (h^2) l d)=_
  unfold numeratorCoeff complementCoeff
  rw [h₂',show (∏ i ∈ range j, (1-(h^2)^(l-j+i+1))/(1-(h^2)^(i+1)))=h^((l-j)*j)*
    ((∏ i ∈ range j, diagSine n (l-j+i+1)/diagSine n (i+1) : ℝ):ℂ) by simpa [h,Nat.add_assoc] using h₁]
  rw [signed_even_product hd' hd (by omega),
    show (-h^2)^d=(-1:ℂ)^d*h^(2*d) by rw [pow_mul,← mul_pow]; ring]
  simp only [ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one,← pow_mul]
  have hc (j : ℕ) : 2*j.choose 2+j=j*j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [MockSixthTransform.choose_two_succ]
      nlinarith only [ih]
  have hje : 2*(j+j.choose 2)+(l-j)*j = j*(l+1) := by
    have hh := congrArg (· * j) (Nat.sub_add_cancel hj)
    nlinarith only [hc j, hh]
  have he₁ : 2*(j+j.choose 2)+(l-j)*j+2*d+l*2*d=n*(l+1) := by
    rw [hje,← show j+2*d=n from he]
    ring
  have hp : h^(2*(j+j.choose 2)) * h^((l-j)*j) * h^(2*d) * h^(l*2*d) = (-1:ℂ)^(l+1) := by
    rw [← pow_add,← pow_add,← pow_add,he₁,pow_mul]
    unfold h
    rw [halfPrincipal_order (by dsimp [n]; omega)]
  let E := l+j+d+(d-(m-l))+(l+1)
  have hE : Even (E+(m-l)) := by
    refine ⟨l+d+(j+1)/2, ?_⟩
    dsimp [E]
    omega
  have ht : (-1:ℂ)^E = ((if l≤ m then (-1:ℝ)^(m+l) else 1:ℝ):ℂ) := by
    have hb : (-1:ℂ)^(E+(m-l))=1 := hE.neg_one_pow
    rw [pow_add] at hb
    have hr : (-1:ℂ)^E=(-1:ℂ)^(m-l) := by
      apply (mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℂ)≠0)))
      rw [hb,←pow_add,show m-l+(m-l)=2*(m-l) by omega,pow_mul]
      norm_num
    rw [hr]
    split
    · rename_i hl
      rw [ofReal_pow,ofReal_neg,ofReal_one,show m+l=m-l+2*l by omega,pow_add,pow_mul]
      norm_num
    · rename_i hl
      rw [show m-l=0 by omega,pow_zero,ofReal_one]
  simp only [sineCoeff,ofReal_mul]
  calc
    _ = (h^(2*(j+j.choose 2))*h^((l-j)*j)*h^(2*d)*h^(l*2*d))*
        ((-1:ℂ)^l*(-1:ℂ)^j*(-1:ℂ)^d*(-1:ℂ)^(d-(m-l)))*
        ((∏ i ∈ range j, diagSine n (l-j+i+1)/diagSine n (i+1) : ℝ):ℂ)*
        ((∏ i ∈ range d, |diagSine n (2*(l+i+1))|/diagSine n (2*(i+1)) : ℝ):ℂ) := by ring
    _ = _ := by
      rw [hp,show (-1:ℂ)^(l+1)*((-1:ℂ)^l*(-1:ℂ)^j*(-1:ℂ)^d*(-1:ℂ)^(d-(m-l)))=
        (-1:ℂ)^(l+j+d+(d-(m-l))+(l+1)) by rw [mul_comm _ _]; simp only [← pow_add]]
      rw [show l+j+d+(d-(m-l))+(l+1)=E by rfl,ht]
      ring))

end MockSigma


namespace MockSigma

open Finset Complex

private def diagSign (m l : ℕ) : ℝ := if l≤ m then (-1:ℝ)^(m+l) else 1

private noncomputable def diagMass (m l : ℕ) : ℝ :=
  ∑ j ∈ range (2*m+1), if j≤ l ∧ j%2=1 ∧ l+(m-j/2)< 2*m+1 then
    sineCoeff (2*m+1) l j (m-j/2) else 0

private abbrev diagMass_nonneg {m l : ℕ} (hl : l< 2*m+1) : 0≤ diagMass m l := by
 aesop (add norm -1000 (by
  apply sum_nonneg
  intro j _
  split
  · rename_i h
    exact sineCoeff_nonneg h.1 hl (by omega)
  · exact le_rfl))

private abbrev diagMass_ge_weight {m l j : ℕ} (hl : l< 2*m+1)
    (hj : j≤ l) (ho : j%2=1) (hd : l+(m-j/2)< 2*m+1) :
    sineCoeff (2*m+1) l j (m-j/2)≤ diagMass m l := by
 aesop (add norm -1000 (by
  classical
  unfold diagMass
  have H := Finset.single_le_sum (f := fun j => if j≤ l ∧ j%2=1 ∧ l+(m-j/2)< 2*m+1 then
      sineCoeff (2*m+1) l j (m-j/2) else 0) (s := range (2*m+1)) (a := j)
    (fun j _ => by
      split
      · rename_i h
        exact sineCoeff_nonneg h.1 hl (by omega)
      · exact le_rfl)
    (mem_range.mpr (by omega))
  simpa [hj,ho,hd] using H))

private abbrev halfPrincipal_primitive {n : ℕ} (hn : 0< n) :
    IsPrimitiveRoot ((halfPrincipal n)^2) n := by
 aesop (add norm -1000 (by
  rw [halfPrincipal_pow]
  convert Complex.isPrimitiveRoot_exp n hn.ne' using 2 <;> push_cast <;> ring))

private abbrev diagonalSum_real {m l : ℕ} (hl : l< 2*m+1) :
    let n := 2*m+1
    let q := halfPrincipal n^2
    ((-1:ℂ)^l*(∑ b ∈ range n, diagonalTerm q (q^b) l)).re =
      (n:ℝ)/2*((-1:ℝ)^l+diagSign m l*diagMass m l) := by
 aesop (add norm -1000 (by
  dsimp only
  let n := 2*m+1
  let q := halfPrincipal n^2
  let w (j d : ℕ) := numeratorCoeff q l j*complementCoeff q l d
  change ((-1:ℂ)^l*∑ b ∈ range n, diagonalTerm q (q^b) l).re=_
  have hq : IsPrimitiveRoot q n := halfPrincipal_primitive (by unfold n; omega)
  have hs : (∑ b ∈ range n, diagonalTerm q (q^b) l) = (n:ℂ)/2 *
      (∑ j ∈ range (l+1), ∑ d ∈ range (n-l),
        if j+2*d=0 ∨ j+2*d=n then w j d else 0) := diagonalSum_expansion hq hl
  have hsel (j d : ℕ) :
      (if j+2*d=0 ∨ j+2*d=n then w j d else 0) =
        (if j=0 then (if d=0 then 1 else 0) else 0)+(if j+2*d=n then w j d else 0) := by
    by_cases h₀ : j=0
    · subst j
      by_cases hd : d=0
      · subst d
        simp [w,numeratorCoeff,complementCoeff,n]
      simp [hd,show ¬0+2*d=0 by omega]
    · simp [h₀,show ¬j+2*d=0 by omega]
  simp_rw [hsel,sum_add_distrib] at hs
  have hc : (∑ j ∈ range (l+1), ∑ d ∈ range (n-l), if j=0 then
      (if d=0 then (1:ℂ) else 0) else 0)=1 := by
    rw [sum_eq_single 0]
    · simp [show 0< n-l by omega]
    · intro j _ hj
      simp [hj]
    · simp
  rw [hc] at hs
  have hrow {j : ℕ} (hj : j≤ l) :
      (-1:ℂ)^l*(∑ d ∈ range (n-l), if j+2*d=n then w j d else 0) =
        ((diagSign m l*(if j%2=1 ∧ l+(m-j/2)< n then sineCoeff n l j (m-j/2) else 0):ℝ):ℂ) := by
    by_cases hsel : j%2=1 ∧ l+(m-j/2)< n
    · rw [if_pos hsel,sum_eq_single (m-j/2)]
      · rw [if_pos (by dsimp [n] at *; omega : j+2*(m-j/2)=n)]
        exact diagonal_coeff_phase hj hsel.2 (by dsimp [n] at *; omega)
      · intro d _ hd
        simp [show ¬j+2*d=n by dsimp [n] at *; omega]
      · intro hd
        exfalso
        exact hd (mem_range.mpr (by omega))
    · rw [if_neg hsel,mul_zero,ofReal_zero]
      have hz : (∑ d ∈ range (n-l), if j+2*d=n then w j d else 0)=0 := by
        apply sum_eq_zero
        intro d hd
        have := mem_range.mp hd
        have he : ¬j+2*d=n := by dsimp [n] at *; omega
        simp [he]
      rw [hz,mul_zero]
  have hrows : (-1:ℂ)^l*(∑ j ∈ range (l+1), ∑ d ∈ range (n-l),
      if j+2*d=n then w j d else 0) = (↑(diagSign m l*diagMass m l):ℂ) := by
    rw [mul_sum]
    have he : (∑ j ∈ range (l+1), if j%2=1 ∧ l+(m-j/2)< n then sineCoeff n l j (m-j/2) else 0) =
        diagMass m l := by
      unfold diagMass
      let f (j : ℕ) := if j≤ l ∧ j%2=1 ∧ l+(m-j/2)< n then sineCoeff n l j (m-j/2) else 0
      change _=∑ j ∈ range n, f j
      calc
        _ = ∑ j ∈ range (l+1), f j := by
          refine sum_congr rfl fun j hj => ?_
          simp [f,show j≤ l by have := mem_range.mp hj; omega]
        _ = _ := by
          apply sum_subset (range_mono (by omega))
          intro j _ hj
          simp [f,show ¬j≤ l by simpa [mem_range, Nat.lt_succ_iff] using hj]
    calc
      _ = ∑ j ∈ range (l+1), ((diagSign m l*(if j%2=1 ∧ l+(m-j/2)< n then
          sineCoeff n l j (m-j/2) else 0):ℝ):ℂ) :=
        sum_congr rfl fun j hj => hrow (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ = _ := by rw [← ofReal_sum,← mul_sum,he]
  rw [hs]
  have hscale (x : ℂ) : (-1:ℂ)^l*((n:ℂ)/2*(1+x))=(n:ℂ)/2*((-1:ℂ)^l+(-1:ℂ)^l*x) := by ring
  rw [hscale,hrows]
  have hex : ((↑((-1:ℝ)^l)):ℂ)=(-1:ℂ)^l := by push_cast; rfl
  rw [← hex,← ofReal_add,← ofReal_natCast,← ofReal_ofNat,← ofReal_div,← ofReal_mul,ofReal_re]))

private abbrev product_window_succ {R : Type*} [CommMonoid R] (f : ℕ → R) (a j : ℕ) :
    (∏ i ∈ range j, f (a+1+i))*f a = (∏ i ∈ range j, f (a+i))*f (a+j) := by
 aesop (add norm -1000 (by
  have h := (prod_range_succ' (fun i => f (a+i)) j).symm.trans
    (prod_range_succ (fun i => f (a+i)) j)
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h))

private abbrev sineCoeff_early_step {m l j d : ℕ} (hl : l< m) (hj : j≤ l)
    (he : j+2*d=2*m+1) :
    sineCoeff (2*m+1) l j d ≤ sineCoeff (2*m+1) (l+1) j d := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  have hd : d≤ m := by omega
  have hA := product_window_succ (diagSine n) (l-j+1) j
  have hB := product_window_succ (fun i => |diagSine n (2*i)|) (l+1) d
  have h₁ : (l+1)-j=l-j+1 := by omega
  have h₂ : l-j+1+j=l+1 := by omega
  have h₃ : l+1+d=l+d+1 := by omega
  have hcross :
      sineCoeff n (l+1) j d*(diagSine n (l-j+1)*|diagSine n (2*(l+1))|) =
      sineCoeff n l j d*(diagSine n (l+1)*|diagSine n (2*(l+d+1))|) := by
    unfold sineCoeff
    simp_rw [prod_div_distrib]
    rw [h₁]
    rw [h₂] at hA
    rw [h₃] at hB
    have hL (P Q R S a b : ℝ) : P/Q*(R/S)*(a*b)=(P*a)/Q*((R*b)/S) := by ring
    rw [hL,hL]
    congr 1
    · congr 1
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hA
    · congr 1
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hB
  have htrig :
      diagSine n (l-j+1)*|diagSine n (2*(l+1))| ≤
      diagSine n (l+1)*|diagSine n (2*(l+d+1))| := by
    let x : ℝ := Real.pi*((l:ℝ)+1)/n
    let y : ℝ := Real.pi*(j:ℝ)/n
    have h₀ : diagSine n (l-j+1)=Real.sin (x-y) := by
      unfold diagSine x y
      congr 1
      push_cast [Nat.cast_sub hj]
      ring
    have hX : diagSine n (l+1)=Real.sin x := by simp [diagSine,x]
    have h2X : |diagSine n (2*(l+1))|=Real.sin (2*x) := by
      rw [abs_of_pos (diagSine_pos (by omega) (by dsimp [n]; omega))]
      unfold diagSine x
      congr 1
      push_cast
      ring
    have h2Y : |diagSine n (2*(l+d+1))|=Real.sin (2*x-y) := by
      have hh : 2*(l+d+1)=n+(2*(l+1)-j) := by dsimp [n]; omega
      rw [hh,diagSine_add_order (by dsimp [n]; omega),abs_neg,abs_of_pos (diagSine_pos (by omega)
        (by dsimp [n]; omega))]
      unfold diagSine x y
      congr 1
      push_cast [Nat.cast_sub (show j≤ 2*(l+1) by omega)]
      ring
    rw [h₀,hX,h2X,h2Y,Real.sin_two_mul]
    have ht : Real.sin (2*x-y)=2*Real.cos x*Real.sin (x-y)+Real.sin y := by
      have hs := Real.sin_sub x (x-y)
      rw [show x-(x-y)=y by ring] at hs
      rw [show 2*x-y=x+(x-y) by ring,Real.sin_add]
      linear_combination -hs
    rw [ht]
    have hsX : 0≤ Real.sin x := by rw [← hX]; exact (diagSine_pos (by omega) (by dsimp [n]; omega)).le
    have hsY : 0≤ Real.sin y := by
      have H : Real.sin y=diagSine n j := rfl
      rw [H]
      by_cases hh : j=0
      · simp [hh,diagSine]
      · exact (diagSine_pos (by omega) (by dsimp [n]; omega)).le
    nlinarith only [mul_nonneg hsX hsY]
  have hpos : 0< diagSine n (l-j+1)*|diagSine n (2*(l+1))| := by
    rw [abs_of_pos (diagSine_pos (by omega) (by dsimp [n]; omega))]
    exact mul_pos (diagSine_pos (by omega) (by dsimp [n]; omega))
      (diagSine_pos (by omega) (by dsimp [n]; omega))
  apply (le_of_mul_le_mul_right · hpos)
  rw [hcross]
  exact mul_le_mul_of_nonneg_left htrig (sineCoeff_nonneg hj (by omega) hd)))

private abbrev diagMass_early_step {m l : ℕ} (hl : l< m) : diagMass m l≤ diagMass m (l+1) := by
 aesop (add norm -1000 (by
  unfold diagMass
  apply sum_le_sum
  intro j hj
  by_cases he : j≤ l ∧ j%2=1 ∧ l+(m-j/2)< 2*m+1
  · rw [if_pos he,if_pos (by omega : j≤ l+1 ∧ j%2=1 ∧ l+1+(m-j/2)< 2*m+1)]
    exact sineCoeff_early_step hl he.1 (by omega)
  · rw [if_neg he]
    split
    · rename_i h
      exact sineCoeff_nonneg h.1 (by omega) (by omega)
    · exact le_rfl))

private abbrev alternating_sum_nonneg (f : ℕ → ℝ) (a : ℕ)
    (hf : ∀ j≤ a, 0≤ f j) (hm : ∀ j< a, f j≤ f (j+1)) :
    0≤∑ j ∈ range (a+1), (-1:ℝ)^(a+j)*f j := by
 aesop (add norm -1000 (by
  induction a using Nat.twoStepInduction with
  | zero => simpa using hf 0 le_rfl
  | one =>
    simpa [sum_range_succ] using sub_nonneg.mpr (hm 0 (by decide))
  | more a ih _ =>
    rw [sum_range_succ,sum_range_succ]
    have hh : (∑ j ∈ range (a+1), (-1:ℝ)^(a+2+j)*f j) =
        ∑ j ∈ range (a+1), (-1:ℝ)^(a+j)*f j := by
      refine sum_congr rfl fun j _ => ?_
      rw [show a+2+j=(a+j)+2 by omega,pow_add]
      norm_num
    rw [hh,show a+2+(a+1)=2*(a+1)+1 by omega,show a+2+(a+2)=2*(a+2) by omega,
      pow_add,pow_mul,pow_mul]
    norm_num
    have ha := ih (fun j hj => hf j (by omega)) (fun j hj => hm j (by omega))
    have hc := hm (a+1) (by omega)
    linarith))

end MockSigma


namespace MockSigma

open Finset Real Set

private abbrev cosDouble_lower {v : ℝ} (hv : 0≤ v) (r : ℕ)
    (hr : 2^r*v≤ π/2) :
    1-(2^r*v)^2/2 ≤ cosDouble (1-v^2/2) r ∧
      cosDouble (1-v^2/2) r ≤ cos (2^r*v) := by
 aesop (add norm -1000 (by
  induction r with
  | zero => simpa [cosDouble] using Real.one_sub_sq_div_two_le_cos (x := v)
  | succ r ih =>
    have hp : 0≤(2:ℝ)^r*v := by positivity
    have hr' : (2:ℝ)^r*v≤ π/4 := by rw [pow_succ] at hr; linarith
    have h₀ := (ih (by linarith [pi_pos])).1
    have h₁ := (ih (by linarith [pi_pos])).2
    have hs : 0≤ 1-((2:ℝ)^r*v)^2/2 := by
      have hb : (2:ℝ)^r*v≤ 1 := by linarith [pi_lt_d4]
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hb)]
    have hsq₀ : (1-((2:ℝ)^r*v)^2/2)^2≤(cosDouble (1-v^2/2) r)^2 := by gcongr
    have hsq₁ : (cosDouble (1-v^2/2) r)^2≤(cos ((2:ℝ)^r*v))^2 := by
      have : 0≤ cosDouble (1-v^2/2) r := hs.trans h₀
      gcongr
    rw [cosDouble,show (2:ℝ)^(r+1)*v=2*((2:ℝ)^r*v) by rw [pow_succ]; ring,Real.cos_two_mul]
    constructor
    · nlinarith only [hsq₀,sq_nonneg (((2:ℝ)^r*v)^2)]
    · linarith only [hsq₁]))

private abbrev cosDouble_upper {v : ℝ} (hv : 0≤ v) (hv' : v≤ 1) (r : ℕ)
    (hr : 2^r*v≤ π/2) : cos (2^r*v)≤ cosDouble (1-v^2/2+(5/96)*v^4) r := by
 aesop (add norm -1000 (by
  induction r with
  | zero =>
    have h := (abs_le.mp (Real.cos_bound (x := v) (by rwa [abs_of_nonneg hv]))).2
    rw [abs_of_nonneg hv] at h
    simpa [cosDouble] using (show cos v≤ 1-v^2/2+(5/96)*v^4 by linarith)
  | succ r ih =>
    have hp : 0≤(2:ℝ)^r*v := by positivity
    have hr' : (2:ℝ)^r*v≤ π/4 := by rw [pow_succ] at hr; linarith
    have h₀ := ih (by linarith [pi_pos])
    have hcos : 0≤ cos ((2:ℝ)^r*v) := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩).le
    have hs : cos ((2:ℝ)^r*v)^2≤(cosDouble (1-v^2/2+(5/96)*v^4) r)^2 := by gcongr
    rw [cosDouble,show (2:ℝ)^(r+1)*v=2*((2:ℝ)^r*v) by rw [pow_succ]; ring,Real.cos_two_mul]
    linarith only [hs]))

private abbrev sin_as_cos (x : ℝ) : sin (π*x)=cos (π*|x-1/2|) := by
 aesop (add norm -1000 (by
  rw [← abs_of_nonneg pi_pos.le,← abs_mul,Real.cos_abs,abs_of_nonneg pi_pos.le,
    show π*(x-1/2)=π*x-π/2 by ring,Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring))

private abbrev lowerSine_sound {x : ℝ} (hx : x∈Set.Icc 0 1) : lowerSine x≤ sin (π*x) := by
 aesop (add norm -1000 (by
  let v : ℝ := (31416/10000)*|x-1/2|/32
  have hv : 0≤ v := by unfold v; positivity
  have ha : |x-1/2|≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hv' : (2:ℝ)^5*v ≤ (31416/10000)/2 := by
    norm_num [v]
    linarith only [ha]
  have hw : π*|x-1/2|≤(2:ℝ)^5*v := by
    dsimp [v]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_right pi_lt_d4.le (abs_nonneg (x-1/2))]
  have h : lowerSine x≤ cos ((2:ℝ)^5*v) := by
    have hp : (2:ℝ)^4*v≤ π/2 := by norm_num at hv' ⊢; linarith [pi_gt_three]
    obtain ⟨hlo,hhi⟩ := cosDouble_lower hv 4 hp
    have hnn : 0≤ cosDouble (1-v^2/2) 4 := by
      apply le_trans _ hlo
      have hb : (2:ℝ)^4*v≤ 1 := by norm_num at hv' ⊢; linarith
      nlinarith [mul_nonneg (show 0≤(2:ℝ)^4*v by positivity) (sub_nonneg.mpr hb)]
    have hs : (cosDouble (1-v^2/2) 4)^2≤ cos ((2:ℝ)^4*v)^2 := by gcongr
    change cosDouble (1-v^2/2) 5≤ _
    rw [cosDouble,show ((2:ℝ)^5)*v=2*((2:ℝ)^4*v) by ring,Real.cos_two_mul]
    linarith only [hs]
  rw [sin_as_cos]
  exact h.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_gt_three]) hw)))

private abbrev upperSine_sound {x : ℝ} (hx : x∈Set.Icc 0 1) : sin (π*x)≤ upperSine x := by
 aesop (add norm -1000 (by
  let v : ℝ := (31415/10000)*|x-1/2|/32
  have hv : 0≤ v := by unfold v; positivity
  have ha : |x-1/2|≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hw : (2:ℝ)^5*v≤ π*|x-1/2| := by
    dsimp [v]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_right pi_gt_d4.le (abs_nonneg (x-1/2))]
  have hp : π*|x-1/2|≤ π/2 := by nlinarith only [mul_le_mul_of_nonneg_left ha pi_pos.le]
  have hv' : v≤ 1 := by norm_num at hw; linarith [pi_lt_d4]
  rw [sin_as_cos]
  exact (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hw).trans
    (cosDouble_upper hv hv' 5 (hw.trans hp))))

private abbrev cast_cosDouble (v : ℚ) (r : ℕ) :
    ((cosDouble v r:ℚ):ℝ)=cosDouble (v:ℝ) r := by
 aesop (add norm -1000 (by
  induction r with
  | zero => rfl
  | succ r ih => simp [cosDouble,ih]))

private abbrev cast_lowerSine (x : ℚ) : ((lowerSine x:ℚ):ℝ)=lowerSine (x:ℝ) := by
 aesop (add norm -1000 (by
  unfold lowerSine
  rw [cast_cosDouble]
  push_cast
  rfl))

private abbrev cast_upperSine (x : ℚ) : ((upperSine x:ℚ):ℝ)=upperSine (x:ℝ) := by
 aesop (add norm -1000 (by
  unfold upperSine
  rw [cast_cosDouble]
  push_cast
  rfl))

end MockSigma


namespace MockSigma

open Finset Real Set

private abbrev sinπ_pos {x : ℝ} (hx : x∈Set.Ioo 0 1) : 0< sin (π*x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (by
    have h := mul_lt_mul_of_pos_left hx.2 pi_pos
    rwa [mul_one] at h)

private abbrev sinπ_nonneg {x : ℝ} (hx : x∈Set.Icc 0 1) : 0≤ sin (π*x) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1) (by
    have h := mul_le_mul_of_nonneg_left hx.2 pi_pos.le
    rwa [mul_one] at h)

private abbrev sine_ratio_decreasing {x y δ : ℝ} (hx : x∈Set.Ioo 0 1)
    (hy : y∈Set.Ioo 0 1) (hxy : x≤ y) (hδ : δ∈Set.Icc 0 1) :
    sin (π*(y+δ))/sin (π*y) ≤ sin (π*(x+δ))/sin (π*x) := by
 aesop (add norm -1000 (by
  apply (div_le_div_iff₀ (sinπ_pos hy) (sinπ_pos hx)).mpr
  have hdiff : sin (π*(x+δ))*sin (π*y)-sin (π*(y+δ))*sin (π*x)=
      sin (π*δ)*sin (π*(y-x)) := by
    rw [mul_add,mul_add,mul_sub,Real.sin_add,Real.sin_add,Real.sin_sub]
    ring
  have h := mul_nonneg (sinπ_nonneg hδ) (sinπ_nonneg (x := y-x) ⟨by linarith,by linarith [hx.1,hy.2]⟩)
  linarith only [hdiff,h]))

private abbrev sin_between_endpoints {a b z : ℝ} (ha : a∈Set.Icc 0 1) (hb : b∈Set.Icc 0 1)
    (hz : z∈Set.Icc a b) (c : ℝ) (h₁ : c≤ sin (π*a)) (h₂ : c≤ sin (π*b)) :
    c≤ sin (π*z) := by
 aesop (add norm -1000 (by
  rw [sin_as_cos] at h₁ h₂ ⊢
  have hab (x : ℝ) (hx : x∈Set.Icc 0 1) : π*|x-1/2|≤ π := by
    apply (mul_le_mul_of_nonneg_left _ pi_pos.le).trans_eq (mul_one π)
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  by_cases h : z≤ 1/2
  · have hp : |z-1/2|≤|a-1/2| := by
      rw [abs_of_nonpos (by linarith : z-1/2≤ 0),abs_of_nonpos (by linarith [hz.1] : a-1/2≤ 0)]
      linarith [hz.1]
    exact h₁.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (hab a ha)
      (mul_le_mul_of_nonneg_left hp pi_pos.le))
  · have hp : |z-1/2|≤|b-1/2| := by
      rw [abs_of_nonneg (by linarith : 0≤ z-1/2),abs_of_nonneg (by linarith [hz.2] : 0≤ b-1/2)]
      linarith [hz.2]
    exact h₂.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (hab b hb)
      (mul_le_mul_of_nonneg_left hp pi_pos.le))))

private abbrev cell_ratio_lower {x a b c : ℚ} (h : SineCellValid x a b c)
    (hx : (x:ℝ)∈Set.Ioo 0 1) (hz₁ : ((x+a:ℚ):ℝ)∈Set.Icc 0 1) (hz₂ : ((x+b:ℚ):ℝ)∈Set.Icc 0 1)
    {δ y : ℝ} (hy : y∈Set.Ioo 0 1) (hyx : y≤(x:ℝ)) (hδ : δ∈Set.Icc (a:ℝ) (b:ℝ))
    (hδ' : δ∈Set.Icc 0 1) : (c:ℝ)≤ sin (π*(y+δ))/sin (π*y) := by
 aesop (add norm -1000 (by
  have hcp : 0<(c:ℝ) := by exact_mod_cast h.1
  have hA : (c:ℝ)*upperSine (x:ℝ)≤ lowerSine ((x:ℝ)+(a:ℝ)) := by
    rw [← cast_upperSine,← Rat.cast_add,← cast_lowerSine,← Rat.cast_mul]
    exact_mod_cast h.2.1
  have hB : (c:ℝ)*upperSine (x:ℝ)≤ lowerSine ((x:ℝ)+(b:ℝ)) := by
    rw [← cast_upperSine,← Rat.cast_add,← cast_lowerSine,← Rat.cast_mul]
    exact_mod_cast h.2.2
  push_cast at hz₁ hz₂
  have hC := mul_le_mul_of_nonneg_left (upperSine_sound ⟨hx.1.le,hx.2.le⟩) hcp.le
  refine (le_div_iff₀ (sinπ_pos hx)).mpr ?_ |>.trans (sine_ratio_decreasing hy hx hyx hδ')
  apply sin_between_endpoints hz₁ hz₂ ⟨by linarith [hδ.1],by linarith [hδ.2]⟩
  · exact hC.trans (hA.trans (lowerSine_sound hz₁))
  · exact hC.trans (hB.trans (lowerSine_sound hz₂))))

private abbrev firstCell_sine_bound {i : ℕ} (hi : i< 38) {δ y : ℝ}
    (hy : y∈Set.Ioo 0 1) (hxy : y≤((i:ℝ)+1)/100) (hδ : δ∈Set.Icc (228/1000) (232/1000)) :
    (firstCell i:ℝ)≤ sin (π*(y+δ))/sin (π*y) := by
 aesop (add norm -1000 (by
  have hi' : (i:ℝ)< 38 := by exact_mod_cast hi
  refine cell_ratio_lower (first_cells_checked ⟨i,hi⟩) ?_ ?_ ?_ hy ?_ ?_ ?_
  · push_cast
    exact ⟨by positivity,by linarith⟩
  · push_cast
    exact ⟨by positivity,by linarith⟩
  · push_cast
    exact ⟨by positivity,by linarith⟩
  · push_cast
    exact hxy
  · push_cast
    exact hδ
  · exact ⟨by linarith [hδ.1],by linarith [hδ.2]⟩))

private abbrev secondCell_sine_bound {i : ℕ} (hi : i< 31) {δ y : ℝ}
    (hy : y∈Set.Ioo 0 1) (hxy : y≤ 2*((i:ℝ)+1)/100) (hδ : δ∈Set.Icc (218/1000) (222/1000)) :
    (secondCell i:ℝ)≤ sin (π*(y+δ))/sin (π*y) := by
 aesop (add norm -1000 (by
  have hi' : (i:ℝ)< 31 := by exact_mod_cast hi
  refine cell_ratio_lower (second_cells_checked ⟨i,hi⟩) ?_ ?_ ?_ hy ?_ ?_ ?_
  · push_cast
    exact ⟨by positivity,by linarith⟩
  · push_cast
    exact ⟨by positivity,by linarith⟩
  · push_cast
    exact ⟨by positivity,by linarith⟩
  · push_cast
    exact hxy
  · push_cast
    exact hδ
  · exact ⟨by linarith [hδ.1],by linarith [hδ.2]⟩))

end MockSigma


namespace MockSigma

open Finset Real Set

private abbrev paired_cell_product_bound (c g : ℕ → ℝ) (n count : ℕ)
    (hc : ∀ b< count, 0< c b)
    (hg : ∀ (b : ℕ), b < count → ∀ (i : ℕ), b * n / 100 ≤ i →
      i < (b + 1) * n / 100 → c b ≤ g i) :
    (∏ b ∈ range count, c b)^(n/100)*(∏ b ∈ range count, min 1 (c b)) ≤
      ∏ i ∈ range (count*n/100), g i := by
 aesop (add norm -1000 (by
  induction count with
  | zero => simp
  | succ b ih =>
    let a := b*n/100
    let d := (b+1)*n/100-a
    have h₁ : a≤(b+1)*n/100 := by unfold a; rw [Nat.add_mul]; omega
    have h₂ : a+d=(b+1)*n/100 := Nat.add_sub_of_le h₁
    have h₃ : d=n/100 ∨ d=n/100+1 := by unfold d a; rw [Nat.add_mul,one_mul]; omega
    have hp := hc b (by omega)
    have hb : (c b)^(n/100)*min 1 (c b) ≤ ∏ i ∈ range d, g (a+i) := by
      calc
        _ ≤ (c b)^d := by
          rcases h₃ with h|h
          · rw [h]
            exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
          · rw [h,pow_succ]
            exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ∏ i ∈ range d, c b := by simp
        _ ≤ _ := by
          refine prod_le_prod (fun _ _ => hp.le) ?_
          intro i hi
          exact hg b (by omega) (a+i) (by omega) (by have := mem_range.mp hi; omega)
    have hr := ih (fun k hk => hc k (by omega)) (fun k hk => hg k (by omega))
    rw [prod_range_succ,prod_range_succ,mul_pow,← h₂,prod_range_add]
    calc
      _ = ((∏ k ∈ range b, c k)^(n/100)*(∏ k ∈ range b, min 1 (c k)))*
          ((c b)^(n/100)*min 1 (c b)) := by ring
      _ ≤ _ := mul_le_mul hr hb (by
        apply mul_nonneg (by positivity)
        exact le_min (by norm_num) hp.le) (hr.trans' (by
        apply mul_nonneg
        · exact pow_nonneg (prod_nonneg fun k hk => (hc k (by have := mem_range.mp hk; omega)).le) _
        · exact prod_nonneg fun k hk => le_min (by norm_num) (hc k (by have := mem_range.mp hk; omega)).le))))

private abbrev cell_grid_le {n b i : ℕ} (hn : 0< n) (hi : i<(b+1)*n/100) :
    ((i:ℝ)+1)/n≤((b:ℝ)+1)/100 := by
 aesop (add norm -1000 (by
  have h : 100*(i+1)≤(b+1)*n := by omega
  have h' : (100:ℝ)*((i:ℝ)+1)≤((b:ℝ)+1)*n := by exact_mod_cast h
  apply (div_le_iff₀ (by exact_mod_cast hn)).mpr
  linarith only [h']))

private abbrev product_prefix_lower {f : ℕ → ℝ} {a j : ℕ} (ha : a≤ j)
    (h : ∀ i< j, 1≤ f i) :
    (∏ i ∈ range a, f i)≤∏ i ∈ range j, f i := by
 aesop (add norm -1000 (by
  have hN : 0≤∏ i ∈ range a, f i :=
    prod_nonneg fun i hi => zero_le_one.trans (h i ((mem_range.mp hi).trans_le ha))
  rw [← Nat.add_sub_of_le ha,prod_range_add]
  apply le_mul_of_one_le_right hN
  simpa using (prod_le_prod (fun _ _ => zero_le_one) (fun i hi => h (a+i)
    (by have := mem_range.mp hi; omega)) :
      (∏ i ∈ range (j-a), (1:ℝ))≤∏ i ∈ range (j-a), f (a+i))))

private abbrev sine_ratio_one {x δ : ℝ} (hx : x∈Set.Ioo 0 1)
    (hδ : 0≤ δ) (h : 2*x+δ≤ 1) :
    1≤ sin (π*(x+δ))/sin (π*x) := by
 aesop (add norm -1000 (by
  apply (le_div_iff₀ (sinπ_pos hx)).mpr
  rw [one_mul,sin_as_cos x,sin_as_cos (x+δ)]
  have hy : |x+δ-1/2|≤|x-1/2| := by
    rw [abs_of_nonpos (show x-1/2≤ 0 by linarith)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_
    (mul_le_mul_of_nonneg_left hy pi_pos.le)
  have he : |x-1/2|≤ 1 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  simpa using mul_le_mul_of_nonneg_left he pi_pos.le))

private abbrev sine_between_extra {x : ℝ} (hx : x∈Set.Icc (218/1000) (85/100)) :
    2/5≤ sin (π*x) := by
 aesop (add norm -1000 (by
  apply sin_between_endpoints (by norm_num) (by norm_num) hx
  · exact (by norm_num [lowerSine,cosDouble] : (2:ℝ)/5≤ lowerSine (218/1000)).trans
      (lowerSine_sound (by norm_num))
  · exact (by norm_num [lowerSine,cosDouble] : (2:ℝ)/5≤ lowerSine (85/100)).trans
      (lowerSine_sound (by norm_num))))

private abbrev sineCoeff_exponential {m : ℕ} (hn : 1201≤ 2*m+1) :
    let n := 2*m+1
    let l := 61*n/100
    let k := 19*n/100
    (2:ℝ)^(53*(n/100)-8)≤ sineCoeff n l (2*k+1) (m-k) := by
 aesop (add norm -1000 (by
  dsimp only
  let n := 2*m+1
  let l := 61*n/100
  let k := 19*n/100
  let j := 2*k+1
  let d := m-k
  let u := n/100
  have hn₀ : 0< n := by dsimp [n]; omega
  have hnR : (0:ℝ)< n := by exact_mod_cast hn₀
  have hj : j≤ l := by dsimp [j,k,l,n]; omega
  have hd : l+d< n := by dsimp [l,d,k,n]; omega
  have hden : 2*d< n := by dsimp [d,n]; omega
  have hjl : l+j≤ n := by dsimp [l,j,k,n]; omega
  have hl : m< l := by dsimp [l,n]; omega
  have hu : 12≤ u := by dsimp [u,n]; omega
  have hj₁ : 38*n/100≤ j := by dsimp [j,k]; omega
  have hd₁ : 31*n/100≤ d := by dsimp [d,k,n]; omega
  have hd₂ : d≤ 31*n/100+1 := by dsimp [d,k,n]; omega
  have ha : ((l-j:ℕ):ℝ)/n∈Set.Icc (228/1000) (232/1000) := by
    constructor
    · apply (le_div_iff₀ hnR).mpr
      have H : 228*n≤ 1000*(l-j) := by dsimp [l,j,k,n]; omega
      have H' : (228:ℝ)*n≤ 1000*((l-j:ℕ):ℝ) := by exact_mod_cast H
      linarith only [H']
    · apply (div_le_iff₀ hnR).mpr
      have H : 1000*(l-j)≤ 232*n := by dsimp [l,j,k,n]; omega
      have H' : (1000:ℝ)*((l-j:ℕ):ℝ)≤ 232*(n:ℝ) := by exact_mod_cast H
      linarith only [H']
  have hb : ((2*l-n:ℕ):ℝ)/n∈Set.Icc (218/1000) (222/1000) := by
    constructor
    · apply (le_div_iff₀ hnR).mpr
      have H : 218*n≤ 1000*(2*l-n) := by dsimp [l,n]; omega
      have H' : (218:ℝ)*n≤ 1000*((2*l-n:ℕ):ℝ) := by exact_mod_cast H
      linarith only [H']
    · apply (div_le_iff₀ hnR).mpr
      have H : 1000*(2*l-n)≤ 222*n := by dsimp [l,n]; omega
      have H' : (1000:ℝ)*((2*l-n:ℕ):ℝ)≤ 222*(n:ℝ) := by exact_mod_cast H
      linarith only [H']
  let f (i : ℕ) := diagSine n (l-j+i+1)/diagSine n (i+1)
  let g (i : ℕ) := |diagSine n (2*(l+i+1))|/diagSine n (2*(i+1))
  have hf_at (i : ℕ) :
      f i=sin (π*(((i:ℝ)+1)/n+((l-j:ℕ):ℝ)/n))/sin (π*(((i:ℝ)+1)/n)) := by
    unfold f diagSine
    push_cast
    congr 1 <;> congr 1 <;> ring
  have hg_at (i : ℕ) (hi : i< d) :
      g i=sin (π*(2*((i:ℝ)+1)/n+((2*l-n:ℕ):ℝ)/n))/sin (π*(2*((i:ℝ)+1)/n)) := by
    have H : 2*(l+i+1)=n+(2*l-n+2*(i+1)) := by dsimp [n] at *; omega
    unfold g
    rw [H,diagSine_add_order hn₀,abs_neg,abs_of_pos (diagSine_pos (by omega) (by omega))]
    unfold diagSine
    push_cast
    congr 1 <;> congr 1 <;> ring
  have hf_range {i : ℕ} (hi : i< j) : ((i:ℝ)+1)/n∈Set.Ioo 0 1 := by
    refine ⟨by positivity,(div_lt_iff₀ hnR).mpr ?_⟩
    have H : i+1< n := by omega
    simpa only [one_mul] using (show ((i:ℝ)+1)<(n:ℝ) by exact_mod_cast H)
  have hg_range {i : ℕ} (hi : i< d) : 2*((i:ℝ)+1)/n∈Set.Ioo 0 1 := by
    refine ⟨by positivity,(div_lt_iff₀ hnR).mpr ?_⟩
    have H : 2*(i+1)< n := by omega
    simpa only [one_mul] using (show (2:ℝ)*((i:ℝ)+1)<(n:ℝ) by exact_mod_cast H)
  have hf_one {i : ℕ} (hi : i< j) : 1≤ f i := by
    rw [hf_at]
    apply sine_ratio_one (hf_range hi) (by positivity)
    have H : 2*(i+1)+(l-j)≤ n := by omega
    have H' : (2:ℝ)*((i:ℝ)+1)+((l-j:ℕ):ℝ)≤ n := by exact_mod_cast H
    rw [← mul_div_assoc,← add_div]
    exact (div_le_iff₀ hnR).mpr (by linarith only [H'])
  have hg_extra {i : ℕ} (hi : i< d) : 2/5≤ g i := by
    rw [hg_at i hi]
    apply (le_div_iff₀ (sinπ_pos (hg_range hi))).mpr
    refine (mul_le_of_le_one_right (by norm_num) (sin_le_one _)).trans (sine_between_extra ?_)
    have H : 100*(2*(i+1)+(2*l-n))≤ 85*n := by dsimp [d,k,l,n] at *; omega
    have H' : (100:ℝ)*(2*((i:ℝ)+1)+((2*l-n:ℕ):ℝ))≤ 85*(n:ℝ) := by exact_mod_cast H
    constructor
    · linarith only [hb.1, (hg_range hi).1]
    · rw [← add_div,div_le_iff₀ hnR]
      linarith only [H']
  let a (i : ℕ) := (firstCell i:ℝ)
  let b (i : ℕ) := (secondCell i:ℝ)
  have ha₀ (i : ℕ) (hi : i< 38) : 0< a i := by
    change (0:ℝ)<(firstCell i:ℝ)
    exact_mod_cast (first_cells_checked ⟨i,hi⟩).1
  have hb₀ (i : ℕ) (hi : i< 31) : 0< b i := by
    change (0:ℝ)<(secondCell i:ℝ)
    exact_mod_cast (second_cells_checked ⟨i,hi⟩).1
  have hFa := paired_cell_product_bound a f n 38 ha₀ (fun c hc i _ hi => by
    have hci : i< j := by
      have H := Nat.div_le_div_right (c := 100) (Nat.mul_le_mul_right n (show c+1≤ 38 by omega))
      omega
    rw [hf_at]
    exact firstCell_sine_bound hc (hf_range hci) (cell_grid_le hn₀ hi) ha)
  have hGb := paired_cell_product_bound b g n 31 hb₀ (fun c hc i _ hi => by
    have hci : i< d := by
      have H := Nat.div_le_div_right (c := 100) (Nat.mul_le_mul_right n (show c+1≤ 31 by omega))
      omega
    rw [hg_at i hci]
    have he := mul_le_mul_of_nonneg_left (cell_grid_le hn₀ hi) (show (0:ℝ)≤ 2 by norm_num)
    exact secondCell_sine_bound hc (hg_range hci) (by simpa only [mul_div_assoc] using he) hb)
  have hfa : (∏ i ∈ range 38, a i)^u*(∏ i ∈ range 38, min 1 (a i))≤∏ i ∈ range j, f i := by
    refine hFa.trans ?_
    exact product_prefix_lower hj₁ (fun i hi => hf_one hi)
  have hgb : (∏ i ∈ range 31, b i)^u*(∏ i ∈ range 31, min 1 (b i))*(2/5)≤∏ i ∈ range d, g i := by
    refine (mul_le_mul_of_nonneg_right hGb (by norm_num)).trans ?_
    have hnn : 0≤∏ i ∈ range (31*n/100), g i :=
      prod_nonneg fun i hi => (by norm_num : (0:ℝ)≤ 2/5).trans (hg_extra (by have := mem_range.mp hi; omega))
    obtain h|h : d=31*n/100 ∨ d=31*n/100+1 := by omega
    · rw [h]
      exact mul_le_of_le_one_right hnn (by norm_num)
    · rw [h,prod_range_succ]
      exact mul_le_mul_of_nonneg_left (hg_extra (by omega)) hnn
  have htable₁ : (2:ℝ)^53≤(∏ i ∈ range 38, a i)*(∏ i ∈ range 31, b i) := by
    have he := Rat.cast_le (K := ℝ).mpr cell_products_checked.1
    push_cast at he
    exact he
  have htable₂ : ((2:ℝ)⁻¹)^6≤
      (∏ i ∈ range 38, min 1 (a i))*(∏ i ∈ range 31, min 1 (b i)) := by
    have he := Rat.cast_le (K := ℝ).mpr cell_products_checked.2
    push_cast at he
    exact he
  have hnn₁ : 0≤(∏ i ∈ range 31, b i)^u*(∏ i ∈ range 31, min 1 (b i))*(2/5) := by
    apply mul_nonneg _ (by norm_num)
    apply mul_nonneg
    · exact pow_nonneg (prod_nonneg fun i hi => (hb₀ i (mem_range.mp hi)).le) _
    · exact prod_nonneg fun i hi => le_min (by norm_num) (hb₀ i (mem_range.mp hi)).le
  have hnn₂ : 0≤∏ i ∈ range j, f i := prod_nonneg fun i hi => zero_le_one.trans (hf_one (mem_range.mp hi))
  have hfinal := mul_le_mul hfa hgb hnn₁ hnn₂
  change (2:ℝ)^(53*u-8)≤(∏ i ∈ range j, f i)*(∏ i ∈ range d, g i)
  refine le_trans ?_ hfinal
  have hpow := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^53) htable₁ u
  rw [← pow_mul,mul_pow] at hpow
  have hp := mul_le_mul hpow htable₂ (by positivity) (by
    exact mul_nonneg (pow_nonneg (prod_nonneg fun i hi => (ha₀ i (mem_range.mp hi)).le) _)
      (pow_nonneg (prod_nonneg fun i hi => (hb₀ i (mem_range.mp hi)).le) _))
  have hq := mul_le_mul_of_nonneg_right hp (by norm_num : (0:ℝ)≤ 2/5)
  have hsplit : (2:ℝ)^(53*u)=(2:ℝ)^(53*u-8)*2^8 := by rw [← pow_add,show 53*u-8+8=53*u by omega]
  rw [hsplit] at hq
  have hv : 0≤(2:ℝ)^(53*u-8) := by positivity
  have he : 1≤ (2:ℝ)^8 * (2:ℝ)⁻¹^6 * (2/5) := by norm_num
  calc
    _ ≤ (2:ℝ)^(53*u-8)*((2:ℝ)^8*(2:ℝ)⁻¹^6*(2/5)) :=
      le_mul_of_one_le_right hv he
    _ = (2:ℝ)^(53*u-8)*2^8*(2:ℝ)⁻¹^6*(2/5) := by ring
    _ ≤ _ := hq.trans_eq (by ring)))

end MockSigma


namespace MockSigma

open Finset Complex
open scoped ComplexConjugate

private abbrev plus_factor_nonzero {q : ℂ} {n : ℕ} (hn : Odd n)
    (hq : IsPrimitiveRoot q n) (i : ℕ) : 1+q^(2*i+1)≠0 := by
 aesop (add norm -1000 (by
  intro h
  have h' : q^(2*i+1)=(-1:ℂ) := by linear_combination h
  have he := congrArg (fun x : ℂ => x^n) h'
  rw [pow_right_comm,hq.pow_eq_one,one_pow,hn.neg_one_pow] at he
  norm_num at he))

private abbrev literal_antidiagonal_entry {q : ℂ} {n b l : ℕ}
    (hn : Odd n) (hq : IsPrimitiveRoot q n) (hb : b< n) :
    literalTerm q (b+l)*conj (literalTerm q (n-1-b)) =
      (n:ℂ)/2*((-1:ℂ)^l*diagonalTerm q (q^b) l) := by
 aesop (add norm -1000 (by
  have hden (a : ℕ) : plusOdd q a≠0 :=
    prod_ne_zero_iff.mpr fun i _ => plus_factor_nonzero hn hq i
  have hD : (∏ i ∈ range (l+1), (1+q^(2*i+1)*(q^b)^2))≠0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    simpa [pow_mul,pow_add,Nat.add_mul,Nat.mul_add,Nat.add_comm,mul_comm,mul_left_comm,mul_assoc]
      using plus_factor_nonzero hn hq (b+i)
  have hq₀ := hq.ne_zero hn.pos.ne'
  have hq₂ : q^(2*n)=1 := by rw [mul_comm,pow_mul,hq.pow_eq_one,one_pow]
  have hanti := literalTerm_antidiagonal hn hq (k := n-1-b) (by omega)
  rw [show n-1-(n-1-b)=b by omega,
    ← inverse_power_of_order hq₂ hq₀ (show 2*(n-1-b)+1≤ 2*n by omega),
    show 2*n-(2*(n-1-b)+1)=2*b+1 by omega] at hanti
  have hP : minusProduct q (b+l)=minusProduct q b*(∏ i ∈ range l, (1-q^(i+1)*q^b)) := by
    unfold minusProduct
    rw [prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [show b+i+1=(i+1)+b by omega,pow_add]
  have hQ : plusOdd q (b+l+1)=plusOdd q b*
      (∏ i ∈ range (l+1), (1+q^(2*i+1)*(q^b)^2)) := by
    unfold plusOdd
    rw [show b+l+1=b+(l+1) by omega,prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [show 2*(b+i)+1=(2*i+1)+b*2 by omega,pow_add,pow_mul]
  have hQ' : plusOdd q (b+1)=plusOdd q b*(1+q^(2*b+1)) := by
    unfold plusOdd
    rw [prod_range_succ]
  have ht : literalTerm q (b+l)=
      (1+q^(2*b+1))*literalTerm q b*((-1:ℂ)^l*diagonalTerm q (q^b) l) := by
    rw [literalTerm,literalTerm,hP,hQ,hQ',pow_add,diagonalTerm]
    generalize (∏ i ∈ range l, (1-q^(i+1)*q^b))=A
    generalize (∏ i ∈ range (l+1), (1+q^(2*i+1)*(q^b)^2))=B at hD ⊢
    field_simp [hden b,hD,plus_factor_nonzero hn hq b] <;> ring
  rw [ht,show ∀ x y z w : ℂ, x*y*z*w=(x*(y*w))*z by intros; ring,hanti]))

private abbrev diagonalTerm_zero_outside {q : ℂ} {n b l : ℕ}
    (hq : IsPrimitiveRoot q n) (hb : b< n) (hbl : n≤ b+l) :
    diagonalTerm q (q^b) l=0 := by
 aesop (add norm -1000 (by
  unfold diagonalTerm
  have hz : 1-q^((n-b-1)+1)*q^b=0 := by
    rw [← pow_add,show n-b-1+1+b=n by omega,hq.pow_eq_one,sub_self]
  rw [prod_eq_zero (mem_range.mpr (by omega)) hz,zero_div]))

private noncomputable def upperTriangle (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range n, ∑ b ∈ range (j+1), literalTerm q j*conj (literalTerm q (n-1-b))

private noncomputable def lowerTriangle (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range n, ∑ b ∈ range n,
    if b≤ j then 0 else literalTerm q j*conj (literalTerm q (n-1-b))

private abbrev triangle_split (q : ℂ) (n : ℕ) :
    (∑ j ∈ range n, literalTerm q j)*conj (∑ j ∈ range n, literalTerm q j) =
      upperTriangle q n + lowerTriangle q n := by
 aesop (add norm -1000 (by
  rw [map_sum,← sum_range_reflect (fun j => conj (literalTerm q j)),sum_mul]
  unfold upperTriangle lowerTriangle
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  have hen (b : ℕ) : literalTerm q j*conj (literalTerm q (n-1-b)) =
      (if b≤ j then literalTerm q j*conj (literalTerm q (n-1-b)) else 0) +
      (if b≤ j then 0 else literalTerm q j*conj (literalTerm q (n-1-b))) := by split <;> simp_all
  have hD : (∑ b ∈ range n, literalTerm q j*conj (literalTerm q (n-1-b))) =
      (∑ b ∈ range n, if b≤ j then literalTerm q j*conj (literalTerm q (n-1-b)) else 0) +
      (∑ b ∈ range n, if b≤ j then 0 else literalTerm q j*conj (literalTerm q (n-1-b))) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ => hen b
  rw [hD]
  congr 1
  have hsub : range (j+1)⊆range n := range_mono (Nat.succ_le_of_lt (mem_range.mp hj))
  let F (b : ℕ) := if b≤ j then literalTerm q j*conj (literalTerm q (n-1-b)) else 0
  change (∑ b ∈ range n, F b)=_
  rw [← sum_subset hsub (f := F)
    (fun b _ hb => if_neg (by simpa [mem_range,Nat.lt_succ_iff] using hb))]
  refine sum_congr rfl fun b hb => ?_
  simp [F,Nat.lt_succ_iff.mp (mem_range.mp hb)]))

private abbrev upperTriangle_diagonals {q : ℂ} {n : ℕ} (hn : Odd n)
    (hq : IsPrimitiveRoot q n) :
    upperTriangle q n=(n:ℂ)/2*
      ∑ l ∈ range n, (-1:ℂ)^l*∑ b ∈ range n, diagonalTerm q (q^b) l := by
 aesop (add norm -1000 (by
  unfold upperTriangle
  conv_lhs =>
    enter [2, j]
    rw [← sum_range_reflect (fun b => literalTerm q j*conj (literalTerm q (n-1-b)))]
  have htri := MockSixthTransform.sum_triangle (fun l b =>
    literalTerm q (b+l)*conj (literalTerm q (n-1-b))) n
  have hleft : (∑ j ∈ range n, ∑ b ∈ range (j+1),
        literalTerm q j*conj (literalTerm q (n-1-(j+1-1-b)))) =
      ∑ j ∈ range n, ∑ l ∈ range (j+1), literalTerm q (j-l+l)*conj (literalTerm q (n-1-(j-l))) := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hl)),Nat.add_sub_cancel]
  rw [hleft,htri,mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [mul_sum,mul_sum]
  have hln := mem_range.mp hl
  calc
    _ = ∑ b ∈ range (n-l), (n:ℂ)/2*((-1:ℂ)^l*diagonalTerm q (q^b) l) :=
      sum_congr rfl fun b hb => literal_antidiagonal_entry hn hq (by have := mem_range.mp hb; omega)
    _ = _ := by
      apply sum_subset (range_mono (Nat.sub_le n l))
      intro b hb hb'
      rw [diagonalTerm_zero_outside hq (mem_range.mp hb) (by simp [mem_range] at hb'; omega),
        mul_zero,mul_zero]))

private abbrev upperTriangle_has_mass {m l : ℕ} (hl₁ : m< l) (hl₂ : l< 2*m+1) :
    let n := 2*m+1
    let q := halfPrincipal n^2
    (n:ℝ)^2/4*diagMass m l≤(upperTriangle q n).re := by
 aesop (add norm -1000 (by
  dsimp only
  let n := 2*m+1
  let q := halfPrincipal n^2
  have hn : Odd n := ⟨m,rfl⟩
  have hq : IsPrimitiveRoot q n := halfPrincipal_primitive hn.pos
  have hde : (upperTriangle q n).re=(n:ℝ)^2/4*
      (∑ i ∈ range n, ((-1:ℝ)^i+diagSign m i*diagMass m i)) := by
    rw [upperTriangle_diagonals hn hq]
    have he : ((n:ℂ)/2) = (((n:ℝ)/2:ℝ):ℂ) := by push_cast; rfl
    simp only [he,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,map_sum]
    have h : (∑ i ∈ range n, ((-1:ℂ)^i*(∑ b ∈ range n, diagonalTerm q (q^b) i)).re) =
        ∑ i ∈ range n, (n:ℝ)/2*((-1:ℝ)^i+diagSign m i*diagMass m i) :=
      sum_congr rfl fun i hi => diagonalSum_real (m := m) (mem_range.mp hi)
    have hr : (∑ i ∈ range n, (-1:ℂ)^i*(∑ b ∈ range n, diagonalTerm q (q^b) i)).re =
        ∑ i ∈ range n, ((-1:ℂ)^i*(∑ b ∈ range n, diagonalTerm q (q^b) i)).re :=
      map_sum Complex.reCLM _ _
    rw [hr,h,← mul_sum]
    ring
  have hconst : (∑ i ∈ range n, (-1:ℝ)^i)=1 := by
    have he := geom_sum_mul (-1:ℝ) n
    rw [hn.neg_one_pow] at he
    linarith
  have hearly : 0≤∑ i ∈ range (m+1), diagSign m i*diagMass m i := by
    have hs := alternating_sum_nonneg (diagMass m) m (fun i hi => diagMass_nonneg (by omega))
      (fun i hi => diagMass_early_step hi)
    have he : (∑ i ∈ range (m+1), diagSign m i*diagMass m i) =
        ∑ i ∈ range (m+1), (-1:ℝ)^(m+i)*diagMass m i :=
      sum_congr rfl fun i hi => by simp [diagSign,Nat.lt_succ_iff.mp (mem_range.mp hi)]
    rwa [he]
  have hlate : diagMass m l≤∑ i ∈ range m, diagSign m (m+1+i)*diagMass m (m+1+i) := by
    have hs := single_le_sum (f := fun i => diagSign m (m+1+i)*diagMass m (m+1+i))
      (s := range m) (a := l-(m+1))
      (fun i hi => by
        rw [diagSign,if_neg (by omega),one_mul]
        exact diagMass_nonneg (by have := mem_range.mp hi; omega))
      (mem_range.mpr (by omega))
    simpa [Nat.add_sub_of_le (show m+1≤ l by omega),diagSign,show ¬l≤ m by omega] using hs
  rw [hde,sum_add_distrib,hconst]
  have he : diagMass m l≤ 1+∑ i ∈ range n, diagSign m i*diagMass m i := by
    rw [show n=m+1+m by unfold n; omega,sum_range_add]
    linarith only [hearly,hlate]
  exact mul_le_mul_of_nonneg_left he (by positivity)))

end MockSigma


namespace MockSigma

open Finset Real Set

private noncomputable def diagCosine (n k : ℕ) : ℝ :=
  |cos (π*((2*k+1:ℕ):ℝ)/(n:ℝ))|

private abbrev diagCosine_nonneg (n k : ℕ) : 0≤ diagCosine n k := abs_nonneg _

private abbrev diagCosine_le_one (n k : ℕ) : diagCosine n k≤ 1 := abs_cos_le_one _

private abbrev norm_plus_diagCosine (n k : ℕ) :
    ‖1+(halfPrincipal n^2)^(2*k+1)‖=2*diagCosine n k := by
 aesop (add norm -1000 (by
  rw [← pow_mul,halfPrincipal_pow]
  have he : (π*(((2*(2*k+1):ℕ):ℝ))/(n:ℝ)) = 2*(π*(((2*k+1:ℕ):ℝ))/(n:ℝ)) := by push_cast; ring
  rw [he]
  simpa [diagCosine,mul_comm,mul_div_assoc] using
    (MockSixth.norm_plus_exp (2*(π*(((2*k+1:ℕ):ℝ))/(n:ℝ))))))

private abbrev diagCosine_pos {m k : ℕ} : 0< diagCosine (2*m+1) k := by
 aesop (add norm -1000 (by
  have hq := halfPrincipal_primitive (show 0< 2*m+1 by omega)
  have h := norm_pos_iff.mpr (plus_factor_nonzero (show Odd (2*m+1) from ⟨m,rfl⟩) hq k)
  rw [norm_plus_diagCosine] at h
  linarith))

private noncomputable def literalMag (n k : ℕ) : ℝ :=
  ‖literalTerm (halfPrincipal n^2) k‖

private abbrev literalMag_step {m k : ℕ} (hk : k+1< 2*m+1) :
    literalMag (2*m+1) (k+1)*diagCosine (2*m+1) (k+1) =
      literalMag (2*m+1) k*diagSine (2*m+1) (k+1) := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let q := halfPrincipal n^2
  have hq := halfPrincipal_primitive (show 0< n by unfold n; omega)
  have hn : Odd n := ⟨m,rfl⟩
  have hd : plusOdd q (k+1)≠0 :=
    prod_ne_zero_iff.mpr fun i _ => plus_factor_nonzero hn hq i
  have he : literalTerm q (k+1)*(1+q^(2*(k+1)+1)) =
      literalTerm q k*((-1:ℂ)*(1-q^(k+1))) := by
    rw [literalTerm,literalTerm,show plusOdd q (k+1+1)=
      plusOdd q (k+1)*(1+q^(2*(k+1)+1)) by unfold plusOdd; rw [prod_range_succ],
      show minusProduct q (k+1)=minusProduct q k*(1-q^(k+1)) by unfold minusProduct; rw [prod_range_succ],pow_succ]
    have hne := plus_factor_nonzero hn hq (k+1)
    generalize (1+q^(2*(k+1)+1))=z at hne ⊢
    field_simp [hd,hne] <;> ring
  have h := congrArg norm he
  simp only [norm_mul,norm_neg,norm_one,one_mul] at h
  have hnorm : ‖1-q^(k+1)‖=2*diagSine n (k+1) := by
    dsimp only [q]
    rw [← pow_mul,factor_diagSine]
    have hP : ‖halfPrincipal n^(k+1)‖=1 := by
      rw [halfPrincipal_pow,Complex.norm_exp]
      simp [Complex.mul_re]
    have hs : 0≤ diagSine n (k+1) := (diagSine_pos (by omega) hk).le
    norm_num [norm_mul,Complex.norm_I,hP,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  rw [hnorm,norm_plus_diagCosine] at h
  change ‖literalTerm q (k+1)‖*diagCosine n (k+1)=‖literalTerm q k‖*diagSine n (k+1)
  linarith only [h]))

private abbrev sinπ_half_mono {a b : ℝ} (ha : 0≤ a) (hb : b≤ 1/2) (h : a≤ b) :
    sin (π*a)≤ sin (π*b) := by
 aesop (add norm -1000 (by
  apply sin_le_sin_of_le_of_le_pi_div_two
  · nlinarith only [mul_nonneg pi_pos.le ha,pi_pos]
  · nlinarith only [mul_le_mul_of_nonneg_left hb pi_pos.le]
  · exact mul_le_mul_of_nonneg_left h pi_pos.le))

private abbrev abs_cos_from_half {t : ℝ} (ht : t∈Set.Icc 0 1) :
    |cos (π*t)|=sin (π*|t-1/2|) := by
 aesop (add norm -1000 (by
  have h : |t-1/2|≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [show cos (π*t)=sin (π*(1/2-t)) by
    rw [mul_sub,show π*(1/2)=π/2 by ring,Real.sin_pi_div_two_sub]]
  by_cases h₀ : 1/2≤ t
  · rw [abs_of_nonneg (sub_nonneg.mpr h₀),show π*(1/2-t)= -(π*(t-1/2)) by ring,
      sin_neg,abs_neg,abs_of_nonneg]
    exact sinπ_nonneg ⟨by linarith,by linarith [ht.2]⟩
  · rw [abs_of_nonpos (by linarith : t-1/2≤ 0),show -(t-1/2)=1/2-t by ring,abs_of_nonneg]
    exact sinπ_nonneg ⟨by linarith,by linarith [ht.1]⟩))

private abbrev abs_cos_from_three_halves {t : ℝ} (ht : t∈Set.Icc 1 2) :
    |cos (π*t)|=sin (π*|t-3/2|) := by
 aesop (add norm -1000 (by
  rw [show π*t=π*(t-1)+π by ring,cos_add_pi,abs_neg,
    abs_cos_from_half ⟨by linarith [ht.1],by linarith [ht.2]⟩,
    show t-1-1/2=t-3/2 by ring]))

private abbrev diagSine_low_decreases {m k : ℕ} (hk : 6*k+2≤ 2*m+1) :
    diagSine (2*m+1) k≤ diagCosine (2*m+1) k := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  have hn : (0:ℝ)< n := by dsimp [n]; positivity
  have h : (6:ℝ)*k+2≤ n := by exact_mod_cast hk
  let t : ℝ := (2*(k:ℝ)+1)/n
  have ht : t≤ 1/2 := by
    have hp : (0:ℝ)≤ k := by positivity
    exact (div_le_iff₀ hn).mpr (by linarith only [h,hp])
  change diagSine n k≤ diagCosine n k
  unfold diagSine diagCosine
  rw [show π*(((2*k+1:ℕ):ℝ))/(n:ℝ)=π*t by unfold t; push_cast; ring,
    abs_cos_from_half ⟨by dsimp [t]; positivity,by linarith⟩,
    abs_of_nonpos (sub_nonpos.mpr ht),show π*(k:ℝ)/n=π*((k:ℝ)/n) by ring]
  apply sinπ_half_mono (by positivity) (by linarith [show 0≤ t by unfold t; positivity])
  rw [neg_sub,le_sub_iff_add_le]
  unfold t
  rw [← add_div,div_le_iff₀ hn]
  linarith only [h]))

private abbrev diagSine_low_increases {m k : ℕ} (hk : k< m) (hk' : 2*m+1≤ 6*k+2) :
    diagCosine (2*m+1) k≤ diagSine (2*m+1) k := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  have hn : (0:ℝ)< n := by dsimp [n]; positivity
  have h : (n:ℝ)≤ 6*(k:ℝ)+2 := by exact_mod_cast hk'
  have hK : (2:ℝ)*k+2≤ n := by exact_mod_cast (show 2*k+2≤ n by dsimp [n]; omega)
  let t : ℝ := (2*(k:ℝ)+1)/n
  have ht : t∈Set.Icc 0 1 := ⟨by unfold t; positivity,(div_le_iff₀ hn).mpr (by linarith only [hK])⟩
  change diagCosine n k≤ diagSine n k
  unfold diagCosine diagSine
  rw [show π*(((2*k+1:ℕ):ℝ))/(n:ℝ)=π*t by unfold t; push_cast; ring,
    abs_cos_from_half ht, show π*(k:ℝ)/n=π*((k:ℝ)/n) by ring]
  refine sinπ_half_mono (abs_nonneg _) ((div_le_iff₀ hn).mpr (by linarith only [hK])) ?_
  apply abs_le.mpr
  constructor
  · unfold t
    have H : (1:ℝ)/2≤(3*(k:ℝ)+1)/n := (le_div_iff₀ hn).mpr (by linarith only [h])
    linarith only [H,add_div (2*(k:ℝ)) 1 n,add_div (3*(k:ℝ)) 1 n,
      mul_div_assoc (2:ℝ) (k:ℝ) n,mul_div_assoc (3:ℝ) (k:ℝ) n]
  · unfold t
    have H : ((k:ℝ)+1)/n≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith only [hK])
    linarith only [H,add_div (k:ℝ) 1 n,add_div (2*(k:ℝ)) 1 n,mul_div_assoc (2:ℝ) (k:ℝ) n]))

private abbrev diagSine_high_comparison {m k : ℕ} (hk : m< k) (hk' : k< 2*m+1) :
    let n := 2*m+1
    (6*k+2≤ 5*n → diagCosine n k≤ diagSine n k) ∧
    (5*n≤ 6*k+2 → diagSine n k≤ diagCosine n k) := by
 aesop (add norm -1000 (by
  dsimp only
  let n := 2*m+1
  have hn : (0:ℝ)< n := by dsimp [n]; positivity
  have hK₁ : (n:ℝ)≤ 2*(k:ℝ)+1 := by exact_mod_cast (show n≤ 2*k+1 by dsimp [n]; omega)
  have hK₂ : (2:ℝ)*k+1≤ 2*(n:ℝ) := by exact_mod_cast (show 2*k+1≤ 2*n by omega)
  have hKr : (k:ℝ)≤ n := by exact_mod_cast hk'.le
  let s : ℝ := (k:ℝ)/n
  let t : ℝ := (2*(k:ℝ)+1)/n
  have ht : t∈Set.Icc 1 2 := ⟨(le_div_iff₀ hn).mpr (by linarith),
    (div_le_iff₀ hn).mpr hK₂⟩
  have hs : 1-s∈Set.Icc 0 (1/2) := by
    have hk₂ : (n:ℝ)≤ 2*(k:ℝ) := by exact_mod_cast (show n≤ 2*k by dsimp [n]; omega)
    have hs₁ : s≤ 1 := (div_le_iff₀ hn).mpr (by simpa only [one_mul] using hKr)
    have hs₂ : 1/2≤ s := (le_div_iff₀ hn).mpr (by linarith only [hk₂])
    exact ⟨by linarith,by linarith⟩
  have hcos : diagCosine n k=sin (π*|t-3/2|) := by
    rw [diagCosine,show π*(((2*k+1:ℕ):ℝ))/(n:ℝ)=π*t by unfold t; push_cast; ring,
      abs_cos_from_three_halves ht]
  have hsin : diagSine n k=sin (π*(1-s)) := by
    unfold diagSine s
    rw [mul_sub,mul_one,Real.sin_pi_sub]
    ring_nf
  have hc : |t-3/2|≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [hcos,hsin]
  constructor
  · intro hh
    have hR : (6:ℝ)*k+2≤ 5*(n:ℝ) := by exact_mod_cast hh
    refine sinπ_half_mono (abs_nonneg _) hs.2 (abs_le.mpr ⟨?_,?_⟩)
    · unfold t s
      have H : (1:ℝ)/2≤((k:ℝ)+1)/n := (le_div_iff₀ hn).mpr (by linarith only [hK₁])
      linarith only [H,add_div (k:ℝ) 1 n,add_div (2*(k:ℝ)) 1 n,mul_div_assoc (2:ℝ) (k:ℝ) n]
    · unfold t s
      have H : ((3:ℝ)*k+1)/n≤ 5/2 := (div_le_iff₀ hn).mpr (by linarith only [hR])
      linarith only [H,add_div (2*(k:ℝ)) 1 n,add_div (3*(k:ℝ)) 1 n,
        mul_div_assoc (2:ℝ) (k:ℝ) n,mul_div_assoc (3:ℝ) (k:ℝ) n]
  · intro hh
    have hR : 5*(n:ℝ)≤ 6*(k:ℝ)+2 := by exact_mod_cast hh
    refine sinπ_half_mono hs.1 hc (le_trans ?_ (le_abs_self _))
    unfold t s
    have H : (5:ℝ)/2≤(3*(k:ℝ)+1)/n := (le_div_iff₀ hn).mpr (by linarith only [hR])
    linarith only [H,add_div (2*(k:ℝ)) 1 n,add_div (3*(k:ℝ)) 1 n,
      mul_div_assoc (2:ℝ) (k:ℝ) n,mul_div_assoc (3:ℝ) (k:ℝ) n]))

private abbrev literalMag_le_step {m k : ℕ} (hk : k+1< 2*m+1)
    (h : diagCosine (2*m+1) (k+1)≤ diagSine (2*m+1) (k+1)) :
    literalMag (2*m+1) k≤ literalMag (2*m+1) (k+1) := by
 aesop (add norm -1000 (by
  apply (le_of_mul_le_mul_right · diagCosine_pos)
  rw [literalMag_step hk]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)))

private abbrev literalMag_ge_step {m k : ℕ} (hk : k+1< 2*m+1)
    (h : diagSine (2*m+1) (k+1)≤ diagCosine (2*m+1) (k+1)) :
    literalMag (2*m+1) (k+1)≤ literalMag (2*m+1) k := by
 aesop (add norm -1000 (by
  apply (le_of_mul_le_mul_right · diagCosine_pos)
  rw [literalMag_step hk]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)))

private abbrev sequence_compare {R : Type*} [Preorder R] {f : ℕ → R} {a b : ℕ}
    (hab : a≤ b) (h : ∀ (i : ℕ), a ≤ i → i < b → f i ≤ f (i+1)) : f a≤ f b := by
 aesop (add norm -1000 (by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (ih fun i hi hlt => h i hi (by omega)).trans (h j hj (by omega))))

end MockSigma


namespace MockSigma

open Finset Real Set Complex
open scoped ComplexConjugate

private abbrev diagCosine_midpoint (m : ℕ) : diagCosine (2*m+1) m=1 := by
  unfold diagCosine
  rw [mul_div_cancel_right₀ _ (by positivity),Real.cos_pi,abs_neg,abs_one]

private abbrev diagSine_middle {m : ℕ} (hm : 1≤ m) : 1/2≤ diagSine (2*m+1) m := by
 aesop (add norm -1000 (by
  let x : ℝ := (m:ℝ)/(2*m+1)
  have hx₁ : 1/3≤ x := (le_div_iff₀ (by positivity)).mpr (by
    have h : (1:ℝ)≤ m := by exact_mod_cast hm
    linarith)
  have hx₂ : x≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  change (1:ℝ)/2≤ Real.sin (Real.pi*(m:ℝ)/((2*m+1:ℕ):ℝ))
  have hh := sinπ_half_mono (a := 1/6) (b := x) (by norm_num) hx₂ (by linarith)
  rw [show Real.pi*(1/6)=Real.pi/6 by ring,Real.sin_pi_div_six] at hh
  simpa [x,mul_div_assoc] using hh))

private abbrev literalMiddle (m : ℕ) : literalMag (2*m+1) m=Real.sqrt (2*m+1)/2 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let q := halfPrincipal n^2
  have hq := halfPrincipal_primitive (show 0< n by unfold n; omega)
  have hq₀ := hq.ne_zero (show n≠0 by unfold n; omega)
  have h := literalTerm_antidiagonal (show Odd n from ⟨m,rfl⟩) hq (k:=m) (by dsimp [n]; omega)
  have hInv : (q⁻¹)^(2*m+1)=1 := hq.inv.pow_eq_one
  change (1+(q⁻¹)^(2*m+1))*(literalTerm q (n-1-m)*conj (literalTerm q m))=(n:ℂ)/2 at h
  rw [hInv,show n-1-m=m by unfold n; omega] at h
  have H := congrArg norm h
  rw [norm_mul,norm_mul,Complex.norm_conj,norm_div,Complex.norm_natCast] at H
  norm_num at H
  change ‖literalTerm q m‖=Real.sqrt (2*(m:ℝ)+1)/2
  have hsq := Real.sq_sqrt (show 0≤ 2*(m:ℝ)+1 by positivity)
  have hnR : (n:ℝ)=2*(m:ℝ)+1 := by unfold n; push_cast; rfl
  rw [hnR] at H
  nlinarith only [H,hsq,norm_nonneg (literalTerm q m),Real.sqrt_nonneg (2*(m:ℝ)+1)]))

private abbrev literalFirst_le_one {m : ℕ} (hm : 1≤ m) : literalMag (2*m+1) 0≤ 1 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  have hn : (3:ℝ)≤ n := by exact_mod_cast (show 3≤ n by dsimp [n]; omega)
  have hpos : 0< Real.pi/n := by positivity
  have ht : Real.pi/n≤ Real.pi/3 := (div_le_div_iff₀ (by linarith : 0<(n:ℝ)) (by norm_num)).mpr (mul_le_mul_of_nonneg_left hn Real.pi_pos.le)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_pos]) ht
  rw [Real.cos_pi_div_three] at hc
  unfold literalMag literalTerm
  simp only [minusProduct,prod_range_zero,pow_zero,one_mul,norm_div,norm_one]
  rw [show plusOdd (halfPrincipal n^2) (0+1) = 1+(halfPrincipal n^2)^(2*0+1) by
    unfold plusOdd; rw [prod_range_one]]
  rw [norm_plus_diagCosine]
  apply (div_le_iff₀ (mul_pos (by norm_num) (diagCosine_pos (m := m) (k := 0)))).mpr
  have hD : diagCosine n 0=|Real.cos (Real.pi/n)| := by simp [diagCosine]
  rw [hD,abs_of_nonneg (by linarith only [hc])]
  linarith only [hc]))

private abbrev literalMag_low {m k : ℕ} (hm : 1≤ m) (hk : k≤ m) :
    literalMag (2*m+1) k≤ Real.sqrt (2*m+1) := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  have hroot : 1≤ Real.sqrt (n:ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have h : (1:ℝ)≤ n := by exact_mod_cast (show 1≤ n by dsimp [n]; omega)
    simpa using h
  have hmid := literalMiddle m
  have hmid' : literalMag n (m-1)≤ Real.sqrt (n:ℝ) := by
    have hs := literalMag_step (m := m) (k := m-1) (by omega)
    rw [Nat.sub_add_cancel hm,diagCosine_midpoint,hmid, mul_one] at hs
    have h := mul_le_mul_of_nonneg_left (diagSine_middle hm)
      (show 0≤ literalMag n (m-1) from norm_nonneg _)
    have hnR : (n:ℝ)=2*(m:ℝ)+1 := by unfold n; push_cast; rfl
    rw [hnR]
    linarith only [hs,h]
  by_cases hh : k=m
  · subst k
    rw [hmid]
    linarith [Real.sqrt_nonneg (2*(m:ℝ)+1)]
  by_cases hc : 6*k+2≤ n
  · have h := sequence_compare (f := fun i => -literalMag n i) (Nat.zero_le k)
      (fun i _ hi => neg_le_neg (literalMag_ge_step (by dsimp [n] at *; omega)
        (diagSine_low_decreases (by dsimp [n] at *; omega))))
    have ha := literalFirst_le_one hm
    have hroot' : 1≤ Real.sqrt (2*(m:ℝ)+1) := by simpa [n] using hroot
    change -literalMag n 0≤-literalMag n k at h
    linarith only [h,ha,hroot']
  · have h := sequence_compare (f := literalMag n) (show k≤ m-1 by omega)
      (fun i hi hj => literalMag_le_step (by omega)
        (diagSine_low_increases (by omega) (by dsimp [n] at *; omega)))
    simpa [n] using h.trans hmid'))

private abbrev literalMag_high_le_peak {m k : ℕ} (hm : 1≤ m)
    (hk : m≤ k) (hkn : k< 2*m+1) :
    literalMag (2*m+1) k≤ literalMag (2*m+1) ((5*(2*m+1)-2)/6) := by
 aesop (add norm -1000 (by
  let J := (5*(2*m+1)-2)/6
  have hmJ : m≤ J := by dsimp [J]; omega
  have hJ : J< 2*m+1 := by dsimp [J]; omega
  change _≤ literalMag (2*m+1) J
  by_cases h : k≤ J
  · apply sequence_compare h
    intro i hi hj
    apply literalMag_le_step (by omega)
    exact (diagSine_high_comparison (show m < i + 1 by omega) (by omega)).1 (by dsimp [J] at *; omega)
  · have hn := sequence_compare (f := fun i => -literalMag (2*m+1) i) (show J≤ k by omega)
      (fun i hi hj => neg_le_neg (literalMag_ge_step (by omega)
        ((diagSine_high_comparison (show m < i + 1 by omega) (by omega)).2 (by dsimp [J] at *; omega))))
    exact neg_le_neg_iff.mp hn))

private abbrev diagCosine_reflect {n i : ℕ} (hi : i< n) :
    diagCosine n (n-1-i)=diagCosine n i := by
 aesop (add norm -1000 (by
  have hn : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have he : (2*(n-1-i)+1:ℕ)+ (2*i+1)=2*n := by omega
  have hc : (((2*(n-1-i)+1:ℕ):ℝ))+(((2*i+1:ℕ):ℝ))=2*(n:ℝ) := by exact_mod_cast he
  unfold diagCosine
  rw [show Real.pi*(((2*(n-1-i)+1:ℕ):ℝ))/n=2*Real.pi-Real.pi*(((2*i+1:ℕ):ℝ))/n by
    field_simp [hn]; nlinarith only [hc],
    Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
  simp))

private abbrev diagCosine_upper_product (m : ℕ) :
    (∏ i ∈ range m, diagCosine (2*m+1) (m+1+i))*(2:ℝ)^m=1 := by
 aesop (add norm -1000 (by
  let n := 2*m+1
  let q := halfPrincipal n^2
  let p := ∏ i ∈ range m, diagCosine n (m+1+i)
  have hq := halfPrincipal_primitive (show 0< n by unfold n; omega)
  have hs : (∏ i ∈ range m, diagCosine n i)=p := by
    unfold p
    rw [← prod_range_reflect (fun i => diagCosine n (m+1+i))]
    refine prod_congr rfl fun i hi => ?_
    rw [show m+1+(m-1-i)=n-1-i by have := mem_range.mp hi; unfold n; omega,
      diagCosine_reflect (by have := mem_range.mp hi; unfold n; omega)]
  have hp : (∏ i ∈ range n, diagCosine n i)=p^2 := by
    rw [show n=m+1+m by unfold n; omega,prod_range_add,prod_range_succ]
    change _=p^2
    rw [show m+1+m=n by unfold n; omega,diagCosine_midpoint, mul_one,hs]
    exact (pow_two p).symm
  have h := congrArg norm (full_diagonal_product hq (t := 1) (by simp))
  simp_rw [norm_prod,one_pow,mul_one,norm_plus_diagCosine] at h
  rw [prod_mul_distrib,prod_const,card_range,hp] at h
  norm_num at h
  have hpow : (2:ℝ)^(2*m+1)=2*((2:ℝ)^m)^2 := by
    rw [pow_succ,Nat.mul_comm 2 m,pow_mul,mul_comm]
  have hsq : (p*(2:ℝ)^m)^2=1 := by
    calc
      _ = ((2:ℝ)^(2*m+1)*p^2)/2 := by rw [hpow]; ring
      _ = 1 := by rw [h]; norm_num
  have hpn : 0≤ p := prod_nonneg fun i _ => diagCosine_nonneg _ _
  have he : (p*(2:ℝ)^m-1)*(p*(2:ℝ)^m+1)=0 := by linear_combination hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))))

private abbrev literalMag_mul_product {m k : ℕ} (hk : k≤ m) :
    literalMag (2*m+1) (m+k)*(∏ i ∈ range k, diagCosine (2*m+1) (m+1+i)) =
      literalMag (2*m+1) m*(∏ i ∈ range k, diagSine (2*m+1) (m+1+i)) := by
 aesop (add norm -1000 (by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,prod_range_succ,← add_assoc]
    have he := literalMag_step (m := m) (k := m+k) (by omega)
    rw [show m+1+k=m+k+1 by omega]
    calc
      _ = (literalMag (2*m+1) (m+k+1)*diagCosine (2*m+1) (m+k+1))*
          (∏ i ∈ range k, diagCosine (2*m+1) (m+1+i)) := by ring
      _ = _ := by rw [he,mul_right_comm,ih (by omega),mul_assoc]))

private abbrev product_interval_bound (f : ℕ → ℝ) {a b n : ℕ} {r : ℝ}
    (hab : a+b≤ n) (hf : ∀ i< n, 0≤ f i ∧ f i≤ 1) (h : ∀ i< b, f (a+i)≤ r) :
    (∏ i ∈ range n, f i)≤ r^b := by
 aesop (add norm -1000 (by
  have he : (∏ i ∈ range n, f i) = (∏ i ∈ range (a+b), f i)*
      (∏ i ∈ range (n-(a+b)), f (a+b+i)) := by
    rw [← prod_range_add,Nat.add_sub_of_le hab]
  rw [he,prod_range_add]
  calc
    _ ≤ ((∏ i ∈ range a, f i)*(∏ i ∈ range b, f (a+i))) := by
      apply mul_le_of_le_one_right
      · exact mul_nonneg (prod_nonneg fun i hi => (hf i (by have := mem_range.mp hi; omega)).1)
          (prod_nonneg fun i hi => (hf (a+i) (by have := mem_range.mp hi; omega)).1)
      · simpa using (prod_le_prod (fun i hi => (hf (a+b+i) (by have := mem_range.mp hi; omega)).1)
        (fun i hi => (hf (a+b+i) (by have := mem_range.mp hi; omega)).2) :
        (∏ i ∈ range (n-(a+b)), f (a+b+i))≤∏ i ∈ range (n-(a+b)), (1:ℝ))
    _ ≤ ∏ i ∈ range b, f (a+i) := by
      apply mul_le_of_le_one_left
      · exact prod_nonneg fun i hi => (hf (a+i) (by have := mem_range.mp hi; omega)).1
      · simpa using (prod_le_prod (fun i hi => (hf i (by have := mem_range.mp hi; omega)).1)
        (fun i hi => (hf i (by have := mem_range.mp hi; omega)).2) :
        (∏ i ∈ range a, f i)≤∏ i ∈ range a, (1:ℝ))
    _ ≤ _ := by
      rw [← show (∏ i ∈ range b, r)=r^b by simp]
      exact prod_le_prod (fun i hi => (hf (a+i) (by have := mem_range.mp hi; omega)).1)
        (fun i hi => h i (mem_range.mp hi))))

private abbrev literalMag_bound {m j : ℕ} (hm : 1≤ m) (hj : j< 2*m+1) :
    let n := 2*m+1
    literalMag n j≤ Real.sqrt (n:ℝ)*(2:ℝ)^(m-n/36) := by
 aesop (add norm -1000 (by
  dsimp only
  let n := 2*m+1
  by_cases hjm : j≤ m
  · have h : literalMag n j≤ Real.sqrt (n:ℝ) := by simpa [n] using literalMag_low hm hjm
    have hp : (1:ℝ)≤(2:ℝ)^(m-n/36) := one_le_pow₀ (by norm_num)
    exact h.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hp)
  let J := (5*n-2)/6
  have hJ : m≤ J := by dsimp [J,n]; omega
  have hJ' : J≤ 2*m := by dsimp [J,n]; omega
  let a := (2*n+2)/3-(m+1)
  have ha : a+n/6≤ J-m := by dsimp [a,J,n]; omega
  have hs (i : ℕ) (hi : i< J-m) : 0≤ diagSine n (m+1+i) ∧ diagSine n (m+1+i)≤ 1 :=
    ⟨(diagSine_pos (by omega) (by dsimp [n]; omega)).le,Real.sin_le_one _⟩
  have hs' (i : ℕ) (hi : i< n/6) : diagSine n (m+1+(a+i))≤ 7/8 := by
    let t : ℝ := ((m+1+(a+i):ℕ):ℝ)/n
    have hnR : (0:ℝ)< n := by dsimp [n]; positivity
    have ht₁ : 2/3≤ t := (le_div_iff₀ hnR).mpr (by
      have H : 2*n≤ 3*(m+1+(a+i)) := by dsimp [a,n]; omega
      have H' : (2:ℝ)*n≤ 3*((m+1+(a+i):ℕ):ℝ) := by exact_mod_cast H
      linarith only [H'])
    have ht₂ : t≤ 1 := (div_le_iff₀ hnR).mpr (by
      have H : m+1+(a+i)≤ n := by omega
      simpa using (show ((m+1+(a+i):ℕ):ℝ)≤(n:ℝ) by exact_mod_cast H))
    have hup : Real.sin (Real.pi*(2/3))≤ 7/8 := (upperSine_sound (by norm_num)).trans
      (by norm_num [upperSine,cosDouble] : upperSine (2/3:ℝ)≤ 7/8)
    have he : Real.sin (Real.pi*t)=Real.sin (Real.pi*(1-t)) := by
      rw [mul_sub,mul_one,Real.sin_pi_sub]
    have he' : Real.sin (Real.pi*(2/3))=Real.sin (Real.pi*(1/3)) := by
      rw [show Real.pi*(1/3)=Real.pi-Real.pi*(2/3) by ring,Real.sin_pi_sub]
    rw [he'] at hup
    change Real.sin (Real.pi*(((m+1+(a+i):ℕ):ℝ))/n)≤ 7/8
    rw [mul_div_assoc,he]
    exact (sinπ_half_mono (by linarith) (by norm_num : (1:ℝ)/3≤ 1/2) (by linarith)).trans hup
  have hprod := product_interval_bound (fun i => diagSine n (m+1+i)) ha hs hs'
  have hC : (∏ i ∈ range (J-m), diagSine n (m+1+i))≤(1/2:ℝ)^(n/36) := by
    have hL := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤(7/8)^6)
      (show ((7:ℝ)/8)^6≤ 1/2 by norm_num) (n/36)
    rw [← pow_mul] at hL
    exact hprod.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hL)
  have hpart := literalMag_mul_product (m := m) (k := J-m) (by omega)
  rw [Nat.add_sub_of_le hJ] at hpart
  have hcos := diagCosine_upper_product m
  change (∏ i ∈ range m, diagCosine n (m+1+i))*2^m=1 at hcos
  let c := ∏ i ∈ range (m-(J-m)), diagCosine n (m+1+(J-m)+i)
  have hc0 : 0≤ c := prod_nonneg fun i _ => diagCosine_nonneg _ _
  have hc1 : c≤ 1 := by
    simpa [c] using (prod_le_prod (fun i _ => diagCosine_nonneg _ _) (fun i _ => diagCosine_le_one _ _) :
      (∏ i ∈ range (m-(J-m)), diagCosine n (m+1+(J-m)+i))≤∏ i ∈ range (m-(J-m)), (1:ℝ))
  have hcos' : (∏ i ∈ range (J-m), diagCosine n (m+1+i))*c*2^m=1 := by
    rw [show (∏ i ∈ range (J-m), diagCosine n (m+1+i))*c = ∏ i ∈ range m, diagCosine n (m+1+i) by
      unfold c
      simp only [Nat.add_assoc]
      rw [← prod_range_add,show J-m+(m-(J-m))=m by omega]]
    exact hcos
  have hmag : literalMag n J = literalMag n m*
      (∏ i ∈ range (J-m), diagSine n (m+1+i))*c*2^m := by
    calc
      _ = literalMag n J*((∏ i ∈ range (J-m), diagCosine n (m+1+i))*c*2^m) := by
        rw [hcos',mul_one]
      _ = (literalMag n J*(∏ i ∈ range (J-m), diagCosine n (m+1+i)))*c*2^m := by ring
      _ = _ := by rw [hpart]
  refine (literalMag_high_le_peak hm (by omega) hj).trans ?_
  change literalMag n J≤ Real.sqrt (n:ℝ)*2^(m-n/36)
  rw [hmag]
  have hM : literalMag n m≤ Real.sqrt (n:ℝ) := by simpa [n] using literalMag_low hm (k := m) le_rfl
  have hS : 0≤∏ i ∈ range (J-m), diagSine n (m+1+i) :=
    prod_nonneg fun i hi => (hs i (mem_range.mp hi)).1
  have hr : literalMag n m*
      (∏ i ∈ range (J-m), diagSine n (m+1+i))*c≤ Real.sqrt (n:ℝ)*(1/2)^(n/36) :=
    (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hS) hc1).trans
      (mul_le_mul hM hC hS (Real.sqrt_nonneg _))
  refine (mul_le_mul_of_nonneg_right hr (by positivity : 0≤(2:ℝ)^m)).trans ?_
  have hn36 : n/36≤ m := by dsimp [n]; omega
  have hE : (2:ℝ)^m = (2:ℝ)^(m-n/36)*(2:ℝ)^(n/36) := by
    rw [← pow_add,Nat.sub_add_cancel hn36]
  nth_rw 1 [hE]
  rw [show ∀ s A B : ℝ, s*(1/2)^ (n/36)*(A*B)=s*A*((1/2)^(n/36)*B) by intros; ring,
    ← mul_pow,show (1:ℝ)/2*2=1 by norm_num,one_pow,mul_one]))

end MockSigma


namespace MockSigma

open Finset Complex
open scoped ComplexConjugate

private abbrev lowerTriangle_bound {m : ℕ} (hm : 1≤ m) :
    let n := 2*m+1
    ‖lowerTriangle (halfPrincipal n^2) n‖≤(n:ℝ)^3*(2:ℝ)^(m-n/36) := by
 aesop (add norm -1000 (by
  dsimp only
  let n := 2*m+1
  let q := halfPrincipal n^2
  let B : ℝ := (2:ℝ)^(m-n/36)
  let F (j b : ℕ) : ℂ := if b≤ j then 0 else literalTerm q j*conj (literalTerm q (n-1-b))
  have hpair (j b : ℕ) (hj : j< n) (hb : b< n) : ‖F j b‖≤(n:ℝ)*B := by
    by_cases h : b≤ j
    · simpa [F,h] using (show 0≤(n:ℝ)*B by positivity)
    have hk : n-1-b< n := by dsimp [n] at *; omega
    have hsplit : j≤ m ∨ n-1-b≤ m := by dsimp [n] at *; omega
    simp only [F,if_neg h,norm_mul,norm_conj]
    change literalMag n j*literalMag n (n-1-b)≤(n:ℝ)*B
    have hn : (0:ℝ)≤ n := by positivity
    have hlow (i : ℕ) (hi : i≤ m) : literalMag n i≤ Real.sqrt (n:ℝ) := by
      simpa [n] using literalMag_low hm hi
    rcases hsplit with h₁|h₁
    · calc
        _ ≤ Real.sqrt (n:ℝ)*(Real.sqrt (n:ℝ)*B) := by
          exact mul_le_mul (hlow j h₁) (literalMag_bound hm hk)
            (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by rw [← mul_assoc,← pow_two,Real.sq_sqrt hn]
    · calc
        _ ≤ (Real.sqrt (n:ℝ)*B)*Real.sqrt (n:ℝ) := by
          exact mul_le_mul (literalMag_bound hm hj) (hlow (n-1-b) h₁)
            (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_right_comm,← pow_two,Real.sq_sqrt hn]
  change ‖∑ j ∈ range n, ∑ b ∈ range n, F j b‖≤(n:ℝ)^3*B
  calc
    _ ≤ ∑ j ∈ range n, ∑ b ∈ range n, ‖F j b‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ range n, ∑ b ∈ range n, (n:ℝ)*B :=
      sum_le_sum fun j hj => sum_le_sum fun b hb => hpair j b (mem_range.mp hj) (mem_range.mp hb)
    _ = _ := by simp; ring))

private abbrev sigma_norm_gap {m : ℕ} (hn : 1201≤ 2*m+1) :
    let n := 2*m+1
    (n:ℝ)^3*(2:ℝ)^(m-n/36)<(n:ℝ)^2/4*(2:ℝ)^(53*(n/100)-8) := by
 aesop (add norm -1000 (by
  dsimp only
  let n := 2*m+1
  let u := n/100
  have hu : 12≤ u := by dsimp [u,n]; omega
  have hnR : 0<(n:ℝ) := by positivity
  have hm : m-n/36≤ 48*u+38 := by dsimp [u,n]; omega
  have huge (v : ℕ) (hv : 12≤ v) : 4*(100*v+99)< 2^(5*v-46) := by
    induction v,hv using Nat.le_induction with
    | base => decide
    | succ v hv ih =>
      rw [show 5*(v+1)-46=(5*v-46)+5 by omega,pow_add]
      norm_num
      omega
  have hsmall : (4:ℝ)*n<(2:ℝ)^(5*u-46) := by
    have h := lt_of_le_of_lt (show 4*n≤ 4*(100*u+99) by dsimp [u]; omega) (huge u hu)
    exact_mod_cast h
  have hepow : (4:ℝ)*n*(2:ℝ)^(m-n/36)<(2:ℝ)^(53*u-8) := by
    calc
      _ < (2:ℝ)^(5*u-46)*(2:ℝ)^(m-n/36) :=
        mul_lt_mul_of_pos_right hsmall (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  change (n:ℝ)^3*(2:ℝ)^(m-n/36)<(n:ℝ)^2/4*(2:ℝ)^(53*u-8)
  calc
    _ = (n:ℝ)^2/4*((4:ℝ)*n*(2:ℝ)^(m-n/36)) := by ring
    _ < _ := mul_lt_mul_of_pos_left hepow (by positivity)))

abbrev literalSigma_nonzero {m : ℕ} (hn : 1201≤ 2*m+1) :
    let n := 2*m+1
    (∑ j ∈ range n, literalTerm (halfPrincipal n^2) j)≠0 := by
 aesop (add norm -1000 (by
  dsimp only
  let n := 2*m+1
  let q := halfPrincipal n^2
  let l := 61*n/100
  let k := 19*n/100
  have hl : m< l := by dsimp [l,n]; omega
  have hl' : l< n := by dsimp [l,n]; omega
  have hj : 2*k+1≤ l := by dsimp [l,k,n]; omega
  have hd : l+(m-(2*k+1)/2)< n := by dsimp [l,k,n]; omega
  have hterm := diagMass_ge_weight hl' hj (show (2*k+1)%2=1 by omega) hd
  rw [show (2*k+1)/2=k by omega] at hterm
  have hweight := (sineCoeff_exponential hn).trans hterm
  have hupper := (mul_le_mul_of_nonneg_left hweight (show 0≤(n:ℝ)^2/4 by positivity)).trans
    (upperTriangle_has_mass hl hl')
  have hlower := lowerTriangle_bound (m := m) (by omega)
  have hgap := sigma_norm_gap hn
  have hup : ‖lowerTriangle q n‖<(upperTriangle q n).re := hlower.trans_lt (hgap.trans_le hupper)
  intro hz
  have hsplit := congrArg re (triangle_split q n)
  rw [hz,zero_mul,zero_re,add_re] at hsplit
  have hlow : -(‖lowerTriangle q n‖)≤(lowerTriangle q n).re :=
    (neg_le_neg (Complex.abs_re_le_norm (lowerTriangle q n))).trans (neg_abs_le _)
  linarith only [hup,hlow,hsplit]))

end MockSigma




namespace MockFifth

open Finset

private def poch5 {K : Type*} [CommRing K] (a q : K) (n : ℕ) : K :=
  ∏ k ∈ range n, (1-a*q^k)

private def fact5 {K : Type*} [CommRing K] (q : K) (n : ℕ) : K :=
  ∏ k ∈ range n, (1-q^(k+1))

private abbrev fact5_zero {K : Type*} [CommRing K] (q : K) : fact5 q 0=1 := by
  simp [fact5]

private abbrev fact5_succ {K : Type*} [CommRing K] (q : K) (n : ℕ) :
    fact5 q (n+1)=fact5 q n*(1-q^(n+1)) := by
  simp only [fact5,prod_range_succ]

private abbrev fact5_ne_zero {K : Type*} [Field K] {q : K}
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (n : ℕ) : fact5 q n≠0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ => hq k

private abbrev fifth_choose_two_succ (n : ℕ) : (n+1).choose 2=n.choose 2+n := by
  have h : (n+1).choose 2=n.choose 1+n.choose 2 := Nat.choose_succ_succ n 1
  rw [h,Nat.choose_one_right,add_comm]

private def weight5 {K : Type*} [CommRing K] (q : K) (n : ℕ) : K :=
  (-1)^n*q^(n.choose 2)

private abbrev fifth_signed_weight_succ {K : Type*} [CommRing K] (q : K) (n : ℕ) :
    weight5 q (n+1)= -q^n*weight5 q n := by
 aesop (add norm -1000 (by
  unfold weight5
  rw [fifth_choose_two_succ,pow_add,pow_succ (-1 : K)]
  ring))

private def fifthBaileyTerm {K : Type*} [Field K] (q : K) (m j : ℕ) : K :=
  weight5 q j*fact5 q (m-j)/fact5 q j

private def fifthBaileyTruncation {K : Type*} [Field K] (q : K) (m n : ℕ) : K :=
  ∑ j ∈ range (n+1), fifthBaileyTerm q m j

private abbrev fifth_bailey_truncation_succ {K : Type*} [Field K] (q : K) (m n : ℕ) :
    fifthBaileyTruncation q m (n+1)=fifthBaileyTruncation q m n+fifthBaileyTerm q m (n+1) := by
  rw [fifthBaileyTruncation,sum_range_succ,fifthBaileyTruncation]

private abbrev fifth_bailey_truncation_recurrence {K : Type*} [Field K] {q : K}
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) {m n : ℕ} (hn : n≤ m) :
    fifthBaileyTruncation q (m+2) (n+1)=
      (1-q^(m+2))*fifthBaileyTruncation q (m+1) (n+1)+q^(m+1)*fifthBaileyTruncation q m n := by
 aesop (add norm -1000 (by
  let t := fifthBaileyTerm q
  let previous : ℕ → K | 0 => 0 | j+1 => t m j
  have hs (j : ℕ) (hj : j≤ n+1) : t (m+2) j=(1-q^(m+2))*t (m+1) j+q^(m+1)*previous j := by
    rcases j with _ | j
    · simp [t,fifthBaileyTerm,weight5,fact5_zero,fact5_succ q (m+1),previous,mul_comm]
    have hjm : j≤ m := by omega
    have hFacet : fact5 q (m+2-(j+1)) = fact5 q (m-j)*(1-q^(m+1-j)) := by
      rw [show m+2-(j+1)=m-j+1 by omega,fact5_succ,show m-j+1=m+1-j by omega]
    have hPower : q^j*q^(m+1-j)=q^(m+1) := by rw [← pow_add,show j+(m+1-j)=m+1 by omega]
    have hPower' : q^(j+1)*q^(m+1-j)=q^(m+2) := by
      rw [← pow_add,show j+1+(m+1-j)=m+2 by omega]
    change fifthBaileyTerm q (m+2) (j+1)=(1-q^(m+2))*fifthBaileyTerm q (m+1) (j+1)+q^(m+1)*fifthBaileyTerm q m j
    unfold fifthBaileyTerm
    rw [hFacet,show m+1-(j+1)=m-j by omega,fact5_succ q j,fifth_signed_weight_succ]
    rw [← hPower,← hPower']
    field_simp [fact5_ne_zero hq j,hq j] <;> ring
  have hsum : (∑ j ∈ range (n+2), previous j)=fifthBaileyTruncation q m n := by
    rw [sum_range_succ']
    simp only [previous,add_zero,fifthBaileyTruncation,t]
  change (∑ j ∈ range (n+2), t (m+2) j)=(1-q^(m+2))*(∑ j ∈ range (n+2), t (m+1) j)+_
  rw [← hsum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j hj => hs j (by have := mem_range.mp hj; omega)))

private def fifthBaileyB {K : Type*} [Field K] (q : K) (n : ℕ) : K := fifthBaileyTruncation q (2*n) n

private def fifthBaileyU {K : Type*} [Field K] (q : K) (n : ℕ) : K := fifthBaileyTruncation q (2*n+1) n

private abbrev fifth_bailey_B_zero {K : Type*} [Field K] (q : K) : fifthBaileyB q 0=1 := by
  simp [fifthBaileyB,fifthBaileyTruncation,fifthBaileyTerm,weight5,fact5_zero]

private abbrev fifth_bailey_B_intermediate {K : Type*} [Field K] {q : K}
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (n : ℕ)
    (hU : fifthBaileyU q n= -q^(2*n+1)*fifthBaileyB q n+weight5 q n*q^n) :
    fifthBaileyB q (n+1)+q^(2*n+2)*fifthBaileyU q n=weight5 q (n+1)*q^(n+1) := by
 aesop (add norm -1000 (by
  have h := fifth_bailey_truncation_recurrence hq (m := 2*n) (n := n) (by omega)
  rw [show 2*n+2=2*(n+1) by omega, fifth_bailey_truncation_succ q (2*n+1) n] at h
  change fifthBaileyB q (n+1)=(1-q^(2*(n+1)))*(fifthBaileyU q n+fifthBaileyTerm q (2*n+1) (n+1))+
    q^(2*n+1)*fifthBaileyB q n at h
  have hTail : (1-q^(2*(n+1)))*fifthBaileyTerm q (2*n+1) (n+1)=
      weight5 q (n+1)*(1+q^(n+1)) := by
    unfold fifthBaileyTerm
    rw [show 2*n+1-(n+1)=n by omega, Nat.mul_comm 2 (n+1),pow_mul,fact5_succ q n]
    field_simp [fact5_ne_zero hq n,hq n] <;> ring
  rw [← show 2*(n+1)=2*n+2 by omega,h,mul_add,hTail,hU,fifth_signed_weight_succ]
  ring))

private abbrev fifth_bailey_U_formula {K : Type*} [Field K] {q : K} (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (n : ℕ) :
    fifthBaileyU q n= -q^(2*n+1)*fifthBaileyB q n+weight5 q n*q^n := by
 aesop (add norm -1000 (by
  induction n with
  | zero => simp [fifthBaileyU,fifthBaileyTruncation,fifthBaileyTerm,weight5,
      fact5_zero,fact5_succ,fifth_bailey_B_zero]; ring
  | succ n ih =>
    have h := fifth_bailey_truncation_recurrence hq (m := 2*n+1) (n := n) (by omega)
    rw [show 2*n+1+2=2*(n+1)+1 by omega,show 2*n+1+1=2*(n+1) by omega] at h
    change fifthBaileyU q (n+1)=(1-q^(2*(n+1)+1))*fifthBaileyB q (n+1)+q^(2*(n+1))*fifthBaileyU q n at h
    have hi := fifth_bailey_B_intermediate hq n ih
    rw [show 2*n+2=2*(n+1) by omega] at hi
    rw [h]
    linear_combination hi))

abbrev fifth_bailey_B_recurrence {K : Type*} [Field K] {q : K} (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (n : ℕ) :
    fifthBaileyB q (n+1)=q^(4*n+3)*fifthBaileyB q n+
      weight5 q (n+1)*q^(n+1)*(1+q^(n+1)) := by
 aesop (add norm -1000 (by
  have hU := fifth_bailey_U_formula hq n
  have hi := fifth_bailey_B_intermediate hq n hU
  have hP : q^(4*n+3)=q^(2*n+2)*q^(2*n+1) := by rw [← pow_add,show 2*n+2+(2*n+1)=4*n+3 by omega]
  have hQ : q^(2*n+2)=q^(n+1)*q^(n+1) := by rw [← pow_add,show n+1+(n+1)=2*n+2 by omega]
  rw [hU,hQ,fifth_signed_weight_succ] at hi
  rw [hP,hQ,fifth_signed_weight_succ]
  linear_combination hi))

private def fifthPentagonalSum {K : Type*} [Field K] (q : K) (n : ℕ) : K :=
  1+∑ i ∈ range n, (-1:K)^(i+1)*
    ((q⁻¹)^(3*(i+1).choose 2+2*(i+1))+(q⁻¹)^(3*(i+1).choose 2+(i+1)))

abbrev fifth_bailey_pentagonal {K : Type*} [Field K] {q : K} (h₀ : q≠0)
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (n : ℕ) :
    fifthBaileyB q n=q^(4*n.choose 2+3*n)*fifthPentagonalSum q n := by
 aesop (add norm -1000 (by
  induction n with
  | zero => simp [fifth_bailey_B_zero,fifthPentagonalSum]
  | succ n ih =>
    have hE : 4*(n+1).choose 2+3*(n+1)=4*n.choose 2+3*n+(4*n+3) := by
      rw [fifth_choose_two_succ]
      ring
    have hEuler (a b c : ℕ) (he : a=b+c) : q^a*(q⁻¹)^b=q^c := by
      rw [he,pow_add,inv_pow]
      calc
        _ = (q^b*(q^b)⁻¹)*q^c := by ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ h₀),one_mul]
    have hOne : q^(4*(n+1).choose 2+3*(n+1))*(q⁻¹)^(3*(n+1).choose 2+2*(n+1))=
        q^((n+1).choose 2+(n+1)) := hEuler _ _ _ (by ring)
    have hTwo : q^(4*(n+1).choose 2+3*(n+1))*(q⁻¹)^(3*(n+1).choose 2+(n+1))=
        q^((n+1).choose 2+(n+1)+(n+1)) := hEuler _ _ _ (by ring)
    rw [fifth_bailey_B_recurrence hq,ih]
    have hPrev : fifthPentagonalSum q (n+1)=fifthPentagonalSum q n+(-1:K)^(n+1)*
      ((q⁻¹)^(3*(n+1).choose 2+2*(n+1))+(q⁻¹)^(3*(n+1).choose 2+(n+1))) := by
      unfold fifthPentagonalSum
      rw [sum_range_succ,add_assoc]
    rw [hPrev]
    conv_rhs => rw [mul_add]
    have hBase : q^(4*(n+1).choose 2+3*(n+1))*fifthPentagonalSum q n=
      q^(4*n+3)*(q^(4*n.choose 2+3*n)*fifthPentagonalSum q n) := by rw [hE,pow_add]; ring
    rw [hBase]
    congr 1
    rw [show ∀ a b c d : K, a*(b*(c+d))=b*(a*c+a*d) by intro a b c d; ring,hOne,hTwo]
    simp only [weight5,pow_add]
    ring))

private abbrev fifth_pochhammer_succ {K : Type*} [CommRing K] (a q : K) (n : ℕ) :
    poch5 a q (n+1)=poch5 a q n*(1-a*q^n) := by
  simp only [poch5,prod_range_succ]

private abbrev fifth_pochhammer_front {K : Type*} [CommRing K] (a q : K) (n : ℕ) :
    poch5 a q (n+1)=(1-a)*poch5 (a*q) q n := by
 aesop (add norm -1000 (by
  unfold poch5
  rw [prod_range_succ',pow_zero,mul_one,mul_comm]
  congr 1
  exact prod_congr rfl fun j _ => by rw [pow_succ]; ring))

private abbrev fact5_shift {K : Type*} [CommRing K] (q : K) (m n : ℕ) :
    fact5 q (m+n)=fact5 q m*poch5 (q^(m+1)) q n := by
 aesop (add norm -1000 (by
  unfold fact5 poch5
  rw [prod_range_add]
  congr 1
  exact prod_congr rfl fun j _ => by rw [← pow_add,show m+j+1=m+1+j by omega]))

private abbrev fifth_binomial_fold {K : Type*} [Field K] {q : K}
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (w : ℕ → K) (n : ℕ) :
    (1-q^(n+1))*(∑ j ∈ range (n+2), w j/(fact5 q j*fact5 q (n+1-j)))=
      ∑ j ∈ range (n+1), (w (j+1)+q^j*w j)/(fact5 q j*fact5 q (n-j)) := by
 aesop (add norm -1000 (by
  let D := fact5 q
  let W := fun j => w j/(D j*D (n+1-j))
  let L := fun j => (1-q^j)*W j
  let R := fun j => q^j*(1-q^(n+1-j))*W j
  have hD (j : ℕ) : D j≠0 := fact5_ne_zero hq j
  have hLR (j : ℕ) (hj : j≤ n+1) : (1-q^(n+1))*W j=L j+R j := by
    have hE : q^j*q^(n+1-j)=q^(n+1) := by rw [← pow_add,show j+(n+1-j)=n+1 by omega]
    dsimp [L,R]
    rw [← hE]
    ring
  have hL : (∑ j ∈ range (n+2), L j)=∑ j ∈ range (n+1), w (j+1)/(D j*D (n-j)) := by
    rw [sum_range_succ']
    have he : L 0=0 := by simp [L]
    rw [he,add_zero]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [L,W]
    rw [show n+1-(j+1)=n-j by omega]
    change (1-q^(j+1))*(w (j+1)/(fact5 q (j+1)*D (n-j)))=w (j+1)/(D j*D (n-j))
    rw [fact5_succ]
    dsimp only [D]
    field_simp [fact5_ne_zero hq j,fact5_ne_zero hq (n-j),hq j]
  have hR : (∑ j ∈ range (n+2), R j)=∑ j ∈ range (n+1), q^j*w j/(D j*D (n-j)) := by
    rw [sum_range_succ]
    have he : R (n+1)=0 := by simp [R]
    rw [he,add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    dsimp only [R,W]
    rw [show n+1-j=n-j+1 by omega]
    change q^j*(1-q^(n-j+1))*(w j/(D j*fact5 q (n-j+1)))=q^j*w j/(D j*D (n-j))
    rw [fact5_succ]
    dsimp only [D]
    field_simp [fact5_ne_zero hq j,fact5_ne_zero hq (n-j),hq (n-j)]
  change (1-q^(n+1))*(∑ j ∈ range (n+2), W j)=_
  rw [mul_sum]
  calc
    _ = (∑ j ∈ range (n+2), (L j+R j)) := sum_congr rfl fun j hj => hLR j (by have := mem_range.mp hj; omega)
    _ = _ := by rw [sum_add_distrib,hL,hR,← sum_add_distrib]; simp_rw [D,add_div]))

private def fifthBinomialSum {K : Type*} [Field K] (q z : K) (n : ℕ) : K :=
  ∑ j ∈ range (n+1), weight5 q j*z^j/(fact5 q j*fact5 q (n-j))

abbrev fifth_euler_finite {K : Type*} [Field K] {q : K} (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (z : K) (n : ℕ) :
    fifthBinomialSum q z n=poch5 z q n/fact5 q n := by
 aesop (add norm -1000 (by
  induction n generalizing z with
  | zero => simp [fifthBinomialSum,weight5,poch5,fact5_zero]
  | succ n ih =>
    have h := fifth_binomial_fold hq (fun j => weight5 q j*z^j) n
    have hSum : (1-q^(n+1))*fifthBinomialSum q z (n+1)=(1-z)*fifthBinomialSum q (q*z) n := by
      change (1-q^(n+1))*(∑ j ∈ range (n+2), weight5 q j*z^j/
        (fact5 q j*fact5 q (n+1-j)))=_
      rw [h,fifthBinomialSum,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [fifth_signed_weight_succ,pow_succ z j,mul_pow]
      ring
    rw [ih,mul_comm q z] at hSum
    apply (mul_right_cancel₀ (hq n))
    rw [mul_comm _ (1-q^(n+1)),hSum,fifth_pochhammer_front,fact5_succ]
    field_simp [fact5_ne_zero hq n,hq n] <;> ring))

private abbrev fifth_binomial_root {K : Type*} [Field K] {q : K} (h₀ : q≠0)
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) {n k : ℕ} (hk : k< n) : fifthBinomialSum q ((q⁻¹)^k) n=0 := by
 aesop (add norm -1000 (by
  rw [fifth_euler_finite hq,poch5]
  have hZ : 1-(q⁻¹)^k*q^k=0 := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ h₀),sub_self]
  rw [prod_eq_zero (mem_range.mpr hk) hZ,zero_div]))

private abbrev fifth_binomial_product_vanish {K : Type*} [Field K] {q : K} (h₀ : q≠0)
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) {n d k : ℕ} (hk : k+d< n) (a : ℕ → K) :
    (∑ j ∈ range (n+1), weight5 q j*((q⁻¹)^k)^j*
      (∏ r ∈ range d, (1-a r*(q⁻¹)^j))/(fact5 q j*fact5 q (n-j)))=0 := by
 aesop (add norm -1000 (by
  induction d generalizing k with
  | zero => simpa only [prod_range_zero,mul_one,fifthBinomialSum] using fifth_binomial_root h₀ hq (by omega : k< n)
  | succ d ih =>
    have h₁ := ih (k := k) (by omega)
    have h₂ := ih (k := k+1) (by omega)
    calc
      _ = (∑ j ∈ range (n+1), weight5 q j*((q⁻¹)^k)^j*
            (∏ r ∈ range d, (1-a r*(q⁻¹)^j))/(fact5 q j*fact5 q (n-j)))-
          a d*(∑ j ∈ range (n+1), weight5 q j*((q⁻¹)^(k+1))^j*
            (∏ r ∈ range d, (1-a r*(q⁻¹)^j))/(fact5 q j*fact5 q (n-j))) := by
        rw [mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [prod_range_succ,pow_succ (q⁻¹) k,mul_pow]
        ring
      _ = _ := by rw [h₁,h₂,mul_zero,sub_zero]))

private def fifthBaileyKernel {K : Type*} [Field K] (q : K) (n k : ℕ) : K :=
  (1-q^(2*k+1))/(fact5 q (n-k)*fact5 q (n+k+1))

private def fifthBaileyInverse {K : Type*} [Field K] (q : K) (n r : ℕ) : K :=
  weight5 q (n-r)*fact5 q (n+r)/fact5 q (n-r)

private def fifthBaileyApply {K : Type*} [Field K] (kernel : ℕ → ℕ → K) (v : ℕ → K) (n : ℕ) : K :=
  ∑ j ∈ range (n+1), kernel n j*v j

private abbrev fifth_reflect_tail {K : Type*} [AddCommMonoid K] (f : ℕ → K) {n k : ℕ} (hk : k≤ n) :
    (∑ j ∈ range (n+1-k), f (k+j))=∑ j ∈ range (n+1-k), f (n-j) := by
 aesop (add norm -1000 (by
  rw [← sum_range_reflect (fun j => f (k+j))]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  congr 1
  omega))

private abbrev fifth_bailey_kernel_inverse {K : Type*} [Field K] {q : K} (h₀ : q≠0)
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) {n k : ℕ} (hk : k≤ n) :
    (∑ j ∈ range (n+1-k), fifthBaileyInverse q n (k+j)*fifthBaileyKernel q (k+j) k)=
      if k=n then 1 else 0 := by
 aesop (add norm -1000 (by
  rcases eq_or_lt_of_le hk with he | hkn
  · subst k
    simp only [Nat.add_sub_cancel_left,sum_range_one,add_zero,if_pos rfl,fifthBaileyInverse,
      fifthBaileyKernel,Nat.sub_self,weight5,pow_zero,one_mul,fact5_zero,div_one]
    rw [show n+n+1=2*n+1 by omega,show n+n=2*n by omega,fact5_succ q (2*n)]
    field_simp [fact5_ne_zero hq (2*n),hq (2*n)] <;> simp
  rw [if_neg hkn.ne,fifth_reflect_tail (fun r => fifthBaileyInverse q n r*fifthBaileyKernel q r k) hk]
  let d := n-k-1
  let a := fun i => q^(n+k+2)*q^i
  have hV := fifth_binomial_product_vanish h₀ hq (n := n-k) (d := d) (k := 0) (by dsimp [d]; omega) a
  simp only [pow_zero,one_pow,mul_one] at hV
  have hN : n+1-k=n-k+1 := by omega
  rw [hN]
  calc
    _ = (1-q^(2*k+1))*∑ j ∈ range (n-k+1), weight5 q j*
      (∏ i ∈ range d, (1-a i*(q⁻¹)^j))/(fact5 q j*fact5 q (n-k-j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      let r := n-j
      have hId : n-r=j ∧ r-k=n-k-j ∧ n+r=(r+k+1)+d := by dsimp [r,d]; omega
      have hP : q^(r+k+2)=q^(n+k+2)*(q⁻¹)^j := by
        rw [inv_pow,← div_eq_mul_inv]
        apply (eq_div_iff (pow_ne_zero _ h₀)).mpr
        rw [← pow_add,show r+k+2+j=n+k+2 by dsimp [r]; omega]
      have hPr : poch5 (q^(r+k+2)) q d=∏ i ∈ range d, (1-a i*(q⁻¹)^j) := by
        rw [hP,poch5]
        exact prod_congr rfl fun i _ => by dsimp [a]; ring
      change fifthBaileyInverse q n r*fifthBaileyKernel q r k=_
      unfold fifthBaileyInverse fifthBaileyKernel
      rw [hId.1,hId.2.1,hId.2.2,fact5_shift,show r+k+1+1=r+k+2 by omega,hPr]
      let P := ∏ i ∈ range d, (1-a i*(q⁻¹)^j)
      change (weight5 q j*(fact5 q (r+k+1)*P)/fact5 q j)*
        ((1-q^(2*k+1))/(fact5 q (n-k-j)*fact5 q (r+k+1)))=
        (1-q^(2*k+1))*(weight5 q j*P/(fact5 q j*fact5 q (n-k-j)))
      field_simp [fact5_ne_zero hq j,fact5_ne_zero hq (n-k-j),fact5_ne_zero hq (r+k+1)] <;> ring
    _ = _ := by rw [hV,mul_zero]))

private abbrev fifth_sum_triangle {K : Type*} [AddCommMonoid K] (f : ℕ → ℕ → K) (n : ℕ) :
    (∑ k ∈ range n, ∑ i ∈ range (k+1), f i (k-i)) =
      ∑ i ∈ range n, ∑ j ∈ range (n-i), f i j := by
 aesop (add norm -1000 (by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (∑ i ∈ range n, ∑ j ∈ range (n+1-i), f i j)=
        (∑ i ∈ range n, ∑ j ∈ range (n-i), f i j)+∑ i ∈ range n, f i (n-i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [show n+1-i=(n-i)+1 by have := mem_range.mp hi; omega,sum_range_succ]
    rw [sum_range_succ (fun k => ∑ i ∈ range (k+1), f i (k-i)),ih,
      sum_range_succ (fun i => ∑ j ∈ range (n+1-i), f i j),he,sum_range_succ (fun i => f i (n-i))]
    simp only [Nat.sub_self,Nat.add_sub_cancel_left,sum_range_one,add_assoc]))

private abbrev fifth_bailey_inverse_left {K : Type*} [Field K] {q : K} (h₀ : q≠0)
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (v : ℕ → K) (n : ℕ) :
    fifthBaileyApply (fifthBaileyInverse q) (fifthBaileyApply (fifthBaileyKernel q) v) n=v n := by
 aesop (add norm -1000 (by
  let f := fun k j => (fifthBaileyInverse q n (k+j)*fifthBaileyKernel q (k+j) k)*v k
  calc
    _ = ∑ r ∈ range (n+1), ∑ k ∈ range (r+1), f k (r-k) := by
      unfold fifthBaileyApply
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      dsimp [f]
      rw [show k+(r-k)=r by omega,mul_assoc]
    _ = ∑ k ∈ range (n+1), ∑ j ∈ range (n+1-k), f k j := fifth_sum_triangle _ _
    _ = ∑ k ∈ range (n+1), (if k=n then 1 else 0)*v k := by
      refine sum_congr rfl fun k hk => ?_
      dsimp [f]
      rw [← sum_mul,fifth_bailey_kernel_inverse h₀ hq (by have := mem_range.mp hk; omega)]
    _ = _ := by
      have he : (∑ k ∈ range (n+1), (if k=n then 1 else 0)*v k)=(if n=n then 1 else 0)*v n :=
        sum_eq_single n (by intro k _ hk; simp [hk]) (by simp)
      simpa using he))

private abbrev fifth_bailey_inverse_diagonal {K : Type*} [Field K] (q : K) (n : ℕ) :
    fifthBaileyInverse q n n=fact5 q (2*n) := by
  simp [fifthBaileyInverse,weight5,fact5_zero,two_mul]

private abbrev fifth_bailey_inverse_injective {K : Type*} [Field K] {q : K}
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) : Function.Injective (fifthBaileyApply (fifthBaileyInverse q)) := by
 aesop (add norm -1000 (by
  intro f g h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrFun h n
    simp only [fifthBaileyApply,sum_range_succ] at he
    have hsum : (∑ j ∈ range n, fifthBaileyInverse q n j*f j)=∑ j ∈ range n, fifthBaileyInverse q n j*g j := by
      exact sum_congr rfl fun j hj => congrArg (fun x => fifthBaileyInverse q n j*x) (ih j (mem_range.mp hj))
    rw [hsum,fifth_bailey_inverse_diagonal] at he
    exact mul_left_cancel₀ (fact5_ne_zero hq (2*n)) (add_left_cancel he)))

private abbrev fifth_bailey_B_from_inverse {K : Type*} [Field K] (q : K) :
    fifthBaileyB q=fifthBaileyApply (fifthBaileyInverse q) (fun _ => 1) := by
 aesop (add norm -1000 (by
  funext n
  unfold fifthBaileyB fifthBaileyTruncation fifthBaileyApply
  rw [← sum_range_reflect (fun j => fifthBaileyInverse q n j*1) (n+1)]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  simp only [fifthBaileyTerm,fifthBaileyInverse,show n+1-1=n by omega,show n-(n-j)=j by omega,
    show n+(n-j)=2*n-j by omega,mul_one]))

abbrev fifth_bailey_pair_q {K : Type*} [Field K] {q : K} (h₀ : q≠0) (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (n : ℕ) :
    (∑ j ∈ range (n+1), (1-q^(2*j+1))*fifthBaileyB q j/
      (fact5 q (n-j)*fact5 q (n+j+1)))=1 := by
 aesop (add norm -1000 (by
  have h : fifthBaileyApply (fifthBaileyKernel q) (fifthBaileyB q)=(fun _ => 1) := by
    apply fifth_bailey_inverse_injective hq
    rw [← fifth_bailey_B_from_inverse]
    funext k
    exact fifth_bailey_inverse_left h₀ hq _ _
  have he := congrFun h n
  simp only [fifthBaileyApply,fifthBaileyKernel] at he
  calc
    _ = ∑ j ∈ range (n+1), (1-q^(2*j+1))/(fact5 q (n-j)*fact5 q (n+j+1))*fifthBaileyB q j :=
      sum_congr rfl fun j _ => by ring
    _ = _ := he))

private def fifthBaileyPrevious {K : Type*} [Field K] (q : K) : ℕ → K
  | 0 => 0
  | j+1 => q^(2*j+1)*fifthBaileyB q j

abbrev fifth_bailey_pair_one {K : Type*} [Field K] {q : K} (h₀ : q≠0) (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (n : ℕ) :
    (∑ j ∈ range (n+1), (fifthBaileyB q j-fifthBaileyPrevious q j)/
      (fact5 q (n-j)*fact5 q (n+j)))=1 := by
 aesop (add norm -1000 (by
  let D := fact5 q
  have hSplit : (∑ j ∈ range (n+1), fifthBaileyPrevious q j/(D (n-j)*D (n+j)))=
      ∑ j ∈ range (n+1), q^(2*j+1)*(1-q^(n-j))*fifthBaileyB q j/(D (n-j)*D (n+j+1)) := by
    rw [sum_range_succ',sum_range_succ]
    simp only [fifthBaileyPrevious,zero_div,add_zero,Nat.sub_self,pow_zero,sub_self,mul_zero,zero_mul]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show n-j=n-(j+1)+1 by omega,show n+(j+1)=n+j+1 by omega]
    dsimp only [D]
    rw [fact5_succ q (n-(j+1))]
    field_simp [fact5_ne_zero hq (n-(j+1)),fact5_ne_zero hq (n+j+1),hq (n-(j+1))]
  have hFirst (j : ℕ) : fifthBaileyB q j/(D (n-j)*D (n+j))=
      (1-q^(n+j+1))*fifthBaileyB q j/(D (n-j)*D (n+j+1)) := by
    dsimp only [D]
    rw [fact5_succ q (n+j)]
    field_simp [fact5_ne_zero hq (n-j),fact5_ne_zero hq (n+j),hq (n+j)]
  change (∑ j ∈ range (n+1), (fifthBaileyB q j-fifthBaileyPrevious q j)/(D (n-j)*D (n+j)))=1
  simp_rw [sub_div,sum_sub_distrib,hSplit,hFirst,← sum_sub_distrib]
  calc
    _ = ∑ j ∈ range (n+1), (1-q^(2*j+1))*fifthBaileyB q j/
        (fact5 q (n-j)*fact5 q (n+j+1)) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have hPow : q^(2*j+1)*q^(n-j)=q^(n+j+1) := by rw [← pow_add,show 2*j+1+(n-j)=n+j+1 by omega]
      rw [← sub_div,← sub_mul,← hPow]
      dsimp only [D]
      ring
    _ = _ := fifth_bailey_pair_q h₀ hq n))

end MockFifth

namespace MockFifth

open Finset

private abbrev fifth_pochhammer_add_finite {K : Type*} [CommRing K] (a q : K) (m n : ℕ) :
    poch5 a q (m+n)=poch5 a q m*poch5 (a*q^m) q n := by
 aesop (add norm -1000 (by
  induction n with
  | zero => simp [poch5]
  | succ n ih => rw [← Nat.add_assoc,fifth_pochhammer_succ,ih,fifth_pochhammer_succ,pow_add]; ring))

private abbrev fifth_binomial_fold_reflect {K : Type*} [Field K] {q : K}
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (w : ℕ → K) (n : ℕ) :
    (1-q^(n+1))*(∑ j ∈ range (n+2), w j/(fact5 q j*fact5 q (n+1-j)))=
      ∑ j ∈ range (n+1), (q^(n-j)*w (j+1)+w j)/(fact5 q j*fact5 q (n-j)) := by
 aesop (add norm -1000 (by
  let D := fact5 q
  have h := fifth_binomial_fold hq (fun j => w (n+1-j)) n
  rw [← sum_range_reflect (fun j => w j/(D j*D (n+1-j))) (n+2)]
  have hI : (∑ j ∈ range (n+2), w (n+2-1-j)/(D (n+2-1-j)*D (n+1-(n+2-1-j))))=
      ∑ j ∈ range (n+2), w (n+1-j)/(D j*D (n+1-j)) := by
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show n+2-1=n+1 by omega,show n+1-(n+1-j)=j by omega,mul_comm]
  change (1-q^(n+1))*(∑ j ∈ range (n+2), w (n+2-1-j)/(D (n+2-1-j)*D (n+1-(n+2-1-j))))=_
  rw [hI,h,← sum_range_reflect (fun j => (q^(n-j)*w (j+1)+w j)/(D j*D (n-j))) (n+1)]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show n+1-1=n by omega,show n-(n-j)=j by omega,show n+1-(j+1)=n-j by omega,
    show n+1-j=n-j+1 by omega]
  ring))

private def fifthFiniteKernel {K : Type*} [Field K] (q b : K) (n : ℕ) : K :=
  ∑ j ∈ range (n+1), (b^j*q^(j*j)*poch5 (b*q^(j+1)) q (n-j))/
    (fact5 q j*fact5 q (n-j))

private abbrev fifth_finite_kernel {K : Type*} [Field K] {q : K}
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (n : ℕ) (b : K) :
    fifthFiniteKernel q b n=1/fact5 q n := by
 aesop (add norm -1000 (by
  induction n generalizing b with
  | zero => simp [fifthFiniteKernel,poch5,fact5_zero]
  | succ n ih =>
    have hf := fifth_binomial_fold_reflect hq
      (fun j => b^j*q^(j*j)*poch5 (b*q^(j+1)) q (n+1-j)) n
    have he : (1-q^(n+1))*fifthFiniteKernel q b (n+1)=
        (1-b*q^(n+1))*fifthFiniteKernel q b n+b*q^(n+1)*fifthFiniteKernel q (b*q) n := by
      unfold fifthFiniteKernel
      rw [hf,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      simp only [show n+1-(j+1)=n-j by omega,show n+1-j=n-j+1 by omega]
      rw [fifth_pochhammer_succ (b*q^(j+1)),show (b*q^(j+1))*q^(n-j)=b*q^(n+1) by
        rw [mul_assoc,← pow_add,show j+1+(n-j)=n+1 by omega]]
      rw [show (b*q)*q^(j+1)=b*q^(j+1+1) by rw [mul_assoc,pow_succ' q (j+1)]]
      have hE : q^((j+1)*(j+1))=q^(j*j)*q^j*q^j*q := by
        rw [← pow_add q (j*j) j,← pow_add q (j*j+j) j,← pow_succ]
        congr 1
        ring
      have hp : q^(n+1)=q^(n-j)*q^j*q := by rw [← pow_add q (n-j) j,show n-j+j=n by omega,pow_succ]
      rw [hE,pow_succ b j,mul_pow,hp]
      ring
    rw [ih,ih] at he
    apply mul_left_cancel₀ (hq n)
    rw [he,fact5_succ]
    field_simp [fact5_ne_zero hq n,hq n] <;> ring))

private abbrev fifth_finite_kernel_div {K : Type*} [Field K] {q : K}
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (n : ℕ) (b : K)
    (hb : ∀ j, poch5 (b*q) q j≠0) :
    (∑ j ∈ range (n+1), b^j*q^(j*j)/
      (fact5 q j*fact5 q (n-j)*poch5 (b*q) q j))=
      1/(fact5 q n*poch5 (b*q) q n) := by
 aesop (add norm -1000 (by
  apply mul_right_cancel₀ (hb n)
  rw [sum_mul,show 1/(fact5 q n*poch5 (b*q) q n)*poch5 (b*q) q n=
    1/fact5 q n by field_simp [fact5_ne_zero hq n,hb n]]
  rw [← fifth_finite_kernel hq n b, fifthFiniteKernel]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have he : poch5 (b*q) q n=poch5 (b*q) q j*poch5 (b*q^(j+1)) q (n-j) := by
    have h := fifth_pochhammer_add_finite (b*q) q j (n-j)
    rwa [show j+(n-j)=n by omega,show b*q*q^j=b*q^(j+1) by rw [mul_assoc,pow_succ']] at h
  rw [he]
  field_simp [fact5_ne_zero hq j,fact5_ne_zero hq (n-j),hb j]))

abbrev fifth_finite_chain {K : Type*} [Field K] {q a : K}
    (hq : ∀ n : ℕ, 1-q^(n+1)≠0) (ha : ∀ j, poch5 (a*q) q j≠0)
    (α β : ℕ → K) (hβ : ∀ k, β k=∑ i ∈ range (k+1),
      α i/(fact5 q (k-i)*poch5 (a*q) q (k+i))) (m : ℕ) :
    (∑ k ∈ range (m+1), a^k*q^(k*k)*β k/fact5 q (m-k))=
      ∑ k ∈ range (m+1), a^k*q^(k*k)*α k/(fact5 q (m-k)*poch5 (a*q) q (m+k)) := by
 aesop (add norm -1000 (by
  let D := fact5 q
  let P := poch5 (a*q) q
  let f := fun i j => a^(i+j)*q^((i+j)*(i+j))*α i/(D (m-(i+j))*D j*P (i+j+i))
  calc
    _ = ∑ k ∈ range (m+1), ∑ i ∈ range (k+1), f i (k-i) := by
      refine sum_congr rfl fun k _ => ?_
      rw [hβ, mul_sum, sum_div]
      refine sum_congr rfl fun i hi => ?_
      dsimp only [f,D,P]
      rw [show i+(k-i)=k by have := mem_range.mp hi; omega]
      ring
    _ = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i), f i j := fifth_sum_triangle f _
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      let b := a*q^(2*i)
      let R := poch5 (b*q) q
      have hR (j : ℕ) : P (2*i+j)=P (2*i)*R j := by
        dsimp only [P,R,b]
        rw [fifth_pochhammer_add_finite,show (a*q)*q^(2*i)=(a*q^(2*i))*q by ac_rfl]
      have hRn (j : ℕ) : R j≠0 := fun h => ha (2*i+j) (by change P (2*i+j)=0; rw [hR,h,mul_zero])
      have hs (l : ℕ) : (∑ j ∈ range (l+1), b^j*q^(j*j)/(D j*D (l-j)*R j))=1/(D l*R l) :=
        fifth_finite_kernel_div hq l b hRn
      rw [show m+1-i=m-i+1 by omega]
      calc
        _ = (a^i*q^(i*i)*α i/P (2*i))*∑ j ∈ range (m-i+1), b^j*q^(j*j)/
            (D j*D (m-i-j)*R j) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          dsimp only [f,b]
          rw [show i+j+i=2*i+j by omega, hR,show m-(i+j)=m-i-j by omega,
            show (i+j)*(i+j)=i*i+2*i*j+j*j by ring,pow_add,pow_add,pow_add,mul_pow,pow_mul (q) (2*i)]
          ring
        _ = _ := by
          rw [hs,← show D (m-i)=fact5 q (m-i) by rfl,
            ← show P (m+i)=poch5 (a*q) q (m+i) by rfl,show m+i=2*i+(m-i) by omega,hR]
          ring))

end MockFifth

namespace MockFifth

open Finset Filter Topology

private noncomputable def fifthRootB (q : ℂ) (k : ℕ) : ℂ :=
  q^(4*k.choose 2+3*k)*fifthPentagonalSum q k

private noncomputable def fifthRootPrev (q : ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => q^(2*k+1)*fifthRootB q k

private abbrev fifth_previous_polynomial {q : ℂ} (h₀ : q≠0)
    (hq : ∀ j : ℕ, 1-q^(j+1)≠0) (k : ℕ) :
    fifthBaileyPrevious q k=fifthRootPrev q k := by
  cases k <;> simp [fifthBaileyPrevious,fifthRootPrev,fifthRootB,fifth_bailey_pentagonal h₀ hq]

private abbrev fifth_pochhammer_factorial (q : ℂ) (j : ℕ) :
    poch5 q q j=fact5 q j := by
  simpa only [fact5_zero,pow_one,one_mul,Nat.zero_add] using (fact5_shift q 0 j).symm

private abbrev fifth_pochhammer_factorial_shift (q : ℂ) (j : ℕ) :
    fact5 q (j+1)=(1-q)*poch5 (q*q) q j := by
 aesop (add norm -1000 (by
  simpa only [fact5_succ q 0,fact5_zero,zero_add,one_add_one_eq_two,pow_one,one_mul,
    pow_two,add_comm 1 j] using fact5_shift q 1 j))

private noncomputable def fifthFiniteLeft (q : ℂ) (m d : ℕ) : ℂ :=
  ∑ k ∈ range (m+1), q^(k*k+d*k)/fact5 q (m-k)

private noncomputable def fifthFiniteRightZero (q : ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ range (m+1), q^(k*k)*(fifthRootB q k-fifthRootPrev q k)/
    (fact5 q (m-k)*fact5 q (m+k))

private noncomputable def fifthFiniteRightOne (q : ℂ) (m : ℕ) : ℂ :=
  (∑ k ∈ range m, q^(k*k+k)*(1-q^(2*k+1))*fifthRootB q k/
    (fact5 q (m-k)*fact5 q (m+k+1)))+
    q^(m*m+m)*fifthRootB q m/fact5 q (2*m)

private abbrev fifth_finite_chain_zero_inside {q : ℂ} (h₀ : q≠0)
    (hq : ∀ j : ℕ, 1-q^(j+1)≠0) (m : ℕ) :
    fifthFiniteLeft q m 0=fifthFiniteRightZero q m := by
 aesop (add norm -1000 (by
  let α := fun j => fifthBaileyB q j - fifthBaileyPrevious q j
  have ha : ∀ j, poch5 ((1:ℂ)*q) q j≠0 := by
    simp only [one_mul,fifth_pochhammer_factorial]
    exact fact5_ne_zero hq
  have hb (j : ℕ) : (1:ℂ)=∑ i ∈ range (j+1),
      α i/(fact5 q (j-i)*poch5 ((1:ℂ)*q) q (j+i)) := by
    simpa only [α,one_mul,fifth_pochhammer_factorial] using (fifth_bailey_pair_one h₀ hq j).symm
  simpa only [fifthFiniteLeft,fifthFiniteRightZero,zero_mul,add_zero,one_mul,fifthRootB,
    fifth_pochhammer_factorial,one_pow,α,mul_one,fifth_previous_polynomial h₀ hq,
    fifth_bailey_pentagonal h₀ hq] using fifth_finite_chain hq ha α (fun _ => 1) hb m))

private abbrev fifth_finite_chain_one_inside {q : ℂ} (h₀ : q≠0)
    (hq : ∀ j : ℕ, 1-q^(j+1)≠0) (m : ℕ) :
    fifthFiniteLeft q m 1=fifthFiniteRightOne q m := by
 aesop (add norm -1000 (by
  let α := fun j => (1-q^(2*j+1))*fifthBaileyB q j/(1-q)
  have hq1 : 1-q≠0 := by simpa using hq 0
  have ha (j : ℕ) : poch5 (q*q) q j≠0 := by
    intro h
    exact fact5_ne_zero hq (j+1) (by rw [fifth_pochhammer_factorial_shift,h,mul_zero])
  have he (j : ℕ) (x : ℂ) (r : ℕ) :
      (x/(1-q))/(fact5 q r*poch5 (q*q) q j)=
        x/(fact5 q r*fact5 q (j+1)) := by
    rw [fifth_pochhammer_factorial_shift]
    field_simp [hq1,ha j,fact5_ne_zero hq r]
  have hb (j : ℕ) : (1:ℂ)=∑ i ∈ range (j+1),
      α i/(fact5 q (j-i)*poch5 (q*q) q (j+i)) := by
    simp_rw [α,he]
    exact (fifth_bailey_pair_q h₀ hq j).symm
  have hh := fifth_finite_chain hq ha α (fun _ => 1) hb m
  have hL : (∑ k ∈ range (m+1), q^k*q^(k*k)*(1:ℂ)/fact5 q (m-k))=
      fifthFiniteLeft q m 1 := by simp only [fifthFiniteLeft,mul_one,← pow_add,one_mul,Nat.add_comm]
  rw [hL] at hh
  rw [hh,fifthFiniteRightOne,sum_range_succ]
  have haK (k : ℕ) :
      q^k*q^(k*k)*α k/(fact5 q (m-k)*poch5 (q*q) q (m+k))=
        q^(k*k+k)*(1-q^(2*k+1))*fifthRootB q k/
          (fact5 q (m-k)*fact5 q (m+k+1)) := by
    dsimp only [α]
    rw [show q^k*q^(k*k)=q^(k*k+k) by rw [← pow_add,Nat.add_comm],← mul_div_assoc,he,
      fifth_bailey_pentagonal h₀ hq,fifthRootB]
    ring
  simp_rw [haK]
  rw [show m+m=2*m by omega,Nat.sub_self,fact5_zero,one_mul,fact5_succ,
    mul_assoc (q^(m*m+m))]
  field_simp [fact5_ne_zero hq (2*m),hq (2*m)] <;> ring))

private abbrev fifth_lift_from_disk {q : ℂ} (hNorm : ‖q‖=1) (f g : ℂ → ℂ)
    (hf : ContinuousAt f q) (hg : ContinuousAt g q)
    (he : ∀ x : ℂ, x≠0 → ‖x‖< 1 → f x=g x) : f q=g q := by
 aesop (add norm -1000 (by
  have hq : q≠0 := by intro h; simp [h] at hNorm
  let path := fun t : ℝ => (t:ℂ)*q
  have hc : ContinuousAt path (1:ℝ) := by dsimp only [path]; fun_prop
  have hp : Tendsto path (𝓝[<] (1:ℝ)) (𝓝 q) := by
    simpa [path] using hc.continuousWithinAt.tendsto
  have hPos : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0< t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  have hLt : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), t< 1 := self_mem_nhdsWithin
  have hfg : (fun t => f (path t)) =ᶠ[𝓝[<] (1:ℝ)] fun t => g (path t) := by
    filter_upwards [hPos,hLt] with t ht ht'
    apply he _ (mul_ne_zero (by exact_mod_cast ht.ne') hq)
    simpa only [path,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,hNorm,mul_one] using ht'
  exact tendsto_nhds_unique ((hf.tendsto.comp hp).congr' hfg) (hg.tendsto.comp hp)))

private abbrev fifth_root_factorial_ne_zero {q : ℂ} {n j : ℕ} (hq : IsPrimitiveRoot q n)
    (hj : j< n) : fact5 q j≠0 := by
 aesop (add norm -1000 (by
  unfold fact5
  exact prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr
    (hq.pow_ne_one_of_pos_of_lt (by omega) (by have := mem_range.mp hi; omega)).symm))

private abbrev fifth_rootB_continuousAt {q : ℂ} (hq : q≠0) (j : ℕ) :
    ContinuousAt (fun z => fifthRootB z j) q := by
 aesop (add norm -1000 (by
  unfold fifthRootB fifthPentagonalSum
  fun_prop))

private abbrev fifth_rootPrev_continuousAt {q : ℂ} (hq : q≠0) (j : ℕ) :
    ContinuousAt (fun z => fifthRootPrev z j) q := by
 aesop (add norm -1000 (by
  cases j with
  | zero => exact continuousAt_const
  | succ j => exact (continuousAt_id.pow _).mul (fifth_rootB_continuousAt hq j)))

abbrev fifth_finite_root {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) (hNorm : ‖q‖=1) :
    fifthFiniteLeft q m 0=fifthFiniteRightZero q m ∧ fifthFiniteLeft q m 1=fifthFiniteRightOne q m := by
 aesop (add norm -1000 (by
  have hq₀ : q≠0 := by intro h; simp [h] at hNorm
  have hF (j : ℕ) : ContinuousAt (fun z : ℂ => fact5 z j) q := by
    unfold fact5
    fun_prop
  have hL (d : ℕ) : ContinuousAt (fun z => fifthFiniteLeft z m d) q := by
    unfold fifthFiniteLeft
    refine tendsto_finsetSum _ fun k hk => ?_
    exact (continuousAt_id.pow _).div (hF _) (fifth_root_factorial_ne_zero hq (by omega))
  have hNZ (x : ℂ) (hx : ‖x‖< 1) (j : ℕ) : 1-x^(j+1)≠0 := by
    intro h
    have hn : ‖x^(j+1)‖< 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx (by omega)
    rw [← sub_eq_zero.mp h,norm_one] at hn
    exact (lt_irrefl (1:ℝ)) hn
  constructor
  · apply fifth_lift_from_disk hNorm _ _ (hL 0) _ (fun x hx₀ hx => fifth_finite_chain_zero_inside hx₀ (hNZ x hx) m)
    unfold fifthFiniteRightZero
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk' := mem_range.mp hk
    apply ContinuousAt.div
    · exact (continuousAt_id.pow _).mul ((fifth_rootB_continuousAt hq₀ k).sub (fifth_rootPrev_continuousAt hq₀ k))
    · exact (hF _).mul (hF _)
    · exact mul_ne_zero (fifth_root_factorial_ne_zero hq (by omega)) (fifth_root_factorial_ne_zero hq (by omega))
  · apply fifth_lift_from_disk hNorm _ _ (hL 1) _ (fun x hx₀ hx => fifth_finite_chain_one_inside hx₀ (hNZ x hx) m)
    unfold fifthFiniteRightOne
    apply ContinuousAt.add
    · refine tendsto_finsetSum _ fun k hk => ?_
      have hk' := mem_range.mp hk
      apply ContinuousAt.div
      · exact ((continuousAt_id.pow _).mul (continuousAt_const.sub (continuousAt_id.pow _))).mul
          (fifth_rootB_continuousAt hq₀ k)
      · exact (hF _).mul (hF _)
      · exact mul_ne_zero (fifth_root_factorial_ne_zero hq (by omega)) (fifth_root_factorial_ne_zero hq (by omega))
    · exact ((continuousAt_id.pow _).mul (fifth_rootB_continuousAt hq₀ m)).div (hF _) (fifth_root_factorial_ne_zero hq (by omega))))

end MockFifth

namespace MockFifth

open Finset

private abbrev fifth_square_primitive {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    IsPrimitiveRoot (q^2) (2*m+1) :=
  hq.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨m,rfl⟩)

private abbrev fifth_root_square_norm {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) : ‖q^2‖=1 := by
 aesop (add norm -1000 (by
  have h := congrArg norm (fifth_square_primitive hq).pow_eq_one
  rw [norm_pow,norm_one] at h
  apply le_antisymm
  · by_contra! hl
    have hp : 1<‖q^2‖^(2*m+1) := one_lt_pow₀ hl (by omega)
    linarith
  · by_contra! hl
    have hp : ‖q^2‖^(2*m+1)< 1 := pow_lt_one₀ (norm_nonneg _) hl (by omega)
    linarith))

private abbrev fifth_square_factorial_split {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) (k : ℕ) :
    fact5 (q^2) (m+k)=fact5 (q^2) m*poch5 q (q^2) k := by
 aesop (add norm -1000 (by
  rw [fact5_shift]
  have h : (q^2)^(m+1)=q := by
    rw [← pow_mul,show 2*(m+1)=2*m+1+1 by omega,pow_succ,hq.pow_eq_one,one_mul]
  rw [h]))

private abbrev fifth_negative_odd_pow (q : ℂ) (k : ℕ) : (-q)^(2*k+1)= -q^(2*k+1) := by
  rw [pow_succ (-q),pow_succ q,pow_mul,pow_mul,neg_sq]
  ring

private abbrev fifth_square_factorial_reverse {q : ℂ} {m k : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (hk : k≤ m) :
    (q^2)^(k*k)*fact5 (q^2) m/fact5 (q^2) (m-k)=
      (-q)^(k*k)*poch5 q (q^2) k := by
 aesop (add norm -1000 (by
  let Q := q^2
  let D := fact5 Q
  let P := poch5 q Q
  have hD (i : ℕ) (hi : i≤ 2*m) : D i≠0 := fifth_root_factorial_ne_zero (fifth_square_primitive hq) (by omega)
  change Q^(k*k)*D m/D (m-k)=(-q)^(k*k)*P k
  induction k with
  | zero => simp [D,P,poch5,hD m (by omega)]
  | succ k ih =>
    have hj : k≤ m := by omega
    have hP : P (k+1)=P k*(1-q^(2*k+1)) := by
      dsimp only [P,Q]
      rw [fifth_pochhammer_succ,show q*(q^2)^k=q^(2*k+1) by rw [← pow_mul,pow_succ' q (2*k)]]
    have hDk : D (m-k)=D (m-(k+1))*(1-Q^(m-k)) := by
      have he := fact5_succ Q (m-(k+1))
      rwa [show m-(k+1)+1=m-k by omega] at he
    have hPow : Q^(m-k)*q^(2*k+1)=1 := by
      dsimp only [Q]
      rw [← pow_mul,← pow_add,show 2*(m-k)+(2*k+1)=2*m+1 by omega,hq.pow_eq_one]
    have hStep : Q^(2*k+1)*(1-Q^(m-k))=(-q)^(2*k+1)*(1-q^(2*k+1)) := by
      rw [fifth_negative_odd_pow,show Q^(2*k+1)=(q^(2*k+1))^2 by dsimp only [Q]; rw [← pow_mul,← pow_mul,Nat.mul_comm]]
      linear_combination (-q^(2*k+1))*hPow
    have hE : (k+1)*(k+1)=k*k+(2*k+1) := by ring
    calc
      _ = (Q^(k*k)*D m/D (m-k))*(Q^(2*k+1)*(1-Q^(m-k))) := by
        rw [hE,pow_add]
        field_simp [hD (m-k) (by omega),hD (m-(k+1)) (by omega)]
        linear_combination (Q^(k*k)*Q^(2*k+1)*D m)*hDk
      _ = _ := by rw [ih hj,hStep,hP,hE,pow_add]; ring))

private abbrev fifth_weighted_factorial_reverse {q : ℂ} {m k d : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (hk : k≤ m) :
    (q^2)^(k*k+d*k)*fact5 (q^2) m/fact5 (q^2) (m-k)=
      (-q)^(k*k+2*(d*k))*poch5 q (q^2) k := by
 aesop (add norm -1000 (by
  calc
    _ = (q^2)^(d*k)*((q^2)^(k*k)*fact5 (q^2) m/fact5 (q^2) (m-k)) := by rw [pow_add]; ring
    _ = _ := by rw [fifth_square_factorial_reverse hq hk,pow_add,pow_mul (-q) 2,neg_sq]; ring))

private noncomputable def fifthWeightedValue (q : ℂ) (m d : ℕ) : ℂ :=
  ∑ k ∈ range (m+1), (-q)^(k*k+2*(d*k))*poch5 q (q^2) k

private abbrev fifth_clear_left {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) (d : ℕ) :
    (fact5 (q^2) m)^2 * fifthFiniteLeft (q^2) m d=
      fact5 (q^2) m*fifthWeightedValue q m d := by
 aesop (add norm -1000 (by
  rw [fifthFiniteLeft,fifthWeightedValue,mul_sum,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [← fifth_weighted_factorial_reverse hq (by omega : k≤ m)]
  ring))

abbrev fifth_finite_eval_zero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    fact5 (q^2) m*fifthWeightedValue q m 0=
      ∑ k ∈ range (m+1), (-q)^(k*k)*(fifthRootB (q^2) k-fifthRootPrev (q^2) k) := by
 aesop (add norm -1000 (by
  let Q := q^2
  let D := fact5 Q
  let P := poch5 q Q
  let α := fun k => fifthRootB Q k-fifthRootPrev Q k
  have hD (i : ℕ) (hi : i≤ 2*m) : D i≠0 := fifth_root_factorial_ne_zero (fifth_square_primitive hq) (by omega)
  have hRoot := (fifth_finite_root (fifth_square_primitive hq) (fifth_root_square_norm hq)).1
  rw [← fifth_clear_left hq,hRoot,fifthFiniteRightZero,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hP : P k≠0 := fun h => hD (m+k) (by omega) (by
    rw [show D (m+k)=D m*P k from fifth_square_factorial_split hq k,h,mul_zero])
  change D m^2*(Q^(k*k)*α k/(D (m-k)*D (m+k)))=(-q)^(k*k)*α k
  rw [show D (m+k)=D m*P k from fifth_square_factorial_split hq k]
  have H := fifth_square_factorial_reverse hq (show k≤ m by omega)
  change Q^(k*k)*D m/D (m-k)=(-q)^(k*k)*P k at H
  field_simp [hD (m-k) (by omega),hD m (by omega),hP] at H ⊢
  linear_combination α k*H))

abbrev fifth_finite_signed_zero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    fact5 (q^2) m*fifthWeightedValue q m 0=
      (∑ k ∈ range m, (-q)^(k*k)*(1+q^(6*k+3))*fifthRootB (q^2) k)+
        (-q)^(m*m)*fifthRootB (q^2) m := by
 aesop (add norm -1000 (by
  rw [fifth_finite_eval_zero hq]
  simp_rw [mul_sub,sum_sub_distrib]
  rw [sum_range_succ (fun k => (-q)^(k*k)*fifthRootB (q^2) k),sum_range_succ']
  simp only [fifthRootPrev,mul_zero,add_zero]
  rw [add_comm _ ((-q)^(m*m)*fifthRootB (q^2) m),add_sub_assoc,add_comm _ ((-q)^(m*m)*fifthRootB (q^2) m),
    ← sum_sub_distrib]
  refine congrArg (fun z => (-q)^(m*m)*fifthRootB (q^2) m+z) (sum_congr rfl fun k _ => ?_)
  have hp : (-q)^((k+1)*(k+1))*(q^2)^(2*k+1)= -((-q)^(k*k)*q^(6*k+3)) := by
    rw [show (k+1)*(k+1)=k*k+(2*k+1) by ring,pow_add,fifth_negative_odd_pow,← pow_mul,
      show 2*(2*k+1)=4*k+2 by ring,show 6*k+3=2*k+1+(4*k+2) by ring,pow_add q (2*k+1)]
    ring
  rw [← mul_assoc,hp]
  ring))

abbrev fifth_finite_eval_one {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    fact5 (q^2) m*fifthWeightedValue q m 1=
      (∑ k ∈ range m, (-q)^(k*k+2*k)*(1+q^(2*k+1))*fifthRootB (q^2) k)+
        (-q)^(m*m+2*m)*fifthRootB (q^2) m := by
 aesop (add norm -1000 (by
  let Q := q^2
  let D := fact5 Q
  let P := poch5 q Q
  let B := fifthRootB Q
  have hD (i : ℕ) (hi : i≤ 2*m) : D i≠0 := fifth_root_factorial_ne_zero (fifth_square_primitive hq) (by omega)
  have hRoot := (fifth_finite_root (fifth_square_primitive hq) (fifth_root_square_norm hq)).2
  rw [← fifth_clear_left hq,hRoot,fifthFiniteRightOne,mul_add,mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    have hP : P (k+1)≠0 := fun h => hD (m+(k+1)) (by omega) (by
      rw [show D (m+(k+1))=D m*P (k+1) from fifth_square_factorial_split hq (k+1),h,mul_zero])
    have hStep : P (k+1)=P k*(1-q^(2*k+1)) := by
      dsimp only [P,Q]
      rw [fifth_pochhammer_succ,show q*(q^2)^k=q^(2*k+1) by rw [← pow_mul,pow_succ' q (2*k)]]
    have hA : 1-Q^(2*k+1)=(1-q^(2*k+1))*(1+q^(2*k+1)) := by
      dsimp only [Q]; rw [← pow_mul,show 2*(2*k+1)=(2*k+1)*2 by omega,pow_mul]; ring
    change D m^2*(Q^(k*k+k)*(1-Q^(2*k+1))*B k/(D (m-k)*D (m+k+1)))=
      (-q)^(k*k+2*k)*(1+q^(2*k+1))*B k
    rw [show m+k+1=m+(k+1) by omega,show D (m+(k+1))=D m*P (k+1) from fifth_square_factorial_split hq (k+1),hA]
    have H := fifth_weighted_factorial_reverse hq (show k≤ m by omega) (d := 1)
    change Q^(k*k+1*k)*D m/D (m-k)=(-q)^(k*k+2*(1*k))*P k at H
    simp only [one_mul] at H
    field_simp [hD (m-k) (by omega),hD m (by omega),hP] at H ⊢
    rw [hStep]
    linear_combination (1-q^(2*k+1))*(1+q^(2*k+1))*B k*H
  · change D m^2*(Q^(m*m+m)*B m/D (2*m))=(-q)^(m*m+2*m)*B m
    rw [show D (2*m)=D m*P m by rw [two_mul]; exact fifth_square_factorial_split hq m]
    have hP : P m≠0 := fun h => hD (m+m) (by omega) (by
      rw [show D (m+m)=D m*P m from fifth_square_factorial_split hq m,h,mul_zero])
    have H := fifth_weighted_factorial_reverse hq (le_refl m) (d := 1)
    change Q^(m*m+1*m)*D m/D (m-m)=(-q)^(m*m+2*(1*m))*P m at H
    simp only [one_mul,Nat.sub_self,show D 0=1 from fact5_zero Q,div_one] at H
    field_simp [hD m (by omega),hP]
    linear_combination B m*H))

end MockFifth

namespace MockFifth

open Finset

private abbrev fifth_sum_symm_int {K : Type*} [AddCommMonoid K] (r : ℕ) (f : ℤ → K) :
    (∑ j ∈ Icc (-(r:ℤ)) (r:ℤ), f j)=
      (∑ k ∈ range (r+1), f (k:ℤ))+(∑ k ∈ range r, f (-(k:ℤ)-1)) := by
 aesop (add norm -1000 (by
  let emb₁ : ℕ ↪ ℤ := ⟨(fun k => (k:ℤ)),Nat.cast_injective⟩
  let emb₂ : ℕ ↪ ℤ := ⟨(fun k => -(k:ℤ)-1),fun a b h => by
    change -(a:ℤ)-1=-(b:ℤ)-1 at h
    omega⟩
  have hdis : Disjoint ((range (r+1)).map emb₁) ((range r).map emb₂) := by
    refine disjoint_left.mpr fun x h₁ h₂ => ?_
    obtain ⟨j,_,rfl⟩ := mem_map.mp h₁
    obtain ⟨k,_,hk⟩ := mem_map.mp h₂
    change -(k:ℤ)-1=(j:ℤ) at hk
    omega
  have he : Icc (-(r:ℤ)) (r:ℤ)=(range (r+1)).map emb₁ ∪ (range r).map emb₂ := by
    ext x
    simp only [mem_Icc,mem_union,mem_map,mem_range]
    constructor
    · intro hx
      by_cases h : 0≤ x
      · exact Or.inl ⟨x.toNat,by omega,by change (x.toNat:ℤ)=x; omega⟩
      · exact Or.inr ⟨(-x-1).toNat,by omega,by change -((-x-1).toNat:ℤ)-1=x; omega⟩
    · rintro (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)
      · change -(r:ℤ)≤(k:ℤ) ∧ (k:ℤ)≤ r
        omega
      · change -(r:ℤ)≤ -(k:ℤ)-1 ∧ -(k:ℤ)-1≤ r
        omega
  rw [he,sum_union hdis,sum_map,sum_map]
  rfl))

private abbrev fifth_choose_two_quadratic (n : ℕ) : 2*n.choose 2+n=n^2 := by
 aesop (add norm -1000 (by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fifth_choose_two_succ]
    linarith [congrArg (fun x : ℕ => x+2*n+1) ih,(by ring : (n+1)^2=n^2+2*n+1)]))

private abbrev fifth_neg_pow_square (z : ℂ) (n : ℕ) : (-z)^(n^2)=(-1:ℂ)^n*z^(n^2) := by
 aesop (add norm -1000 (by
  rw [neg_eq_neg_one_mul,mul_pow]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)^2=n^2+2*n+1 by ring,pow_add (-1:ℂ) (n^2+2*n) 1,pow_add (-1:ℂ) (n^2) (2*n),
      pow_mul,ih,pow_succ (-1:ℂ) n]
    norm_num))

private noncomputable def fifthInnerZ (q : ℂ) (j : ℤ) : ℂ := (-1:ℂ)^j*q^(-(3*j^2+j))

private noncomputable def fifthOuterZ (q : ℂ) (T j : ℤ) : ℂ := (-1:ℂ)^j*q^(5*j^2+T*j)

private abbrev fifth_inner_pentagonal {q : ℂ} (r : ℕ) :
    (∑ j ∈ Icc (-(r:ℤ)) (r:ℤ), fifthInnerZ q j)=fifthPentagonalSum (q^2) r := by
 aesop (add norm -1000 (by
  have hPow (l : ℤ) (a : ℕ) (h : l=2*(a:ℤ)) : q^(-l)=((q^2)⁻¹)^a := by
    rw [h,zpow_neg,zpow_mul,zpow_natCast,inv_pow]
    rfl
  have hNat (j : ℕ) : fifthInnerZ q j=(-1:ℂ)^j*((q^2)⁻¹)^(3*j.choose 2+2*j) := by
    unfold fifthInnerZ
    rw [zpow_natCast]
    congr 1
    apply hPow
    push_cast
    have h : 2*(j.choose 2:ℤ)+(j:ℤ)=(j:ℤ)^2 := by exact_mod_cast fifth_choose_two_quadratic j
    linear_combination -3*h
  have hNeg (j : ℕ) : fifthInnerZ q (-(j:ℤ)-1)=(-1:ℂ)^(j+1)*((q^2)⁻¹)^(3*(j+1).choose 2+(j+1)) := by
    unfold fifthInnerZ
    rw [show -(j:ℤ)-1= -((j+1:ℕ):ℤ) by push_cast; ring,zpow_neg (-1:ℂ),zpow_natCast,← inv_pow,inv_neg,inv_one]
    congr 1
    apply hPow
    have h : 2*((j+1).choose 2:ℤ)+((j+1:ℕ):ℤ)=((j+1:ℕ):ℤ)^2 := by
      exact_mod_cast fifth_choose_two_quadratic (j+1)
    push_cast at h ⊢
    linear_combination -3*h
  rw [fifth_sum_symm_int, sum_range_succ',fifthPentagonalSum]
  simp_rw [hNat,hNeg]
  norm_num only [Nat.choose_zero_succ,zero_mul,mul_zero,add_zero,pow_zero,one_mul]
  rw [add_comm _ (1:ℂ),add_assoc,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by ring))

private def fifthSignZ (j : ℤ) : ℂ := if 0≤ j then 1 else -1

private def fifthConeSign (k j : ℤ) : ℂ := fifthSignZ (k+j)+fifthSignZ (k-j)

private abbrev fifth_cone_sign_pos (k : ℕ) (j : ℤ) :
    fifthConeSign k j=if -(k:ℤ)≤ j ∧ j≤(k:ℤ) then 2 else 0 := by
 aesop (add norm -1000 (by
  unfold fifthConeSign fifthSignZ
  split_ifs <;> first | omega | norm_num))

private abbrev fifth_cone_sign_neg (k : ℕ) (j : ℤ) :
    fifthConeSign (-(k:ℤ)-1) j=if -(k:ℤ)≤ j ∧ j≤(k:ℤ) then -2 else 0 := by
 aesop (add norm -1000 (by
  unfold fifthConeSign fifthSignZ
  split_ifs <;> first | omega | norm_num))

private abbrev fifth_restrict_strip (q : ℂ) {m k : ℕ} (hk : k≤ m) (a : ℂ) :
    (∑ j ∈ Icc (-(m:ℤ)) (m:ℤ), if -(k:ℤ)≤ j ∧ j≤(k:ℤ) then a*fifthInnerZ q j else 0)=
      a*fifthPentagonalSum (q^2) k := by
 aesop (add norm -1000 (by
  have he : (Icc (-(m:ℤ)) (m:ℤ)).filter (fun j => -(k:ℤ)≤ j ∧ j≤(k:ℤ))=Icc (-(k:ℤ)) (k:ℤ) := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,he,← mul_sum,fifth_inner_pentagonal]))

private noncomputable def fifthSquareSum (q : ℂ) (m : ℕ) (T : ℤ) : ℂ :=
  ∑ k ∈ Icc (-(m:ℤ)) (m:ℤ), ∑ j ∈ Icc (-(m:ℤ)) (m:ℤ),
    fifthConeSign k j*fifthOuterZ q T k*fifthInnerZ q j

private abbrev fifth_square_sum_strips (q : ℂ) (m : ℕ) (T : ℤ) :
    fifthSquareSum q m T=2*(
      (∑ k ∈ range (m+1), fifthOuterZ q T (k:ℤ)*fifthPentagonalSum (q^2) k)+
      (∑ k ∈ range m, -fifthOuterZ q T (-(k:ℤ)-1)*fifthPentagonalSum (q^2) k)) := by
 aesop (add norm -1000 (by
  unfold fifthSquareSum
  rw [fifth_sum_symm_int,mul_add,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [← mul_assoc]
    convert fifth_restrict_strip q (by omega : k≤ m) (2*fifthOuterZ q T (k:ℤ)) using 1
    exact sum_congr rfl fun j _ => by rw [fifth_cone_sign_pos]; split_ifs <;> simp
  · refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [← mul_assoc]
    convert fifth_restrict_strip q (by omega : k≤ m) (2*(-fifthOuterZ q T (-(k:ℤ)-1))) using 1
    exact sum_congr rfl fun j _ => by rw [fifth_cone_sign_neg]; split_ifs <;> ring))

private abbrev fifth_square_pos_coeff {q : ℂ} (h₀ : q≠0) (T k : ℕ) (hT : T=2 ∨ T=4) :
    fifthOuterZ q T k*fifthPentagonalSum (q^2) k=
      (-q)^(k*k+(T-2)*k)*fifthRootB (q^2) k := by
 aesop (add norm -1000 (by
  have hAr : 5*(k:ℤ)^2+(T:ℤ)*k=((k*k+(T-2)*k:ℕ):ℤ)+2*((4*k.choose 2+3*k:ℕ):ℤ) := by
    have h : 2*(k.choose 2:ℤ)+(k:ℤ)=(k:ℤ)^2 := by exact_mod_cast fifth_choose_two_quadratic k
    rcases hT with rfl|rfl <;> norm_num <;> push_cast <;> linear_combination -4*h
  rw [fifthOuterZ,hAr,zpow_add₀ h₀,zpow_mul q (2:ℤ),show q^(2:ℤ)=q^(2:ℕ) by rfl]
  simp only [zpow_natCast,fifthRootB]
  rcases hT with rfl|rfl
  · simp only [Nat.sub_self,zero_mul,add_zero,← pow_two,fifth_neg_pow_square]
    ring
  · norm_num only [show 4-2=2 by decide,← pow_two]
    rw [pow_add (-q),pow_mul (-q) 2,neg_sq,fifth_neg_pow_square,pow_add q (k^2) (2*k),pow_mul q 2 k]
    ring))

private abbrev fifth_square_neg_coeff {q : ℂ} (h₀ : q≠0) (T k : ℕ) (hT : T=2 ∨ T=4) :
    -fifthOuterZ q T (-(k:ℤ)-1)*fifthPentagonalSum (q^2) k=
      (-q)^(k*k+(T-2)*k)*q^((10-2*T)*k+(5-T))*fifthRootB (q^2) k := by
 aesop (add norm -1000 (by
  have hAr : 5*(-(k:ℤ)-1)^2+(T:ℤ)*(-(k:ℤ)-1)=
      ((k*k+(T-2)*k:ℕ):ℤ)+(((10-2*T)*k+(5-T):ℕ):ℤ)+2*((4*k.choose 2+3*k:ℕ):ℤ) := by
    have h : 2*(k.choose 2:ℤ)+(k:ℤ)=(k:ℤ)^2 := by exact_mod_cast fifth_choose_two_quadratic k
    rcases hT with rfl|rfl <;> norm_num <;> push_cast <;> linear_combination -4*h
  have hs : (-1:ℂ)^(-(k:ℤ)-1)= -(-1:ℂ)^k := by
    rw [show -(k:ℤ)-1= -((k+1:ℕ):ℤ) by push_cast; ring,zpow_neg,zpow_natCast,← inv_pow,inv_neg,inv_one,pow_succ]
    ring
  rw [fifthOuterZ,hs,hAr,zpow_add₀ h₀,zpow_add₀ h₀,zpow_mul q (2:ℤ),show q^(2:ℤ)=q^(2:ℕ) by rfl]
  simp only [zpow_natCast,fifthRootB]
  rcases hT with rfl|rfl
  · simp only [Nat.sub_self,zero_mul,add_zero,← pow_two,fifth_neg_pow_square]
    ring
  · norm_num only [show 4-2=2 by decide,← pow_two]
    rw [pow_add (-q),pow_mul (-q) 2,neg_sq,fifth_neg_pow_square,pow_add q (k^2) (2*k),pow_mul q 2 k]
    ring))

abbrev fifth_finite_square {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) (T : ℕ) (hT : T=2 ∨ T=4) :
    fifthSquareSum q m T=2*(fact5 (q^2) m*fifthWeightedValue q m ((T-2)/2)) := by
 aesop (add norm -1000 (by
  have h₀ : q≠0 := by
    intro h
    have H := hq.pow_eq_one
    rw [h,zero_pow (by omega)] at H
    norm_num at H
  rw [fifth_square_sum_strips]
  simp_rw [fifth_square_pos_coeff h₀ T _ hT,fifth_square_neg_coeff h₀ T _ hT]
  congr 1
  rcases hT with rfl|rfl
  · rw [show (2-2)/2=0 by decide,fifth_finite_signed_zero hq]
    norm_num only [Nat.sub_self,zero_mul,add_zero,show 10-2*2=6 by decide,show 5-2=3 by decide]
    rw [sum_range_succ,add_right_comm,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  · rw [show (4-2)/2=1 by decide,fifth_finite_eval_one hq]
    norm_num only [show 4-2=2 by decide,show 10-2*4=2 by decide,show 5-4=1 by decide]
    rw [sum_range_succ,add_right_comm,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by ring))

end MockFifth

namespace MockFifth

open Finset

private abbrev fifth_quad_shift {A K : Type*} [CommRing A] [Fintype A] [CommRing K]
    (χ : AddChar A K) (a c : A) :
    (∑ x : A, χ (a*(x+c)^2))=∑ x : A, χ (a*x^2) := by
  exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

abbrev fifth_quad_gauss {A K : Type*} [CommRing A] [Fintype A] [DecidableEq A] [CommRing K] [IsDomain K]
    (χ : AddChar A K) (hχ : χ.IsPrimitive) (a : A) (ha : IsUnit (2*a)) :
    (∑ x : A, χ (a*x^2))*(∑ y : A, χ (-a*y^2))=(Fintype.card A : K) := by
 aesop (add norm -1000 (by
  classical
  calc
    _ = ∑ y : A, ∑ x : A, χ (a*(x^2-y^2)) := by
      rw [mul_comm,sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [show a*(x^2-y^2)=(-a*y^2)+(a*x^2) by ring,χ.map_add_eq_mul]
    _ = ∑ y : A, ∑ x : A, χ (a*((x+y)^2-y^2)) := by
      refine sum_congr rfl fun y _ => ?_
      symm
      exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun _ => rfl)
    _ = ∑ x : A, χ (a*x^2)*(∑ y : A, χ (y*(2*a*x))) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [show a*((x+y)^2-y^2)=a*x^2+y*(2*a*x) by ring,χ.map_add_eq_mul]
    _ = _ := by
      simp_rw [AddChar.sum_mulShift _ hχ]
      have hz (x : A) : 2*a*x=0 ↔ x=0 := by
        constructor
        · intro h
          exact ha.mul_right_injective (h.trans (mul_zero _).symm)
        · rintro rfl
          simp
      simp [hz,apply_ite]))

private abbrev fifth_character_coefficient {A I K : Type*} [CommRing A] [Fintype A] [DecidableEq A]
    [Fintype I] [CommRing K] [IsDomain K] (χ : AddChar A K) (hχ : χ.IsPrimitive)
    (f : I → A) (a : I → K) (b : A) :
    (∑ t : A, (∑ i, a i*χ (t*f i))*χ (t*(-b)))=
      (∑ i, if f i=b then a i else 0)*(Fintype.card A : K) := by
 aesop (add norm -1000 (by
  classical
  simp_rw [sum_mul,mul_assoc,← χ.map_add_eq_mul,← mul_add,← sub_eq_add_neg]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,AddChar.sum_mulShift (f i-b) hχ]
  simp only [sub_eq_zero]
  split_ifs <;> simp))

abbrev fifth_project_coordinate {A I K : Type*} [CommRing A] [Fintype A] [DecidableEq A]
    [Fintype I] [Field K] (χ : AddChar A K) (hχ : χ.IsPrimitive) (hcard : (Fintype.card A : K)≠0)
    (f : I → A) (a : I → K) (target missing : A) (hm : ∀ i, f i≠missing)
    (hs : ∀ t, χ (t*(-target))≠χ (t*(-missing)) → ∑ i, a i*χ (t*f i)=0) :
    (∑ i, if f i=target then a i else 0)=0 := by
 aesop (add norm -1000 (by
  classical
  have h : (∑ t : A, (∑ i, a i*χ (t*f i))*(χ (t*(-target))-χ (t*(-missing))))=0 :=
    sum_eq_zero fun t _ => by
      by_cases ht : χ (t*(-target))=χ (t*(-missing))
      · rw [ht,sub_self,mul_zero]
      · rw [hs t ht,zero_mul]
  simp_rw [mul_sub,sum_sub_distrib,fifth_character_coefficient χ hχ f a] at h
  simpa [hm,hcard] using h))

abbrev fifth_phase_shift {A : Type*} [CommRing A] (T u b : A) (hb : 3*b=1) :
    -60*u^2-(12*T+20)*u-(T+1)^2=
      -60*(u+b)^2-(12*T-20)*(u+b)-(T-1)^2 := by
  linear_combination (40*u+20*b+4*T)*hb

abbrev fifth_phase_reflect {A : Type*} [CommRing A] (T u b : A) (hb : 5*b=T) :
    -60*u^2-(12*T+20)*u-(T+1)^2=
      -60*(-b-u)^2-(12*T-20)*(-b-u)-(T-1)^2 := by
  linear_combination (24*u+12*b+4)*hb

private def fifthSquarePhase {A : Type*} [CommRing A] (T k j : A) : A :=
  5*k^2+T*k-3*j^2-j

private def phase5 {A : Type*} [CommRing A] (T s u : A) : A :=
  -60*u^2-(12*T+20*s)*u-(T+s)^2

private abbrev fifth_complete_fiber {A : Type*} [CommRing A]
    (T s u k b : A) (h₄ : 4*b=1) (hs : s=1 ∨ s= -1) :
    8*fifthSquarePhase T k (s*(u-k))=16*(k+b*(T+s+6*u))^2+phase5 T s u := by
 aesop (add norm -1000 (by
  have h : 8*fifthSquarePhase T k (s*(u-k))=
      16*k^2+8*(T+s+6*u)*k+(-24*u^2-8*s*u) := by
    rcases hs with rfl|rfl <;> unfold fifthSquarePhase <;> ring
  rw [h]
  unfold phase5
  linear_combination -(8*(T+s+6*u)*k+(4*b+1)*(T+s+6*u)^2)*h₄))

abbrev fifth_collapse_fiber {A K : Type*} [CommRing A] [Fintype A] [CommRing K]
    (χ : AddChar A K) (T s b : A) (h₄ : 4*b=1) (hs : s=1 ∨ s= -1) (w : A → K) :
    (∑ k : A, ∑ j : A, w (k+s*j)*χ (8*fifthSquarePhase T k j))=
      (∑ k : A, χ (16*k^2))*(∑ u : A, w u*χ (phase5 T s u)) := by
 aesop (add norm -1000 (by
  have hInv (k j : A) : s*(k+s*j-k)=j := by rcases hs with rfl|rfl <;> ring
  have hInv' (k u : A) : k+s*(s*(u-k))=u := by rcases hs with rfl|rfl <;> ring
  calc
    _ = ∑ k : A, ∑ u : A, w u*χ (8*fifthSquarePhase T k (s*(u-k))) := by
      refine sum_congr rfl fun k _ => ?_
      let e : A ≃ A := ⟨(fun j => k+s*j),(fun u => s*(u-k)),hInv k,hInv' k⟩
      apply Fintype.sum_equiv e
      intro j
      change w (k+s*j)*χ (8*fifthSquarePhase T k j)=w (k+s*j)*χ (8*fifthSquarePhase T k (s*(k+s*j-k)))
      rw [hInv]
    _ = ∑ u : A, (∑ k : A, χ (16*k^2))*(w u*χ (phase5 T s u)) := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      calc
        _ = ∑ k : A, χ (16*(k+b*(T+s+6*u))^2)*(w u*χ (phase5 T s u)) := by
          refine sum_congr rfl fun k _ => ?_
          rw [fifth_complete_fiber T s u k b h₄ hs,χ.map_add_eq_mul]
          ring
        _ = _ := by rw [← sum_mul,fifth_quad_shift]
    _ = _ := (mul_sum _ _ _).symm))

end MockFifth

namespace MockFifth

open Finset

private abbrev fifth_sum_cast_interval {K : Type*} [AddCommMonoid K] (m : ℕ)
    (f : ZMod (2*m+1) → K) :
    (∑ k ∈ Icc (-(m:ℤ)) (m:ℤ), f (k:ZMod (2*m+1)))=∑ u, f u := by
 aesop (add norm -1000 (by
  let N := 2*m+1
  letI : NeZero N := ⟨by dsimp [N]; omega⟩
  change (∑ k ∈ Icc (-(m:ℤ)) (m:ℤ), f (k:ZMod N))=∑ u : ZMod N, f u
  apply sum_bij (fun (k : ℤ) _ => (k:ZMod N))
  · intro k _
    exact mem_univ _
  · intro a ha b hb h
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    have h' : (((a+(m:ℤ)):ℤ):ZMod N)=(((b+(m:ℤ)):ℤ):ZMod N) := by simp only [Int.cast_add,h]
    rw [ZMod.intCast_eq_intCast_iff',Int.emod_eq_of_lt (by omega) (by dsimp [N]; omega),
      Int.emod_eq_of_lt (by omega) (by dsimp [N]; omega)] at h'
    omega
  · intro u _
    let v : ZMod N := u+(m:ℕ)
    have hv := ZMod.val_lt v
    refine ⟨(v.val:ℤ)-(m:ℤ),mem_Icc.mpr ⟨by have := Nat.zero_le v.val; omega,by dsimp [N] at hv; omega⟩,?_⟩
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,v,add_sub_cancel_right]
  · intros
    rfl))

private abbrev fifth_char_int {n : ℕ} [NeZero n] {z : ℂ} (hz : z^n=1) (e : ℤ) :
    AddChar.zmodChar n hz (e:ZMod n)=z^e := by
 aesop (add norm -1000 (by
  have h₀ : z≠0 := by
    intro h
    rw [h,zero_pow (NeZero.ne n)] at hz
    norm_num at hz
  rw [AddChar.zmodChar_apply,← zpow_natCast,ZMod.val_intCast]
  conv_rhs => rw [← Int.emod_add_mul_ediv e (n:ℤ)]
  rw [zpow_add₀ h₀,zpow_mul,zpow_natCast,hz,one_zpow,mul_one]))

private noncomputable def fifthAlternating {n : ℕ} (u : ZMod n) : ℂ := (-1:ℂ)^u.val

private abbrev fifth_sign_representative {m : ℕ} (s : ℤ)
    (hl : -((2*m+1:ℕ):ℤ)< s) (hr : s<((2*m+1:ℕ):ℤ)) :
    fifthSignZ s*(-1:ℂ)^s=fifthAlternating (s:ZMod (2*m+1)) := by
  let N := 2*m+1
  letI : NeZero N := ⟨by dsimp [N]; omega⟩
  change fifthSignZ s*(-1:ℂ)^s=fifthAlternating (s:ZMod N)
  rw [fifthAlternating,← zpow_natCast,ZMod.val_intCast]
  by_cases h : 0≤ s
  · rw [Int.emod_eq_of_lt h hr,fifthSignZ,if_pos h,one_mul]
  · have hmod : s%(N:ℤ)=s+(N:ℤ) := by
      have H : (s+(N:ℤ))%(N:ℤ)=s%(N:ℤ) := Int.add_emod_right _ _
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at H
      exact H.symm
    have hpow : (-1:ℂ)^N= -1 := (show Odd N from ⟨m,rfl⟩).neg_one_pow
    rw [hmod,zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_natCast,hpow,fifthSignZ,if_neg h,mul_comm]

private abbrev fifth_sign_difference (k j : ℤ) : (-1:ℂ)^(k-j)=(-1:ℂ)^(k+j) := by
  rw [sub_eq_add_neg,zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_add₀ (by norm_num : (-1:ℂ)≠0),
    zpow_neg (-1:ℂ),← inv_zpow,inv_neg,inv_one]

private abbrev fifth_phase_factors {q z : ℂ} {n : ℕ} [NeZero n] (hz : z^n=1) (he : z^8=q)
    (T k j : ℤ) :
    fifthOuterZ q T k*fifthInnerZ q j=(-1:ℂ)^(k+j)*AddChar.zmodChar n hz
      (8*fifthSquarePhase (T:ZMod n) (k:ZMod n) (j:ZMod n)) := by
 aesop (add norm -1000 (by
  have hz₀ : z≠0 := by
    intro h
    rw [h,zero_pow (NeZero.ne n)] at hz
    norm_num at hz
  have hq₀ : q≠0 := he ▸ pow_ne_zero 8 hz₀
  have hPhase : q^(fifthSquarePhase T k j)=AddChar.zmodChar n hz
      (8*fifthSquarePhase (T:ZMod n) (k:ZMod n) (j:ZMod n)) := by
    have h := fifth_char_int hz (8*fifthSquarePhase T k j)
    simp only [fifthSquarePhase,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_sub,Int.cast_pow] at h ⊢
    rw [zpow_mul,show z^(8:ℤ)=z^(8:ℕ) by rfl,he] at h
    exact h.symm
  unfold fifthOuterZ fifthInnerZ
  rw [mul_mul_mul_comm,← zpow_add₀ (by norm_num : (-1:ℂ)≠0),← zpow_add₀ hq₀]
  rw [show 5*k^2+T*k+-(3*j^2+j)=fifthSquarePhase T k j by unfold fifthSquarePhase; ring,hPhase]))

private abbrev fifth_square_character {q z : ℂ} {m : ℕ} (hz : z^(2*m+1)=1) (he : z^8=q) (T : ℤ) :
    fifthSquareSum q m T=
    (∑ k : ZMod (2*m+1), AddChar.zmodChar (2*m+1) hz (16*k^2))*
      ((∑ u : ZMod (2*m+1), fifthAlternating u*AddChar.zmodChar (2*m+1) hz (phase5 (T:ZMod (2*m+1)) 1 u))+
       (∑ u : ZMod (2*m+1), fifthAlternating u*AddChar.zmodChar (2*m+1) hz (phase5 (T:ZMod (2*m+1)) (-1) u))) := by
 aesop (add norm -1000 (by
  let N := 2*m+1
  letI : NeZero N := ⟨by dsimp [N]; omega⟩
  let A := ZMod N
  let χ := AddChar.zmodChar N hz
  let g := fun (s k j : A) => fifthAlternating (k+s*j)*χ (8*fifthSquarePhase (T:A) k j)
  have hs (k j : ℤ) (hk : k∈Icc (-(m:ℤ)) (m:ℤ)) (hj : j∈Icc (-(m:ℤ)) (m:ℤ)) :
      fifthConeSign k j*fifthOuterZ q T k*fifthInnerZ q j=g 1 (k:A) (j:A)+g (-1) (k:A) (j:A) := by
    have hK := mem_Icc.mp hk
    have hJ := mem_Icc.mp hj
    let v := χ (8*fifthSquarePhase (T:A) (k:A) (j:A))
    have hP : fifthOuterZ q T k*fifthInnerZ q j=(-1:ℂ)^(k+j)*v := fifth_phase_factors hz he T k j
    calc
      _ = (fifthSignZ (k+j)*(-1:ℂ)^(k+j))*v+(fifthSignZ (k-j)*(-1:ℂ)^(k-j))*v := by
        rw [fifth_sign_difference,fifthConeSign,mul_assoc,hP]
        ring
      _ = _ := by
        rw [fifth_sign_representative (m := m) (k+j) (by omega) (by omega),
          fifth_sign_representative (m := m) (k-j) (by omega) (by omega)]
        simp only [g,v,Int.cast_add,Int.cast_sub,Int.cast_neg,one_mul,neg_one_mul,sub_eq_add_neg]
  have h4 : IsUnit (4:A) := by
    have h2 : IsUnit (2:A) := by
      simpa using (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 ⟨m,rfl⟩)
    simpa only [show (2:A)^2=4 by norm_num] using h2.pow 2
  obtain ⟨u,hu⟩ := h4
  let b : A := (↑u⁻¹:A)
  have hB : (4:A)*b=1 := by rw [← hu]; exact u.mul_inv
  unfold fifthSquareSum
  calc
    _ = ∑ k ∈ Icc (-(m:ℤ)) (m:ℤ), ∑ j ∈ Icc (-(m:ℤ)) (m:ℤ), (g 1 (k:A) (j:A)+g (-1) (k:A) (j:A)) :=
      sum_congr rfl fun k hk => sum_congr rfl fun j hj => hs k j hk hj
    _ = ∑ k : A, ∑ j : A, (g 1 k j+g (-1) k j) := by
      have h (k : ℤ) := fifth_sum_cast_interval m (fun j : A => g 1 (k:A) j+g (-1) (k:A) j)
      simp_rw [h]
      exact fifth_sum_cast_interval m (fun k : A => ∑ j : A, (g 1 k j+g (-1) k j))
    _ = _ := by
      simp_rw [sum_add_distrib]
      dsimp only [g]
      rw [fifth_collapse_fiber χ (T:A) 1 b hB (Or.inl rfl),
        fifth_collapse_fiber χ (T:A) (-1) b hB (Or.inr rfl),← mul_add]))

abbrev fifth_finite_gauss {q z : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (hz : z^(2*m+1)=1) (he : z^8=q) (T : ℕ) (hT : T=2 ∨ T=4) :
    2*(fact5 (q^2) m*fifthWeightedValue q m ((T-2)/2))=
      (∑ k : ZMod (2*m+1), AddChar.zmodChar (2*m+1) hz (16*k^2))*
        ((∑ u : ZMod (2*m+1), fifthAlternating u*AddChar.zmodChar (2*m+1) hz (phase5 (T:ZMod (2*m+1)) 1 u))+
         (∑ u : ZMod (2*m+1), fifthAlternating u*AddChar.zmodChar (2*m+1) hz (phase5 (T:ZMod (2*m+1)) (-1) u))) := by
 aesop (add norm -1000 (by
  rw [← fifth_finite_square hq T hT]
  simpa only [Int.cast_natCast] using fifth_square_character hz he (T:ℤ)))

end MockFifth

namespace MockFifth

open Finset Polynomial

private abbrev fifth_primitive_mul {x y : ℂ} {m n : ℕ}
    (hx : IsPrimitiveRoot x m) (hy : IsPrimitiveRoot y n) (hc : m.Coprime n) :
    IsPrimitiveRoot (x*y) (m*n) := by
 aesop (add norm -1000 (by
  constructor
  · rw [mul_pow,pow_mul x m n,Nat.mul_comm m n,pow_mul y n m,hx.pow_eq_one,hy.pow_eq_one,one_pow,one_pow,mul_one]
  · intro k hk
    have ha := congrArg (fun x : ℂ => x^n) hk
    have hb := congrArg (fun x : ℂ => x^m) hk
    simp only [mul_pow,one_pow] at ha hb
    rw [← pow_mul y k n,Nat.mul_comm k n,pow_mul,hy.pow_eq_one,one_pow,mul_one,← pow_mul] at ha
    rw [← pow_mul x k m,Nat.mul_comm k m,pow_mul,hx.pow_eq_one,one_pow,one_mul,← pow_mul] at hb
    exact hc.mul_dvd_of_dvd_of_dvd (hc.dvd_of_dvd_mul_right (hx.dvd_of_pow_eq_one _ ha))
      (hc.symm.dvd_of_dvd_mul_right (hy.dvd_of_pow_eq_one _ hb))))

private abbrev fifth_root_linear_transfer {I : Type*} [Fintype I] {n : ℕ} (hn : 0< n)
    {q z : ℂ} (hq : IsPrimitiveRoot q n) (hz : IsPrimitiveRoot z n) (a f : I → ℤ)
    (h : ∑ i, (a i:ℂ)*q^(f i)=0) : ∑ i, (a i:ℂ)*z^(f i)=0 := by
 aesop (add norm -1000 (by
  letI : NeZero n := ⟨hn.ne'⟩
  let P : Polynomial ℤ := ∑ i, C (a i)*X^((f i:ZMod n).val)
  have he (w : ℂ) (hw : w^n=1) : P.eval₂ (Int.castRingHom ℂ) w=∑ i, (a i:ℂ)*w^(f i) := by
    dsimp only [P]
    rw [eval₂_finset_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    rw [← AddChar.zmodChar_apply hw (f i:ZMod n),fifth_char_int]
    rfl
  have hd : cyclotomic n ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hq hn]
    apply minpoly.isIntegrallyClosed_dvd (hq.isIntegral hn)
    rw [aeval_def,show algebraMap ℤ ℂ=Int.castRingHom ℂ from Subsingleton.elim _ _,he q hq.pow_eq_one,h]
  obtain ⟨R,hR⟩ := hd
  have hh : (cyclotomic n ℤ).eval₂ (Int.castRingHom ℂ) z=0 := by
    rw [eval₂_eq_eval_map,map_cyclotomic_int]
    exact hz.isRoot_cyclotomic hn
  rw [← he z hz.pow_eq_one,hR,eval₂_mul,hh,zero_mul]))

private abbrev fifth_project_prime {I : Type*} [Fintype I] {p a n : ℕ}
    (hp : p.Prime) (hc : p.Coprime n) (hn : 0< n) (f : I → ℤ) (w : I → ℂ)
    (target missing c : ZMod (p^(a+1))) (hmissing : missing=target+(↑(p^a):ZMod (p^(a+1)))*c)
    (hm : ∀ i, (f i : ZMod (p^(a+1)))≠missing)
    (h : ∀ z : ℂ, IsPrimitiveRoot z (p^(a+1)*n) → ∑ i, w i*z^(f i)=0) :
    ∀ η : ℂ, IsPrimitiveRoot η n → (∑ i, if (f i:ZMod (p^(a+1)))=target then w i*η^(f i) else 0)=0 := by
 aesop (add norm -1000 (by
  classical
  intro η hη
  let N := p^(a+1)
  letI : NeZero N := ⟨pow_ne_zero _ hp.ne_zero⟩
  let ξ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/(N:ℂ))
  have hξ : IsPrimitiveRoot ξ N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  let χ := AddChar.zmodChar N hξ.pow_eq_one
  apply fifth_project_coordinate χ (AddChar.zmodChar_primitive_of_primitive_root N hξ)
    (by rw [ZMod.card]; exact_mod_cast NeZero.ne N) (fun i => (f i:ZMod N)) _ target missing hm
  intro t hne
  have ht : ¬p∣t.val := by
    rintro ⟨k,hk⟩
    have hz : t*(↑(p^a):ZMod N)=0 := by
      rw [← ZMod.natCast_zmod_val t,← Nat.cast_mul,hk,show p*k*p^a=N*k by dsimp [N]; rw [pow_succ]; ring]
      simp
    apply hne
    congr 1
    simp only [hmissing,neg_add,mul_add,mul_neg,← mul_assoc,hz,zero_mul,neg_zero,add_zero]
  have ht' : t.val.Coprime N := ((hp.coprime_iff_not_dvd).2 ht).symm.pow_right _
  have hprim := fifth_primitive_mul (hξ.pow_of_coprime t.val ht') hη (hc.pow_left (a+1))
  have hSum := h _ hprim
  rw [← hSum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [χ]
  have hPow : AddChar.zmodChar N hξ.pow_eq_one (t*(f i:ZMod N))=(ξ^t.val)^(f i) := by
    nth_rw 1 [← ZMod.natCast_zmod_val t]
    rw [← Int.cast_natCast,← Int.cast_mul,fifth_char_int,zpow_mul,zpow_natCast]
  rw [hPow,mul_zpow]
  ring))

private abbrev fifth_prime_power_dvd_square {p : ℕ} (hp : p.Prime) (a x : ℕ) :
    p^a ∣ x^2 ↔ p^((a+1)/2) ∣ x := by
 aesop (add norm -1000 (by
  by_cases hx : x=0
  · simp [hx]
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hx),hp.pow_dvd_iff_le_factorization hx,
    Nat.factorization_pow]
  change a≤ 2*x.factorization p ↔ (a+1)/2≤ x.factorization p
  omega))

private abbrev fifth_scaled_modEq {a b x y : ℕ} (ha : 0< a) :
    a*x ≡ a*y [MOD a*b] ↔ x ≡ y [MOD b] := by
 aesop (add norm -1000 (by
  change (a*x)%(a*b)=(a*y)%(a*b) ↔ x%b=y%b
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact ⟨Nat.eq_of_mul_eq_mul_left ha,congrArg (a*·)⟩))

private abbrev fifth_missing_square {p : ℕ} (hp : p.Prime) (hp₂ : p≠2) (a : ℕ) :
    ∃ b : ℕ, ∀ x : ℕ, (x:ZMod (p^(a+1)))^2≠(↑(p^a*b):ZMod (p^(a+1))) := by
 aesop (add norm -1000 (by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,hw⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  let b := w.val
  have hb : (b:ZMod p)=w := ZMod.natCast_zmod_val w
  refine ⟨b,fun x hx => ?_⟩
  rw [← Nat.cast_pow,ZMod.natCast_eq_natCast_iff] at hx
  have hd := hx.of_dvd (pow_dvd_pow p (by omega : a≤ a+1))
  have hdvd : p^a∣x^2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    change x^2%p^a=(p^a*b)%p^a at hd
    simpa using hd
  obtain ⟨y,hy⟩ := (fifth_prime_power_dvd_square hp a x).1 hdvd
  rw [hy,mul_pow,← pow_mul] at hx
  rcases Nat.even_or_odd a with ⟨d,hd⟩|⟨d,hd⟩
  · rw [show (a+1)/2*2=a by omega,pow_succ] at hx
    have hh := (fifth_scaled_modEq (pow_pos hp.pos _)).1 hx
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).2 hh
    rw [Nat.cast_pow,hb] at hz
    exact hw ⟨(y:ZMod p),by simpa [pow_two,eq_comm] using hz⟩
  · rw [show (a+1)/2*2=a+1 by omega,pow_succ] at hx
    rw [show p^a*p*y^2=p^a*(p*y^2) by ring] at hx
    have hh := (fifth_scaled_modEq (pow_pos hp.pos _)).1 hx
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).2 hh
    rw [Nat.cast_mul,ZMod.natCast_self,zero_mul,hb] at hz
    exact hw ⟨0,by simp [← hz]⟩))

private abbrev fifth_project_square_prime {I : Type*} [Fintype I] {p a n : ℕ}
    (hp : p.Prime) (hp₂ : p≠2) (hp₁₅ : ¬p∣15) (hc : p.Coprime n) (hn : 0< n)
    (f : I → ℤ) (w : I → ℂ) (center : I → ℕ) (offset : ℤ)
    (hCenter : ∀ i, 15*f i+offset= -((center i:ℤ)^2))
    (h : ∀ z : ℂ, IsPrimitiveRoot z (p^(a+1)*n) → ∑ i, w i*z^(f i)=0) :
    ∀ η : ℂ, IsPrimitiveRoot η n → (∑ i, if p^((a+2)/2) ∣ center i then w i*η^(f i) else 0)=0 := by
 aesop (add norm -1000 (by
  classical
  let N := p^(a+1)
  let R := ZMod N
  have h15 : IsUnit (15:R) := by
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (show 0< a+1 by omega) (a := 15)).2 hp₁₅
  obtain ⟨b,hB⟩ := fifth_missing_square hp hp₂ a
  let v : R := (15:R)⁻¹
  have hv : (15:R)*v=1 := ZMod.mul_inv_of_unit _ h15
  let target := -(offset:R)*v
  let missing := target-(↑(p^a):R)*((b:R)*v)
  have ht : 15*target= -(offset:R) := by dsimp only [target]; linear_combination -(offset:R)*hv
  have hm : 15*missing= -(offset:R)-(↑(p^a*b):R) := by
    dsimp only [missing]
    rw [Nat.cast_mul]
    linear_combination ht-(↑(p^a):R)*(b:R)*hv
  have hC (i : I) : 15*(f i:R)+(offset:R)= -((center i:R)^2) := by
    have he := congrArg (Int.castRingHom R) (hCenter i)
    rw [map_add,map_mul,map_neg,map_pow] at he
    change ((15:ℤ):R)*(f i:R)+(offset:R)= -(((center i:ℤ):R)^2) at he
    simpa only [Int.cast_ofNat,Int.cast_natCast] using he
  have hMiss (i : I) : (f i:R)≠missing := by
    intro hEq
    have hSq := hC i
    rw [hEq,hm] at hSq
    exact hB (center i) (by linear_combination hSq)
  have hEq (i : I) : (f i:R)=target ↔ p^((a+2)/2)∣center i := by
    rw [← fifth_prime_power_dvd_square hp (a+1),← ZMod.natCast_eq_zero_iff (b := N)]
    rw [Nat.cast_pow]
    constructor
    · intro he
      have hSq := hC i
      rw [he,ht] at hSq
      linear_combination hSq
    · intro he
      apply h15.mul_right_injective
      change 15*(f i:R)=15*target
      rw [ht]
      linear_combination hC i - he
  have hM : missing=target+(↑(p^a):R)*(-(b:R)*v) := by dsimp only [missing]; ring
  simpa only [hEq] using fifth_project_prime hp hc hn f w target missing (-(b:R)*v) hM hMiss h))

private abbrev fifth_project_ordinary {I : Type*} [Fintype I] (M E : ℕ) (hM₀ : 0< M) (hE₀ : 0< E)
    (hME : E.Coprime M) (hMO : M.Coprime 30) (f : I → ℤ) (center : I → ℕ) (offset : ℤ)
    (hCenter : ∀ i, 15*f i+offset= -((center i:ℤ)^2)) (w : I → ℂ)
    (h : ∀ z : ℂ, IsPrimitiveRoot z (E*M) → ∑ i, w i*z^(f i)=0) :
    ∃ D, D∣M ∧ ∀ η : ℂ, IsPrimitiveRoot η E → (∑ i, if D∣center i then w i*η^(f i) else 0)=0 := by
 aesop (add norm -1000 (by
  classical
  induction M using Nat.strong_induction_on generalizing w with
  | h M ih =>
    by_cases hOne : M=1
    · subst M
      exact ⟨1,dvd_refl 1,fun η hη => by simpa using h η (by simpa using hη)⟩
    obtain ⟨p,hp,hpM⟩ := Nat.exists_prime_and_dvd hOne
    obtain ⟨a,R,hpR,hM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM₀.ne' p hp.ne_one
    cases a with
    | zero => exact (hpR (by rw [hM] at hpM; simpa using hpM)).elim
    | succ a =>
      have hp30 : ¬p∣30 := hp.coprime_iff_not_dvd.mp (hMO.coprime_dvd_left hpM)
      have hp₂ : p≠2 := by intro hh; subst p; exact hp30 (by decide)
      have hp₁₅ : ¬p∣15 := fun hh => hp30 (hh.trans (by decide : 15∣30))
      have hpE : p.Coprime E := (hME.coprime_dvd_right hpM).symm
      have hpR' : p.Coprime R := hp.coprime_iff_not_dvd.mpr hpR
      have hRM : R∣M := hM.symm ▸ dvd_mul_left R (p^(a+1))
      have hR₀ : 0< R := by
        by_contra! hh
        have hRz : R=0 := by omega
        simp [hRz] at hM
        omega
      have hlt : R< M := by
        rw [hM]
        have hp' : 1< p^(a+1) := one_lt_pow₀ hp.one_lt (by omega)
        have he := Nat.mul_le_mul_right R hp'
        nlinarith
      let d := p^((a+2)/2)
      let weight := fun i => if d∣center i then w i else 0
      have hProj : ∀ z : ℂ, IsPrimitiveRoot z (E*R) → ∑ i, weight i*z^(f i)=0 := by
        have H := fifth_project_square_prime hp hp₂ hp₁₅ (hpE.mul_right hpR') (Nat.mul_pos hE₀ hR₀)
          f w center offset hCenter (a := a) (fun z hz => h z (by rwa [hM,mul_left_comm E]))
        simpa only [d,weight,ite_mul,zero_mul] using H
      obtain ⟨D,hDR,hFinal⟩ := ih R hlt hR₀ (hME.coprime_dvd_right hRM) (hMO.coprime_dvd_left hRM) weight hProj
      have hdD : d.Coprime D := (hpR'.pow_left _).coprime_dvd_right hDR
      have hdP : d∣p^(a+1) := pow_dvd_pow p (by omega)
      refine ⟨d*D,hM.symm ▸ Nat.mul_dvd_mul hdP hDR,fun η hη => ?_⟩
      calc
        _ = ∑ i, if D∣center i then weight i*η^(f i) else 0 := by
          refine sum_congr rfl fun i _ => ?_
          have hdEq : d*D∣center i ↔ d∣center i ∧ D∣center i :=
            ⟨fun hh => ⟨(dvd_mul_right d D).trans hh,(dvd_mul_left D d).trans hh⟩,
             fun hh => hdD.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
          simp only [weight,hdEq,ite_mul,zero_mul]
          split_ifs <;> tauto
        _ = _ := hFinal η hη))

end MockFifth

namespace MockFifth

open Finset

private abbrev fifth_project_lower_phase {I : Type*} [Fintype I] {r L : ℕ} (hr : 0< r) (hL : 0< L)
    (hRad : ∀ p : ℕ, p.Prime → p∣r*L → p∣r) (f : I → ℤ) (w : I → ℂ)
    (h : ∀ z : ℂ, IsPrimitiveRoot z (r*L) → ∑ i, w i*z^(f i)=0)
    {η : ℂ} (hη : IsPrimitiveRoot η (r*L)) (e : ZMod L) :
    (∑ i, if (f i:ZMod L)=e then w i*η^(f i) else 0)=0 := by
 aesop (add norm -1000 (by
  classical
  letI : NeZero L := ⟨hL.ne'⟩
  have hηr : IsPrimitiveRoot (η^r) L := IsPrimitiveRoot.pow (Nat.mul_pos hr hL) hη rfl
  let χ := AddChar.zmodChar L hηr.pow_eq_one
  let a := fun i => w i*η^(f i)
  have hSum (t : ZMod L) : (∑ i, a i*χ (t*(f i:ZMod L)))=0 := by
    have hc : (1+r*t.val).Coprime (r*L) := by
      by_contra hh
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hh
      have hpr := hRad p hp (hd.trans (Nat.gcd_dvd_right (1+r*t.val) (r*L)))
      have hpd := hd.trans (Nat.gcd_dvd_left (1+r*t.val) (r*L))
      have hOne := Nat.dvd_sub hpd (hpr.trans (dvd_mul_right r t.val))
      rw [show 1+r*t.val-r*t.val=1 by omega] at hOne
      exact hp.ne_one (Nat.dvd_one.mp hOne)
    have hV := h _ (hη.pow_of_coprime (1+r*t.val) hc)
    calc
      _ = ∑ i, w i*(η^(1+r*t.val))^(f i) := by
        refine sum_congr rfl fun i _ => ?_
        have hPow : χ (t*(f i:ZMod L))=((η^r)^t.val)^(f i) := by
          dsimp only [χ]
          nth_rw 1 [← ZMod.natCast_zmod_val t]
          rw [← Int.cast_natCast,← Int.cast_mul,fifth_char_int,zpow_mul,zpow_natCast]
        rw [hPow,pow_add,pow_one,pow_mul,mul_zpow]
        dsimp only [a]
        ring
      _ = _ := hV
  have hc := fifth_character_coefficient χ (AddChar.zmodChar_primitive_of_primitive_root L hηr)
    (fun i => (f i:ZMod L)) a e
  simp only [hSum,zero_mul,sum_const_zero,ZMod.card] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_right (by exact_mod_cast hL.ne')))

private abbrev fifth_center_canonical {D : ℕ} (hD : 0< D) (hc : (30:ℕ).Coprime D) (A : ℕ) :
    ∃ c< D, ∀ u : ℕ, (D∣30*u+A) ↔ u%D=c := by
 aesop (add norm -1000 (by
  letI : NeZero D := ⟨hD.ne'⟩
  let R := ZMod D
  let v : R := (30:R)⁻¹
  have h30 : IsUnit (30:R) := by simpa using (ZMod.isUnit_iff_coprime 30 D).2 hc
  have hv : (30:R)*v=1 := ZMod.mul_inv_of_unit _ h30
  let z := -(A:R)*v
  have hz : 30*z= -(A:R) := by dsimp only [z]; linear_combination -(A:R)*hv
  refine ⟨z.val,ZMod.val_lt z,fun u => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff (30*u+A) D,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hEq : (u:R)=z ↔ u%D=z.val := by
    nth_rw 1 [← ZMod.natCast_zmod_val z]
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (ZMod.val_lt z)]
  rw [← hEq]
  constructor
  · intro hu
    apply h30.mul_right_injective
    change 30*(u:R)=30*z
    rw [hz]
    exact add_eq_zero_iff_eq_neg.mp hu
  · intro hu
    rw [hu,hz,neg_add_cancel]))

private abbrev fifth_progression_sum {K : Type*} [AddCommMonoid K] {D N c : ℕ} (hD : 0< D) (hc : c< D)
    (hDN : D∣N) (f : ℕ → K) :
    (∑ u ∈ range N, if u%D=c then f u else 0)=∑ j ∈ range (N/D), f (c+D*j) := by
 aesop (add norm -1000 (by
  classical
  rw [← sum_filter]
  symm
  apply sum_bij (fun (j:ℕ) _ => c+D*j)
  · intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · calc
        c+D*j < D+D*j := Nat.add_lt_add_right hc _
        _ = D*(j+1) := by ring
        _ ≤ D*(N/D) := Nat.mul_le_mul_left _ (by have := mem_range.mp hj; omega)
        _ = N := Nat.mul_div_cancel' hDN
    · rw [Nat.add_mod,Nat.mod_eq_of_lt hc,Nat.mul_mod_right,add_zero,Nat.mod_eq_of_lt hc]
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel he)
  · intro u hu
    obtain ⟨hb,he⟩ := mem_filter.mp hu
    refine ⟨u/D,mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).2 (by
      rw [Nat.div_mul_cancel hDN]; exact mem_range.mp hb)),?_⟩
    rw [← he,Nat.mod_add_div]
  · intros
    rfl))

private abbrev fifth_odd_alternation (n : ℕ) (hn : Odd n) {z : ℂ} (hz : z^n=1) :
    (∑ j ∈ range n, (-1:ℂ)^j*z^j)=2/(1+z) := by
 aesop (add norm -1000 (by
  have hneg : (-z)^n= -1 := by rw [neg_eq_neg_one_mul,mul_pow,hn.neg_one_pow,hz,mul_one]
  have hden : 1+z≠0 := by
    intro h
    have he : z= -1 := by linear_combination h
    rw [he,neg_neg,one_pow] at hneg
    norm_num at hneg
  simp_rw [← mul_pow,neg_one_mul]
  apply (eq_div_iff hden).2
  calc
    _ = -((∑ j ∈ range n, (-z)^j)*(-z-1)) := by ring
    _ = _ := by rw [geom_sum_mul,hneg]; norm_num))

private abbrev fifth_nilpotent_quad_injective {R : Type*} [CommRing R] (a b c : R)
    (ha : IsNilpotent a) (hb : IsUnit b) :
    Function.Injective (fun x : R => a*x^2+b*x+c) := by
 aesop (add norm -1000 (by
  intro x y h
  obtain ⟨n,hn⟩ := ha
  have hN : IsNilpotent (a*(x+y)) := ⟨n,by rw [mul_pow,hn,zero_mul]⟩
  have hU : IsUnit (a*(x+y)+b) :=
    hN.isUnit_add_right_of_commute hb (Commute.all _ _)
  suffices hh : (x-y)*(a*(x+y)+b)=0 by
    have hw := hU.mul_left_injective (show (x-y)*(a*(x+y)+b)=0*(a*(x+y)+b) by simp [hh])
    exact sub_eq_zero.mp hw
  dsimp at h
  linear_combination h))

private abbrev fifth_center_sum {D c₁ c₂ T : ℕ} (hD : 0< D) (hc₁ : c₁< D) (hc₂ : c₂< D)
    (hT : T=2 ∨ T=4) (hd₁ : D∣30*c₁+(3*T+5)) (hd₂ : D∣30*c₂+(3*T-5)) :
    ∃ k : ℕ, (k=2 ∨ k=4 ∨ k=6 ∨ k=8) ∧ 5*(c₁+c₂)+T=D*k := by
 aesop (add norm -1000 (by
  obtain ⟨v₁,hv₁⟩ := hd₁
  obtain ⟨v₂,hv₂⟩ := hd₂
  have hmax₁ : v₁< 30 := by
    by_contra! h
    have hbound := Nat.mul_le_mul_left D h
    rcases hT with rfl|rfl <;> omega
  have hmax₂ : v₂< 30 := by
    by_contra! h
    have hbound := Nat.mul_le_mul_left D h
    rcases hT with rfl|rfl <;> omega
  let d : Fin 30 := ⟨D%30,Nat.mod_lt _ (by decide)⟩
  let x : Fin 30 := ⟨v₁,hmax₁⟩
  let y : Fin 30 := ⟨v₂,hmax₂⟩
  have hmod (v : ℕ) : ((D%30)*v)%30=(D*v)%30 := by simp [Nat.mul_mod]
  have hS : v₁+v₂=12 ∨ v₁+v₂=24 ∨ v₁+v₂=36 ∨ v₁+v₂=48 := by
    rcases hT with rfl|rfl
    · apply fifth_center_table_zero d x y
      · change ((D%30)*v₁)%30=11
        rw [hmod,← hv₁,Nat.add_mod,Nat.mul_mod_right]
      · change ((D%30)*v₂)%30=1
        rw [hmod,← hv₂,Nat.add_mod,Nat.mul_mod_right]
    · apply fifth_center_table_one d x y
      · change ((D%30)*v₁)%30=17
        rw [hmod,← hv₁,Nat.add_mod,Nat.mul_mod_right]
      · change ((D%30)*v₂)%30=7
        rw [hmod,← hv₂,Nat.add_mod,Nat.mul_mod_right]
  have hE : D*(v₁+v₂)=6*(5*(c₁+c₂)+T) := by
    rw [mul_add,← hv₁,← hv₂]
    rcases hT with rfl|rfl <;> omega
  rcases hS with h|h|h|h
  · exact ⟨2,by decide,by rw [h] at hE; omega⟩
  · exact ⟨4,by decide,by rw [h] at hE; omega⟩
  · exact ⟨6,by decide,by rw [h] at hE; omega⟩
  · exact ⟨8,by decide,by rw [h] at hE; omega⟩))

end MockFifth

namespace MockFifth

open Finset

private def fifthExceptionPhase {R : Type*} [CommRing R] (B C u : R) : R := -60*u^2+B*u+C

private abbrev fifth_identify_fiber {L D c : ℕ} (hL : 0< L) (hD : D.Coprime L) (B C : ℤ)
    (hA : IsNilpotent (-60:ZMod L)) (hB : IsUnit (B:ZMod L)) (e : ZMod L) :
    ∃ j₀< L, ∀ j : ℕ, (fifthExceptionPhase B C (((c+D*j:ℕ):ℤ)):ZMod L)=e ↔ j%L=j₀ := by
 aesop (add norm -1000 (by
  letI : NeZero L := ⟨hL.ne'⟩
  let g := fun x : ZMod L => fifthExceptionPhase (B:ZMod L) (C:ZMod L) (c+D*x)
  have hDU : IsUnit (D:ZMod L) := (ZMod.isUnit_iff_coprime D L).2 hD
  have hP := fifth_nilpotent_quad_injective (-60:ZMod L) (B:ZMod L) (C:ZMod L) hA hB
  have hG : Function.Injective g := fun x y h => hDU.mul_right_injective (add_left_cancel (hP h))
  obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp hG) e
  refine ⟨x.val,ZMod.val_lt x,fun j => ?_⟩
  have hF : (fifthExceptionPhase B C (((c+D*j:ℕ):ℤ)):ZMod L)=g (j:ZMod L) := by
    dsimp only [fifthExceptionPhase,g]
    push_cast <;> rfl
  rw [hF,← hx,hG.eq_iff]
  nth_rw 1 [← ZMod.natCast_zmod_val x]
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (ZMod.val_lt x)]))

private abbrev fifth_zpow_eq_iff {η : ℂ} {n : ℕ} (hn : n≠0) (hη : IsPrimitiveRoot η n) (a b : ℤ) :
    η^a=η^b ↔ (n:ℤ)∣a-b := by
  rw [← hη.zpow_eq_one_iff_dvd,zpow_sub₀ (hη.ne_zero hn),div_eq_one_iff_eq (zpow_ne_zero _ (hη.ne_zero hn))]

private abbrev fifth_odd_root_signed_zero {η : ℂ} {n : ℕ} (hn : Odd n) (hη : IsPrimitiveRoot η n)
    (t u : ℕ) (a b : ℤ) (h : (-1:ℂ)^t*η^a+(-1:ℂ)^u*η^b=0) :
    Odd (t+u) ∧ ((n:ℤ)∣a-b) := by
 aesop (add norm -1000 (by
  have hp (e : ℤ) : (η^e)^n=1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm e, zpow_mul,zpow_natCast,hη.pow_eq_one,one_zpow]
  have hSum : η^a+(-1:ℂ)^(t+u)*η^b=0 := by
    have H := congrArg (fun x => (-1:ℂ)^t*x) h
    simp only [mul_add,← mul_assoc,← pow_add,mul_zero] at H
    rwa [show t+t=2*t by omega,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow,one_mul] at H
  rcases Nat.even_or_odd (t+u) with ht|ht
  · rw [ht.neg_one_pow,one_mul] at hSum
    have he : η^a= -(η^b) := add_eq_zero_iff_eq_neg.mp hSum
    have H := congrArg (fun z : ℂ => z^n) he
    rw [hp,neg_eq_neg_one_mul,mul_pow,hn.neg_one_pow,hp,mul_one] at H
    norm_num at H
  · rw [ht.neg_one_pow,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] at hSum
    exact ⟨ht,(fifth_zpow_eq_iff hn.pos.ne' hη a b).1 hSum⟩))

private abbrev fifth_fiber_geometric {D c L r R j₀ : ℕ} (hD : Odd D) (hL : Odd L) (hr : Odd r) (hR : Odd R)
    (hr60 : (r:ℤ)∣60) (hj₀ : j₀< L) {η : ℂ} (hη : IsPrimitiveRoot η (r*L))
    (B C : ℤ) (e : ZMod L)
    (hIndex : ∀ j : ℕ, (fifthExceptionPhase B C (((c+D*j:ℕ):ℤ)):ZMod L)=e ↔ j%L=j₀) :
    (∑ j ∈ range (r*L*R), if (fifthExceptionPhase B C (((c+D*j:ℕ):ℤ)):ZMod L)=e
      then (-1:ℂ)^(c+D*j)*η^(fifthExceptionPhase B C (((c+D*j:ℕ):ℤ))) else 0)=
      2*((-1:ℂ)^(c+D*j₀)*η^(fifthExceptionPhase B C (((c+D*j₀:ℕ):ℤ))))/
        (1+(η^L)^(B*(D:ℤ))) := by
 aesop (add norm -1000 (by
  let f := fun x : ℕ => fifthExceptionPhase B C (x:ℤ)
  let t := c+D*j₀
  let z := (η^L)^(B*(D:ℤ))
  let a := (-1:ℂ)^t*η^(f t)
  have hn : 0< r*L := Nat.mul_pos hr.pos hL.pos
  have hη₀ := hη.ne_zero hn.ne'
  have hω : IsPrimitiveRoot (η^L) r := IsPrimitiveRoot.pow hn hη (Nat.mul_comm r L)
  have hz : z^(r*R)=1 := by
    dsimp only [z]
    rw [← zpow_natCast,← zpow_mul,show B*(D:ℤ)*((r*R:ℕ):ℤ)=(r:ℤ)*(B*D*R) by push_cast; ring,
      zpow_mul,zpow_natCast,hω.pow_eq_one,one_zpow]
  have he : r*L*R=L*(r*R) := by ring
  have hdiv : L∣r*L*R := ⟨r*R,he⟩
  simp_rw [hIndex]
  rw [fifth_progression_sum hL.pos hj₀ hdiv,he,Nat.mul_div_cancel_left _ hL.pos]
  calc
    _ = a*(∑ s ∈ range (r*R), (-1:ℂ)^s*z^s) := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have hh : c+D*(j₀+L*s)=t+D*L*s := by dsimp only [t]; ring
      have hParity : (-1:ℂ)^(c+D*(j₀+L*s))=(-1:ℂ)^t*(-1:ℂ)^s := by
        rw [hh,pow_add,pow_mul (-1:ℂ) (D*L) s,(hD.mul hL).neg_one_pow]
      have hPhase : η^(f (c+D*(j₀+L*s)))=η^(f t)*z^s := by
        rw [hh]
        have hF : ((r*L:ℕ):ℤ)∣f (t+D*L*s)-(f t+(L:ℤ)*(B*D)*s) := by
          obtain ⟨u,hu⟩ := hr60
          refine ⟨-u*D*s*(D*L*s+2*t),?_⟩
          simp only [f,fifthExceptionPhase,Nat.cast_add,Nat.cast_mul]
          linear_combination -(D:ℤ)*L*s*(D*L*s+2*t)*hu
        rw [(fifth_zpow_eq_iff hn.ne' hη _ _).2 hF,zpow_add₀ hη₀,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
      change (-1:ℂ)^(c+D*(j₀+L*s))*η^(f (c+D*(j₀+L*s)))=a*((-1:ℂ)^s*z^s)
      rw [hParity,hPhase]
      dsimp only [a]
      ring
    _ = _ := by rw [fifth_odd_alternation _ (hr.mul hR) hz]; dsimp [a,z,f,t]; ring))

end MockFifth

namespace MockFifth

open Finset

private abbrev fifth_zmod_eq_of_divides {n : ℕ} {a b : ℤ} (h : (n:ℤ)∣a-b) :
    (a:ZMod n)=(b:ZMod n) := by
 aesop (add norm -1000 (by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) n).2 h
  rw [Int.cast_sub] at he
  exact sub_eq_zero.mp he))

private abbrev fifth_cancel_int_dvd {n D : ℕ} (hc : D.Coprime n) {x : ℤ} (h : (n:ℤ)∣(D:ℤ)*x) :
    (n:ℤ)∣x := by
 aesop (add norm -1000 (by
  have hU : IsUnit (D:ZMod n) := (ZMod.isUnit_iff_coprime D n).2 hc
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ((D:ℤ)*x) n).2 h
  rw [Int.cast_mul,Int.cast_natCast] at hh
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x n).1 (hU.mul_right_injective (hh.trans (mul_zero _).symm))))

private abbrev fifth_root_pow_one {n : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η n) (e : ℤ) : (η^e)^n=1 := by
  rw [← zpow_natCast,← zpow_mul,mul_comm e,zpow_mul,zpow_natCast,hη.pow_eq_one,one_zpow]

private abbrev fifth_odd_denominator {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z^n=1) : 1+z≠0 := by
 aesop (add norm -1000 (by
  intro h
  have he : z = -(1:ℂ) := by linear_combination h
  rw [he,hn.neg_one_pow] at hz
  norm_num at hz))

private abbrev fifth_compare_denominators {a b u v : ℂ} (ha : a≠0) (hb : b≠0) (hu : u≠0) (hv : v≠0)
    (hU : 1+u≠0) (hV : 1+v≠0) (hU' : 1+u⁻¹≠0) (hV' : 1+v⁻¹≠0)
    (h : a/(1+u)+b/(1+v)=0) (h' : a⁻¹/(1+u⁻¹)+b⁻¹/(1+v⁻¹)=0) : u=v ∨ u=v⁻¹ := by
 aesop (add norm -1000 (by
  have hA : a*(1+v)= -(b*(1+u)) := by
    field_simp [hU,hV] at h
    linear_combination h
  have hB : a⁻¹*(1+v⁻¹)= -(b⁻¹*(1+u⁻¹)) := by
    have hh : a⁻¹/(1+u⁻¹)=(-b⁻¹)/(1+v⁻¹) := by rw [neg_div]; exact add_eq_zero_iff_eq_neg.mp h'
    simpa only [neg_mul] using (div_eq_div_iff hU' hV').mp hh
  have hP : (1+v)*(1+v⁻¹)=(1+u)*(1+u⁻¹) := calc
    _ = (a*(1+v))*(a⁻¹*(1+v⁻¹)) := by field_simp [ha] <;> ring
    _ = _ := by rw [hA,hB]; field_simp [hb] <;> ring
  have hQ : (u-v)*(u*v-1)=0 := by
    field_simp [hu,hv] at hP
    linear_combination -hP
  rcases mul_eq_zero.mp hQ with hEq|hInv
  · exact Or.inl (sub_eq_zero.mp hEq)
  · right
    apply mul_right_cancel₀ hv
    rw [sub_eq_zero.mp hInv,inv_mul_cancel₀ hv]))

private abbrev fifth_three_index_even {j L K : ℕ} (hL : 3≤ L) (hj : j< L)
    (hK : K=2 ∨ K=4 ∨ K=6 ∨ K=8) (h : 5*j+K ≡ 5*L [MOD 3*L]) : Even j := by
 aesop (add norm -1000 (by
  change (5*j+K)%(3*L)=(5*L)%(3*L) at h
  rw [show 5*L=2*L+3*L by ring,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 2*L< 3*L)] at h
  have hd := Nat.mod_add_div (5*j+K) (3*L)
  rw [h] at hd
  have hlt : (5*j+K)/(3*L)< 3 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rcases hK with rfl|rfl|rfl|rfl <;> omega)
  generalize hq : (5*j+K)/(3*L)=q at hd hlt
  interval_cases q <;> rcases hK with rfl|rfl|rfl|rfl <;> exact Nat.even_iff.mpr (by omega)))

private abbrev fifth_int_dvd_product {a b : ℕ} (hc : a.Coprime b) {w : ℤ}
    (ha : (a:ℤ)∣w) (hb : (b:ℤ)∣w) : (a:ℤ)*(b:ℤ)∣w := by
 aesop (add norm -1000 (by
  have hC : (a:ℤ).natAbs.Coprime (b:ℤ).natAbs := by simpa using hc
  exact Int.modEq_zero_iff_dvd.mp ((Int.modEq_and_modEq_iff_modEq_mul hC).1 ⟨ha.modEq_zero_int,hb.modEq_zero_int⟩)))

private abbrev fifth_int_small_multiple {n w : ℤ} (hl : -n< w) (hu : w< n) (hd : n∣w) : w=0 := by
 aesop (add norm -1000 (by
  by_cases h : 0≤ w
  · have hZ := Int.emod_eq_zero_of_dvd hd
    rwa [Int.emod_eq_of_lt h hu] at hZ
  · have hZ := Int.emod_eq_zero_of_dvd (dvd_neg.mpr hd)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hZ
    omega))

private abbrev fifth_five_center_divides {D c₁ c₂ T : ℕ} (hT : T=2 ∨ T=4) (hDC : D.Coprime 30)
    (hd₁ : D∣30*c₁+(3*T+5)) (hd₂ : D∣30*c₂+(3*T-5)) :
    (D:ℤ)∣3*((c₂:ℤ)-(c₁:ℤ))-1 := by
 aesop (add norm -1000 (by
  let A := ZMod D
  have hU : IsUnit (10:A) := (ZMod.isUnit_iff_coprime 10 D).2 (hDC.symm.coprime_dvd_left (by decide : 10∣30))
  have hh₁ := (ZMod.natCast_eq_zero_iff _ _).2 hd₁
  have hh₂ := (ZMod.natCast_eq_zero_iff _ _).2 hd₂
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  have hz : (3:A)*((c₂:A)-(c₁:A))-1=0 := by
    apply hU.mul_right_injective
    change (10:A)*(3*((c₂:A)-(c₁:A))-1)=10*0
    rcases hT with rfl|rfl <;> push_cast at hh₁ hh₂ <;> norm_num at hh₁ hh₂ <;> linear_combination hh₂ - hh₁
  simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one] using hz))

private abbrev fifth_five_index_impossible {D L c₁ c₂ j T : ℕ} (hD : 0< D) (hL : 0< L)
    (h₁ : c₁< D) (h₂ : c₂< D) (hj : j< L) (hT : T=2 ∨ T=4) (hDC : D.Coprime 30) (hc : D.Coprime (5*L))
    (hd₁ : D∣30*c₁+(3*T+5)) (hd₂ : D∣30*c₂+(3*T-5))
    (h : ((5*L:ℕ):ℤ)∣3*((c₂:ℤ)+D*j-c₁)-1) : False := by
 aesop (add norm -1000 (by
  have hw := fifth_five_center_divides hT hDC hd₁ hd₂
  let w : ℤ := 3*((c₂:ℤ)+D*j-c₁)-1
  have hd : (D:ℤ)∣w := by
    rw [show w=3*((c₂:ℤ)-c₁)-1+D*(3*j) by dsimp [w]; ring]
    exact dvd_add hw (dvd_mul_right _ _)
  have hAll := fifth_int_dvd_product hc hd h
  have hu : w<(D:ℤ)*((5*L:ℕ):ℤ) := by
    dsimp [w]
    push_cast
    have hm : (D:ℤ)*j≤ D*(L-1:ℤ) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have hprod : 0<(D:ℤ)*(L:ℤ) := by positivity
    nlinarith only [hm,hprod,show (c₂:ℤ)< D by exact_mod_cast h₂,show 0≤(c₁:ℤ) by positivity]
  have hl : -((D:ℤ)*((5*L:ℕ):ℤ))< w := by
    dsimp [w]
    push_cast
    have hprod : (D:ℤ)≤(D:ℤ)*(L:ℤ) := le_mul_of_one_le_right (by positivity) (by omega)
    nlinarith only [hprod,show (c₁:ℤ)< D by exact_mod_cast h₁,show 0≤(c₂:ℤ) by positivity,show 0≤(D:ℤ)*j by positivity]
  have hzero := fifth_int_small_multiple hl hu hAll
  dsimp [w] at hzero
  have hh := congrArg (fun y : ℤ => y%3) hzero
  omega))

private def fifthLinear {R : Type*} [CommRing R] (T s : R) : R := -(12*T+20*s)

private abbrev fifth_unary_cast {n : ℕ} (T s x : ℤ) :
    (↑(phase5 T s x):ZMod n)=phase5 (T:ZMod n) (s:ZMod n) (x:ZMod n) := by
 aesop (add norm -1000 (by
  unfold phase5
  push_cast <;> rfl))

private abbrev fifth_zero_cross {a b u v : ℂ} (hu : u≠0) (hv : v≠0) (h : a/u+b/v=0) :
    a*v+b*u=0 := by
 aesop (add norm -1000 (by
  field_simp [hu,hv] at h
  linear_combination h))

private abbrev fifth_exceptional_no_cancel {D c₁ c₂ j T r L : ℕ} (hT : T=2 ∨ T=4)
    (hR : r=3 ∨ r=5 ∨ r=15) (hL : Odd L) (hL₃ : r=3 → L=1 ∨ 3≤ L)
    (hD : 0< D) (hDC : D.Coprime 30) (hDE : D.Coprime (r*L)) (h₁ : c₁< D) (h₂ : c₂< D) (hj : j< L)
    (hd₁ : D∣30*c₁+ (3*T+5)) (hd₂ : D∣30*c₂+ (3*T-5))
    (hc₃ : r=5 → (3:ℕ).Coprime (r*L)) (hc₅ : r=3 → (5:ℕ).Coprime (r*L))
    (hInj : Function.Injective (phase5 (T:ZMod (r*L)) (-1)))
    (h : ∀ η : ℂ, IsPrimitiveRoot η (r*L) →
      (-1:ℂ)^c₁*η^(phase5 (T:ℤ) 1 (c₁:ℤ))/(1+(η^L)^(fifthLinear (T:ℤ) 1*(D:ℤ)))+
      (-1:ℂ)^(c₂+D*j)*η^(phase5 (T:ℤ) (-1) ((c₂+D*j:ℕ):ℤ))/(1+(η^L)^(fifthLinear (T:ℤ) (-1)*(D:ℤ)))=0) : False := by
 aesop (add norm -1000 (by
  let E := r*L
  have hr : Odd r := by rcases hR with rfl|rfl|rfl <;> decide
  have hE : Odd E := hr.mul hL
  let η := Complex.exp (2*(Real.pi:ℂ)*Complex.I/(E:ℂ))
  have hη : IsPrimitiveRoot η E := Complex.isPrimitiveRoot_exp E hE.pos.ne'
  have hη₀ := hη.ne_zero hE.pos.ne'
  let ω := η^L
  have hω : IsPrimitiveRoot ω r := IsPrimitiveRoot.pow hE.pos hη (Nat.mul_comm r L)
  let t := c₂+D*j
  let X : ℤ := fifthLinear (T:ℤ) 1*(D:ℤ)
  let Y : ℤ := fifthLinear (T:ℤ) (-1)*(D:ℤ)
  let F₁ := phase5 (T:ℤ) 1
  let F₂ := phase5 (T:ℤ) (-1)
  let a := (-1:ℂ)^c₁*η^(F₁ c₁)
  let b := (-1:ℂ)^t*η^(F₂ t)
  let u := ω^X
  let v := ω^Y
  have ha : a≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hη₀)
  have hb : b≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hη₀)
  have hu : u≠0 := zpow_ne_zero _ (hω.ne_zero hr.pos.ne')
  have hv : v≠0 := zpow_ne_zero _ (hω.ne_zero hr.pos.ne')
  have hU := fifth_odd_denominator hr (fifth_root_pow_one hω X)
  have hV := fifth_odd_denominator hr (fifth_root_pow_one hω Y)
  have hEq : a/(1+u)+b/(1+v)=0 := h η hη
  have hCross := fifth_zero_cross hU hV hEq
  change a*(1+v)+b*(1+u)=0 at hCross
  have hDr : D.Coprime r := hDE.coprime_dvd_right (dvd_mul_right r L)
  let A := ZMod E
  have hDU : IsUnit (D:A) := (ZMod.isUnit_iff_coprime D E).2 hDE
  have htA : (t:A)=(c₂:A)+(D:A)*j := by
    change ((c₂+D*j:ℕ):A)=_
    rw [Nat.cast_add,Nat.cast_mul]
  rcases hR with hR₃|hR₅|hR₁₅
  · have hProd : u*v=1 := by
      change ω^X*ω^Y=1
      rw [← zpow_add₀ (hω.ne_zero hr.pos.ne'),hω.zpow_eq_one_iff_dvd]
      refine ⟨-8*(T:ℤ)*D,?_⟩
      dsimp only [X,Y,fifthLinear]
      rw [hR₃]
      push_cast
      ring
    have hReplace : 1+u=u*(1+v) := by linear_combination -hProd
    have hAZ : a+b*u=0 := by
      rw [hReplace] at hCross
      have he : (a+b*u)*(1+v)=0 := by linear_combination hCross
      exact (mul_eq_zero.mp he).resolve_right hV
    have hExp : b*u=(-1:ℂ)^t*η^(F₂ t+(L:ℤ)*X) := by
      dsimp only [b,u,ω]
      rw [zpow_add₀ hη₀,zpow_mul η (L:ℤ) X,zpow_natCast,mul_assoc]
    rw [hExp] at hAZ
    obtain ⟨hOdd,hPhase⟩ := fifth_odd_root_signed_zero hE hη c₁ t (F₁ c₁) (F₂ t+(L:ℤ)*X) hAZ
    obtain ⟨k,hK,hEqK⟩ := fifth_center_sum hD h₁ h₂ hT hd₁ hd₂
    have hEven : Even (c₁+c₂) := Nat.even_iff.mpr (by
      rcases hT with hT|hT <;> rcases hK with hK|hK|hK|hK <;> rw [hT,hK] at hEqK <;> omega)
    obtain hL₁|hLbig := hL₃ hR₃
    · have he : j=0 := by omega
      have hEven' : Even (c₁+t) := by simpa [t,he] using hEven
      have := Nat.odd_iff.mp hOdd
      have := Nat.even_iff.mp hEven'
      omega
    have h5 : IsUnit (5:A) := by simpa using (ZMod.isUnit_iff_coprime 5 E).2 (hc₅ hR₃)
    let s : A := (T:A)*(5:A)⁻¹
    have hs : 5*s=(T:A) := by
      dsimp only [s]
      rw [mul_left_comm,ZMod.mul_inv_of_unit _ h5,mul_one]
    have hCast : phase5 (T:A) 1 (c₁:A)=phase5 (T:A) (-1) (t:A)+
        (L:A)*(fifthLinear (T:A) 1*(D:A)) := by
      have he := fifth_zmod_eq_of_divides hPhase
      simpa only [F₁,F₂,X,fifthLinear,fifth_unary_cast,Int.cast_add,Int.cast_mul,Int.cast_neg,
        Int.cast_one,Int.cast_ofNat,Int.cast_natCast] using he
    have hZero : (3:A)*(L:A)=0 := by
      have hh : ((r*L:ℕ):A)=0 := ZMod.natCast_self E
      rw [Nat.cast_mul,hR₃,Nat.cast_ofNat] at hh
      exact hh
    have hShift : phase5 (T:A) (-1) ((t:A)-(D:A)*(L:A)) =
        phase5 (T:A) (-1) (t:A)+(L:A)*(fifthLinear (T:A) 1*(D:A)) := by
      unfold phase5 fifthLinear
      linear_combination ((D:A)*(40*(t:A)-20*D*L+8*T))*hZero
    have hRef : phase5 (T:A) 1 (c₁:A)=phase5 (T:A) (-1) (-s-(c₁:A)) := by
      unfold phase5
      convert fifth_phase_reflect (T:A) (c₁:A) s hs using 1 <;> ring
    have hT₂ : (t:A)-(D:A)*(L:A)= -s-(c₁:A) := hInj (by
      rw [hShift,← hRef]
      exact hCast.symm)
    have hC : (5:A)*((c₁:A)+(c₂:A)+(D:A)*j)+(T:A)=5*(D:A)*L := by
      rw [htA] at hT₂
      linear_combination 5*hT₂-hs
    have hKC : (5:A)*((c₁:A)+(c₂:A))+(T:A)=(D:A)*k := by
      have he := congrArg (fun x : ℕ => (x:A)) hEqK
      change ((5*(c₁+c₂)+T:ℕ):A)=((D*k:ℕ):A) at he
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] at he
      exact he
    have hJ : (5:A)*j+(k:A)=5*(L:A) := hDU.mul_right_injective (by
      change (D:A)*(5*j+k)=D*(5*L)
      linear_combination hC-hKC)
    have hMod : 5*j+k ≡ 5*L [MOD 3*L] := by
      rw [← ZMod.natCast_eq_natCast_iff _ _ (3*L),← hR₃]
      push_cast
      exact hJ
    have hjEven := fifth_three_index_even hLbig hj hK hMod
    have hEven' : Even (c₁+t) := by simpa [t,add_assoc] using hEven.add (hjEven.mul_left D)
    have := Nat.odd_iff.mp hOdd
    have := Nat.even_iff.mp hEven'
    omega
  · have hUV : u=v := (fifth_zpow_eq_iff hr.pos.ne' hω _ _).2 (by
      refine ⟨-8*(D:ℤ),?_⟩
      dsimp only [X,Y,fifthLinear]
      rw [hR₅]
      push_cast
      ring)
    rw [hUV] at hCross
    have heZ : a+b=0 := (mul_eq_zero.mp (show (a+b)*(1+v)=0 by linear_combination hCross)).resolve_right hV
    have hPhase := (fifth_odd_root_signed_zero hE hη c₁ t (F₁ c₁) (F₂ t) heZ).2
    have hCast : phase5 (T:A) 1 (c₁:A)=phase5 (T:A) (-1) (t:A) := by
      have he := fifth_zmod_eq_of_divides hPhase
      simpa only [F₁,F₂,fifth_unary_cast,Int.cast_natCast,Int.cast_one,Int.cast_neg] using he
    have h3 : IsUnit (3:A) := by simpa using (ZMod.isUnit_iff_coprime 3 E).2 (hc₃ hR₅)
    let s : A := (3:A)⁻¹
    have hs : 3*s=1 := ZMod.mul_inv_of_unit _ h3
    have hShift : phase5 (T:A) 1 (c₁:A)=phase5 (T:A) (-1) ((c₁:A)+s) := by
      unfold phase5
      convert fifth_phase_shift (T:A) (c₁:A) s hs using 1 <;> ring
    have hT₂ : (t:A)=(c₁:A)+s := hInj (by rw [← hShift,hCast])
    have hV : (3:A)*((c₂:A)+D*j-c₁)-1=0 := by
      rw [htA] at hT₂
      linear_combination 3*hT₂+hs
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*((c₂:ℤ)+D*j-c₁)-1) E).1 (by push_cast; exact hV)
    exact fifth_five_index_impossible hD hL.pos h₁ h₂ hj hT hDC (by simpa [E,hR₅] using hDE) hd₁ hd₂ (by simpa [E,hR₅] using hd)
  · have hUi := fifth_odd_denominator hr (fifth_root_pow_one hω.inv X)
    have hVi := fifth_odd_denominator hr (fifth_root_pow_one hω.inv Y)
    have hEqInv : a⁻¹/(1+u⁻¹)+b⁻¹/(1+v⁻¹)=0 := by
      have ha' : a⁻¹=(-1:ℂ)^c₁*η⁻¹^(F₁ c₁) := by
        dsimp only [a]
        rw [mul_inv_rev,← inv_zpow,← inv_pow,inv_neg,inv_one,mul_comm]
      have hb' : b⁻¹=(-1:ℂ)^t*η⁻¹^(F₂ t) := by
        dsimp only [b]
        rw [mul_inv_rev,← inv_zpow,← inv_pow,inv_neg,inv_one,mul_comm]
      change a⁻¹/(1+(ω^X)⁻¹)+b⁻¹/(1+(ω^Y)⁻¹)=0
      rw [ha',hb',← inv_zpow ω X,← inv_zpow ω Y,show ω⁻¹=(η⁻¹)^L by rw [← inv_pow]]
      exact h η⁻¹ hη.inv
    rw [inv_zpow] at hUi hVi
    rcases fifth_compare_denominators ha hb hu hv hU hV hUi hVi hEq hEqInv with hEqU|hEqV
    · have hd := (fifth_zpow_eq_iff hr.pos.ne' hω X Y).1 hEqU
      have hd' := fifth_cancel_int_dvd hDr (x := -40) (by
        have he : X-Y=(D:ℤ)*(-40) := by dsimp [X,Y,fifthLinear]; ring
        rwa [← he])
      rw [hR₁₅] at hd'
      norm_num at hd'
    · change ω^X=(ω^Y)⁻¹ at hEqV
      rw [← zpow_neg] at hEqV
      have hd := (fifth_zpow_eq_iff hr.pos.ne' hω X (-Y)).1 hEqV
      have hd' := fifth_cancel_int_dvd hDr (x := -24*(T:ℤ)) (by
        have he : X-(-Y)=(D:ℤ)*(-24*(T:ℤ)) := by dsimp [X,Y,fifthLinear]; ring
        rwa [← he])
      rw [hR₁₅] at hd'
      rcases hT with rfl|rfl <;> norm_num at hd'))

end MockFifth

namespace MockFifth

open Finset

private abbrev fifth_decompose_35 {N : ℕ} (hN : Odd N) :
    ∃ a b M : ℕ, N=3^a*5^b*M ∧ Odd M ∧ (3^a*5^b).Coprime M ∧ M.Coprime 30 := by
 aesop (add norm -1000 (by
  obtain ⟨a,Q,hQ,hNQ⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.pos.ne' 3 (by decide)
  have hQ₀ : Q≠0 := by intro he; simp [he] at hNQ; omega
  obtain ⟨b,M,hM,hQM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hQ₀ 5 (by decide)
  have hEq : N=3^a*5^b*M := by rw [hNQ,hQM]; ring
  have hm : Odd M := (Nat.odd_mul.mp (hEq ▸ hN)).2
  have h₃ : (3:ℕ).Coprime M := Nat.prime_three.coprime_iff_not_dvd.2
    (fun hh => hQ (hQM.symm ▸ hh.trans (dvd_mul_left M (5^b))))
  have h₅ : (5:ℕ).Coprime M := Nat.prime_five.coprime_iff_not_dvd.2 hM
  have h₂ : (2:ℕ).Coprime M := Nat.coprime_two_left.2 hm
  exact ⟨a,b,M,hEq,hm, (h₃.pow_left a).mul_left (h₅.pow_left b), ((h₂.mul_left h₃).mul_left h₅).symm⟩))

private abbrev fifth_radical_35 {a b : ℕ} (hE : 3^a*5^b≠1) :
    ∃ r L : ℕ, 3^a*5^b=r*L ∧ (r=3 ∨ r=5 ∨ r=15) ∧ Odd L ∧
      (r=3 → L=1 ∨ 3≤ L) ∧ (r=5 → (3:ℕ).Coprime (r*L)) ∧ (r=3 → (5:ℕ).Coprime (r*L)) ∧
      (∀ p : ℕ, p.Prime → p∣r*L → p∣r) := by
 aesop (add norm -1000 (by
  cases a with
  | zero =>
    cases b with
    | zero => exact (hE (by decide)).elim
    | succ b =>
      refine ⟨5,5^b,by rw [pow_zero,one_mul,pow_succ'],Or.inr (Or.inl rfl),(by decide : Odd 5).pow,
        fun hh => by omega,fun _ => ?_,fun hh => by omega,?_⟩
      · rw [← pow_succ']
        exact (by decide : Nat.Coprime 3 5).pow_right _
      · intro p hp hd
        rw [← pow_succ'] at hd
        exact hp.dvd_of_dvd_pow hd
  | succ a =>
    cases b with
    | zero =>
      refine ⟨3,3^a,by rw [pow_zero,mul_one,pow_succ'],Or.inl rfl,(by decide : Odd 3).pow,
        fun _ => ?_,fun hh => by omega,fun _ => ?_,?_⟩
      · by_cases h : a=0
        · simp [h]
        · right
          simpa using (pow_le_pow_right₀ (by decide : (1:ℕ)≤ 3) (by omega : 1≤ a))
      · rw [← pow_succ']
        exact (by decide : Nat.Coprime 5 3).pow_right _
      · intro p hp hd
        rw [← pow_succ'] at hd
        exact hp.dvd_of_dvd_pow hd
    | succ b =>
      refine ⟨15,3^a*5^b,by rw [pow_succ' 3,pow_succ' 5]; ring,Or.inr (Or.inr rfl),
        ((by decide : Odd 3).pow).mul ((by decide : Odd 5).pow),fun hh => by omega,
        fun hh => by omega,fun hh => by omega,?_⟩
      intro p hp hd
      rcases hp.dvd_mul.mp hd with h|h
      · exact h
      rcases hp.dvd_mul.mp h with h|h
      · exact (hp.dvd_of_dvd_pow h).trans (by decide : 3∣15)
      · exact (hp.dvd_of_dvd_pow h).trans (by decide : 5∣15)))

private abbrev fifth_prime_power_nil {a b N : ℕ} (he : N∣3^a*5^b) : IsNilpotent (-60:ZMod N) := by
 aesop (add norm -1000 (by
  have hz : N∣60^(a+b) := he.trans (by
    rw [pow_add]
    exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : 3∣60) _) (pow_dvd_pow_of_dvd (by decide : 5∣60) _))
  have hh := (ZMod.natCast_eq_zero_iff _ _).2 hz
  rw [Nat.cast_pow,Nat.cast_ofNat] at hh
  refine ⟨a+b,?_⟩
  rw [neg_eq_neg_one_mul,mul_pow,hh,mul_zero]))

private abbrev fifth_linear_unit {a b N T : ℕ} {s : ℤ} (hT : T=2 ∨ T=4) (hs : s=1 ∨ s= -1)
    (he : N∣3^a*5^b) : IsUnit (fifthLinear (T:ZMod N) (s:ZMod N)) := by
 aesop (add norm -1000 (by
  have hU (x : ℕ) (h3 : x.Coprime 3) (h5 : x.Coprime 5) : IsUnit (x:ZMod N) :=
    (ZMod.isUnit_iff_coprime x N).2 (((h3.pow_right a).mul_right (h5.pow_right b)).coprime_dvd_right he)
  rcases hT with rfl|rfl <;> rcases hs with rfl|rfl
  all_goals simp only [Nat.cast_ofNat,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  · rw [show fifthLinear (2:ZMod N) (1:ZMod N)= -(44:ZMod N) by unfold fifthLinear; ring]
    exact (hU 44 (by decide) (by decide)).neg
  · rw [show fifthLinear (2:ZMod N) (-1:ZMod N)= -(4:ZMod N) by unfold fifthLinear; ring]
    exact (hU 4 (by decide) (by decide)).neg
  · rw [show fifthLinear (4:ZMod N) (1:ZMod N)= -(68:ZMod N) by unfold fifthLinear; ring]
    exact (hU 68 (by decide) (by decide)).neg
  · rw [show fifthLinear (4:ZMod N) (-1:ZMod N)= -(28:ZMod N) by unfold fifthLinear; ring]
    exact (hU 28 (by decide) (by decide)).neg))

private abbrev fifth_phase_coeff {R : Type*} [CommRing R] (T s x : R) :
    fifthExceptionPhase (fifthLinear T s) (-(T+s)^2) x=phase5 T s x := by
 aesop (add norm -1000 (by
  unfold fifthExceptionPhase fifthLinear phase5
  ring))

private abbrev fifth_phase_coeff_cast {n : ℕ} (T s x : ℤ) :
    fifthExceptionPhase (↑(fifthLinear T s):ZMod n) (↑(-(T+s)^2):ZMod n) (x:ZMod n)=
      (↑(phase5 T s x):ZMod n) := by
 aesop (add norm -1000 (by
  unfold fifthExceptionPhase fifthLinear phase5
  push_cast
  ring))

private abbrev fifth_sum_zmod_range {K : Type*} [AddCommMonoid K] {n : ℕ} [NeZero n] (g : ℕ → K) :
    (∑ u : ZMod n, g u.val)=∑ k ∈ range n, g k := by
 aesop (add norm -1000 (by
  apply sum_bij (fun (u:ZMod n) _ => u.val)
  · intro u _
    exact mem_range.mpr (ZMod.val_lt u)
  · intro u _ v _ h
    exact ZMod.val_injective n h
  · intro k hk
    exact ⟨(k:ZMod n),mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hk)]⟩
  · intros
    rfl))

private abbrev fifth_eighth_root {q : ℂ} {n : ℕ} (hn : Odd n) (hq : IsPrimitiveRoot q n) :
    ∃ z : ℂ, IsPrimitiveRoot z n ∧ z^8=q := by
 aesop (add norm -1000 (by
  letI : NeZero n := ⟨hn.pos.ne'⟩
  have h8 : (8:ℕ).Coprime n := by simpa using (Nat.coprime_two_left.2 hn).pow_left 3
  let e := ZMod.unitOfCoprime 8 h8
  let t := ((e⁻¹:(ZMod n)ˣ):ZMod n).val
  have ht : t.Coprime n := ZMod.val_coe_unit_coprime e⁻¹
  have ht8 : (↑(t*8):ZMod n)=(↑(1:ℕ):ZMod n) := by
    rw [Nat.cast_mul,Nat.cast_one,show ((8:ℕ):ZMod n)=↑e from (ZMod.coe_unitOfCoprime 8 h8).symm,
      show (t:ZMod n)=↑e⁻¹ from ZMod.natCast_zmod_val _]
    exact Units.inv_mul e
  refine ⟨q^t,hq.pow_of_coprime t ht,?_⟩
  calc
    _ = q^(t*8) := (pow_mul _ _ _).symm
    _ = AddChar.zmodChar n hq.pow_eq_one ((t*8:ℕ):ZMod n) := (AddChar.zmodChar_apply' hq.pow_eq_one _).symm
    _ = q := by rw [ht8,AddChar.zmodChar_apply',pow_one]))

end MockFifth

namespace MockFifth

open Finset

private abbrev fifth_sum_fin_range {K : Type*} [AddCommMonoid K] {n : ℕ} (g : ℕ → K) :
    (∑ u : Fin n, g u.val)=∑ k ∈ range n, g k := by
 aesop (add norm -1000 (by
  apply sum_bij (fun (u:Fin n) _ => u.val)
  · intro u _
    exact mem_range.mpr u.isLt
  · intro u _ v _ h
    exact Fin.ext h
  · intro k hk
    exact ⟨⟨k,mem_range.mp hk⟩,mem_univ _,rfl⟩
  · intros
    rfl))

private abbrev fifth_project_two_progressions {r L Q : ℕ} (hr : 0< r) (hL : 0< L)
    (hRad : ∀ p : ℕ, p.Prime → p∣r*L → p∣r) (f₁ f₂ : ℕ → ℤ) (w₁ w₂ : ℕ → ℂ)
    (h : ∀ z : ℂ, IsPrimitiveRoot z (r*L) →
      (∑ j ∈ range Q, w₁ j*z^(f₁ j))+(∑ j ∈ range Q, w₂ j*z^(f₂ j))=0)
    {η : ℂ} (hη : IsPrimitiveRoot η (r*L)) (e : ZMod L) :
    (∑ j ∈ range Q, if (f₁ j:ZMod L)=e then w₁ j*η^(f₁ j) else 0)+
      (∑ j ∈ range Q, if (f₂ j:ZMod L)=e then w₂ j*η^(f₂ j) else 0)=0 := by
 aesop (add norm -1000 (by
  let f := fun c : Bool × Fin Q => if c.1 then f₁ c.2 else f₂ c.2
  let w := fun c : Bool × Fin Q => if c.1 then w₁ c.2 else w₂ c.2
  have hZ (z : ℂ) (hz : IsPrimitiveRoot z (r*L)) : ∑ i, w i*z^(f i)=0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [f,w,if_true,Bool.false_eq_true,if_false]
    rw [fifth_sum_fin_range (fun j => w₁ j*z^(f₁ j)),fifth_sum_fin_range (fun j => w₂ j*z^(f₂ j))]
    exact h z hz
  have hProj := fifth_project_lower_phase hr hL hRad f w hZ hη e
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hProj
  simp only [f,w,if_true,Bool.false_eq_true,if_false] at hProj
  rw [fifth_sum_fin_range (fun j => if (f₁ j:ZMod L)=e then w₁ j*η^(f₁ j) else 0),
    fifth_sum_fin_range (fun j => if (f₂ j:ZMod L)=e then w₂ j*η^(f₂ j) else 0)] at hProj
  exact hProj))

private abbrev fifth_alternating_progression (c D R : ℕ) (hD : Odd D) (hR : Odd R) :
    (∑ j ∈ range R, (-1:ℂ)^(c+D*j))=(-1:ℂ)^c := by
 aesop (add norm -1000 (by
  simp_rw [pow_add,pow_mul (-1:ℂ) D,hD.neg_one_pow]
  rw [← mul_sum]
  have hZ : (∑ j ∈ range R, (-1:ℂ)^j)=1 := by
    simpa only [one_pow,mul_one,show (2:ℂ)/(1+1)=1 by norm_num] using
      fifth_odd_alternation R hR (z := (1:ℂ)) (one_pow _)
  rw [hZ,mul_one]))

private abbrev fifth_projected_pair_no_zero {a b D c₁ c₂ T R : ℕ} (hT : T=2 ∨ T=4)
    (hD : Odd D) (hR : Odd R) (hDC : D.Coprime 30) (hDE : D.Coprime (3^a*5^b))
    (h₁ : c₁< D) (h₂ : c₂< D) (hd₁ : D∣30*c₁+(3*T+5)) (hd₂ : D∣30*c₂+(3*T-5))
    (h : ∀ η : ℂ, IsPrimitiveRoot η (3^a*5^b) →
      (∑ j ∈ range (3^a*5^b*R), (-1:ℂ)^(c₁+D*j)*η^(phase5 (T:ℤ) 1 ((c₁+D*j:ℕ):ℤ)))+
      (∑ j ∈ range (3^a*5^b*R), (-1:ℂ)^(c₂+D*j)*η^(phase5 (T:ℤ) (-1) ((c₂+D*j:ℕ):ℤ)))=0) : False := by
 aesop (add norm -1000 (by
  by_cases hE : 3^a*5^b=1
  · have hh := h 1 (by rw [hE]; exact IsPrimitiveRoot.one)
    simp only [hE,one_mul,one_zpow,mul_one] at hh
    rw [fifth_alternating_progression c₁ D R hD hR,fifth_alternating_progression c₂ D R hD hR] at hh
    obtain ⟨k,hK,hEqK⟩ := fifth_center_sum hD.pos h₁ h₂ hT hd₁ hd₂
    have hEven : Even (c₁+c₂) := Nat.even_iff.mpr (by
      rcases hT with hT|hT <;> rcases hK with hK|hK|hK|hK <;> rw [hT,hK] at hEqK <;> omega)
    have hOdd := (fifth_odd_root_signed_zero (by decide : Odd 1) (IsPrimitiveRoot.one (M := ℂ)) c₁ c₂ 0 0 (by simpa using hh)).1
    have := Nat.odd_iff.mp hOdd
    have := Nat.even_iff.mp hEven
    omega
  obtain ⟨r,L,hEq,hRad,hL,hL₃,hC₃,hC₅,hP⟩ := fifth_radical_35 hE
  have hRo : Odd r := by rcases hRad with rfl|rfl|rfl <;> decide
  have hr60 : (r:ℤ)∣60 := by rcases hRad with rfl|rfl|rfl <;> decide
  have hLDiv : L∣3^a*5^b := hEq.symm ▸ dvd_mul_left L r
  have hEDiv : r*L∣3^a*5^b := hEq.symm ▸ dvd_refl _
  have hCL : D.Coprime L := hDE.coprime_dvd_right hLDiv
  let e : ZMod L := (↑(phase5 (T:ℤ) 1 (c₁:ℤ)):ZMod L)
  let B₁ := fifthLinear (T:ℤ) 1
  let B₂ := fifthLinear (T:ℤ) (-1)
  let C₁ : ℤ := -((T:ℤ)+1)^2
  let C₂ : ℤ := -((T:ℤ)-1)^2
  have hB₁ : IsUnit (B₁:ZMod L) := by
    dsimp only [B₁,fifthLinear]
    push_cast
    simpa [fifthLinear] using fifth_linear_unit hT (Or.inl rfl : (1:ℤ)=1 ∨ (1:ℤ)= -1) hLDiv
  have hB₂ : IsUnit (B₂:ZMod L) := by
    dsimp only [B₂,fifthLinear]
    push_cast
    simpa [fifthLinear] using fifth_linear_unit hT (Or.inr rfl : (-1:ℤ)=1 ∨ (-1:ℤ)= -1) hLDiv
  have hN := fifth_prime_power_nil hLDiv
  obtain ⟨i,hi,hFi⟩ := fifth_identify_fiber (c := c₁) hL.pos hCL B₁ C₁ hN hB₁ e
  obtain ⟨j,hj,hFj⟩ := fifth_identify_fiber (c := c₂) hL.pos hCL B₂ C₂ hN hB₂ e
  have hiZero : i=0 := by
    have he := (hFi 0).1 (by
      dsimp only [B₁,C₁,e]
      rw [Nat.mul_zero,add_zero,fifth_phase_coeff_cast])
    simpa [eq_comm] using he
  subst i
  have hInj : Function.Injective (phase5 (T:ZMod (r*L)) (-1)) := by
    have he := fifth_nilpotent_quad_injective (-60:ZMod (r*L)) (fifthLinear (T:ZMod (r*L)) (-1))
      (-((T:ZMod (r*L))+(-1))^2) (fifth_prime_power_nil hEDiv)
      (by simpa [fifthLinear] using fifth_linear_unit hT (Or.inr rfl : (-1:ℤ)=1 ∨ (-1:ℤ)= -1) hEDiv)
    change Function.Injective (fifthExceptionPhase _ _) at he
    rw [show fifthExceptionPhase (fifthLinear (T:ZMod (r*L)) (-1)) (-(↑T+(-1))^2)=
        phase5 (T:ZMod (r*L)) (-1) from funext (fifth_phase_coeff _ _)] at he
    exact he
  refine fifth_exceptional_no_cancel hT hRad hL hL₃ hD.pos (by simpa [hEq] using hDC) (by rwa [← hEq])
    h₁ h₂ hj hd₁ hd₂ hC₃ hC₅ hInj ?_
  intro η hη
  let f₁ := fun x : ℕ => phase5 (T:ℤ) 1 ((c₁+D*x:ℕ):ℤ)
  let f₂ := fun x : ℕ => phase5 (T:ℤ) (-1) ((c₂+D*x:ℕ):ℤ)
  let w₁ := fun x : ℕ => (-1:ℂ)^(c₁+D*x)
  let w₂ := fun x : ℕ => (-1:ℂ)^(c₂+D*x)
  have hAll (z : ℂ) (hz : IsPrimitiveRoot z (r*L)) :
      (∑ x ∈ range (r*L*R), w₁ x*z^(f₁ x))+(∑ x ∈ range (r*L*R), w₂ x*z^(f₂ x))=0 := by
    rw [← hEq]
    exact h z (hEq.symm ▸ hz)
  have hFilter := fifth_project_two_progressions hRo.pos hL.pos hP f₁ f₂ w₁ w₂ hAll hη e
  have hF₁ := fifth_fiber_geometric hD hL hRo hR hr60 hi hη B₁ C₁ e hFi
  have hF₂ := fifth_fiber_geometric hD hL hRo hR hr60 hj hη B₂ C₂ e hFj
  simp only [B₁,C₁,fifth_phase_coeff,fifth_phase_coeff_cast,Nat.mul_zero,add_zero] at hF₁
  simp only [B₂,C₂,sub_eq_add_neg,fifth_phase_coeff,fifth_phase_coeff_cast] at hF₂
  dsimp only [f₁,f₂,w₁,w₂] at hFilter
  rw [hF₁,hF₂,mul_div_assoc (2:ℂ),mul_div_assoc (2:ℂ),← mul_add] at hFilter
  exact (mul_eq_zero.mp hFilter).resolve_left (by norm_num)))

end MockFifth

namespace MockFifth

open Finset

abbrev fifth_finite_algebraic_nonzero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1))
    (T : ℕ) (hT : T=2 ∨ T=4) : fifthWeightedValue q m ((T-2)/2)≠0 := by
 aesop (add norm -1000 (by
  classical
  let N := 2*m+1
  have hN : Odd N := ⟨m,rfl⟩
  letI : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨z,hz,he⟩ := fifth_eighth_root hN hq
  let χ := AddChar.zmodChar N hz.pow_eq_one
  have h₂ : IsUnit (2:ZMod N) := by
    simpa using (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 hN)
  have h₁₆ : IsUnit (2*(16:ZMod N)) := by
    simpa only [show (2:ZMod N)^5=2*16 by ring] using h₂.pow 5
  have hGauss : (∑ k : ZMod N, χ (16*k^2))≠0 := by
    intro hh
    have hG := fifth_quad_gauss χ (AddChar.zmodChar_primitive_of_primitive_root N hz) 16 h₁₆
    rw [hh,zero_mul,ZMod.card] at hG
    exact hN.pos.ne' (by exact_mod_cast hG.symm)
  intro hZero
  have hGaussEq := fifth_finite_gauss hq hz.pow_eq_one he T hT
  rw [hZero,mul_zero,mul_zero] at hGaussEq
  have hS := (mul_eq_zero.mp hGaussEq.symm).resolve_left hGauss
  let coef : Bool × ZMod N → ℤ := fun i => (-1)^i.2.val
  let f : Bool × ZMod N → ℤ := fun i => phase5 (T:ℤ) (if i.1 then 1 else -1) (i.2.val:ℤ)
  have hχ (s : ℤ) (u : ZMod N) : χ (phase5 (T:ZMod N) (s:ZMod N) u)=
      z^(phase5 (T:ℤ) s (u.val:ℤ)) := by
    rw [← fifth_char_int hz.pow_eq_one,fifth_unary_cast,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
  have hSum : ∑ i, (coef i:ℂ)*z^(f i)=0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [coef, f, if_true,Bool.false_eq_true,if_false,Int.cast_pow,Int.cast_neg,Int.cast_one]
    simpa only [← hχ,Int.cast_one,Int.cast_neg,χ,fifthAlternating] using hS
  obtain ⟨a,b,M,hEq,hM,hEM,hM30⟩ := fifth_decompose_35 hN
  let center : Bool × ZMod N → ℕ := fun i => if i.1 then 30*i.2.val+(3*T+5) else 30*i.2.val+(3*T-5)
  let offset : ℤ := 6*(T:ℤ)^2-10
  have hCenter (i : Bool × ZMod N) : 15*f i+offset= -((center i:ℤ)^2) := by
    rcases i with ⟨s,u⟩
    rcases hT with rfl|rfl <;> cases s <;>
      norm_num [f,center,offset,phase5] <;> push_cast <;> ring
  obtain ⟨D,hDM,hProj⟩ := fifth_project_ordinary M (3^a*5^b) hM.pos (by positivity) hEM hM30 f center offset
    hCenter (fun i => (coef i:ℂ))
    (fun w hw => fifth_root_linear_transfer hN.pos hz (by rwa [hEq]) coef f hSum)
  let R := M/D
  have hDR : D*R=M := Nat.mul_div_cancel' hDM
  obtain ⟨hD,hR⟩ := Nat.odd_mul.mp (hDR.symm ▸ hM)
  have hDE : D.Coprime (3^a*5^b) := (hEM.coprime_dvd_right hDM).symm
  have hD30 : D.Coprime 30 := hM30.coprime_dvd_left hDM
  obtain ⟨c₁,hc₁,hC₁⟩ := fifth_center_canonical hD.pos hD30.symm (3*T+5)
  obtain ⟨c₂,hc₂,hC₂⟩ := fifth_center_canonical hD.pos hD30.symm (3*T-5)
  have hd₁ := (hC₁ c₁).2 (Nat.mod_eq_of_lt hc₁)
  have hd₂ := (hC₂ c₂).2 (Nat.mod_eq_of_lt hc₂)
  have hDN : D∣N := by rw [hEq]; exact hDM.trans (dvd_mul_left _ _)
  have hQuot : N/D=3^a*5^b*R := by rw [hEq,Nat.mul_div_assoc _ hDM]
  refine fifth_projected_pair_no_zero hT hD hR hD30 hDE hc₁ hc₂ hd₁ hd₂ ?_
  intro η hη
  have hP := hProj η hη
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hP
  simp only [center,coef,f,if_true,Bool.false_eq_true,if_false,Int.cast_pow,Int.cast_neg,Int.cast_one] at hP
  let w₁ := fun u : ℕ => (-1:ℂ)^u*η^(phase5 (T:ℤ) 1 (u:ℤ))
  let w₂ := fun u : ℕ => (-1:ℂ)^u*η^(phase5 (T:ℤ) (-1) (u:ℤ))
  rw [fifth_sum_zmod_range (fun u => if D∣30*u+(3*T+5) then w₁ u else 0),
    fifth_sum_zmod_range (fun u => if D∣30*u+(3*T-5) then w₂ u else 0)] at hP
  simp_rw [hC₁,hC₂] at hP
  rw [fifth_progression_sum hD.pos hc₁ hDN w₁,fifth_progression_sum hD.pos hc₂ hDN w₂,hQuot] at hP
  exact hP))

abbrev fifth_weighted_values_ne_zero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    fifthWeightedValue q m 0≠0 ∧ fifthWeightedValue q m 1≠0 :=
  ⟨fifth_finite_algebraic_nonzero hq 2 (Or.inl rfl),fifth_finite_algebraic_nonzero hq 4 (Or.inr rfl)⟩

end MockFifth




namespace MockFinite

abbrev primed_sigma_all_high {n : ℕ} (hn : Odd n) (hnBound : 1201≤ n) {q : ℂ} (hq : IsPrimitiveRoot q n) :
    (longSeries (fun _ => 0)).value n q ≠ 0 := by
 aesop (add norm -1000 (by
  obtain ⟨m,rfl⟩ := hn
  let n := 2*m+1
  let s := longSeries (fun _ => 0)
  let a := MockSigma.halfPrincipal n^2
  have ha : IsPrimitiveRoot a n := MockSigma.halfPrincipal_primitive (by unfold n; omega)
  have he : s.value n a =
      ∑ k ∈ Finset.range n, (-1:ℂ)^k * MockSigma.minusProduct a k/
        MockSigma.plusOdd a (k+1) := by
    simp only [s,Series.value,longSeries,id_eq,Series.weight,Series.numeratorStep,zero_mul,pow_zero,one_mul,
      mul_one,Denominator.initialProduct,Denominator.index,Denominator.factor,oddShiftedDen,pow_one,
      MockSigma.minusProduct,MockSigma.plusOdd,Nat.add_comm 1]
  have hNonzero : s.value n a≠0 := by
    rw [he]
    exact MockSigma.literalSigma_nonzero hnBound
  have hn : Odd n := ⟨m,rfl⟩
  apply s.value_ne_zero_of_scaled hn hq ha
  intro hZero
  exact hNonzero (by rw [← s.scaled_quotient hn ha.pow_eq_one (by norm_num),hZero,zero_div])))

end MockFinite


namespace MockFifth

open Finset

private noncomputable def fifthPhiFinite (n : ℕ) (q : ℂ) (i : ℕ) : ℂ :=
  ∑ k ∈ range ((n+1)/2), (-q)^((k+i)^2)*poch5 q (q^2) k

private abbrev fifth_phi_finite_factor (q : ℂ) (m i : ℕ) :
    fifthPhiFinite (2*m+1) q i=(-q)^(i*i)*fifthWeightedValue q m i := by
 aesop (add norm -1000 (by
  rw [fifthPhiFinite,fifthWeightedValue,show (2*m+1+1)/2=m+1 by omega,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show (k+i)^2=i*i+(k*k+2*(i*k)) by ring,pow_add,mul_assoc]))

private abbrev fifth_phi_finite_ne_zero {q : ℂ} {m : ℕ} (hq : IsPrimitiveRoot q (2*m+1)) :
    fifthPhiFinite (2*m+1) q 0≠0 ∧ fifthPhiFinite (2*m+1) q 1≠0 := by
 aesop (add norm -1000 (by
  have hq₀ : q≠0 := hq.ne_zero (by omega)
  have he := fifth_weighted_values_ne_zero hq
  exact ⟨by rw [fifth_phi_finite_factor]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hq₀)) he.1,
    by rw [fifth_phi_finite_factor]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hq₀)) he.2⟩))

end MockFifth

namespace MockFinite

private abbrev fifth_short_series_eval (n : ℕ) (q : ℂ) (i : ℕ) :
    (shortSeries (fun k => (k+i)^2) (fun k => (k+i)^2) oneDen).value n q =
      MockFifth.fifthPhiFinite n q i := by
 aesop (add norm -1000 (by
  simp [Series.value, Series.weight, Series.numeratorStep, Denominator.initialProduct,
    Denominator.index, Denominator.factor, shortSeries, shortLength, oneDen,
    MockFifth.fifthPhiFinite, MockFifth.poch5, neg_power_rule q, pow_add, pow_mul,
    mul_assoc, mul_left_comm q, mul_comm, Nat.add_comm 1, pow_right_comm q 2]))

private abbrev fifth_values_nonzero {m : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q (2*m+1)) :
    (shortSeries squareIndex squareIndex oneDen).value (2*m+1) q ≠ 0 ∧
      (shortSeries raisedSquareIndex raisedSquareIndex oneDen).value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  obtain ⟨h₀,h₁⟩ := MockFifth.fifth_phi_finite_ne_zero hq
  constructor
  · change (shortSeries (fun k => (k+0)^2) (fun k => (k+0)^2) oneDen).value (2*m+1) q≠0
    rw [fifth_short_series_eval]
    exact h₀
  · change (shortSeries (fun k => (k+1)^2) (fun k => (k+1)^2) oneDen).value (2*m+1) q≠0
    rw [fifth_short_series_eval]
    exact h₁))

private abbrev value_by_cutoff (certificate : Covered 0 600)
    {m : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q (2*m+1))
    {entry : Series × ℕ} (he : entry ∈ allSeries.zip finiteCutoffs)
    (hc : entry.2 ≤ 1199) (ho : Odd entry.2)
    (hu : entry.2+2 ≤ 2*m+1 → entry.1.value (2*m+1) q ≠ 0) :
    entry.1.value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  by_cases h : 2*m+1 ≤ entry.2
  · apply certificate m (by omega) (by omega) q hq
    exact List.mem_map.mpr ⟨entry,List.mem_filter.mpr ⟨he,by simpa using h⟩,rfl⟩
  · apply hu
    obtain ⟨j,hj⟩ := ho
    omega))

set_option maxHeartbeats 2000000 in
private abbrev checked_series (certificate : Covered 0 600)
    {m : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q (2*m+1))
    (entry : Series × ℕ) (he : entry ∈ allSeries.zip finiteCutoffs) :
    entry.1.value (2*m+1) q ≠ 0 := by
 aesop (add norm -1000 (by
  have hN : shortLength (2*m+1)=m+1 := by unfold shortLength; omega
  have hOdd : Odd (2*m+1) := ⟨m,rfl⟩
  have cuts : ∀ i ∈ finiteCutoffs, i ≤ 1199 ∧ Odd i := by decide +kernel
  have hc := cuts entry.2 (List.of_mem_zip (a := entry.1) (b := entry.2) he).2
  apply value_by_cutoff certificate hq he hc.1 hc.2
  suffices hall : ∀ e ∈ allSeries.zip finiteCutoffs,
      e.2+2 ≤ 2*m+1 → e.1.value (2*m+1) q ≠ 0 from hall entry he
  simp only [allSeries,originalSeries,primedSeries,finiteCutoffs,List.cons_append,List.nil_append,
    List.zip_cons_cons,List.zip_nil_left,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  all_goals intro hl
  · exact (MockSixthTransform.phi_sigma_values_nonzero hl hq).1
  · exact shiftedDouble_series_nonzero hq _ _
  · exact (sixth_linear_values_nonzero hl hq).1
  · exact (sixth_linear_values_nonzero hl hq).2.1
  · exact (rho_values_nonzero hq).1
  · exact (MockSixthTransform.phi_sigma_values_nonzero hl hq).2.2
  · simpa [Series.value,Series.weight,Series.numeratorStep,Denominator.initialProduct,
      Denominator.index,Denominator.factor,shortSeries,hN,evenDen,squareIndex,
      MockGauss.oddNumerator,MockGauss.evenDenom,
      neg_power_rule q,pow_add,pow_mul,mul_assoc,mul_comm (q^2),Nat.add_comm 1] using
      (MockGauss.S_values_complex hq).1
  · simpa [Series.value,Series.weight,Series.numeratorStep,Denominator.initialProduct,
      Denominator.index,Denominator.factor,shortSeries,hN,evenDen,
      MockGauss.oddNumerator,MockGauss.evenDenom,
      neg_power_rule q,pow_add,pow_mul,mul_assoc,mul_comm (q^2),Nat.add_comm 1] using
      (MockGauss.S_values_complex hq).2
  · simpa [Series.value,Series.weight,Series.numeratorStep,Denominator.initialProduct,
      Denominator.index,Denominator.factor,shortSeries,hN,fourthDen,squareIndex,
      MockGauss.oddNumerator,MockGauss.fourthDenom,
      neg_power_rule q,pow_add,pow_mul,mul_assoc,mul_comm (q^4),Nat.add_comm 1] using
      MockGauss.U_zero_complex hq
  · exact (U_one_values_nonzero hl hq).1
  · exact (fifth_values_nonzero hq).1
  · exact (fifth_values_nonzero hq).2
  · simpa [Series.value,Series.weight,Series.numeratorStep,Denominator.initialProduct,
      Denominator.index,Denominator.factor,shortSeries,hN,evenDen,squareIndex,
      MockGauss.oddNumerator,MockGauss.evenDenom,
      pow_add,pow_mul,mul_assoc,mul_comm (q^2),Nat.add_comm 1] using
      MockGauss.U_second_complex hq
  · exact (MockSixthTransform.phi_sigma_values_nonzero hl hq).2.1
  · exact (sixth_linear_values_nonzero hl hq).2.2.1
  · exact primed_sigma_all_high hOdd hl hq
  · exact shiftedDouble_series_nonzero hq _ _
  · exact (sixth_linear_values_nonzero hl hq).2.2.2
  · exact (rho_values_nonzero hq).2
  · exact S_zero_primed_nonzero (by omega) hq
  · simpa [Series.value,Series.weight,Series.numeratorStep,Denominator.initialProduct,
      Denominator.index,Denominator.factor,shortSeries,hN,evenDen,
      MockGauss.oddNumerator,MockGauss.evenDenom,
      neg_power_rule q,pow_add,pow_mul,mul_assoc,mul_comm (q^2),Nat.add_comm 1] using
      MockGauss.S_prime_one_complex hq
  · exact U_zero_primed_nonzero hl hq
  · exact (U_one_values_nonzero hl hq).2))

private abbrev all_values_nonzero (certificate : Covered 0 600)
    (n : ℕ) (hn : Odd n) (q : ℂ) (hq : IsPrimitiveRoot q n)
    (z : ℂ) (hz : z ∈ originalValues n q ++ primedValues n q) : z ≠ 0 := by
 aesop (add norm -1000 (by
  rw [← allSeries_specs n q hn.pos hq.pow_eq_one] at hz
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
  obtain ⟨m,rfl⟩ := hn
  have he : (allSeries.zip finiteCutoffs).map Prod.fst=allSeries := rfl
  rw [← he] at hs
  obtain ⟨entry,he,rfl⟩ := List.mem_map.mp hs
  exact checked_series certificate hq entry he))

end MockFinite


namespace OMA.S_arxiv_2106_12953

private noncomputable def poch (a q : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (1 - a * q ^ j)

/-- The values in Theorems 1–5, in the order of formulas (3)–(6).
At an odd primitive n-th root the numerator forces each series to terminate.
For the two sixth-order functions evaluated at -q the last possible
nonzero term is at k = n - 1. For the others it is at k = (n - 1) / 2. -/
private noncomputable def originalValues (n : ℕ) (q : ℂ) : List ℂ :=
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  [
    ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * poch q (q ^ 2) k / poch (-q) q (2*k),
    ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ ((k + 1) ^ 2) * poch q (q ^ 2) k /
      poch (-q) q (2*k + 1),
    ∑ k ∈ short, (-q) ^ k * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ long, (-q) ^ ((k + 1).choose 2) * poch q (-q) k /
      poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ long, (-q) ^ ((k + 2).choose 2) * poch q (-q) k /
      poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, (-q) ^ (k ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ (k * (k + 2)) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ (k ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 4)) (q ^ 4) k,
    ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 4) k,
    ∑ k ∈ short, (-q) ^ (k ^ 2) * poch q (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * poch q (q ^ 2) k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * poch q (q ^ 2) k /
      (poch (-(q ^ 2)) (q ^ 2) k) ^ 2
  ]

/-- The primed functions in Corollaries 1–3, with their indicated signs
in the arguments. The k = 0 term of μ' is written separately in the paper. -/
private noncomputable def primedValues (n : ℕ) (q : ℂ) : List ℂ :=
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  [
    ∑ k ∈ short, q ^ k * poch q (q ^ 2) k / poch (-q) q (2*k),
    ∑ k ∈ short, q ^ (-((k - 1).choose 2 : ℤ)) * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ long, (-1 : ℂ) ^ k * poch q q k / poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, q ^ k * poch q (q ^ 2) k / poch (-q) q (2*k + 1),
    ∑ k ∈ short, q ^ (-(k.choose 2 : ℤ)) * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ long, (-1 : ℂ) ^ k * q ^ (k + 1) * poch q q k / poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k + 1)) * poch q (q ^ 2) k /
      poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k - 1)) * poch q (q ^ 2) k /
      poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (2*k*(k + 1)) * poch q (q ^ 2) k /
      poch (-(q ^ 4)) (q ^ 4) k,
    ∑ k ∈ short, (-1 : ℂ) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1) * poch q (q ^ 2) k /
      poch (-(q ^ 2)) (q ^ 4) k
  ]

private abbrev checkedMain :
    ∀ n : ℕ, Odd n → ∀ q : ℂ, IsPrimitiveRoot q n →
      ∀ z ∈ originalValues n q ++ primedValues n q, z ≠ 0 :=
  MockFinite.all_values_nonzero MockFinite.covered000to600

end OMA.S_arxiv_2106_12953

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_12953.main :=
  OMA.S_arxiv_2106_12953.checkedMain
