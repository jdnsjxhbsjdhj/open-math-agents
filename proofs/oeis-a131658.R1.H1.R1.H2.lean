import OMAReductions.R_oeis_a131658_R1_H1_R1

namespace OeisA131658Proof

section ComputableHelpers
open Finset

/-! ### Computable Modular Helpers for Fast Kernel `decide` Verifications -/

private def vpNatAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k => if p ∣ k then 1 + vpNatAux p fuel (k / p) else 0

private def vpNat (p k : ℕ) : ℕ := vpNatAux p k k

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e == 0 then acc
      else powModAux m fuel ((b * b) % m) (e / 2) (if e % 2 == 1 then (acc * b) % m else acc)

private def invMod (m e a : ℕ) : ℕ := powModAux m 12 (a % m) e 1

private def checkPrefix (m : ℕ) (invCheck : ℕ → Bool) (term : ℕ → ℕ) (pred : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, k, acc => pred k (acc % m)
  | rem + 1, k, acc =>
      pred k (acc % m) && invCheck (k + 1) && checkPrefix m invCheck term pred rem (k + 1) ((acc + term (k + 1)) % m)

private lemma checkPrefix_spec (m : ℕ) (invCheck : ℕ → Bool) (term : ℕ → ℕ)
    (pred : ℕ → ℕ → Bool) :
    ∀ (rem k₀ acc₀ : ℕ), checkPrefix m invCheck term pred rem k₀ acc₀ = true →
      (∀ t, k₀ < t → t ≤ k₀ + rem → invCheck t = true) ∧
      (∀ j, k₀ ≤ j → j ≤ k₀ + rem → pred j ((acc₀ + ∑ t ∈ Finset.Ioc k₀ j, term t) % m) = true)
  | 0, k₀, acc₀, h => by
    simp only [checkPrefix] at h
    refine ⟨fun t h1 h2 => by omega, fun j h1 h2 => ?_⟩
    have hj : j = k₀ := by omega
    subst hj; simpa using h
  | rem + 1, k₀, acc₀, h => by
    simp only [checkPrefix, Bool.and_eq_true] at h
    obtain ⟨⟨hp0, hinv1⟩, hrec⟩ := h
    obtain ⟨hinv_tail, hpred_tail⟩ := checkPrefix_spec m invCheck term pred rem (k₀ + 1) ((acc₀ + term (k₀ + 1)) % m) hrec
    constructor
    · intro t h1 h2
      by_cases ht : t = k₀ + 1
      · subst ht; exact hinv1
      · exact hinv_tail t (by omega) (by omega)
    · intro j h1 h2
      by_cases hj : j = k₀
      · subst hj; simpa using hp0
      · have hj1 : k₀ + 1 ≤ j := by omega
        have htail := hpred_tail j hj1 (by omega)
        have hsum : ∑ t ∈ Finset.Ioc k₀ j, term t = term (k₀ + 1) + ∑ t ∈ Finset.Ioc (k₀ + 1) j, term t := by
          have hpart : Finset.Ioc k₀ j = insert (k₀ + 1) (Finset.Ioc (k₀ + 1) j) := by
            ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hpart, Finset.sum_insert (by simp)]
        have hmod : ((acc₀ + term (k₀ + 1)) % m + ∑ t ∈ Finset.Ioc (k₀ + 1) j, term t) % m =
            (acc₀ + ∑ t ∈ Finset.Ioc k₀ j, term t) % m := by
          rw [hsum, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rwa [hmod] at htail

private lemma vpNatAux_eq {p : ℕ} [hp : Fact p.Prime] :
    ∀ (fuel k : ℕ), 1 ≤ k → k ≤ fuel → vpNatAux p fuel k = padicValNat p k
  | 0, k, hk, hle => by omega
  | fuel + 1, k, hk, hle => by
    unfold vpNatAux
    by_cases hd : p ∣ k
    · rw [if_pos hd]
      have hk0 : k ≠ 0 := by omega
      have hdiv_pos : 1 ≤ k / p := Nat.div_pos (Nat.le_of_dvd hk hd) hp.1.pos
      have hdiv_lt : k / p < k := Nat.div_lt_self hk hp.1.one_lt
      rw [vpNatAux_eq fuel (k / p) hdiv_pos (by omega)]
      obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left q hp.1.pos, padicValNat.mul hp.1.ne_zero (by intro h0; subst h0; simp at hk),
        padicValNat.self hp.1.one_lt]
    · rw [if_neg hd, padicValNat.eq_zero_of_not_dvd hd]

private lemma vpNat_eq_padicValNat {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    vpNat p k = padicValNat p k :=
  vpNatAux_eq k k hk (le_refl k)

private def hzmInvCheck (p M e k : ℕ) : Bool :=
  let u := k / p ^ vpNat p k
  ((u * invMod (p ^ M) e u) % (p ^ M)) == 1

private def hzmTerm (p d M e k : ℕ) : ℕ :=
  let v := vpNat p k
  let u := k / p ^ v
  (p ^ (d - v) * invMod (p ^ M) e u) % (p ^ M)

private def checkHarmonicZModList (p d M e c maxL : ℕ) (targets : List ℕ) : Bool :=
  checkPrefix (p ^ M) (hzmInvCheck p M e) (hzmTerm p d M e)
    (fun L acc => !(targets.elem L) || (acc != (c * p ^ d) % (p ^ M))) maxL 0 0

private lemma zmod_inv_eq_of_mul_mod_eq_one {p M u inv : ℕ} [hp : Fact p.Prime]
    (hnd : ¬ p ∣ u) (hmul : (u * inv) % (p ^ M) = 1) :
    (u : ZMod (p ^ M))⁻¹ = (inv : ZMod (p ^ M)) := by
  have hu : (u : ZMod (p ^ M)) * (u : ZMod (p ^ M))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one u ((hp.1.coprime_iff_not_dvd.mpr hnd).symm.pow_right M)
  have h1 : (u : ZMod (p ^ M)) * (inv : ZMod (p ^ M)) = 1 := by
    have : ((u * inv : ℕ) : ZMod (p ^ M)) = ((1 : ℕ) : ZMod (p ^ M)) := by
      rw [← ZMod.natCast_mod (u * inv) (p ^ M), hmul]
    simpa using this
  calc (u : ZMod (p ^ M))⁻¹
      = (u : ZMod (p ^ M))⁻¹ * ((u : ZMod (p ^ M)) * (inv : ZMod (p ^ M))) := by rw [h1, mul_one]
    _ = ((u : ZMod (p ^ M)) * (u : ZMod (p ^ M))⁻¹) * (inv : ZMod (p ^ M)) := by ring
    _ = (inv : ZMod (p ^ M)) := by rw [hu, one_mul]

private def checkModP (p e c0 : ℕ) : Bool :=
  ((c0 * invMod p e c0) % p == 1) &&
  checkPrefix p (fun k => (k * invMod p e k) % p == 1) (fun k => invMod p e k)
    (fun _ acc => acc != 0) (p - 1) 0 ((invMod p e c0 + (p - 1)) % p)

private lemma hzm3_J3_check :
    checkHarmonicZModList 3 4 5 161 0 68 [1, 6, 8, 21, 23, 66, 67, 68] = true := by decide

private lemma hzm3_sub1_neg_check :
    checkHarmonicZModList 3 4 5 161 1 67 [2, 6, 7, 8, 21, 22, 23, 67] = true := by decide

set_option maxRecDepth 20000 in
private lemma hzm3_sub1_66_68_check :
    checkHarmonicZModList 3 4 6 485 1 68 [66, 68] = true := by decide

set_option maxRecDepth 20000 in
private lemma hzm5_J5_check :
    checkHarmonicZModList 5 3 4 499 0 124
      [1, 2, 3, 21, 22, 23, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124] = true := by decide

set_option maxRecDepth 20000 in
private lemma hzm5_sub1_neg_check :
    checkHarmonicZModList 5 3 4 499 1 124
      [2, 4, 20, 22, 24, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124] = true := by decide

set_option maxRecDepth 20000 in
private lemma hzm5_sub1_3_21_23_check :
    checkHarmonicZModList 5 3 5 2499 1 23 [3, 21, 23] = true := by decide

private lemma mod11_check : checkModP 11 9 6 = true := by decide

private lemma mod137_check : checkModP 137 135 60 = true := by decide

end ComputableHelpers

noncomputable section

section Part1
open Finset PowerSeries

/-! ### Section 1A: `p`-adic Valuation Predicate `ValGe` on `ℚ` and Elementary Properties -/

/-- `ValGe p k x` means `x ∈ p^k ℤ_(p)` in `ℚ`. -/
def ValGe (p : ℕ) (k : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ k ≤ padicValRat p x

lemma valGe_zero (p : ℕ) (k : ℤ) : ValGe p k 0 := Or.inl rfl

lemma valGe_of_le {p : ℕ} {k l : ℤ} {x : ℚ} (hlk : l ≤ k) (hx : ValGe p k x) : ValGe p l x :=
  hx.imp_right (le_trans hlk)

lemma valGe_iff_of_ne_zero {p : ℕ} {k : ℤ} {x : ℚ} (hx : x ≠ 0) :
    ValGe p k x ↔ k ≤ padicValRat p x := by
  simp [ValGe, hx]

lemma valGe_neg {p : ℕ} {k : ℤ} {x : ℚ} (hx : ValGe p k x) : ValGe p k (-x) := by
  rcases hx with rfl | h
  · left; simp
  · right; simpa [padicValRat.neg] using h

lemma valGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with rfl | hx
    · simpa using hy
    · rcases hy with rfl | hy
      · rw [add_zero]; exact Or.inr hx
      · right
        exact le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add hxy)

lemma valGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x - y) := by
  rw [sub_eq_add_neg]; exact valGe_add hx (valGe_neg hy)

lemma valGe_sum {ι : Type*} {p : ℕ} [Fact p.Prime] {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ValGe p k (f i)) : ValGe p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valGe_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valGe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma valGe_mul {p : ℕ} [Fact p.Prime] {k l : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p l y) : ValGe p (k + l) (x * y) := by
  rcases hx with rfl | hx
  · left; simp
  · rcases hy with rfl | hy
    · left; simp
    · by_cases hxy : x * y = 0
      · exact Or.inl hxy
      · right
        have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
        have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
        rw [padicValRat.mul hx0 hy0]; omega

lemma valGe_prod_zero {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ValGe p 0 (f i)) : ValGe p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => right; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using valGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma valGe_intCast {p : ℕ} (z : ℤ) : ValGe p 0 (z : ℚ) := by
  right; rw [padicValRat.of_int]; exact Int.natCast_nonneg _

lemma valGe_natCast {p : ℕ} (n : ℕ) : ValGe p 0 (n : ℚ) := by
  right; rw [padicValRat.of_nat]; exact Int.natCast_nonneg _

lemma valGe_one {p : ℕ} : ValGe p 0 1 := by
  simpa using valGe_natCast (p := p) 1

lemma valGe_pow {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ} (hx : ValGe p k x) (m : ℕ) :
    ValGe p ((m : ℤ) * k) (x ^ m) := by
  induction m with
  | zero => simpa using valGe_one
  | succ m ih =>
    rw [pow_succ]
    have h := valGe_mul ih hx
    have heq : (m : ℤ) * k + k = ((m + 1 : ℕ) : ℤ) * k := by push_cast; ring
    rwa [heq] at h

lemma valGe_pow_zero {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : ValGe p 0 x) (m : ℕ) :
    ValGe p 0 (x ^ m) := by
  simpa using valGe_pow hx m

lemma valGe_zpow_prime {p : ℕ} [hp : Fact p.Prime] (a : ℤ) : ValGe p a ((p : ℚ) ^ a) := by
  right; rw [padicValRat.zpow, padicValRat.self hp.1.one_lt, mul_one]

lemma valGe_mul_prime_iff {p : ℕ} [hp : Fact p.Prime] (k : ℤ) (x : ℚ) :
    ValGe p (k + 1) ((p : ℚ) * x) ↔ ValGe p k x := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  constructor
  · intro h
    rcases h with h0 | hle
    · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hp0)
    · by_cases hx : x = 0
      · exact Or.inl hx
      · right
        rw [padicValRat.mul hp0 hx, padicValRat.self hp.1.one_lt] at hle
        omega
  · intro h
    have h1 : ValGe p 1 (p : ℚ) := by right; rw [padicValRat.self hp.1.one_lt]
    simpa [add_comm] using valGe_mul h1 h

lemma valGe_div_of_val {p : ℕ} [Fact p.Prime] {k l : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : y ≠ 0) (hvy : padicValRat p y ≤ l) :
    ValGe p (k - l) (x / y) := by
  rcases hx with rfl | hx
  · left; simp
  · by_cases hx0 : x = 0
    · left; simp [hx0]
    · right; rw [padicValRat.div hx0 hy]; omega

lemma valGe_inv_of_val {p : ℕ} [Fact p.Prime] {l : ℤ} {y : ℚ}
    (hy : y ≠ 0) (hvy : padicValRat p y ≤ l) : ValGe p (-l) y⁻¹ := by
  simpa [one_div] using valGe_div_of_val valGe_one hy hvy

lemma valGe_int_dvd {p : ℕ} [hp : Fact p.Prime] {z : ℤ} {k : ℕ}
    (hdvd : ((p : ℤ) ^ k) ∣ z) : ValGe p k (z : ℚ) := by
  obtain ⟨q, rfl⟩ := hdvd
  push_cast
  have h1 : ValGe p k ((p : ℚ) ^ k) := by
    simpa [zpow_natCast] using valGe_zpow_prime (p := p) (k : ℤ)
  simpa using valGe_mul h1 (valGe_intCast q)

lemma valGe_nat_dvd {p : ℕ} [hp : Fact p.Prime] {n k : ℕ}
    (hdvd : p ^ k ∣ n) : ValGe p k (n : ℚ) := by
  have h : ((p : ℤ) ^ k) ∣ (n : ℤ) := by exact_mod_cast hdvd
  simpa using valGe_int_dvd h

lemma padicValRat_nat_eq_zero_of_not_dvd {p n : ℕ} [_hp : Fact p.Prime] (hnd : ¬ p ∣ n) :
    padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]; rfl

lemma not_dvd_den_of_valGe_zero {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : ValGe p 0 x) :
    ¬ p ∣ x.den := by
  rcases hx with rfl | hle
  · simp [hp.1.not_dvd_one]
  · intro hdvd
    by_cases hx0 : x = 0
    · subst hx0; simp at hdvd; exact hp.1.ne_one hdvd
    · have hnum_nd : ¬ p ∣ x.num.natAbs := fun hnum =>
        hp.1.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hnum hdvd)
      have hnum0 : (x.num : ℚ) ≠ 0 := by
        intro h; exact hx0 (by rw [← Rat.num_div_den x, h, zero_div])
      have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hval : padicValRat p x = (padicValNat p x.num.natAbs : ℤ) - (padicValNat p x.den : ℤ) := by
        conv_lhs => rw [← Rat.num_div_den x]
        rw [padicValRat.div hnum0 hden0, padicValRat.of_int, padicValRat.of_nat]
        rfl
      have h1 : padicValNat p x.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hnum_nd
      have h2 : 1 ≤ padicValNat p x.den := one_le_padicValNat_of_dvd x.den_nz hdvd
      rw [hval, h1] at hle
      omega

/-- **Lemma 1**: a rational number in `ℤ_(p)` for all primes `p` is an integer. -/
lemma exists_int_of_forall_valGe (x : ℚ) (h : ∀ p : ℕ, p.Prime → ValGe p 0 x) :
    ∃ z : ℤ, x = (z : ℚ) := by
  have hden1 : x.den = 1 := by
    by_contra hne
    set p := x.den.minFac
    have : Fact p.Prime := ⟨Nat.minFac_prime hne⟩
    exact not_dvd_den_of_valGe_zero (h p (Nat.minFac_prime hne)) (Nat.minFac_dvd x.den)
  refine ⟨x.num, ?_⟩
  rw [← Rat.num_div_den x, hden1]; simp

/-- Fermat's Little Theorem in `ℤ_(p)`: `ValGe p 0 x → ValGe p 1 (x ^ p - x)`. -/
lemma fermat_valGe {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : ValGe p 0 x) :
    ValGe p 1 (x ^ p - x) := by
  have hden_nd : ¬ p ∣ x.den := not_dvd_den_of_valGe_zero hx
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hrew : x ^ p - x = ((x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) : ℤ) : ℚ) / (x.den : ℚ) ^ p := by
    conv_lhs => rw [← Rat.num_div_den x]
    have hpow : (x.den : ℚ) ^ p = (x.den : ℚ) ^ (p - 1) * (x.den : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel hp.1.pos]
    have hdenp0 : (x.den : ℚ) ^ (p - 1) ≠ 0 := pow_ne_zero _ hden0
    rw [div_pow, hpow]
    push_cast
    field_simp [hden0, hdenp0]
  rw [hrew]
  have hdvd : (p : ℤ) ∣ x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hden_zmod : (x.den : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hden_nd
    rw [ZMod.pow_card, ZMod.pow_card_sub_one_eq_one hden_zmod, mul_one, sub_self]
  have hnum_val : ValGe p 1 ((x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) : ℤ) : ℚ) :=
    valGe_int_dvd (p := p) (k := 1) (by simpa using hdvd)
  have hden_val : padicValRat p ((x.den : ℚ) ^ p) = 0 := by
    rw [padicValRat.pow, padicValRat_nat_eq_zero_of_not_dvd hden_nd, mul_zero]
  simpa using valGe_div_of_val hnum_val (pow_ne_zero p hden0) (le_of_eq hden_val)

/-- Legendre bound: for `k ≥ 1`, `padicValNat p k! < k`. -/
lemma padicValNat_factorial_lt {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k) :
    padicValNat p k.factorial < k := by
  have hp2 : 2 ≤ p := hp.1.two_le
  set b := Nat.log p k + 1
  have hleg := padicValNat_factorial (p := p) (n := k) (b := b) (Nat.lt_succ_self _)
  rw [hleg]
  -- Prove `(p - 1) * ∑_{i=1}^{b-1} ⌊k / p^i⌋ < k` by telescoping!
  have hmul : ∀ m : ℕ, (p - 1) * (∑ i ∈ Finset.Ico 1 (m + 1), k / p ^ i) + k / p ^ m ≤ k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), mul_add]
      have hstep : (p - 1) * (k / p ^ (m + 1)) + k / p ^ (m + 1) ≤ k / p ^ m := by
        have h1 : (p - 1) * (k / p ^ (m + 1)) + k / p ^ (m + 1) = p * (k / p ^ (m + 1)) := by
          cases p with
          | zero => omega
          | succ p' => simp; ring
        rw [h1, show k / p ^ (m + 1) = (k / p ^ m) / p by rw [pow_succ, Nat.div_div_eq_div_mul]]
        exact Nat.mul_div_le (k / p ^ m) p
      omega
  have hb_eq : b = Nat.log p k + 1 := rfl
  have hle := hmul (Nat.log p k)
  have htop : 1 ≤ k / p ^ Nat.log p k := by
    rw [Nat.le_div_iff_mul_le (pow_pos hp.1.pos _), one_mul]
    exact Nat.pow_log_le_self p (by omega)
  have h1 : 1 ≤ p - 1 := by omega
  have h2 : ∑ i ∈ Finset.Ico 1 b, k / p ^ i ≤ (p - 1) * ∑ i ∈ Finset.Ico 1 b, k / p ^ i :=
    Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [b] at h2 ⊢
  omega

/-! ### Section 1B: `substPowQ`, `expS`, Dwork's Lemma (Lemma 2), and Lemma 4 -/

private lemma mem_antidiag {n : ℕ} {p : ℕ × ℕ} :
    p ∈ Finset.HasAntidiagonal.antidiagonal n ↔ p.1 + p.2 = n :=
  Finset.HasAntidiagonal.mem_antidiagonal

def substPowQ (a : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if a ∣ n then coeff (n / a) f else 0

@[simp] lemma coeff_substPowQ (a n : ℕ) (f : PowerSeries ℚ) :
    coeff n (substPowQ a f) = if a ∣ n then coeff (n / a) f else 0 := by
  simp [substPowQ]

lemma substPowQ_zero (a : ℕ) : substPowQ a 0 = 0 := by
  ext n; simp

lemma substPowQ_one (a : ℕ) : substPowQ a 1 = 1 := by
  ext n; rw [coeff_substPowQ]; simp only [coeff_one]
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [if_neg h0]
    split_ifs with hdvd hdiv
    · exfalso; obtain ⟨q, rfl⟩ := hdvd
      rcases a with _ | a'
      · simp at h0
      · rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at hdiv; subst hdiv; simp at h0
    · rfl
    · rfl

lemma substPowQ_C (a : ℕ) (c : ℚ) : substPowQ a (C c) = C c := by
  ext n; rw [coeff_substPowQ]; simp only [coeff_C]
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [if_neg h0]
    split_ifs with hdvd hdiv
    · exfalso; obtain ⟨q, rfl⟩ := hdvd
      rcases a with _ | a'
      · simp at h0
      · rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at hdiv; subst hdiv; simp at h0
    · rfl
    · rfl

lemma substPowQ_add (a : ℕ) (f g : PowerSeries ℚ) :
    substPowQ a (f + g) = substPowQ a f + substPowQ a g := by
  ext n; simp [coeff_substPowQ]; split_ifs <;> simp

lemma substPowQ_sub (a : ℕ) (f g : PowerSeries ℚ) :
    substPowQ a (f - g) = substPowQ a f - substPowQ a g := by
  ext n; simp [coeff_substPowQ]; split_ifs <;> simp

lemma substPowQ_mul {a : ℕ} (ha : 0 < a) (f g : PowerSeries ℚ) :
    substPowQ a (f * g) = substPowQ a f * substPowQ a g := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_substPowQ]
  by_cases hdvd : a ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    rw [if_pos ⟨m, rfl⟩, Nat.mul_div_cancel_left m ha, PowerSeries.coeff_mul]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => a ∣ p.1 ∧ a ∣ p.2)]
    · refine Finset.sum_bij (fun p _ => (p.1 / a, p.2 / a)) ?_ ?_ ?_ ?_
      · rintro ⟨x, y⟩ hp
        obtain ⟨hanti, ⟨qx, rfl⟩, ⟨qy, rfl⟩⟩ := Finset.mem_filter.mp hp
        rw [mem_antidiag] at hanti ⊢
        rw [Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel_left _ ha]
        exact mul_left_cancel₀ ha.ne' (by linarith)
      · rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        obtain ⟨_, ⟨qx1, rfl⟩, ⟨qy1, rfl⟩⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, ⟨qx2, rfl⟩, ⟨qy2, rfl⟩⟩ := Finset.mem_filter.mp h2
        simp only [Nat.mul_div_cancel_left _ ha, Prod.mk.injEq] at heq
        simp [heq.1, heq.2]
      · rintro ⟨qx, qy⟩ hq
        rw [mem_antidiag] at hq; dsimp only at hq
        refine ⟨(a * qx, a * qy),
          Finset.mem_filter.mpr ⟨mem_antidiag.mpr (by dsimp only; rw [← mul_add, hq]), ⟨qx, rfl⟩, ⟨qy, rfl⟩⟩,
          by simp [Nat.mul_div_cancel_left _ ha]⟩
      · rintro ⟨x, y⟩ hp
        obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hp
        simp [coeff_substPowQ, hx, hy]
    · rintro ⟨x, y⟩ _ hne
      simp only [coeff_substPowQ] at hne
      by_contra hnot; push Not at hnot
      by_cases hx : a ∣ x
      · rw [if_neg (hnot hx), mul_zero] at hne; exact hne rfl
      · rw [if_neg hx, zero_mul] at hne; exact hne rfl
  · rw [if_neg hdvd]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨x, y⟩ hxy
    rw [mem_antidiag] at hxy
    simp only [coeff_substPowQ]
    by_cases hx : a ∣ x
    · have hy : ¬ a ∣ y := fun hy => hdvd (hxy ▸ dvd_add hx hy)
      rw [if_neg hy, mul_zero]
    · rw [if_neg hx, zero_mul]

lemma substPowQ_pow {a : ℕ} (ha : 0 < a) (f : PowerSeries ℚ) :
    ∀ k : ℕ, substPowQ a (f ^ k) = (substPowQ a f) ^ k
  | 0 => by simp [substPowQ_one]
  | k + 1 => by rw [pow_succ, pow_succ, substPowQ_mul ha, substPowQ_pow ha f k]

lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℚ} (h0 : coeff 0 f = 0) :
    ∀ {k m : ℕ}, m < k → coeff m (f ^ k) = 0
  | 0, _, h => by omega
  | k + 1, m, h => by
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    have hs := mem_antidiag.mp hab
    by_cases hb0 : b = 0
    · rw [hb0, h0, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt h0 (by omega : a < k), zero_mul]

lemma valGe_coeff_mul {p : ℕ} [Fact p.Prime] {k l : ℤ} {f g : PowerSeries ℚ} {N : ℕ}
    (hf : ∀ i ≤ N, ValGe p k (coeff i f)) (hg : ∀ i ≤ N, ValGe p l (coeff i g)) :
    ∀ i ≤ N, ValGe p (k + l) (coeff i (f * g)) := by
  intro i hi
  rw [PowerSeries.coeff_mul]
  exact valGe_sum _ _ fun q hq =>
    valGe_mul (hf q.1 (by have := mem_antidiag.mp hq; omega))
      (hg q.2 (by have := mem_antidiag.mp hq; omega))

lemma valGe_coeff_pow_zero {p : ℕ} [Fact p.Prime] {f : PowerSeries ℚ} {N : ℕ}
    (hf : ∀ i ≤ N, ValGe p 0 (coeff i f)) :
    ∀ r : ℕ, ∀ i ≤ N, ValGe p 0 (coeff i (f ^ r))
  | 0, i, _ => by rw [pow_zero, coeff_one]; split_ifs <;> [exact valGe_one; exact valGe_zero _ _]
  | r + 1, i, hi => by
    rw [pow_succ]
    simpa using valGe_coeff_mul (valGe_coeff_pow_zero hf r) hf i hi

lemma valGe_coeff_invOfUnit {p : ℕ} [Fact p.Prime] {f : PowerSeries ℚ}
    (h0 : coeff 0 f = 1) (hf : ∀ i : ℕ, ValGe p 0 (coeff i f)) :
    ∀ n : ℕ, ValGe p 0 (coeff n (f.invOfUnit 1)) := by
  have hmul : f * f.invOfUnit 1 = 1 :=
    PowerSeries.mul_invOfUnit f 1 (by rw [← coeff_zero_eq_constantCoeff_apply]; simpa using h0)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hc := congrArg (coeff n) hmul
    rw [PowerSeries.coeff_mul] at hc
    have h0n : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n := mem_antidiag.mpr (zero_add n)
    rw [← Finset.add_sum_erase _ _ h0n, h0, one_mul] at hc
    have heq : coeff n (f.invOfUnit 1) =
        coeff n (1 : PowerSeries ℚ) -
          ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
            coeff q.1 f * coeff q.2 (f.invOfUnit 1) := by linarith
    rw [heq]
    apply valGe_sub
    · rw [coeff_one]; split_ifs <;> [exact valGe_one; exact valGe_zero _ _]
    · refine valGe_sum _ _ fun q hq => ?_
      have hne := (Finset.mem_erase.mp hq).1
      have hs := mem_antidiag.mp (Finset.mem_erase.mp hq).2
      have hq2 : q.2 < n := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      simpa using valGe_mul (hf q.1) (ih q.2 hq2)

lemma valGe_coeff_mul_left_cancel {p : ℕ} [Fact p.Prime] {k : ℤ} {u f : PowerSeries ℚ}
    (hu0 : coeff 0 u = 1) (hu : ∀ i, ValGe p 0 (coeff i u))
    (huf : ∀ i, ValGe p k (coeff i (u * f))) :
    ∀ i, ValGe p k (coeff i f) := by
  have hinv := valGe_coeff_invOfUnit hu0 hu
  have hmul : u.invOfUnit 1 * u = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_invOfUnit u 1 (by rw [← coeff_zero_eq_constantCoeff_apply]; simpa using hu0)
  intro i
  have hf_eq : f = u.invOfUnit 1 * (u * f) := by rw [← mul_assoc, hmul, one_mul]
  rw [hf_eq]
  simpa using valGe_coeff_mul (fun j _ => hinv j) (fun j _ => huf j) i (le_refl i)

/-- Freshman's Dream in `PowerSeries ℚ` modulo `p ℤ_(p)[[X]]`. -/
lemma valGe_add_pow_sub {p : ℕ} [hp : Fact p.Prime] {f g : PowerSeries ℚ}
    (hf : ∀ i, ValGe p 0 (coeff i f)) (hg : ∀ i, ValGe p 0 (coeff i g)) :
    ∀ n : ℕ, ValGe p 1 (coeff n ((f + g) ^ p - (f ^ p + g ^ p))) := by
  have hbin : (f + g) ^ p - (f ^ p + g ^ p) =
      ∑ r ∈ Finset.Ioo 0 p, ((p.choose r : ℕ) : ℚ) • (f ^ r * g ^ (p - r)) := by
    rw [add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      have := hp.1.pos; omega
    have hp0 : (0 : ℕ) ≠ p := hp.1.ne_zero.symm
    rw [hsplit, Finset.sum_insert (by simp [hp0]), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, Nat.sub_zero, Nat.sub_self,
      one_mul, mul_one, Nat.cast_one]
    have hsmul : ∀ r ∈ Finset.Ioo 0 p,
        f ^ r * g ^ (p - r) * (p.choose r : PowerSeries ℚ) =
          ((p.choose r : ℕ) : ℚ) • (f ^ r * g ^ (p - r)) := by
      intro r _
      ext k; rw [mul_comm, show (p.choose r : PowerSeries ℚ) = C (p.choose r : ℚ) by simp,
        coeff_C_mul, map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl hsmul]
    ring
  intro n
  rw [hbin, map_sum]
  refine valGe_sum _ _ fun r hr => ?_
  rw [Finset.mem_Ioo] at hr
  rw [map_smul, smul_eq_mul]
  have hch : ValGe p 1 ((p.choose r : ℕ) : ℚ) :=
    by simpa using valGe_nat_dvd (p := p) (k := 1) (by simpa using hp.1.dvd_choose_self hr.1.ne' hr.2)
  have hfg : ValGe p 0 (coeff n (f ^ r * g ^ (p - r))) := by
    simpa using valGe_coeff_mul (valGe_coeff_pow_zero (fun i _ => hf i) r)
      (valGe_coeff_pow_zero (fun i _ => hg i) (p - r)) n (le_refl n)
  simpa using valGe_mul hch hfg

/-- **Lemma 2 (Dwork's Lemma)**: `S ∈ 1 + X ℚ[[X]]` with `S(X^p) = H * S^p` and `H ∈ 1 + p X ℤ_(p)[[X]]`
implies `S ∈ ℤ_(p)[[X]]`. -/
theorem dwork_lemma {p : ℕ} [hp : Fact p.Prime] {S H : PowerSeries ℚ}
    (hS0 : coeff 0 S = 1) (hH0 : coeff 0 H = 1)
    (hH : ∀ m ≥ 1, ValGe p 1 (coeff m H))
    (heq : substPowQ p S = H * S ^ p) :
    ∀ m : ℕ, ValGe p 0 (coeff m S) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [hS0]; exact valGe_one
    · -- Let `T = ∑_{j < m} (coeff j S) X^j` (coefficients all in `ℤ_(p)` by IH).
      let T : PowerSeries ℚ := ∑ j ∈ Finset.range m, C (coeff j S) * X ^ j
      have hT_coeff : ∀ k : ℕ, coeff k T = if k < m then coeff k S else 0 := by
        intro k
        simp only [T, map_sum, coeff_C_mul_X_pow]
        by_cases hkm : k < m
        · rw [if_pos hkm, Finset.sum_eq_single k]
          · rw [if_pos rfl]
          · intro j _ hne; rw [if_neg (Ne.symm hne)]
          · intro hk; exact absurd (Finset.mem_range.mpr hkm) hk
        · rw [if_neg hkm]
          apply Finset.sum_eq_zero; intro j hj
          have hjm := Finset.mem_range.mp hj
          rw [if_neg (by omega)]
      have hT0 : coeff 0 T = 1 := by rw [hT_coeff, if_pos hm_pos, hS0]
      have hT_val : ∀ k : ℕ, ValGe p 0 (coeff k T) := by
        intro k; rw [hT_coeff]; split_ifs with h
        · exact ih k h
        · exact valGe_zero _ _
      -- Compare `coeff k (S ^ r)` and `coeff k (T ^ r)` for `k < m`: identical!
      have hST_lt : ∀ r : ℕ, ∀ k < m, coeff k (S ^ r) = coeff k (T ^ r) := by
        intro r
        induction r with
        | zero => intro k _; rfl
        | succ r ihr =>
          intro k hk
          rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hs := mem_antidiag.mp hq
          rw [ihr q.1 (by omega), hT_coeff q.2, if_pos (by omega)]
      -- At degree `m`: `coeff m (S ^ r) = coeff m (T ^ r) + r * coeff m S`!
      have hST_m : ∀ r : ℕ, coeff m (S ^ r) = coeff m (T ^ r) + (r : ℚ) * coeff m S := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          have h0m : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m := mem_antidiag.mpr (zero_add m)
          have hm0 : (m, 0) ∈ Finset.HasAntidiagonal.antidiagonal m := mem_antidiag.mpr (add_zero m)
          have hne0m : (m, 0) ≠ (0, m) := by intro h; have := congrArg Prod.fst h; omega
          have hsplit : ∀ (f g : PowerSeries ℚ),
              (∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, coeff q.1 f * coeff q.2 g) =
                coeff 0 f * coeff m g + coeff m f * coeff 0 g +
                ∑ q ∈ ((Finset.HasAntidiagonal.antidiagonal m).erase (0, m)).erase (m, 0),
                  coeff q.1 f * coeff q.2 g := by
            intro f g
            rw [← Finset.add_sum_erase _ _ h0m,
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne0m, hm0⟩)]
            ring
          rw [hsplit (S ^ r) S, hsplit (T ^ r) T]
          have hrest : (∑ q ∈ ((Finset.HasAntidiagonal.antidiagonal m).erase (0, m)).erase (m, 0),
              coeff q.1 (S ^ r) * coeff q.2 S) =
              ∑ q ∈ ((Finset.HasAntidiagonal.antidiagonal m).erase (0, m)).erase (m, 0),
                coeff q.1 (T ^ r) * coeff q.2 T := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hne1 := (Finset.mem_erase.mp hq).1
            have hq' := (Finset.mem_erase.mp hq).2
            have hne2 := (Finset.mem_erase.mp hq').1
            have hs := mem_antidiag.mp (Finset.mem_erase.mp hq').2
            have hq1_lt : q.1 < m := by by_contra hge; exact hne1 (Prod.ext (by omega) (by omega))
            have hq2_lt : q.2 < m := by by_contra hge; exact hne2 (Prod.ext (by omega) (by omega))
            rw [hST_lt r q.1 hq1_lt, hT_coeff q.2, if_pos hq2_lt]
          have hS0r : coeff 0 (S ^ r) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hS0, one_pow]
          have hT0r : coeff 0 (T ^ r) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hT0, one_pow]
          rw [hrest, hS0r, hT0r, hS0, hT0, hT_coeff m, if_neg (lt_irrefl m), ihr]
          push_cast; ring
      -- Prove `ValGe p 1 (coeff m (T ^ p) - coeff m (substPowQ p T))` by induction on `k`!
      have hTp_congr : ∀ s : Finset ℕ, (∀ j ∈ s, ValGe p 0 (coeff j S)) →
          ∀ n : ℕ, ValGe p 1 (coeff n ((∑ j ∈ s, C (coeff j S) * X ^ j) ^ p -
            ∑ j ∈ s, C (coeff j S) * X ^ (p * j))) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _ n; simp [zero_pow hp.1.ne_zero, valGe_zero]
        | @insert a s ha ihs =>
          intro hvals n
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          set f : PowerSeries ℚ := C (coeff a S) * X ^ a
          set g : PowerSeries ℚ := ∑ j ∈ s, C (coeff j S) * X ^ j
          set g' : PowerSeries ℚ := ∑ j ∈ s, C (coeff j S) * X ^ (p * j)
          have hfa : ValGe p 0 (coeff a S) := hvals a (Finset.mem_insert_self a s)
          have hf_val : ∀ k, ValGe p 0 (coeff k f) := fun k => by
            simp only [f, coeff_C_mul_X_pow]; split_ifs <;> [exact hfa; exact valGe_zero _ _]
          have hg_val : ∀ k, ValGe p 0 (coeff k g) := fun k => by
            simp only [g, map_sum, coeff_C_mul_X_pow]
            exact valGe_sum _ _ fun j hj => by
              split_ifs <;> [exact hvals j (Finset.mem_insert_of_mem hj); exact valGe_zero _ _]
          have h1 := valGe_add_pow_sub hf_val hg_val n
          have h2 := ihs (fun j hj => hvals j (Finset.mem_insert_of_mem hj)) n
          have hfp : f ^ p - C (coeff a S) * X ^ (p * a) =
              C ((coeff a S) ^ p - coeff a S) * X ^ (p * a) := by
            simp only [f, mul_pow, ← map_pow, ← pow_mul, mul_comm a p, map_sub, sub_mul]
          have h3 : ValGe p 1 (coeff n (f ^ p - C (coeff a S) * X ^ (p * a))) := by
            rw [hfp, coeff_C_mul_X_pow]; split_ifs
            · exact fermat_valGe hfa
            · exact valGe_zero _ _
          have hcomb : coeff n ((f + g) ^ p - (C (coeff a S) * X ^ (p * a) + g')) =
              coeff n ((f + g) ^ p - (f ^ p + g ^ p)) +
              coeff n (f ^ p - C (coeff a S) * X ^ (p * a)) +
              coeff n (g ^ p - g') := by
            simp only [map_sub, map_add]; ring
          rw [hcomb]
          exact valGe_add (valGe_add h1 h3) h2
      -- Note `coeff m (substPowQ p S) = coeff m (∑ j ∈ range m, C (coeff j S) * X ^ (p * j))`!
      have hsub_eq : coeff m (substPowQ p S) = coeff m (∑ j ∈ Finset.range m, C (coeff j S) * X ^ (p * j)) := by
        rw [coeff_substPowQ, map_sum]
        simp only [coeff_C_mul_X_pow]
        by_cases hd : p ∣ m
        · obtain ⟨q, rfl⟩ := hd
          rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q hp.1.pos]
          have hqm : q < p * q := by
            have := hp.1.two_le
            have hq0 : 1 ≤ q := by
              by_contra h0; have : q = 0 := by omega
              subst this; simp at hm_pos
            nlinarith
          rw [Finset.sum_eq_single q]
          · rw [if_pos rfl]
          · intro j _ hne; rw [if_neg (fun h => hne (mul_left_cancel₀ hp.1.ne_zero h).symm)]
          · intro hq; exact absurd (Finset.mem_range.mpr hqm) hq
        · rw [if_neg hd]
          symm; apply Finset.sum_eq_zero; intro j _
          rw [if_neg (fun h => hd ⟨j, h⟩)]
      -- Extract `coeff m` of `substPowQ p S = H * S ^ p`:
      have hcm := congrArg (coeff m) heq
      rw [PowerSeries.coeff_mul] at hcm
      have h0m : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m := mem_antidiag.mpr (zero_add m)
      rw [← Finset.add_sum_erase _ _ h0m, hH0, one_mul, hST_m p] at hcm
      -- Show the rest of the convolution has `ValGe p 1`!
      have htail : ValGe p 1 (∑ q ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m),
          coeff q.1 H * coeff q.2 (S ^ p)) := by
        refine valGe_sum _ _ fun q hq => ?_
        have hne := (Finset.mem_erase.mp hq).1
        have hs := mem_antidiag.mp (Finset.mem_erase.mp hq).2
        have hq1_pos : 1 ≤ q.1 := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
        have hq2_lt : q.2 < m := by omega
        rw [hST_lt p q.2 hq2_lt]
        simpa using valGe_mul (hH q.1 hq1_pos) (valGe_coeff_pow_zero (fun i _ => hT_val i) p q.2 (le_refl _))
      have hTp := hTp_congr (Finset.range m) (fun j hj => ih j (Finset.mem_range.mp hj)) m
      rw [map_sub, ← hsub_eq] at hTp
      have hpS : (p : ℚ) * coeff m S =
          -(coeff m (T ^ p) - coeff m (substPowQ p S)) -
            ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m),
              coeff q.1 H * coeff q.2 (S ^ p) := by linarith
      have hval_pS : ValGe p 1 ((p : ℚ) * coeff m S) := by
        rw [hpS]; exact valGe_sub (valGe_neg hTp) htail
      exact (valGe_mul_prime_iff 0 (coeff m S)).mp (by simpa using hval_pS)

/-- Formal exponential of a series `T` with `coeff 0 T = 0`. -/
def expS (T : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ∑ j ∈ Finset.range (m + 1), coeff m (T ^ j) / (j.factorial : ℚ)

lemma coeff_expS (T : PowerSeries ℚ) (m : ℕ) :
    coeff m (expS T) = ∑ j ∈ Finset.range (m + 1), coeff m (T ^ j) / (j.factorial : ℚ) := by
  simp [expS]

lemma coeff_zero_expS (T : PowerSeries ℚ) : coeff 0 (expS T) = 1 := by
  simp [expS]

lemma expS_add {T U : PowerSeries ℚ} (hT : coeff 0 T = 0) (hU : coeff 0 U = 0) :
    expS (T + U) = expS T * expS U := by
  ext m
  rw [PowerSeries.coeff_mul, coeff_expS]
  have hext : ∀ (f : PowerSeries ℚ) (hf : coeff 0 f = 0) (a : ℕ), a ≤ m →
      coeff a (expS f) = ∑ j ∈ Finset.range (m + 1), coeff a (f ^ j) / (j.factorial : ℚ) := by
    intro f hf a ham
    rw [coeff_expS]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hnot
    have hlt : a < j := by simp only [Finset.mem_range] at hnot; omega
    rw [coeff_pow_eq_zero_of_lt hf hlt, zero_div]
  have h1 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, coeff q.1 (expS T) * coeff q.2 (expS U)) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          (coeff q.1 (T ^ i) * coeff q.2 (U ^ j)) / ((i.factorial : ℚ) * (j.factorial : ℚ)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hs := mem_antidiag.mp hq
    rw [hext T hT q.1 (by omega), hext U hU q.2 (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  simp_rw [Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal m) (t := Finset.range (m + 1))]
  have h2 : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
        (coeff q.1 (T ^ i) * coeff q.2 (U ^ j)) / ((i.factorial : ℚ) * (j.factorial : ℚ))) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        coeff m (T ^ i * U ^ j) / ((i.factorial : ℚ) * (j.factorial : ℚ)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_div, PowerSeries.coeff_mul]
  rw [h2]
  -- Group `(i, j)` by `k = i + j` (for `i + j > m`, `coeff m (T^i * U^j) = 0`)!
  have hzero_gt : ∀ i j : ℕ, m < i + j → coeff m (T ^ i * U ^ j) = 0 := by
    intro i j hgt
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero; rintro ⟨a, b⟩ hab
    have hs := mem_antidiag.mp hab
    by_cases ha : a < i
    · rw [coeff_pow_eq_zero_of_lt hT ha, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hU (by omega : b < j), mul_zero]
  have h3 : (∑ k ∈ Finset.range (m + 1), coeff m ((T + U) ^ k) / (k.factorial : ℚ)) =
      ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1),
        coeff m (T ^ i * U ^ (k - i)) / ((i.factorial : ℚ) * ((k - i).factorial : ℚ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_comm (T ^ i * U ^ (k - i)), show (k.choose i : PowerSeries ℚ) = C (k.choose i : ℚ) by simp,
      coeff_C_mul]
    have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hf1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hf2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hf3 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    field_simp [hf1, hf2, hf3]
    linear_combination coeff m (T ^ i * U ^ (k - i)) * hch
  rw [h3]
  -- Bijection between `{(k, i) | k ≤ m, i ≤ k}` and `{(i, j) | i ≤ m, j ≤ m, i + j ≤ m}`!
  symm
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ => q.1 + q.2 ≤ m)]
  · conv_rhs => rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hq
      obtain ⟨_, hle⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_range.mpr (by dsimp only; omega)⟩
    · rintro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      ext <;> omega
    · rintro ⟨k, i⟩ hki
      obtain ⟨hk, hi⟩ := Finset.mem_sigma.mp hki
      dsimp only at hk hi
      rw [Finset.mem_range] at hk hi
      refine ⟨(i, k - i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, ?_⟩
      ext
      · simp; omega
      · simp
    · rintro ⟨i, j⟩ _; simp
  · rintro ⟨i, j⟩ _ hne
    by_contra hgt; push Not at hgt
    rw [hzero_gt i j hgt, zero_div] at hne; exact hne rfl

lemma expS_nsmul {T : PowerSeries ℚ} (hT : coeff 0 T = 0) :
    ∀ k : ℕ, expS ((k : ℚ) • T) = (expS T) ^ k
  | 0 => by
    ext m; rw [Nat.cast_zero, zero_smul, pow_zero, coeff_expS, coeff_one]
    cases m with
    | zero => simp
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m)]
      apply Finset.sum_eq_zero; intro j _
      cases j with
      | zero => simp [coeff_one]
      | succ j => simp [zero_pow (Nat.succ_ne_zero j)]
  | k + 1 => by
    have hadd : ((k + 1 : ℕ) : ℚ) • T = (k : ℚ) • T + T := by
      push_cast; rw [add_smul, one_smul]
    have hk0 : coeff 0 ((k : ℚ) • T) = 0 := by rw [map_smul, hT, smul_zero]
    rw [hadd, expS_add hk0 hT, expS_nsmul hT k, pow_succ]

lemma substPowQ_expS {p : ℕ} (hp : 0 < p) {T : PowerSeries ℚ} (hT : coeff 0 T = 0) :
    substPowQ p (expS T) = expS (substPowQ p T) := by
  ext n
  rw [coeff_substPowQ, coeff_expS]
  by_cases hd : p ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [if_pos ⟨k, rfl⟩, Nat.mul_div_cancel_left k hp, coeff_expS]
    symm
    have hterm : ∀ j ∈ Finset.range (p * k + 1),
        coeff (p * k) (substPowQ p T ^ j) / (j.factorial : ℚ) =
          coeff k (T ^ j) / (j.factorial : ℚ) := by
      intro j _
      rw [← substPowQ_pow hp, coeff_substPowQ, if_pos ⟨k, rfl⟩, Nat.mul_div_cancel_left k hp]
    rw [Finset.sum_congr rfl hterm]
    symm
    refine Finset.sum_subset (Finset.range_mono (by nlinarith)) ?_
    intro j _ hnot
    have hlt : k < j := by simp only [Finset.mem_range] at hnot; omega
    rw [coeff_pow_eq_zero_of_lt hT hlt, zero_div]
  · rw [if_neg hd]
    symm; rw [coeff_expS]; apply Finset.sum_eq_zero; intro j _
    rw [← substPowQ_pow hp, coeff_substPowQ, if_neg hd, zero_div]

lemma valGe_coeff_expS_of_valGe_one {p : ℕ} [hp : Fact p.Prime] {U : PowerSeries ℚ}
    (hU0 : coeff 0 U = 0) (hU : ∀ m ≥ 1, ValGe p 1 (coeff m U)) :
    ∀ m ≥ 1, ValGe p 1 (coeff m (expS U)) := by
  have hpow_val : ∀ j : ℕ, ∀ m : ℕ, ValGe p j (coeff m (U ^ j)) := by
    intro j
    induction j with
    | zero => intro m; rw [pow_zero, coeff_one]; split_ifs <;> [exact valGe_one; exact valGe_zero _ _]
    | succ j ih =>
      intro m
      rw [pow_succ, PowerSeries.coeff_mul]
      refine valGe_sum _ _ fun q hq => ?_
      rcases Nat.eq_zero_or_pos q.2 with h0 | hpos
      · rw [h0, hU0, mul_zero]; exact valGe_zero _ _
      · have hm := valGe_mul (ih q.1) (hU q.2 hpos)
        simpa [Nat.cast_add, Nat.cast_one] using hm
  intro m hm
  rw [coeff_expS]
  refine valGe_sum _ _ fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, coeff_one, if_neg (by omega), zero_div]; exact valGe_zero _ _
  · have hfac : padicValRat p (j.factorial : ℚ) ≤ (j : ℤ) - 1 := by
      rw [padicValRat.of_nat]
      have hlt := padicValNat_factorial_lt (p := p) hj
      omega
    have hdiv := valGe_div_of_val (hpow_val j m) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) hfac
    simpa using hdiv

/-- **Lemma 4**: `A(X) B(X^p) - p A(X^p) B(X) ∈ p u X ℤ_(p)[[X]]` implies `exp(B/(u A)) ∈ ℤ_(p)[[X]]`. -/
theorem dwork_exp_quotient_int {p u : ℕ} [hp : Fact p.Prime] (hu : 0 < u)
    {A B : PowerSeries ℚ}
    (hA0 : coeff 0 A = 1) (hA : ∀ m, ValGe p 0 (coeff m A)) (hB0 : coeff 0 B = 0)
    (hcong : ∀ m ≥ 1, ValGe p (1 + (padicValNat p u : ℤ))
      (coeff m (A * substPowQ p B - C (p : ℚ) * substPowQ p A * B))) :
    ∀ m : ℕ, ValGe p 0 (coeff m (expS (C (u : ℚ)⁻¹ * (B * A.invOfUnit 1)))) := by
  set T : PowerSeries ℚ := C (u : ℚ)⁻¹ * (B * A.invOfUnit 1)
  have hT0 : coeff 0 T = 0 := by
    simp only [T, PowerSeries.coeff_mul]; simp [hB0]
  set U : PowerSeries ℚ := substPowQ p T - (p : ℚ) • T
  have hU0 : coeff 0 U = 0 := by
    simp only [U, map_sub, coeff_substPowQ, if_pos (dvd_zero p), Nat.zero_div, map_smul, hT0, smul_zero, sub_zero]
  have hAinv : A * A.invOfUnit 1 = 1 :=
    PowerSeries.mul_invOfUnit A 1 (by rw [← coeff_zero_eq_constantCoeff_apply]; simpa using hA0)
  have hAp_inv : substPowQ p A * substPowQ p (A.invOfUnit 1) = 1 := by
    rw [← substPowQ_mul hp.1.pos, hAinv, substPowQ_one]
  have hAp0 : coeff 0 (substPowQ p A) = 1 := by
    rw [coeff_substPowQ, if_pos (dvd_zero p), Nat.zero_div, hA0]
  have hAp_val : ∀ m, ValGe p 0 (coeff m (substPowQ p A)) := fun m => by
    rw [coeff_substPowQ]; split_ifs <;> [exact hA _; exact valGe_zero _ _]
  -- Algebraic identity: `(A * substPowQ p A) * U = C u⁻¹ * (A * substPowQ p B - C p * substPowQ p A * B)`!
  have hAU : (A * substPowQ p A) * U =
      C (u : ℚ)⁻¹ * (A * substPowQ p B - C (p : ℚ) * substPowQ p A * B) := by
    have hsmul : (p : ℚ) • T = C (p : ℚ) * T := by
      ext k; rw [map_smul, smul_eq_mul]; conv_rhs => rw [coeff_C_mul]
    simp only [U, hsmul, T, substPowQ_mul hp.1.pos, substPowQ_C]
    calc A * substPowQ p A *
          (C (u : ℚ)⁻¹ * (substPowQ p B * substPowQ p (A.invOfUnit 1)) -
            C (p : ℚ) * (C (u : ℚ)⁻¹ * (B * A.invOfUnit 1)))
        = C (u : ℚ)⁻¹ * (A * substPowQ p B * (substPowQ p A * substPowQ p (A.invOfUnit 1)) -
            C (p : ℚ) * substPowQ p A * B * (A * A.invOfUnit 1)) := by ring
      _ = C (u : ℚ)⁻¹ * (A * substPowQ p B - C (p : ℚ) * substPowQ p A * B) := by
          rw [hAp_inv, hAinv, mul_one, mul_one]
  have hAU_val : ∀ m : ℕ, ValGe p 1 (coeff m ((A * substPowQ p A) * U)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [PowerSeries.coeff_mul]; simp [hU0, valGe_zero]
    · rw [hAU, coeff_C_mul]
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
      have hvu : padicValRat p (u : ℚ) ≤ (padicValNat p u : ℤ) := by rw [padicValRat.of_nat]
      have hdiv := valGe_div_of_val (hcong m hm) hu0 hvu
      simpa [div_eq_inv_mul] using hdiv
  have hU_val : ∀ m : ℕ, ValGe p 1 (coeff m U) := by
    apply valGe_coeff_mul_left_cancel (u := A * substPowQ p A)
    · rw [PowerSeries.coeff_mul]; simp [hA0]
    · intro i; simpa using valGe_coeff_mul (fun j _ => hA j) (fun j _ => hAp_val j) i (le_refl i)
    · exact hAU_val
  have hrel : substPowQ p (expS T) = expS U * (expS T) ^ p := by
    rw [substPowQ_expS hp.1.pos hT0, ← expS_nsmul hT0 p, ← expS_add hU0 (by rw [map_smul, hT0, smul_zero])]
    congr 1; simp [U]
  exact dwork_lemma (coeff_zero_expS T) (coeff_zero_expS U)
    (valGe_coeff_expS_of_valGe_one hU0 (fun m _ => hU_val m)) hrel

/-! ### Section 1C: Dwork's Formal Congruences Theorem (Proposition 1) -/

/-- Block truncation `F_{m, s}(z) = ∑_{j = m p^s}^{(m+1) p^s - 1} A(j) z^j`. -/
def blockSeries (A : ℕ → ℚ) (p m s : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => if m * p ^ s ≤ j ∧ j < (m + 1) * p ^ s then A j else 0

lemma coeff_blockSeries (A : ℕ → ℚ) (p m s j : ℕ) :
    coeff j (blockSeries A p m s) = if m * p ^ s ≤ j ∧ j < (m + 1) * p ^ s then A j else 0 := by
  simp [blockSeries]

lemma blockSeries_split (A : ℕ → ℚ) {p : ℕ} (hp : 0 < p) (m s : ℕ) :
    blockSeries A p m (s + 1) =
      ∑ r ∈ Finset.range p, blockSeries A p (m * p + r) s := by
  ext j
  simp only [coeff_blockSeries, map_sum]
  by_cases h : m * p ^ (s + 1) ≤ j ∧ j < (m + 1) * p ^ (s + 1)
  · rw [if_pos h]
    set q := j / p ^ s
    have hps : 0 < p ^ s := pow_pos hp s
    have hq_lo : m * p ≤ q := by
      rw [Nat.le_div_iff_mul_le hps]; simpa [pow_succ', mul_assoc] using h.1
    have hq_hi : q < (m + 1) * p := by
      rw [Nat.div_lt_iff_lt_mul hps]; simpa [pow_succ', mul_assoc] using h.2
    set r := q - m * p
    have hr_lt : r < p := by
      have : (m + 1) * p = m * p + p := by ring
      omega
    have hq_eq : m * p + r = q := by omega
    rw [Finset.sum_eq_single r]
    · rw [hq_eq, if_pos]
      refine ⟨Nat.div_mul_le_self j (p ^ s), ?_⟩
      have hlt := Nat.lt_div_mul_add (a := j) hps
      have hmul : (q + 1) * p ^ s = q * p ^ s + p ^ s := by ring
      dsimp only [q] at hmul ⊢
      omega
    · intro r' _ hne
      rw [if_neg]; rintro ⟨h1, h2⟩
      have hq1 : m * p + r' ≤ q := (Nat.le_div_iff_mul_le hps).mpr h1
      have hq2 : q < m * p + r' + 1 := (Nat.div_lt_iff_lt_mul hps).mpr h2
      omega
    · intro hr; exact absurd (Finset.mem_range.mpr hr_lt) hr
  · rw [if_neg h]
    symm; apply Finset.sum_eq_zero; intro r hr
    have hr_lt := Finset.mem_range.mp hr
    rw [if_neg]; rintro ⟨h1, h2⟩
    apply h
    have hps : 0 < p ^ s := pow_pos hp s
    refine ⟨?_, ?_⟩
    · calc m * p ^ (s + 1) = (m * p) * p ^ s := by rw [pow_succ]; ring
        _ ≤ (m * p + r) * p ^ s := Nat.mul_le_mul_right _ (by omega)
        _ ≤ j := h1
    · calc j < (m * p + r + 1) * p ^ s := h2
        _ ≤ ((m + 1) * p) * p ^ s := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (m + 1) * p ^ (s + 1) := by rw [pow_succ]; ring

lemma blockSeries_split_pow (A : ℕ → ℚ) {p : ℕ} (hp : 0 < p) (m t s : ℕ) :
    blockSeries A p m (t + s) =
      ∑ u ∈ Finset.range (p ^ s), blockSeries A p (m * p ^ s + u) t := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    rw [show t + (s + 1) = (t + s) + 1 by omega, blockSeries_split A hp m (t + s)]
    simp_rw [ih]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => x.1 * p ^ s + x.2) ?_ ?_ ?_ ?_
    · rintro ⟨r, u⟩ hx
      obtain ⟨hr, hu⟩ := Finset.mem_sigma.mp hx
      dsimp only at hr hu
      rw [Finset.mem_range] at hr hu ⊢
      have hps : 0 < p ^ s := pow_pos hp s
      calc r * p ^ s + u < r * p ^ s + p ^ s := by omega
        _ = (r + 1) * p ^ s := by ring
        _ ≤ p * p ^ s := Nat.mul_le_mul_right _ (by omega)
        _ = p ^ (s + 1) := by rw [pow_succ']
    · rintro ⟨r1, u1⟩ h1 ⟨r2, u2⟩ h2 heq
      have hu1 := Finset.mem_range.mp (Finset.mem_sigma.mp h1).2
      have hu2 := Finset.mem_range.mp (Finset.mem_sigma.mp h2).2
      dsimp only at hu1 hu2
      have hps : 0 < p ^ s := pow_pos hp s
      have hr : r1 = r2 := by
        have d1 : (r1 * p ^ s + u1) / p ^ s = r1 := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hps, Nat.div_eq_of_lt hu1, add_zero]
        have d2 : (r2 * p ^ s + u2) / p ^ s = r2 := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hps, Nat.div_eq_of_lt hu2, add_zero]
        rw [← d1, heq, d2]
      subst hr
      have hu : u1 = u2 := by dsimp only at heq; omega
      subst hu; rfl
    · intro v hv
      rw [Finset.mem_range] at hv
      have hps : 0 < p ^ s := pow_pos hp s
      refine ⟨⟨v / p ^ s, v % p ^ s⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hps).mpr (by simpa [pow_succ'] using hv)),
         Finset.mem_range.mpr (Nat.mod_lt v hps)⟩, ?_⟩
      simpa [mul_comm] using Nat.div_add_mod v (p ^ s)
    · rintro ⟨r, u⟩ _
      congr 1; rw [pow_succ']; ring

/-- **Proposition 1 (Dwork's Formal Congruences Theorem, `A_r = g_r = A`)**:
for every `s, m : ℕ`, `F(z^p) F_{m, s+1}(z) - F(z) F_{m, s}(z^p) ∈ p^{s+1} A(m) ℤ_(p)[[z]]`. -/
theorem dwork_formal_congruence {p : ℕ} [hp : Fact p.Prime] {A : ℕ → ℚ}
    (hA0 : A 0 = 1) (hAne : ∀ m, A m ≠ 0) (hAint : ∀ m, ValGe p 0 (A m))
    (hDwork : ∀ (u v n s : ℕ), u < p ^ s → v < p →
      ValGe p ((s + 1 : ℕ) + padicValRat p (A n) - padicValRat p (A (v + u * p)))
        (A (v + u * p + n * p ^ (s + 1)) / A (v + u * p) - A (u + n * p ^ s) / A u)) :
    ∀ (s m k : ℕ),
      ValGe p ((s + 1 : ℕ) + padicValRat p (A m))
        (coeff k (substPowQ p (PowerSeries.mk A) * blockSeries A p m (s + 1) -
          PowerSeries.mk A * substPowQ p (blockSeries A p m s))) := by
  set F : PowerSeries ℚ := PowerSeries.mk A
  have hF0 : coeff 0 F = 1 := by simp [F, hA0]
  have hFint : ∀ k, ValGe p 0 (coeff k F) := fun k => by simp [F, hAint k]
  let E : ℕ → ℕ → PowerSeries ℚ := fun m s =>
    substPowQ p F * blockSeries A p m (s + 1) - F * substPowQ p (blockSeries A p m s)
  -- Helper: `E m (t + r) = ∑ u ∈ range (p^r), E (m * p^r + u) t`!
  have hE_split : ∀ m t r : ℕ, E m (t + r) = ∑ u ∈ Finset.range (p ^ r), E (m * p ^ r + u) t := by
    intro m t r
    have h1 : blockSeries A p m (t + r + 1) =
        ∑ u ∈ Finset.range (p ^ r), blockSeries A p (m * p ^ r + u) (t + 1) := by
      rw [show t + r + 1 = (t + 1) + r by omega]; exact blockSeries_split_pow A hp.1.pos m (t + 1) r
    have h2 : blockSeries A p m (t + r) =
        ∑ u ∈ Finset.range (p ^ r), blockSeries A p (m * p ^ r + u) t :=
      blockSeries_split_pow A hp.1.pos m t r
    have h2p : substPowQ p (blockSeries A p m (t + r)) =
        ∑ u ∈ Finset.range (p ^ r), substPowQ p (blockSeries A p (m * p ^ r + u) t) := by
      rw [h2]
      clear h1 h2
      induction (Finset.range (p ^ r)) using Finset.induction_on with
      | empty => simp [substPowQ_zero]
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, substPowQ_add, ih]
    simp only [E, h1, h2p, Finset.mul_sum, Finset.sum_sub_distrib]
  -- Helper: multiplying condition `(iii)` by `A (v + u * p)` clears its denominator!
  have hDwork' : ∀ (u v n s : ℕ), u < p ^ s → v < p →
      ValGe p ((s + 1 : ℕ) + padicValRat p (A n))
        (A (v + u * p + n * p ^ (s + 1)) - (A (u + n * p ^ s) / A u) * A (v + u * p)) := by
    intro u v n s hu hv
    have h1 := hDwork u v n s hu hv
    have hAv : ValGe p (padicValRat p (A (v + u * p))) (A (v + u * p)) := Or.inr (le_refl _)
    have hm := valGe_mul h1 hAv
    have hrew : (A (v + u * p + n * p ^ (s + 1)) / A (v + u * p) - A (u + n * p ^ s) / A u) * A (v + u * p) =
        A (v + u * p + n * p ^ (s + 1)) - (A (u + n * p ^ s) / A u) * A (v + u * p) := by
      rw [sub_mul, div_mul_cancel₀ _ (hAne _)]
    rw [hrew] at hm
    have hexp : (↑(s + 1) + padicValRat p (A n) - padicValRat p (A (v + u * p)) + padicValRat p (A (v + u * p))) =
        ↑(s + 1) + padicValRat p (A n) := by ring
    rwa [hexp] at hm
  -- Helper: `coeff k (∑_{m ≤ k} E m s) = 0`!
  have hsum_E_zero : ∀ (s k : ℕ), coeff k (∑ m ∈ Finset.range (k + 1), E m s) = 0 := by
    intro s k
    have hFb1 : ∀ i ≤ k, coeff i (∑ m ∈ Finset.range (k + 1), blockSeries A p m (s + 1)) = coeff i F := by
      intro i hi
      rw [map_sum]; simp only [coeff_blockSeries, F, coeff_mk]
      have hps : 0 < p ^ (s + 1) := pow_pos hp.1.pos _
      set q := i / p ^ (s + 1)
      have hq_le : q ≤ k := le_trans (Nat.div_le_self i _) hi
      rw [Finset.sum_eq_single q]
      · rw [if_pos ⟨Nat.div_mul_le_self i _, by
            have hlt := Nat.lt_div_mul_add (a := i) hps
            have hmul : (q + 1) * p ^ (s + 1) = q * p ^ (s + 1) + p ^ (s + 1) := by ring
            dsimp only [q] at hmul ⊢; omega⟩]
      · intro m _ hne; rw [if_neg]; rintro ⟨h1, h2⟩
        have := (Nat.le_div_iff_mul_le hps).mpr h1
        have := (Nat.div_lt_iff_lt_mul hps).mpr h2
        omega
      · intro hq; exact absurd (Finset.mem_range.mpr (by omega)) hq
    have hFb2 : ∀ i ≤ k, coeff i (∑ m ∈ Finset.range (k + 1), substPowQ p (blockSeries A p m s)) = coeff i (substPowQ p F) := by
      intro i hi
      rw [map_sum]; simp only [coeff_substPowQ, coeff_blockSeries, F, coeff_mk]
      by_cases hd : p ∣ i
      · rw [if_pos hd]
        have hps : 0 < p ^ s := pow_pos hp.1.pos _
        set q := (i / p) / p ^ s
        have hq_le : q ≤ k := le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) hi)
        rw [Finset.sum_eq_single q]
        · rw [if_pos hd, if_pos ⟨Nat.div_mul_le_self _ _, by
              have hlt := Nat.lt_div_mul_add (a := i / p) hps
              have hmul : (q + 1) * p ^ s = q * p ^ s + p ^ s := by ring
              dsimp only [q] at hmul ⊢; omega⟩]
        · intro m _ hne; rw [if_pos hd, if_neg]; rintro ⟨h1, h2⟩
          have := (Nat.le_div_iff_mul_le hps).mpr h1
          have := (Nat.div_lt_iff_lt_mul hps).mpr h2
          omega
        · intro hq; exact absurd (Finset.mem_range.mpr (by omega)) hq
      · rw [if_neg hd]; apply Finset.sum_eq_zero; intro m _; rw [if_neg hd]
    have hE_sum : (∑ m ∈ Finset.range (k + 1), E m s) =
        substPowQ p F * (∑ m ∈ Finset.range (k + 1), blockSeries A p m (s + 1)) -
          F * (∑ m ∈ Finset.range (k + 1), substPowQ p (blockSeries A p m s)) := by
      simp only [E, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hE_sum, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have hL : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        coeff q.1 (substPowQ p F) * coeff q.2 (∑ m ∈ Finset.range (k + 1), blockSeries A p m (s + 1))) =
        coeff k (substPowQ p F * F) := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hFb1 q.2 (by have := mem_antidiag.mp hq; omega)]
    have hR : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        coeff q.1 F * coeff q.2 (∑ m ∈ Finset.range (k + 1), substPowQ p (blockSeries A p m s))) =
        coeff k (F * substPowQ p F) := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hFb2 q.2 (by have := mem_antidiag.mp hq; omega)]
    rw [hL, hR, mul_comm (substPowQ p F) F, sub_self]
  -- Strong induction on `s`!
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    -- Step 1: For EVERY `m`, prove `E m s - C (A m) * X ^ (m * p ^ (s + 1)) * E 0 s ∈ p^(s+1) A(m) ℤ_(p)[[X]]`!
    have hrel : ∀ (m k : ℕ),
        ValGe p ((s + 1 : ℕ) + padicValRat p (A m))
          (coeff k (E m s - C (A m) * X ^ (m * p ^ (s + 1)) * E 0 s)) := by
      intro m
      -- First compare `blockSeries A p m (s + 1)` with `X^(m p^(s+1)) * ∑_{u < p^s} (A(u+mp^s)/A u) • blockSeries A p u 1`!
      set R1 : PowerSeries ℚ :=
        blockSeries A p m (s + 1) -
          X ^ (m * p ^ (s + 1)) * ∑ u ∈ Finset.range (p ^ s), C (A (u + m * p ^ s) / A u) * blockSeries A p u 1
      have hR1_val : ∀ k : ℕ, ValGe p ((s + 1 : ℕ) + padicValRat p (A m)) (coeff k R1) := by
        intro k
        simp only [R1, map_sub, coeff_blockSeries]
        rw [mul_comm (X ^ (m * p ^ (s + 1))), coeff_mul_X_pow']
        by_cases hlo : m * p ^ (s + 1) ≤ k
        · rw [if_pos hlo]
          set j := k - m * p ^ (s + 1)
          have hkj : k = j + m * p ^ (s + 1) := by omega
          by_cases hhi : j < p ^ (s + 1)
          · have hmem : m * p ^ (s + 1) ≤ k ∧ k < (m + 1) * p ^ (s + 1) := ⟨hlo, by nlinarith⟩
            rw [if_pos hmem, map_sum]
            set u := j / p
            set v := j % p
            have hu_lt : u < p ^ s := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by simpa [pow_succ] using hhi)
            have hv_lt : v < p := Nat.mod_lt j hp.1.pos
            have hj_eq : j = v + u * p := by
              have hdm := Nat.div_add_mod j p
              dsimp only [u, v]; linarith
            rw [Finset.sum_eq_single u]
            · rw [coeff_C_mul, coeff_blockSeries, if_pos ⟨by rw [pow_one]; linarith, by rw [pow_one]; nlinarith⟩, hkj, hj_eq]
              exact hDwork' u v m s hu_lt hv_lt
            · intro u' _ hne
              rw [coeff_C_mul, coeff_blockSeries, if_neg, mul_zero]
              rintro ⟨h1, h2⟩
              have := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by simpa [pow_one] using h1)
              have := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by simpa [pow_one] using h2)
              omega
            · intro hu; exact absurd (Finset.mem_range.mpr hu_lt) hu
          · rw [if_neg (by rintro ⟨_, h2⟩; apply hhi; nlinarith), map_sum]
            have hsum0 : (∑ u ∈ Finset.range (p ^ s),
                coeff j (C (A (u + m * p ^ s) / A u) * blockSeries A p u 1)) = 0 := by
              apply Finset.sum_eq_zero; intro u hu
              have hu_lt := Finset.mem_range.mp hu
              rw [coeff_C_mul, coeff_blockSeries, if_neg, mul_zero]
              rintro ⟨_, h2⟩
              have : (u + 1) * p ^ 1 ≤ p ^ (s + 1) := by
                rw [pow_one, pow_succ]; exact Nat.mul_le_mul_right p (by omega)
              omega
            rw [hsum0, sub_zero]; exact valGe_zero _ _
        · rw [if_neg hlo, if_neg (by rintro ⟨h1, _⟩; exact hlo h1), sub_zero]; exact valGe_zero _ _
      -- Exact identity for `substPowQ p (blockSeries A p m s)`:
      have hR2_eq : substPowQ p (blockSeries A p m s) =
          X ^ (m * p ^ (s + 1)) * ∑ u ∈ Finset.range (p ^ s),
            C (A (u + m * p ^ s) / A u) * substPowQ p (blockSeries A p u 0) := by
        ext k
        rw [mul_comm (X ^ (m * p ^ (s + 1))), coeff_mul_X_pow', coeff_substPowQ]
        by_cases hlo : m * p ^ (s + 1) ≤ k
        · rw [if_pos hlo, map_sum]
          set j := k - m * p ^ (s + 1)
          have hkj : k = j + m * p ^ (s + 1) := by omega
          by_cases hd : p ∣ k
          · have hdj : p ∣ j := by
              have hd2 : p ∣ m * p ^ (s + 1) := dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero s)) m
              obtain ⟨a, ha⟩ := hd; obtain ⟨b, hb⟩ := hd2
              refine ⟨a - b, ?_⟩; rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
            rw [if_pos hd, coeff_blockSeries]
            have hdiv : k / p = j / p + m * p ^ s := by
              obtain ⟨q, hq⟩ := hdj
              have h1 : k = p * (q + m * p ^ s) := by rw [hkj, hq, pow_succ]; ring
              rw [h1, hq, Nat.mul_div_cancel_left _ hp.1.pos, Nat.mul_div_cancel_left _ hp.1.pos]
            by_cases hhi : j / p < p ^ s
            · rw [if_pos ⟨by rw [hdiv]; exact Nat.le_add_left _ _, by rw [hdiv]; nlinarith⟩]
              rw [Finset.sum_eq_single (j / p)]
              · rw [coeff_C_mul, coeff_substPowQ, if_pos hdj, coeff_blockSeries,
                  if_pos ⟨by simp, by simp⟩, hdiv, div_mul_cancel₀ _ (hAne _)]
              · intro u' _ hne
                rw [coeff_C_mul, coeff_substPowQ, if_pos hdj, coeff_blockSeries, if_neg, mul_zero]
                rintro ⟨h1, h2⟩; simp at h1 h2; omega
              · intro hu; exact absurd (Finset.mem_range.mpr hhi) hu
            · rw [if_neg (by rintro ⟨_, h2⟩; apply hhi; rw [hdiv] at h2; nlinarith)]
              symm; apply Finset.sum_eq_zero; intro u hu
              have hu_lt := Finset.mem_range.mp hu
              rw [coeff_C_mul, coeff_substPowQ, if_pos hdj, coeff_blockSeries, if_neg, mul_zero]
              rintro ⟨h1, h2⟩; simp at h1 h2; omega
          · rw [if_neg hd]
            symm; apply Finset.sum_eq_zero; intro u _
            have hndj : ¬ p ∣ j := by
              intro hdj; apply hd; rw [hkj]
              exact dvd_add hdj (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero s)) m)
            rw [coeff_C_mul, coeff_substPowQ, if_neg hndj, mul_zero]
        · rw [if_neg hlo]
          split_ifs with hd
          · rw [coeff_blockSeries, if_neg]; rintro ⟨h1, _⟩
            apply hlo
            have : m * p ^ (s + 1) = (m * p ^ s) * p := by rw [pow_succ]; ring
            rw [this]
            calc m * p ^ s * p ≤ (k / p) * p := Nat.mul_le_mul_right p h1
              _ ≤ k := Nat.div_mul_le_self k p
          · rfl
      -- Now combine `R1` and `hR2_eq`:
      -- `E m s = substPowQ p F * R1 + X^(m p^(s+1)) * ∑_{u < p^s} C(A(u+mp^s)/A u) * E u 0`!
      have hEm_eq : E m s = substPowQ p F * R1 +
          X ^ (m * p ^ (s + 1)) * ∑ u ∈ Finset.range (p ^ s), C (A (u + m * p ^ s) / A u) * E u 0 := by
        have hbl : blockSeries A p m (s + 1) =
            R1 + X ^ (m * p ^ (s + 1)) * ∑ u ∈ Finset.range (p ^ s),
              C (A (u + m * p ^ s) / A u) * blockSeries A p u 1 := by dsimp only [R1]; ring
        simp only [E, hbl, hR2_eq, mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        have h1 : (∑ x ∈ Finset.range (p ^ s),
              substPowQ p F * (X ^ (m * p ^ (s + 1)) * (C (A (x + m * p ^ s) / A x) * blockSeries A p x 1))) =
            ∑ x ∈ Finset.range (p ^ s),
              X ^ (m * p ^ (s + 1)) * (C (A (x + m * p ^ s) / A x) * (substPowQ p F * blockSeries A p x 1)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have h2 : (∑ x ∈ Finset.range (p ^ s),
              F * (X ^ (m * p ^ (s + 1)) * (C (A (x + m * p ^ s) / A x) * substPowQ p (blockSeries A p x 0)))) =
            ∑ x ∈ Finset.range (p ^ s),
              X ^ (m * p ^ (s + 1)) * (C (A (x + m * p ^ s) / A x) * (F * substPowQ p (blockSeries A p x 0))) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2]; ring
      -- Telescope `A(u + m p^s) / A u - A m = ∑_{t=0}^{s-1} (A(u/p^t + m p^{s-t})/A(u/p^t) - A(u/p^{t+1} + m p^{s-t-1})/A(u/p^{t+1}))`!
      have htel : ∀ u ∈ Finset.range (p ^ s),
          A (u + m * p ^ s) / A u - A m =
            ∑ t ∈ Finset.range s,
              (A (u / p ^ t + m * p ^ (s - t)) / A (u / p ^ t) -
               A (u / p ^ (t + 1) + m * p ^ (s - (t + 1))) / A (u / p ^ (t + 1))) := by
        intro u hu
        have hu_lt := Finset.mem_range.mp hu
        let g : ℕ → ℚ := fun t => A (u / p ^ t + m * p ^ (s - t)) / A (u / p ^ t)
        have hsub_tel : ∀ r : ℕ, (∑ t ∈ Finset.range r, (g t - g (t + 1))) = g 0 - g r := by
          intro r; induction r with
          | zero => simp
          | succ r ihr => rw [Finset.sum_range_succ, ihr]; ring
        rw [hsub_tel s]
        simp only [g, pow_zero, Nat.div_one, Nat.sub_zero, Nat.sub_self, mul_one,
          Nat.div_eq_of_lt hu_lt, zero_add, hA0, div_one]
      have hE0_sum : E 0 s = ∑ u ∈ Finset.range (p ^ s), E u 0 := by
        simpa using hE_split 0 0 s
      -- Rewrite `∑_{u < p^s} C(A(u+mp^s)/A u) * E u 0 - C (A m) * E 0 s`!
      have hdiff_eq : E m s - C (A m) * X ^ (m * p ^ (s + 1)) * E 0 s =
          substPowQ p F * R1 +
          X ^ (m * p ^ (s + 1)) *
            ∑ t ∈ Finset.range s,
              ∑ q ∈ Finset.range (p ^ (s - t)),
                C (A (q + m * p ^ (s - t)) / A q -
                   A (q / p + m * p ^ (s - (t + 1))) / A (q / p)) * E q t := by
        rw [hEm_eq, hE0_sum]
        have hstep1 : (∑ u ∈ Finset.range (p ^ s), C (A (u + m * p ^ s) / A u) * E u 0) -
            C (A m) * ∑ u ∈ Finset.range (p ^ s), E u 0 =
            ∑ u ∈ Finset.range (p ^ s),
              ∑ t ∈ Finset.range s,
                C (A (u / p ^ t + m * p ^ (s - t)) / A (u / p ^ t) -
                   A (u / p ^ (t + 1) + m * p ^ (s - (t + 1))) / A (u / p ^ (t + 1))) * E u 0 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← sub_mul, ← map_sub, htel u hu, map_sum, Finset.sum_mul]
        have hstep2 : (∑ t ∈ Finset.range s, ∑ u ∈ Finset.range (p ^ s),
            C (A (u / p ^ t + m * p ^ (s - t)) / A (u / p ^ t) -
               A (u / p ^ (t + 1) + m * p ^ (s - (t + 1))) / A (u / p ^ (t + 1))) * E u 0) =
            ∑ t ∈ Finset.range s, ∑ q ∈ Finset.range (p ^ (s - t)),
              C (A (q + m * p ^ (s - t)) / A q -
                 A (q / p + m * p ^ (s - (t + 1))) / A (q / p)) * E q t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hts : t < s := Finset.mem_range.mp ht
          have hEqt : ∀ q : ℕ, E q t = ∑ r ∈ Finset.range (p ^ t), E (q * p ^ t + r) 0 := fun q => by
            simpa using hE_split q 0 t
          simp_rw [hEqt, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_sigma']
          symm
          refine Finset.sum_bij (fun x _ => x.1 * p ^ t + x.2) ?_ ?_ ?_ ?_
          · rintro ⟨q, r⟩ hx
            obtain ⟨hq, hr⟩ := Finset.mem_sigma.mp hx
            dsimp only at hq hr
            rw [Finset.mem_range] at hq hr ⊢
            have hpt : 0 < p ^ t := pow_pos hp.1.pos t
            calc q * p ^ t + r < q * p ^ t + p ^ t := by omega
              _ = (q + 1) * p ^ t := by ring
              _ ≤ p ^ (s - t) * p ^ t := Nat.mul_le_mul_right _ (by omega)
              _ = p ^ s := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          · rintro ⟨q1, r1⟩ h1 ⟨q2, r2⟩ h2 heq
            have hr1 := Finset.mem_range.mp (Finset.mem_sigma.mp h1).2
            have hr2 := Finset.mem_range.mp (Finset.mem_sigma.mp h2).2
            dsimp only at hr1 hr2
            have hpt : 0 < p ^ t := pow_pos hp.1.pos t
            have hq : q1 = q2 := by
              have d1 : (q1 * p ^ t + r1) / p ^ t = q1 := by
                rw [Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hpt, Nat.div_eq_of_lt hr1, add_zero]
              have d2 : (q2 * p ^ t + r2) / p ^ t = q2 := by
                rw [Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hpt, Nat.div_eq_of_lt hr2, add_zero]
              rw [← d1, heq, d2]
            subst hq; have : r1 = r2 := by dsimp only at heq; omega
            subst this; rfl
          · intro u hu
            rw [Finset.mem_range] at hu
            have hpt : 0 < p ^ t := pow_pos hp.1.pos t
            refine ⟨⟨u / p ^ t, u % p ^ t⟩, Finset.mem_sigma.mpr
              ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hpt).mpr (by
                rwa [← pow_add, Nat.sub_add_cancel (by omega)])),
               Finset.mem_range.mpr (Nat.mod_lt u hpt)⟩, ?_⟩
            simpa [mul_comm] using Nat.div_add_mod u (p ^ t)
          · rintro ⟨q, r⟩ hx
            have hr := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2
            have hpt : 0 < p ^ t := pow_pos hp.1.pos t
            have hd1 : (q * p ^ t + r) / p ^ t = q := by
              rw [Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hpt, Nat.div_eq_of_lt hr, add_zero]
            have hd2 : (q * p ^ t + r) / p ^ (t + 1) = q / p := by
              rw [pow_succ, ← Nat.div_div_eq_div_mul, hd1]
            rw [hd1, hd2]
        rw [Finset.sum_comm] at hstep2
        calc substPowQ p F * R1 +
              X ^ (m * p ^ (s + 1)) * ∑ u ∈ Finset.range (p ^ s), C (A (u + m * p ^ s) / A u) * E u 0 -
              C (A m) * X ^ (m * p ^ (s + 1)) * ∑ u ∈ Finset.range (p ^ s), E u 0
            = substPowQ p F * R1 +
              X ^ (m * p ^ (s + 1)) *
                ((∑ u ∈ Finset.range (p ^ s), C (A (u + m * p ^ s) / A u) * E u 0) -
                  C (A m) * ∑ u ∈ Finset.range (p ^ s), E u 0) := by ring
          _ = _ := by rw [hstep1, hstep2]
      intro k
      rw [hdiff_eq, map_add]
      apply valGe_add
      · have hFp_val : ∀ i, ValGe p 0 (coeff i (substPowQ p F)) := fun i => by
          rw [coeff_substPowQ]; split_ifs <;> [exact hFint _; exact valGe_zero _ _]
        simpa using valGe_coeff_mul (fun i _ => hFp_val i) (fun i _ => hR1_val i) k (le_refl k)
      · rw [mul_comm (X ^ (m * p ^ (s + 1))), coeff_mul_X_pow']
        split_ifs with hle
        · rw [map_sum]
          refine valGe_sum _ _ fun t ht => ?_
          have hts : t < s := Finset.mem_range.mp ht
          rw [map_sum]
          refine valGe_sum _ _ fun q hq => ?_
          have hq_lt := Finset.mem_range.mp hq
          rw [coeff_C_mul]
          -- Apply `hDwork` with `(u, v, n, s') = (q / p, q % p, m, s - t - 1)`!
          set s' := s - t - 1
          have hs'_succ : s' + 1 = s - t := by omega
          have hs'_eq : s' = s - (t + 1) := by omega
          have hqu : q / p < p ^ s' :=
            (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by rw [← pow_succ, hs'_succ]; exact hq_lt)
          have hqv : q % p < p := Nat.mod_lt q hp.1.pos
          have hq_decomp : q % p + q / p * p = q := by
            have hdm := Nat.div_add_mod q p; linarith
          have hDw := hDwork (q / p) (q % p) m s' hqu hqv
          rw [hq_decomp, hs'_succ] at hDw
          rw [hs'_eq] at hDw
          have hEih := ih t hts q (k - m * p ^ (s + 1))
          have hm := valGe_mul hDw hEih
          have hexp : (↑(s - t) + padicValRat p (A m) - padicValRat p (A q) + (↑(t + 1) + padicValRat p (A q))) =
              ↑(s + 1) + padicValRat p (A m) := by omega
          rwa [hexp] at hm
        · exact valGe_zero _ _
    -- Step 2: Sum `hrel` over `m = 0 .. k` to deduce `ValGe p (s + 1) (coeff k (E 0 s))`!
    have hE0 : ∀ k : ℕ, ValGe p (s + 1 : ℕ) (coeff k (E 0 s)) := by
      have hFu : ∀ k : ℕ, ValGe p (s + 1 : ℕ) (coeff k (substPowQ (p ^ (s + 1)) F * E 0 s)) := by
        intro k
        have hF_trunc : coeff k (substPowQ (p ^ (s + 1)) F * E 0 s) =
            coeff k ((∑ m ∈ Finset.range (k + 1), C (A m) * X ^ (m * p ^ (s + 1))) * E 0 s) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          congr 1
          have hq1_le : q.1 ≤ k := by have := mem_antidiag.mp hq; omega
          rw [coeff_substPowQ, map_sum]
          simp only [coeff_C_mul_X_pow]
          have hps : 0 < p ^ (s + 1) := pow_pos hp.1.pos _
          by_cases hd : p ^ (s + 1) ∣ q.1
          · obtain ⟨m, hm⟩ := hd
            rw [if_pos ⟨m, hm⟩, hm, Nat.mul_div_cancel_left m hps]
            have hmk : m ≤ k := by
              have : m ≤ p ^ (s + 1) * m := Nat.le_mul_of_pos_left m hps
              omega
            rw [Finset.sum_eq_single m]
            · rw [if_pos (by ring)]; simp [F]
            · intro m' _ hne; rw [if_neg (fun h => hne (mul_right_cancel₀ hps.ne' (by linarith)).symm)]
            · intro hm'; exact absurd (Finset.mem_range.mpr (by omega)) hm'
          · rw [if_neg hd]
            symm; apply Finset.sum_eq_zero; intro m _
            rw [if_neg (fun h => hd ⟨m, by linarith⟩)]
        rw [hF_trunc, Finset.sum_mul, map_sum]
        have hneg : -(∑ m ∈ Finset.range (k + 1), coeff k (C (A m) * X ^ (m * p ^ (s + 1)) * E 0 s)) =
            ∑ m ∈ Finset.range (k + 1), coeff k (E m s - C (A m) * X ^ (m * p ^ (s + 1)) * E 0 s) := by
          have h0 := hsum_E_zero s k
          rw [map_sum] at h0
          simp only [map_sub, Finset.sum_sub_distrib, h0, zero_sub]
        have hsum_val : ValGe p (s + 1 : ℕ)
            (∑ m ∈ Finset.range (k + 1), coeff k (E m s - C (A m) * X ^ (m * p ^ (s + 1)) * E 0 s)) := by
          refine valGe_sum _ _ fun m _ => ?_
          have hAm_nonneg : 0 ≤ padicValRat p (A m) := (valGe_iff_of_ne_zero (hAne m)).mp (hAint m)
          exact valGe_of_le (by omega) (hrel m k)
        rw [← hneg] at hsum_val
        simpa using valGe_neg hsum_val
      have hFps0 : coeff 0 (substPowQ (p ^ (s + 1)) F) = 1 := by
        rw [coeff_substPowQ, if_pos (dvd_zero _), Nat.zero_div, hF0]
      have hFps_val : ∀ i, ValGe p 0 (coeff i (substPowQ (p ^ (s + 1)) F)) := fun i => by
        rw [coeff_substPowQ]; split_ifs <;> [exact hFint _; exact valGe_zero _ _]
      exact valGe_coeff_mul_left_cancel hFps0 hFps_val hFu
    -- Step 3: Plug `hE0` back into `hrel m k`!
    intro m k
    have hsplit : coeff k (E m s) =
        coeff k (E m s - C (A m) * X ^ (m * p ^ (s + 1)) * E 0 s) +
        coeff k (C (A m) * X ^ (m * p ^ (s + 1)) * E 0 s) := by
      rw [← map_add, sub_add_cancel]
    rw [hsplit]
    apply valGe_add (hrel m k)
    rw [show C (A m) * X ^ (m * p ^ (s + 1)) * E 0 s = (C (A m) * E 0 s) * X ^ (m * p ^ (s + 1)) by ring,
      coeff_mul_X_pow']
    split_ifs with hle
    · rw [coeff_C_mul]
      have hAm : ValGe p (padicValRat p (A m)) (A m) := Or.inr (le_refl _)
      have hm := valGe_mul hAm (hE0 (k - m * p ^ (s + 1)))
      rwa [add_comm] at hm
    · exact valGe_zero _ _

/-! ### Section 1D: Factorial Ratios `B_N(m)`, Legendre Estimates, `Γ_p`, and Lemma 10 -/

/-- `B_N(m) = (N * m)! / (m!)^N` (matches `OMA.S_oeis_a131658.factorialRatio`). -/
def BN (N m : ℕ) : ℚ := ((N * m).factorial : ℚ) / (m.factorial : ℚ) ^ N

lemma BN_zero (N : ℕ) : BN N 0 = 1 := by simp [BN]

lemma BN_one (N : ℕ) : BN N 1 = (N.factorial : ℚ) := by simp [BN]

lemma BN_pos (N m : ℕ) : 0 < BN N m := by
  unfold BN; positivity

lemma BN_ne_zero (N m : ℕ) : BN N m ≠ 0 := (BN_pos N m).ne'

/-- **Lemma `multinomial/N!`**: for `m ≥ 1` and `N ≥ 1`, `N! ∣ B_N(m)` in `ℕ`. -/
lemma N_factorial_dvd_BN_nat (N m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ k : ℕ, (k : ℚ) * (N.factorial : ℚ) = BN N m := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · refine ⟨1, ?_⟩; simp [BN, Nat.factorial_ne_zero]
    · obtain ⟨k, hk⟩ := ih hNpos
      refine ⟨((N + 1) * m - 1).choose (m - 1) * k, ?_⟩
      -- `B_{N+1}(m) / (N+1)! = ((N+1)m - 1 choose (m - 1)) * (B_N(m) / N!)`!
      have hfac_eq : (((N + 1) * m - 1).choose (m - 1) : ℚ) * ((N * m).factorial : ℚ) * (m.factorial : ℚ) * ((N + 1 : ℕ) : ℚ) =
          (((N + 1) * m).factorial : ℚ) := by
        have hch : (((N + 1) * m - 1).choose (m - 1) : ℕ) * (m - 1).factorial * (N * m).factorial =
            ((N + 1) * m - 1).factorial := by
          have hsub : (N + 1) * m - 1 - (m - 1) = N * m := by
            have : (N + 1) * m = N * m + m := by ring
            omega
          simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (n := (N + 1) * m - 1) (k := m - 1) (by
            have : (N + 1) * m = N * m + m := by ring
            omega)
        have hm_fac : m.factorial = m * (m - 1).factorial := by
          cases m with | zero => omega | succ m' => exact Nat.factorial_succ m'
        have hNm_fac : ((N + 1) * m).factorial = ((N + 1) * m) * ((N + 1) * m - 1).factorial := by
          have hpos : 1 ≤ (N + 1) * m := by nlinarith
          cases h : (N + 1) * m with
          | zero => omega
          | succ t => simp [Nat.factorial_succ]
        have hnat : ((N + 1) * m - 1).choose (m - 1) * (N * m).factorial * m.factorial * (N + 1) =
            ((N + 1) * m).factorial := by
          rw [hm_fac, hNm_fac]
          calc ((N + 1) * m - 1).choose (m - 1) * (N * m).factorial * (m * (m - 1).factorial) * (N + 1)
              = ((N + 1) * m) * (((N + 1) * m - 1).choose (m - 1) * (m - 1).factorial * (N * m).factorial) := by ring
            _ = ((N + 1) * m) * ((N + 1) * m - 1).factorial := by rw [hch]
        exact_mod_cast hnat
      have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hNf : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      calc ((((N + 1) * m - 1).choose (m - 1) * k : ℕ) : ℚ) * ((N + 1).factorial : ℚ)
          = (((N + 1) * m - 1).choose (m - 1) : ℚ) * ((k : ℚ) * (N.factorial : ℚ)) * ((N + 1 : ℕ) : ℚ) := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ = (((N + 1) * m - 1).choose (m - 1) : ℚ) * BN N m * ((N + 1 : ℕ) : ℚ) := by rw [hk]
        _ = ((((N + 1) * m - 1).choose (m - 1) : ℚ) * ((N * m).factorial : ℚ) * (m.factorial : ℚ) * ((N + 1 : ℕ) : ℚ)) /
              ((m.factorial : ℚ) ^ (N + 1)) := by
            unfold BN; rw [pow_succ]; field_simp [hmf]
        _ = BN (N + 1) m := by rw [hfac_eq]; rfl

lemma BN_is_nat (N m : ℕ) : ∃ k : ℕ, (k : ℚ) = BN N m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, by simp [BN]⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, by simp [BN]⟩
    · obtain ⟨k, hk⟩ := N_factorial_dvd_BN_nat N m hN hm
      exact ⟨k * N.factorial, by push_cast; exact hk⟩

lemma valGe_BN_zero {p : ℕ} (N m : ℕ) : ValGe p 0 (BN N m) := by
  obtain ⟨k, hk⟩ := BN_is_nat N m
  rw [← hk]; exact valGe_natCast k

lemma valGe_BN_factorial {p : ℕ} [Fact p.Prime] {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ValGe p (padicValNat p N.factorial) (BN N m) := by
  obtain ⟨k, hk⟩ := N_factorial_dvd_BN_nat N m hN hm
  rw [← hk]
  have h1 : ValGe p (padicValNat p N.factorial) (N.factorial : ℚ) := by
    right; rw [padicValRat.of_nat]
  simpa using valGe_mul (valGe_natCast k) h1

/-- Legendre formula for `padicValRat p (BN N m)`. -/
lemma padicValRat_BN_eq_sum {p : ℕ} [hp : Fact p.Prime] (N m b : ℕ)
    (hb : Nat.log p (N * m) < b) (hbm : Nat.log p m < b) :
    padicValRat p (BN N m) =
      ∑ i ∈ Finset.Ico 1 b, (((N * m) / p ^ i : ℕ) - N * (m / p ^ i : ℕ) : ℤ) := by
  unfold BN
  rw [padicValRat.div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero N (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
    padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat,
    padicValNat_factorial hb, padicValNat_factorial hbm]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- `v_p(B_N(p * m)) = v_p(B_N(m))`! -/
lemma padicValRat_BN_mul_prime {p : ℕ} [hp : Fact p.Prime] (N m : ℕ) :
    padicValRat p (BN N (m * p)) = padicValRat p (BN N m) := by
  set b := max (Nat.log p (N * (m * p))) (Nat.log p (m * p)) + 2
  have hb1 : Nat.log p (N * (m * p)) < b := by omega
  have hb2 : Nat.log p (m * p) < b := by omega
  have hb3 : Nat.log p (N * m) < b - 1 := by
    have : Nat.log p (N * m) ≤ Nat.log p (N * (m * p)) :=
      Nat.log_mono_right (Nat.mul_le_mul_left N (Nat.le_mul_of_pos_right m hp.1.pos))
    omega
  have hb4 : Nat.log p m < b - 1 := by
    have : Nat.log p m ≤ Nat.log p (m * p) :=
      Nat.log_mono_right (Nat.le_mul_of_pos_right m hp.1.pos)
    omega
  rw [padicValRat_BN_eq_sum N (m * p) b hb1 hb2, padicValRat_BN_eq_sum N m (b - 1) hb3 hb4]
  have h1 : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp)]
  have hterm1 : (((N * (m * p) / p ^ 1 : ℕ) : ℤ) - (N : ℤ) * ((m * p / p ^ 1 : ℕ) : ℤ)) = 0 := by
    rw [pow_one, show N * (m * p) = (N * m) * p by ring,
      Nat.mul_div_cancel _ hp.1.pos, Nat.mul_div_cancel _ hp.1.pos]
    push_cast; ring
  rw [hterm1, zero_add]
  refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
  · intro i1 h1 i2 h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
  · intro j hj; exact ⟨j + 1, by simp only [Finset.mem_Ico] at hj ⊢; omega, by omega⟩
  · intro i hi
    have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
    have hpi : p ^ i = p ^ (i - 1) * p := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    rw [hpi, show N * (m * p) = (N * m) * p by ring,
      Nat.mul_div_mul_right _ _ hp.1.pos, Nat.mul_div_mul_right _ _ hp.1.pos]

lemma padicValRat_BN_mul_prime_pow {p : ℕ} [Fact p.Prime] (N m s : ℕ) :
    padicValRat p (BN N (m * p ^ s)) = padicValRat p (BN N m) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, padicValRat_BN_mul_prime, ih]

/-- **Lemma 6**: for `u < p^s`, `B_N(u + n p^s) / B_N(u) ∈ B_N(n) ℤ_(p)`. -/
lemma lem6_val {p : ℕ} [hp : Fact p.Prime] {N n s u : ℕ} (hu : u < p ^ s) :
    ValGe p (padicValRat p (BN N n)) (BN N (u + n * p ^ s) / BN N u) := by
  -- Rewrite as `choose (N*u + N*n*p^s) (N*u) * B_N(n*p^s) / (choose (u + n*p^s) u)^N`!
  have hrew : BN N (u + n * p ^ s) / BN N u =
      ((((N * (u + n * p ^ s)).choose (N * u) : ℕ) : ℚ) * BN N (n * p ^ s)) /
        (((u + n * p ^ s).choose u : ℕ) : ℚ) ^ N := by
    have hch1 : ((N * (u + n * p ^ s)).choose (N * u) : ℚ) * ((N * u).factorial : ℚ) *
        ((N * (n * p ^ s)).factorial : ℚ) = ((N * (u + n * p ^ s)).factorial : ℚ) := by
      have hsub : N * (u + n * p ^ s) - N * u = N * (n * p ^ s) := by
        rw [mul_add]; omega
      have := Nat.choose_mul_factorial_mul_factorial (n := N * (u + n * p ^ s)) (k := N * u)
        (Nat.mul_le_mul_left N (Nat.le_add_right u _))
      rw [hsub] at this; exact_mod_cast this
    have hch2 : ((u + n * p ^ s).choose u : ℚ) * (u.factorial : ℚ) * ((n * p ^ s).factorial : ℚ) =
        ((u + n * p ^ s).factorial : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial (n := u + n * p ^ s) (k := u) (Nat.le_add_right u _)
      rw [Nat.add_sub_cancel_left] at this; exact_mod_cast this
    unfold BN
    have h1 : ((u + n * p ^ s).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (u.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : ((n * p ^ s).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : ((N * u).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h5 : (((u + n * p ^ s).choose u : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right u _)).ne'
    have hch2_pow : (((u + n * p ^ s).choose u : ℕ) : ℚ) ^ N * (u.factorial : ℚ) ^ N *
        ((n * p ^ s).factorial : ℚ) ^ N = ((u + n * p ^ s).factorial : ℚ) ^ N := by
      rw [← mul_pow, ← mul_pow, hch2]
    field_simp [h1, h2, h3, h4, h5]
    calc ((N * (u + n * p ^ s)).factorial : ℚ) * (u.factorial : ℚ) ^ N *
            ((n * p ^ s).factorial : ℚ) ^ N * (((u + n * p ^ s).choose u : ℕ) : ℚ) ^ N
        = ((N * (u + n * p ^ s)).factorial : ℚ) *
            ((((u + n * p ^ s).choose u : ℕ) : ℚ) ^ N * (u.factorial : ℚ) ^ N *
              ((n * p ^ s).factorial : ℚ) ^ N) := by ring
      _ = ((N * (u + n * p ^ s)).factorial : ℚ) * ((u + n * p ^ s).factorial : ℚ) ^ N := by rw [hch2_pow]
      _ = (((N * (u + n * p ^ s)).choose (N * u) : ℕ) : ℚ) * ((N * u).factorial : ℚ) *
            ((N * (n * p ^ s)).factorial : ℚ) * ((u + n * p ^ s).factorial : ℚ) ^ N := by rw [hch1]
      _ = _ := by ring
  rw [hrew]
  -- Show `padicValRat p (choose (u + n * p^s) u) = 0` via Legendre's formula!
  have hch_val : padicValRat p (((u + n * p ^ s).choose u : ℕ) : ℚ) = 0 := by
    have hch_eq : (((u + n * p ^ s).choose u : ℕ) : ℚ) =
        ((u + n * p ^ s).factorial : ℚ) / ((u.factorial : ℚ) * ((n * p ^ s).factorial : ℚ)) := by
      have := Nat.choose_mul_factorial_mul_factorial (n := u + n * p ^ s) (k := u) (Nat.le_add_right u _)
      rw [Nat.add_sub_cancel_left] at this
      have h1 : (u.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((n * p ^ s).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h1, h2]; exact_mod_cast this
    set b := Nat.log p (u + n * p ^ s) + 2
    have hb1 : Nat.log p (u + n * p ^ s) < b := by omega
    have hb2 : Nat.log p u < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_right _ _)) hb1
    have hb3 : Nat.log p (n * p ^ s) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_left _ _)) hb1
    rw [hch_eq,
      padicValRat.div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
      padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat,
      padicValNat_factorial hb1, padicValNat_factorial hb2, padicValNat_factorial hb3]
    simp only [Nat.cast_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro k _
    by_cases hks : k ≤ s
    · have hdvd : p ^ k ∣ n * p ^ s :=
        dvd_mul_of_dvd_right (pow_dvd_pow p hks) n
      rw [Nat.add_div_of_dvd_left hdvd]; push_cast; ring
    · have hlt : s < k := by omega
      have hpk_gt : u < p ^ k := lt_of_lt_of_le hu (pow_le_pow_right₀ hp.1.pos hlt.le)
      have hu0 : u / p ^ k = 0 := Nat.div_eq_of_lt hpk_gt
      have hdiv_eq : (u + n * p ^ s) / p ^ k = (n * p ^ s) / p ^ k := by
        have hpk_eq : p ^ k = p ^ s * p ^ (k - s) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [hpk_eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_of_dvd_left (dvd_mul_left _ _), Nat.div_eq_of_lt hu, zero_add]
      rw [hu0, hdiv_eq]; push_cast; ring
  have hnum : ValGe p (padicValRat p (BN N n))
      ((((N * (u + n * p ^ s)).choose (N * u) : ℕ) : ℚ) * BN N (n * p ^ s)) := by
    have hBN : ValGe p (padicValRat p (BN N n)) (BN N (n * p ^ s)) := by
      right; rw [padicValRat_BN_mul_prime_pow]
    simpa using valGe_mul (valGe_natCast _) hBN
  have hden_ne : (((u + n * p ^ s).choose u : ℕ) : ℚ) ^ N ≠ 0 :=
    pow_ne_zero N (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right u _)).ne')
  have hden_val : padicValRat p ((((u + n * p ^ s).choose u : ℕ) : ℚ) ^ N) = 0 := by
    rw [padicValRat.pow, hch_val, mul_zero]
  simpa using valGe_div_of_val hnum hden_ne (le_of_eq hden_val)

/-! #### Finite `p`-adic Gamma Function `gammaP` and Morita Congruence (with exact `p = 2, s = 2` sign!) -/

def gammaP (p n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * ∏ k ∈ (Finset.Ico 1 n).filter (fun k => ¬ p ∣ k), (k : ℤ)

lemma gammaP_not_dvd {p : ℕ} [hp : Fact p.Prime] (n : ℕ) : ¬ (p : ℤ) ∣ gammaP p n := by
  unfold gammaP
  intro hdvd
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
  rcases hp_prime_int.dvd_or_dvd hdvd with h1 | h2
  · have hunit : IsUnit ((-1 : ℤ) ^ n) := isUnit_one.neg.pow n
    exact hp_prime_int.not_isUnit (isUnit_of_dvd_unit h1 hunit)
  · obtain ⟨k, hk, hpk⟩ := (hp_prime_int.dvd_finsetProd_iff _).mp h2
    exact (Finset.mem_filter.mp hk).2 (Int.ofNat_dvd.mp hpk)

lemma gammaP_ne_zero {p : ℕ} [hp : Fact p.Prime] (n : ℕ) : (gammaP p n : ℚ) ≠ 0 := by
  intro h0
  have hz : gammaP p n = 0 := by exact_mod_cast h0
  exact gammaP_not_dvd (p := p) n (hz ▸ dvd_zero _)

lemma padicValRat_gammaP {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    padicValRat p (gammaP p n : ℚ) = 0 := by
  rw [padicValRat.of_int]
  have hnd : ¬ p ∣ (gammaP p n).natAbs := fun h =>
    gammaP_not_dvd (p := p) n (Int.natCast_dvd.mpr h)
  simp [padicValInt, padicValNat.eq_zero_of_not_dvd hnd]

/-- **Lemma `gammap (i)`**: `(n * p)! / n! = (-1)^(n*p + 1) * p^n * gammaP p (1 + n * p)`. -/
lemma factorial_div_eq_gammaP {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (((n * p).factorial : ℚ) / (n.factorial : ℚ)) =
      (-1 : ℚ) ^ (n * p + 1) * (p : ℚ) ^ n * (gammaP p (1 + n * p) : ℚ) := by
  have hprod : ((n * p).factorial : ℤ) =
      (p : ℤ) ^ n * (n.factorial : ℤ) * ∏ k ∈ (Finset.Ico 1 (1 + n * p)).filter (fun k => ¬ p ∣ k), (k : ℤ) := by
    have hnf : (n.factorial : ℤ) = ∏ j ∈ Finset.Ico 1 (n + 1), (j : ℤ) := by
      induction n with
      | zero => simp
      | succ m ih => rw [Nat.factorial_succ, Finset.prod_Ico_succ_top (by omega), ← ih]; push_cast; ring
    have hfac : ((n * p).factorial : ℤ) = ∏ k ∈ Finset.Ico 1 (1 + n * p), (k : ℤ) := by
      have : (n * p).factorial = ∏ k ∈ Finset.Ico 1 (1 + n * p), k := by
        rw [show 1 + n * p = n * p + 1 by omega]
        induction (n * p) with
        | zero => simp
        | succ m ih => rw [Nat.factorial_succ, Finset.prod_Ico_succ_top (by omega), ih, mul_comm]
      rw [this]; push_cast; rfl
    rw [hfac, ← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (1 + n * p)) (fun k => p ∣ k)]
    congr 1
    have hbij : (∏ k ∈ (Finset.Ico 1 (1 + n * p)).filter (fun k => p ∣ k), (k : ℤ)) =
        ∏ j ∈ Finset.Ico 1 (n + 1), ((p : ℤ) * (j : ℤ)) := by
      symm
      refine Finset.prod_bij (fun j _ => p * j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩, ⟨j, rfl⟩⟩
      · intro j1 _ j2 _ h; exact mul_left_cancel₀ hp.ne' h
      · intro k hk
        obtain ⟨hI, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hk
        simp only [Finset.mem_Ico] at hI
        exact ⟨j, Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩, rfl⟩
      · intro j _; push_cast; rfl
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel, ← hnf]
  have hnf0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsign : (-1 : ℚ) ^ (n * p + 1) * (-1 : ℚ) ^ (1 + n * p) = 1 := by
    rw [← pow_add, show (n * p + 1) + (1 + n * p) = 2 * (n * p + 1) by ring, pow_mul]; norm_num
  have hprodQ : ((n * p).factorial : ℚ) =
      (p : ℚ) ^ n * (n.factorial : ℚ) * (∏ k ∈ (Finset.Ico 1 (1 + n * p)).filter (fun k => ¬ p ∣ k), (k : ℤ) : ℤ) := by
    exact_mod_cast hprod
  rw [hprodQ]
  unfold gammaP; push_cast
  rw [div_eq_iff hnf0]
  linear_combination -(p : ℚ) ^ n * (n.factorial : ℚ) *
    (∏ x ∈ (Finset.Ico 1 (1 + n * p)).filter (fun k => ¬ p ∣ k), (x : ℚ)) * hsign

private lemma prod_invol_zmod2 :
    (∏ u ∈ Finset.univ.filter (fun u : (ZMod 2)ˣ => u = u⁻¹), (u : ZMod 2)) = 1 := by
  decide

private lemma prod_invol_zmod4 :
    (∏ u ∈ Finset.univ.filter (fun u : (ZMod 4)ˣ => u = u⁻¹), (u : ZMod 4)) = -1 := by
  decide

/-- Generalized Wilson's Theorem: product of units in `ZMod (p^s)` is `-1` (for odd `p`, or `p=2, s=2`),
`+1` (for `p=2, s ≥ 3`, or `s = 0, 1`). -/
private lemma prod_units_zmod_prime_pow {p : ℕ} [hp : Fact p.Prime] (s : ℕ) :
    (∏ k ∈ (Finset.range (p ^ s)).filter (fun k => ¬ p ∣ k), (k : ZMod (p ^ s))) =
      if p = 2 ∧ s = 2 then (-1 : ZMod (p ^ s))
      else if p = 2 then (1 : ZMod (p ^ s))
      else (-1 : ZMod (p ^ s)) := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.1.ne_zero⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : Subsingleton (ZMod (p ^ 0)) := by simp; infer_instance
    exact Subsingleton.elim _ _
  -- Rewrite the product as `∏ u : (ZMod (p^s))ˣ, (u : ZMod (p^s))`!
  have hcoe_prod : ∀ t : Finset (ZMod (p ^ s))ˣ,
      ((∏ u ∈ t, u : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) = ∏ u ∈ t, (u : ZMod (p ^ s)) := fun t => by
    simp
  have hprod_units : (∏ k ∈ (Finset.range (p ^ s)).filter (fun k => ¬ p ∣ k), (k : ZMod (p ^ s))) =
      ((∏ u : (ZMod (p ^ s))ˣ, u : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) := by
    rw [hcoe_prod]
    symm
    refine Finset.prod_bij (fun u _ => (u : ZMod (p ^ s)).val) ?_ ?_ ?_ ?_
    · intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      intro hdvd
      have hcop : Nat.Coprime (u : ZMod (p ^ s)).val (p ^ s) := ZMod.val_coe_unit_coprime u
      have hpdvd : p ∣ p ^ s := dvd_pow_self p hs.ne'
      exact hp.1.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd hpdvd)
    · intro u1 _ u2 _ heq
      ext; exact (ZMod.val_injective _ heq)
    · intro k hk
      obtain ⟨hlt, hnd⟩ := Finset.mem_filter.mp hk
      have hcop : Nat.Coprime k (p ^ s) :=
        (hp.1.coprime_iff_not_dvd.mpr hnd).symm.pow_right s
      refine ⟨ZMod.unitOfCoprime k hcop, Finset.mem_univ _, ?_⟩
      simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)]
    · intro u _; simp
  rw [hprod_units]
  -- By `Finset.prod_univ_eq_prod_involutions` (`u ↦ u⁻¹`), product of ALL units = product of units with `u^2 = 1`!
  have hinv_prod : (∏ u : (ZMod (p ^ s))ˣ, u) =
      ∏ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ s))ˣ => u = u⁻¹), u := by
    have := Finset.prod_involution (s := Finset.univ.filter (fun u : (ZMod (p ^ s))ˣ => u ≠ u⁻¹))
      (f := fun u : (ZMod (p ^ s))ˣ => u) (g := fun u _ => u⁻¹)
      (by intro u _; exact mul_inv_cancel u)
      (by intro u hu _; exact (Finset.mem_filter.mp hu).2.symm)
      (by intro u hu; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [inv_inv]; exact (Finset.mem_filter.mp hu).2.symm)
      (by intro u _; exact inv_inv u)
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : (ZMod (p ^ s))ˣ => u = u⁻¹)]
    have hneq : (Finset.univ.filter fun u : (ZMod (p ^ s))ˣ => ¬ u = u⁻¹) =
        Finset.univ.filter (fun u : (ZMod (p ^ s))ˣ => u ≠ u⁻¹) := rfl
    rw [hneq, this, mul_one]
  rw [hinv_prod, hcoe_prod]
  -- Classify solutions of `x^2 = 1` in `ZMod (p^s)`:
  by_cases hp2 : p = 2
  · subst hp2
    rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | hs3
    · simpa using prod_invol_zmod2
    · simpa using prod_invol_zmod4
    · rw [if_neg (by omega), if_pos rfl]
      -- For `2^s` (`s ≥ 3`), the solutions of `u^2 = 1` are `{1, -1, 2^(s-1) - 1, 2^(s-1) + 1}` whose product is `1`!
      set h := 2 ^ (s - 1)
      have hh2 : 2 * h = 2 ^ s := by
        rw [show s = (s - 1) + 1 by omega, pow_succ']
      have h4h : 4 ∣ h := by
        have : 2 ≤ s - 1 := by omega
        exact dvd_trans (by decide : 4 ∣ 2 ^ 2) (pow_dvd_pow 2 this)
      have hsq_half : ((h : ZMod (2 ^ s)) ^ 2) = 0 := by
        rw [sq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have : 2 ^ s ∣ 2 ^ (2 * (s - 1)) := pow_dvd_pow 2 (by omega)
        simpa [h, ← pow_add, two_mul] using this
      have h2h_zero : (2 : ZMod (2 ^ s)) * (h : ZMod (2 ^ s)) = 0 := by
        have hz : ((2 * h : ℕ) : ZMod (2 ^ s)) = 0 := by rw [hh2, ZMod.natCast_self]
        simpa using hz
      -- Construct the 4 units `1, -1, 1 + h, -1 + h` explicitly!
      let u1 : (ZMod (2 ^ s))ˣ := 1
      let u2 : (ZMod (2 ^ s))ˣ := -1
      let u3 : (ZMod (2 ^ s))ˣ := ⟨1 + h, 1 + h,
        by linear_combination hsq_half + h2h_zero, by linear_combination hsq_half + h2h_zero⟩
      let u4 : (ZMod (2 ^ s))ˣ := ⟨-1 + h, -1 + h,
        by linear_combination hsq_half - h2h_zero, by linear_combination hsq_half - h2h_zero⟩
      have hset : (Finset.univ.filter fun u : (ZMod (2 ^ s))ˣ => u = u⁻¹) = {u1, u2, u3, u4} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          have hsq1 : ((u : ZMod (2 ^ s)) ^ 2) = 1 := by
            have hmul : u * u = 1 := calc u * u = u * u⁻¹ := congrArg (u * ·) hu
              _ = 1 := mul_inv_cancel u
            have := congrArg Units.val hmul
            simpa [sq] using this
          set x := (u : ZMod (2 ^ s)).val
          have hx_lt : x < 2 ^ s := ZMod.val_lt _
          have hx1 : 1 ≤ x := by
            by_contra h0; have hx0 : x = 0 := by omega
            have hz : ((x : ZMod (2 ^ s)) ^ 2 - 1) = 0 := by
              rw [ZMod.natCast_zmod_val, hsq1, sub_self]
            rw [hx0] at hz; simp at hz
            have : Nontrivial (ZMod (2 ^ s)) := ZMod.nontrivial_iff.mpr (by
              have : 2 ^ 3 ≤ 2 ^ s := pow_le_pow_right₀ (by decide) hs3; omega)
            exact one_ne_zero hz
          have hdvd : 2 ^ s ∣ (x - 1) * (x + 1) := by
            have hz : ((x : ZMod (2 ^ s)) ^ 2 - 1) = 0 := by
              rw [ZMod.natCast_zmod_val, hsq1, sub_self]
            have hz' : (((x : ℤ) ^ 2 - 1 : ℤ) : ZMod (2 ^ s)) = 0 := by push_cast; exact hz
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz'
            have hfac : (x : ℤ) ^ 2 - 1 = ((x : ℤ) - 1) * ((x : ℤ) + 1) := by ring
            rw [hfac] at hz'
            have : (((x - 1) * (x + 1) : ℕ) : ℤ) = ((x : ℤ) - 1) * ((x : ℤ) + 1) := by
              push_cast [Nat.cast_sub hx1]; ring
            rw [← this] at hz'; exact Int.ofNat_dvd.mp hz'
          have hx_odd : Odd x := by
            by_contra hev
            rw [Nat.not_odd_iff_even] at hev
            obtain ⟨t, ht⟩ := hev
            rw [ht] at hdvd hx1
            have h2 : 2 ∣ (t + t - 1) * (t + t + 1) := dvd_trans (dvd_pow_self 2 hs.ne') hdvd
            rcases Nat.prime_two.dvd_mul.mp h2 with h | h <;> omega
          obtain ⟨t, ht⟩ := hx_odd
          have hprod2 : (x - 1) * (x + 1) = 4 * (t * (t + 1)) := by
            rw [ht, Nat.add_sub_cancel]; ring
          rw [hprod2] at hdvd
          have hdiv : 2 ^ (s - 2) ∣ t * (t + 1) := by
            have : 2 ^ s = 4 * 2 ^ (s - 2) := by
              rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, Nat.add_sub_cancel' (by omega)]
            rw [this] at hdvd; exact (mul_dvd_mul_iff_left (by decide : 4 ≠ 0)).mp hdvd
          have hcop : Nat.Coprime t (t + 1) := by simp
          -- Either `2^(s-2) ∣ t` or `2^(s-2) ∣ t + 1`!
          have hcases : 2 ^ (s - 2) ∣ t ∨ 2 ^ (s - 2) ∣ t + 1 := by
            rcases Nat.even_or_odd t with hev | hodd
            · left
              have hcop2 : Nat.Coprime (2 ^ (s - 2)) (t + 1) :=
                (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨c, rfl⟩ := hev; omega)).pow_left _
              exact hcop2.dvd_of_dvd_mul_right hdiv
            · right
              have hcop2 : Nat.Coprime (2 ^ (s - 2)) t :=
                (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨c, rfl⟩ := hodd; omega)).pow_left _
              exact hcop2.dvd_of_dvd_mul_left hdiv
          have ht_lt : t < 2 ^ (s - 1) := by omega
          have h2s2 : 2 * 2 ^ (s - 2) = 2 ^ (s - 1) := by
            rw [← pow_succ', show s - 2 + 1 = s - 1 by omega]
          have hpos2 : 0 < 2 ^ (s - 2) := pow_pos (by decide) _
          rcases hcases with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hq2 : q = 0 ∨ q = 1 := by
              have : q < 2 := by nlinarith
              omega
            rcases hq2 with rfl | rfl
            · left; ext
              rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ s))]
              change (x : ZMod (2 ^ s)) = (u1 : ZMod (2 ^ s))
              rw [ht, hq]; simp [u1]
            · right; right; left; ext
              rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ s))]
              change (x : ZMod (2 ^ s)) = (u3 : ZMod (2 ^ s))
              rw [ht, hq, mul_one, h2s2]
              simp [u3, h, add_comm]
          · have hq2 : q = 1 ∨ q = 2 := by
              have hq1 : 1 ≤ q := by nlinarith
              have hq_le : q ≤ 2 := by nlinarith
              omega
            rcases hq2 with rfl | rfl
            · right; right; right; ext
              rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ s))]
              change (x : ZMod (2 ^ s)) = (u4 : ZMod (2 ^ s))
              have hx_eq : x + 1 = h := by omega
              have hxz : ((x + 1 : ℕ) : ZMod (2 ^ s)) = (h : ZMod (2 ^ s)) := congrArg Nat.cast hx_eq
              push_cast at hxz
              simp only [u4]; linear_combination hxz
            · right; left; ext
              rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ s))]
              change (x : ZMod (2 ^ s)) = (u2 : ZMod (2 ^ s))
              have hx_eq : x + 1 = 2 ^ s := by omega
              have hxz : ((x + 1 : ℕ) : ZMod (2 ^ s)) = 0 := by
                rw [hx_eq, ZMod.natCast_self]
              push_cast at hxz
              simp only [u2, Units.val_neg, Units.val_one]; linear_combination hxz
        · rintro (rfl | rfl | rfl | rfl)
          · simp [u1]
          · simp [u2]
          · exact Units.ext (by simp [u3])
          · exact Units.ext (by simp [u4])
      -- Check the 4 units are distinct and their product is `1`!
      have h12 : u1 ≠ u2 := by
        intro heq; have := congrArg Units.val heq
        simp only [u1, u2, Units.val_one, Units.val_neg] at this
        have h2z : ((2 : ℕ) : ZMod (2 ^ s)) = 0 := by push_cast; linear_combination this
        rw [ZMod.natCast_eq_zero_iff] at h2z
        have : 2 ^ 3 ≤ 2 ^ s := pow_le_pow_right₀ (by decide) hs3
        have := Nat.le_of_dvd (by decide : 0 < 2) h2z; omega
      have h13 : u1 ≠ u3 := by
        intro heq; have := congrArg Units.val heq
        simp only [u1, u3, Units.val_one] at this
        have hhz : (h : ZMod (2 ^ s)) = 0 := by linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at hhz
        have := Nat.le_of_dvd (pow_pos (by decide) _) hhz; omega
      have h14 : u1 ≠ u4 := by
        intro heq; have := congrArg Units.val heq
        simp only [u1, u4, Units.val_one] at this
        have hhz : ((h - 2 : ℕ) : ZMod (2 ^ s)) = 0 := by
          have hh2' : 2 ≤ h := by have : 4 ≤ h := Nat.le_of_dvd (pow_pos (by decide) _) h4h; omega
          rw [Nat.cast_sub hh2']; push_cast; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at hhz
        have hh4 : 4 ≤ h := Nat.le_of_dvd (pow_pos (by decide) _) h4h
        have := Nat.le_of_dvd (by omega) hhz; omega
      have h23 : u2 ≠ u3 := by
        intro heq; have := congrArg Units.val heq
        simp only [u2, u3, Units.val_neg, Units.val_one] at this
        have hhz : ((h + 2 : ℕ) : ZMod (2 ^ s)) = 0 := by push_cast; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at hhz
        have hh4 : 4 ≤ h := Nat.le_of_dvd (pow_pos (by decide) _) h4h
        have := Nat.le_of_dvd (by omega) hhz; omega
      have h24 : u2 ≠ u4 := by
        intro heq; have := congrArg Units.val heq
        simp only [u2, u4, Units.val_neg, Units.val_one] at this
        have hhz : (h : ZMod (2 ^ s)) = 0 := by linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at hhz
        have := Nat.le_of_dvd (pow_pos (by decide) _) hhz; omega
      have h34 : u3 ≠ u4 := by
        intro heq; have := congrArg Units.val heq
        simp only [u3, u4] at this
        have h2z : ((2 : ℕ) : ZMod (2 ^ s)) = 0 := by push_cast; linear_combination this
        rw [ZMod.natCast_eq_zero_iff] at h2z
        have : 2 ^ 3 ≤ 2 ^ s := pow_le_pow_right₀ (by decide) hs3
        have := Nat.le_of_dvd (by decide : 0 < 2) h2z; omega
      rw [hset, Finset.prod_insert (by simp [h12, h13, h14]),
        Finset.prod_insert (by simp [h23, h24]), Finset.prod_insert (by simp [h34]),
        Finset.prod_singleton]
      simp only [u1, u2, u3, u4, Units.val_one, Units.val_neg]
      linear_combination -hsq_half
  · rw [if_neg (by tauto), if_neg hp2]
    -- Odd prime `p`: only `1` and `-1` satisfy `u^2 = 1` in `ZMod (p^s)`!
    have hset : (Finset.univ.filter fun u : (ZMod (p ^ s))ˣ => u = u⁻¹) = {1, -1} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        have hsq1 : ((u : ZMod (p ^ s)) ^ 2) = 1 := by
          have hmul : u * u = 1 := calc u * u = u * u⁻¹ := congrArg (u * ·) hu
            _ = 1 := mul_inv_cancel u
          have := congrArg Units.val hmul
          simpa [sq] using this
        set x := (u : ZMod (p ^ s)).val
        have hx_lt : x < p ^ s := ZMod.val_lt _
        have hz : ((((x : ℤ) - 1) * ((x : ℤ) + 1) : ℤ) : ZMod (p ^ s)) = 0 := by
          have : ((x : ZMod (p ^ s)) ^ 2 - 1) = 0 := by rw [ZMod.natCast_zmod_val, hsq1, sub_self]
          push_cast; linear_combination this
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
        -- `p` cannot divide both `x - 1` and `x + 1` (since `p ≠ 2`)!
        have hnotboth : ¬ ((p : ℤ) ∣ (x : ℤ) - 1 ∧ (p : ℤ) ∣ (x : ℤ) + 1) := by
          rintro ⟨h1, h2⟩
          have h2d : (p : ℤ) ∣ 2 := by
            have := dvd_sub h2 h1
            simpa [show ((x : ℤ) + 1) - ((x : ℤ) - 1) = 2 by ring] using this
          have := Int.ofNat_dvd.mp h2d
          have := Nat.le_of_dvd (by decide : 0 < 2) this
          have := hp.1.two_le; omega
        by_cases hp1 : (p : ℤ) ∣ (x : ℤ) - 1
        · have hnd : ¬ (p : ℤ) ∣ (x : ℤ) + 1 := fun h => hnotboth ⟨hp1, h⟩
          have hcop : IsCoprime ((p : ℤ) ^ s) ((x : ℤ) + 1) := by
            have hc : Nat.Coprime p ((x + 1 : ℕ)) :=
              hp.1.coprime_iff_not_dvd.mpr (fun h => hnd (by exact_mod_cast h))
            exact_mod_cast (hc.pow_left s).isCoprime
          have hd : ((p : ℤ) ^ s) ∣ (x : ℤ) - 1 := hcop.dvd_of_dvd_mul_right (by simpa using hz)
          left; ext
          rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ s))]
          change (x : ZMod (p ^ s)) = 1
          have hxz : (((x : ℤ) - 1 : ℤ) : ZMod (p ^ s)) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hd
          push_cast at hxz; exact sub_eq_zero.mp hxz
        · have hcop : IsCoprime ((p : ℤ) ^ s) ((x : ℤ) - 1) := by
            have hx1 : 1 ≤ x := by
              by_contra h0; have : x = 0 := by omega
              rw [this] at hz; simp at hz
              have : (p ^ s : ℕ) ≤ 1 := by
                have h1 : (p ^ s : ℕ) ∣ 1 := by exact_mod_cast (show ((p ^ s : ℕ) : ℤ) ∣ 1 by simpa using hz)
                exact Nat.le_of_dvd one_pos h1
              have : 2 ≤ p ^ s := le_trans hp.1.two_le (Nat.le_self_pow hs.ne' p)
              omega
            have hc : Nat.Coprime p (x - 1) :=
              hp.1.coprime_iff_not_dvd.mpr (fun h => hp1 (by
                have : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := Nat.cast_sub hx1
                rw [← this]; exact_mod_cast h))
            have h1 := (hc.pow_left s).isCoprime
            have h2 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := Nat.cast_sub hx1
            rw [← h2]; exact_mod_cast h1
          have hd : ((p : ℤ) ^ s) ∣ (x : ℤ) + 1 := hcop.dvd_of_dvd_mul_left (by simpa using hz)
          right; ext
          rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ s))]
          change (x : ZMod (p ^ s)) = -1
          have hxz : (((x : ℤ) + 1 : ℤ) : ZMod (p ^ s)) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hd
          push_cast at hxz; linear_combination hxz
      · rintro (rfl | rfl) <;> simp
    have h1n1 : (1 : (ZMod (p ^ s))ˣ) ≠ -1 := by
      intro heq; have := congrArg Units.val heq
      simp only [Units.val_one, Units.val_neg] at this
      have h2z : ((2 : ℕ) : ZMod (p ^ s)) = 0 := by push_cast; linear_combination this
      rw [ZMod.natCast_eq_zero_iff] at h2z
      have h2p : p ∣ 2 := dvd_trans (dvd_pow_self p hs.ne') h2z
      have := Nat.le_of_dvd (by decide : 0 < 2) h2p
      have := hp.1.two_le; omega
    rw [hset, Finset.prod_pair h1n1]; simp

/-- **Lemma `gammap (ii)` (exact for ALL primes `p ≥ 2` and ALL `s ≥ 0`)**:
`gammaP p (k + n * p^s) ≡ σ^n * gammaP p k (mod p^s)` where `σ = -1` if `p = 2 ∧ s = 2` and `σ = 1` otherwise! -/
lemma gammaP_congr {p : ℕ} [hp : Fact p.Prime] (k n s : ℕ) (hk : 1 ≤ k) :
    ((p : ℤ) ^ s) ∣
      gammaP p (k + n * p ^ s) - (if p = 2 ∧ s = 2 then (-1 : ℤ) ^ n else 1) * gammaP p k := by
  -- Reduce to `n = 1` by induction on `n`!
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((p : ℤ) ^ s) ∣ gammaP p (m + p ^ s) - (if p = 2 ∧ s = 2 then (-1 : ℤ) else 1) * gammaP p m := by
    intro m hm
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    -- `gammaP p (m + p^s) = (-1)^(p^s) * (∏_{m ≤ j < m + p^s, p ∤ j} j) * gammaP p m`!
    have hsplit : (Finset.Ico 1 (m + p ^ s)).filter (fun j => ¬ p ∣ j) =
        (Finset.Ico 1 m).filter (fun j => ¬ p ∣ j) ∪
        (Finset.Ico m (m + p ^ s)).filter (fun j => ¬ p ∣ j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint ((Finset.Ico 1 m).filter (fun j => ¬ p ∣ j))
        ((Finset.Ico m (m + p ^ s)).filter (fun j => ¬ p ∣ j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
    have hgamma_mul : gammaP p (m + p ^ s) =
        ((-1 : ℤ) ^ (p ^ s) * ∏ j ∈ (Finset.Ico m (m + p ^ s)).filter (fun j => ¬ p ∣ j), (j : ℤ)) *
          gammaP p m := by
      unfold gammaP
      rw [hsplit, Finset.prod_union hdisj, pow_add]; ring
    rw [hgamma_mul]
    push_cast
    suffices hblock : (((-1 : ZMod (p ^ s)) ^ (p ^ s)) *
        ∏ j ∈ (Finset.Ico m (m + p ^ s)).filter (fun j => ¬ p ∣ j), (j : ZMod (p ^ s))) =
        if p = 2 ∧ s = 2 then (-1 : ZMod (p ^ s)) else (1 : ZMod (p ^ s)) by
      rw [← hblock]; ring
    -- Shift `j ∈ [m, m + p^s)` modulo `p^s` to `j % p^s ∈ [0, p^s)`!
    have hshift : (∏ j ∈ (Finset.Ico m (m + p ^ s)).filter (fun j => ¬ p ∣ j), (j : ZMod (p ^ s))) =
        ∏ r ∈ (Finset.range (p ^ s)).filter (fun r => ¬ p ∣ r), (r : ZMod (p ^ s)) := by
      have hps : 0 < p ^ s := pow_pos hp.1.pos s
      refine Finset.prod_bij (fun j _ => j % p ^ s) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨_, hnd⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hps), ?_⟩
        intro hpr; apply hnd
        have h1 := Nat.div_add_mod j (p ^ s)
        rw [← h1]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self p hs.ne') _) hpr
      · intro j1 h1 j2 h2 heq
        have hI1 := Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1
        have hI2 := Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1
        have hd1 := Nat.div_add_mod j1 (p ^ s)
        have hd2 := Nat.div_add_mod j2 (p ^ s)
        have hq : j1 / p ^ s = j2 / p ^ s ∨ j1 / p ^ s + 1 = j2 / p ^ s ∨ j2 / p ^ s + 1 = j1 / p ^ s := by
          by_contra hnot
          have hge2 : j1 / p ^ s + 2 ≤ j2 / p ^ s ∨ j2 / p ^ s + 2 ≤ j1 / p ^ s := by omega
          rcases hge2 with h | h <;> nlinarith [Nat.mod_lt j1 hps, Nat.mod_lt j2 hps]
        rcases hq with h | h | h <;> nlinarith
      · intro r hr
        obtain ⟨hlt, hnd⟩ := Finset.mem_filter.mp hr
        rw [Finset.mem_range] at hlt
        have hdm : (m / p ^ s) * p ^ s + m % p ^ s = m := by
          rw [mul_comm]; exact Nat.div_add_mod m (p ^ s)
        have hmod : m % p ^ s < p ^ s := Nat.mod_lt m hps
        by_cases hmr : m % p ^ s ≤ r
        · refine ⟨(m / p ^ s) * p ^ s + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
            ⟨by linarith, calc (m / p ^ s) * p ^ s + r < (m / p ^ s) * p ^ s + p ^ s := Nat.add_lt_add_left hlt _
              _ ≤ m + p ^ s := Nat.add_le_add_right (Nat.div_mul_le_self m (p ^ s)) _⟩, ?_⟩, ?_⟩
          · intro hdj; apply hnd
            have hd1 : p ∣ (m / p ^ s) * p ^ s := dvd_mul_of_dvd_right (dvd_pow_self p hs.ne') _
            exact (Nat.dvd_add_right hd1).mp hdj
          · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
        · have hmul1 : (m / p ^ s + 1) * p ^ s = (m / p ^ s) * p ^ s + p ^ s := by ring
          refine ⟨(m / p ^ s + 1) * p ^ s + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
          · intro hdj; apply hnd
            have hd1 : p ∣ (m / p ^ s + 1) * p ^ s := dvd_mul_of_dvd_right (dvd_pow_self p hs.ne') _
            exact (Nat.dvd_add_right hd1).mp hdj
          · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
      · intro j _
        exact (ZMod.natCast_mod j (p ^ s)).symm
    rw [hshift, prod_units_zmod_prime_pow s]
    by_cases hp2 : p = 2
    · subst hp2
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · have : Subsingleton (ZMod (2 ^ 0)) := by simp; infer_instance
        exact Subsingleton.elim _ _
      · have hev : Even (2 ^ s) := by
          rw [show s = (s - 1) + 1 by omega, pow_succ']; exact even_two_mul _
        rw [hev.neg_one_pow, one_mul]
        by_cases hs2 : s = 2
        · subst hs2; simp
        · simp [hs2]
    · have hodd : Odd (p ^ s) := (hp.1.odd_of_ne_two hp2).pow
      rw [hodd.neg_one_pow, if_neg (by tauto), if_neg hp2, if_neg (by tauto)]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hstep (k + n * p ^ s) (by omega)
    have hrew : k + (n + 1) * p ^ s = (k + n * p ^ s) + p ^ s := by ring
    rw [hrew]
    have hmul : ((p : ℤ) ^ s) ∣
        (if p = 2 ∧ s = 2 then (-1 : ℤ) else 1) *
          (gammaP p (k + n * p ^ s) - (if p = 2 ∧ s = 2 then (-1 : ℤ) ^ n else 1) * gammaP p k) :=
      dvd_mul_of_dvd_right ih _
    have heq : gammaP p ((k + n * p ^ s) + p ^ s) -
          (if p = 2 ∧ s = 2 then (-1 : ℤ) ^ (n + 1) else 1) * gammaP p k =
        (gammaP p ((k + n * p ^ s) + p ^ s) -
          (if p = 2 ∧ s = 2 then (-1 : ℤ) else 1) * gammaP p (k + n * p ^ s)) +
        (if p = 2 ∧ s = 2 then (-1 : ℤ) else 1) *
          (gammaP p (k + n * p ^ s) - (if p = 2 ∧ s = 2 then (-1 : ℤ) ^ n else 1) * gammaP p k) := by
      split_ifs <;> [rw [pow_succ']; skip] <;> ring
    rw [heq]
    exact dvd_add h1 hmul

/-- **Step 2 of Lemma 10** (`eq:2`): `B_N(u p + n p^{s+1}) / B_N(u + n p^s) = (B_N(u p) / B_N(u)) * (1 + O(p^{s+1}))`!
Note the `p = 2, s = 1` sign `(-1)^n` cancels between numerator `(-1)^{N n}` and denominator `((-1)^n)^N`! -/
lemma lem10_step2 {p : ℕ} [hp : Fact p.Prime] (N u n s : ℕ) :
    ValGe p (s + 1 : ℕ)
      (BN N (u * p + n * p ^ (s + 1)) / BN N (u + n * p ^ s) - BN N (u * p) / BN N u) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [BN, valGe_zero]
  have hBN_ratio : ∀ m : ℕ, BN N (m * p) / BN N m =
      (-1 : ℚ) ^ (N - 1) * (gammaP p (1 + N * m * p) : ℚ) / (gammaP p (1 + m * p) : ℚ) ^ N := by
    intro m
    unfold BN
    have h1 := factorial_div_eq_gammaP hp.1.pos (N * m)
    have h2 := factorial_div_eq_gammaP hp.1.pos m
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmpf : ((m * p).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hNmf : ((N * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hgp : (gammaP p (1 + m * p) : ℚ) ≠ 0 := gammaP_ne_zero _
    have hsign : (-1 : ℚ) ^ (N * m * p + 1) / ((-1 : ℚ) ^ (m * p + 1)) ^ N = (-1 : ℚ) ^ (N - 1) := by
      rw [← pow_mul]
      have hne : (-1 : ℚ) ^ ((m * p + 1) * N) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [div_eq_iff hne, ← pow_add]
      have hev : (N - 1) + (m * p + 1) * N = N * m * p + 1 + 2 * (N - 1) := by
        cases N with | zero => omega | succ N' => simp; ring
      conv_rhs => rw [hev, pow_add, show (-1 : ℚ) ^ (2 * (N - 1)) = 1 by rw [pow_mul]; norm_num, mul_one]
    have hdiv_eq : ((N * (m * p)).factorial : ℚ) / (m * p).factorial ^ N /
        (((N * m).factorial : ℚ) / m.factorial ^ N) =
        (((N * m * p).factorial : ℚ) / (N * m).factorial) / (((m * p).factorial : ℚ) / m.factorial) ^ N := by
      rw [mul_assoc, div_pow]; field_simp [hmf, hmpf, hNmf]
    rw [hdiv_eq, h1, h2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m N]
    have hp0 : (p : ℚ) ^ (N * m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.1.ne_zero)
    calc (-1 : ℚ) ^ (N * m * p + 1) * (p : ℚ) ^ (N * m) * (gammaP p (1 + N * m * p) : ℚ) /
          ((-1 : ℚ) ^ ((m * p + 1) * N) * (p : ℚ) ^ (N * m) * (gammaP p (1 + m * p) : ℚ) ^ N)
        = ((-1 : ℚ) ^ (N * m * p + 1) / ((-1 : ℚ) ^ (m * p + 1)) ^ N) *
            (gammaP p (1 + N * m * p) : ℚ) / (gammaP p (1 + m * p) : ℚ) ^ N := by
          rw [← pow_mul]; field_simp [hp0, hgp]
      _ = _ := by rw [hsign]
  have hLHS : BN N (u * p + n * p ^ (s + 1)) / BN N (u + n * p ^ s) =
      (-1 : ℚ) ^ (N - 1) * (gammaP p (1 + N * (u + n * p ^ s) * p) : ℚ) /
        (gammaP p (1 + (u + n * p ^ s) * p) : ℚ) ^ N := by
    have heq : (u + n * p ^ s) * p = u * p + n * p ^ (s + 1) := by rw [pow_succ]; ring
    rw [← heq, hBN_ratio]
  rw [hLHS, hBN_ratio u]
  set σ : ℤ := if p = 2 ∧ s + 1 = 2 then (-1 : ℤ) ^ n else 1
  set σN : ℤ := if p = 2 ∧ s + 1 = 2 then (-1 : ℤ) ^ (N * n) else 1
  have hσ_pow : σ ^ N = σN := by
    dsimp only [σ, σN]; split_ifs
    · rw [← pow_mul, mul_comm n N]
    · simp
  have hg1 : ((p : ℤ) ^ (s + 1)) ∣ gammaP p (1 + N * (u + n * p ^ s) * p) - σN * gammaP p (1 + N * u * p) := by
    have heq : 1 + N * (u + n * p ^ s) * p = (1 + N * u * p) + (N * n) * p ^ (s + 1) := by
      rw [pow_succ]; ring
    rw [heq]; exact gammaP_congr (1 + N * u * p) (N * n) (s + 1) (by omega)
  have hg2 : ((p : ℤ) ^ (s + 1)) ∣ gammaP p (1 + (u + n * p ^ s) * p) - σ * gammaP p (1 + u * p) := by
    have heq : 1 + (u + n * p ^ s) * p = (1 + u * p) + n * p ^ (s + 1) := by
      rw [pow_succ]; ring
    rw [heq]; exact gammaP_congr (1 + u * p) n (s + 1) (by omega)
  have hg2_pow : ((p : ℤ) ^ (s + 1)) ∣
      gammaP p (1 + (u + n * p ^ s) * p) ^ N - σN * gammaP p (1 + u * p) ^ N := by
    rw [← hσ_pow, ← mul_pow]
    exact dvd_trans hg2 (sub_dvd_pow_sub_pow _ _ N)
  set A1 := gammaP p (1 + N * (u + n * p ^ s) * p)
  set A0 := gammaP p (1 + N * u * p)
  set B1 := gammaP p (1 + (u + n * p ^ s) * p)
  set B0 := gammaP p (1 + u * p)
  have hnum_dvd : ((p : ℤ) ^ (s + 1)) ∣ A1 * B0 ^ N - A0 * B1 ^ N := by
    have h1 := dvd_mul_of_dvd_left hg1 (B0 ^ N)
    have h2 := dvd_mul_of_dvd_right hg2_pow A0
    have heq : A1 * B0 ^ N - A0 * B1 ^ N =
        (gammaP p (1 + N * (u + n * p ^ s) * p) - σN * gammaP p (1 + N * u * p)) * B0 ^ N -
        A0 * (gammaP p (1 + (u + n * p ^ s) * p) ^ N - σN * gammaP p (1 + u * p) ^ N) := by
      dsimp only [A1, A0, B1, B0]; ring
    rw [heq]; exact dvd_sub h1 h2
  have hB1ne : (B1 : ℚ) ^ N ≠ 0 := pow_ne_zero N (gammaP_ne_zero _)
  have hB0ne : (B0 : ℚ) ^ N ≠ 0 := pow_ne_zero N (gammaP_ne_zero _)
  have hcomb : (-1 : ℚ) ^ (N - 1) * (A1 : ℚ) / (B1 : ℚ) ^ N - (-1 : ℚ) ^ (N - 1) * (A0 : ℚ) / (B0 : ℚ) ^ N =
      (-1 : ℚ) ^ (N - 1) * ((A1 * B0 ^ N - A0 * B1 ^ N : ℤ) : ℚ) / ((B1 : ℚ) ^ N * (B0 : ℚ) ^ N) := by
    push_cast; field_simp [hB1ne, hB0ne]
  rw [hcomb]
  have hnum_val : ValGe p (s + 1 : ℕ) ((-1 : ℚ) ^ (N - 1) * ((A1 * B0 ^ N - A0 * B1 ^ N : ℤ) : ℚ)) := by
    have h1 : ValGe p 0 ((-1 : ℚ) ^ (N - 1)) := valGe_pow_zero (valGe_neg valGe_one) _
    simpa using valGe_mul h1 (valGe_int_dvd hnum_dvd)
  have hden_val : padicValRat p ((B1 : ℚ) ^ N * (B0 : ℚ) ^ N) = 0 := by
    rw [padicValRat.mul hB1ne hB0ne, padicValRat.pow, padicValRat.pow,
      padicValRat_gammaP, padicValRat_gammaP]; simp
  simpa using valGe_div_of_val hnum_val (mul_ne_zero hB1ne hB0ne) (le_of_eq hden_val)

/-- **Step 1 of Lemma 10** (`eq:1`): for `v < p`,
`B_N(v + u p + n p^{s+1}) / B_N(u p + n p^{s+1}) ≡ B_N(v + u p) / B_N(u p) (mod p^{s+1})`,
and `B_N(v + u p) / B_N(u p) ∈ ℤ_(p)`. -/
lemma lem10_step1 {p : ℕ} [hp : Fact p.Prime] {N u v n s : ℕ} (hv : v < p) :
    ValGe p 0 (BN N (v + u * p) / BN N (u * p)) ∧
    ValGe p (s + 1 : ℕ)
      (BN N (v + u * p + n * p ^ (s + 1)) / BN N (u * p + n * p ^ (s + 1)) -
       BN N (v + u * p) / BN N (u * p)) := by
  -- Express `BN N (v + M) / BN N M = (∏_{j=1}^{N*v} (N*M + j)) / (∏_{j=1}^v (M + j))^N`!
  have hratio : ∀ M : ℕ, BN N (v + M) / BN N M =
      ((∏ j ∈ Finset.Icc 1 (N * v), (N * M + j : ℕ) : ℕ) : ℚ) /
        (((∏ j ∈ Finset.Icc 1 v, (M + j : ℕ) : ℕ) : ℚ) ^ N) := by
    intro M
    have hfac_prod : ∀ a b : ℕ, (a + b).factorial = a.factorial * ∏ j ∈ Finset.Icc 1 b, (a + j) := by
      intro a b
      induction b with
      | zero => simp
      | succ b ih =>
        rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ, ih,
          show Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]
        ring
    have h1 : (N * (v + M)).factorial = (N * M).factorial * ∏ j ∈ Finset.Icc 1 (N * v), (N * M + j) := by
      rw [show N * (v + M) = N * M + N * v by ring]; exact hfac_prod (N * M) (N * v)
    have h2 : (v + M).factorial = M.factorial * ∏ j ∈ Finset.Icc 1 v, (M + j) := by
      rw [add_comm]; exact hfac_prod M v
    unfold BN
    have h1Q : ((N * (v + M)).factorial : ℚ) = ((N * M).factorial : ℚ) * ((∏ j ∈ Finset.Icc 1 (N * v), (N * M + j) : ℕ) : ℚ) := by
      exact_mod_cast h1
    have h2Q : ((v + M).factorial : ℚ) = (M.factorial : ℚ) * ((∏ j ∈ Finset.Icc 1 v, (M + j) : ℕ) : ℚ) := by
      exact_mod_cast h2
    have ha : ((N * M).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hb : (M.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc : ((∏ j ∈ Finset.Icc 1 v, (M + j) : ℕ) : ℚ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr; apply Finset.prod_ne_zero_iff.mpr; intro j hj
      have := (Finset.mem_Icc.mp hj).1; omega
    rw [h1Q, h2Q, mul_pow]
    field_simp [ha, hb, hc]
  -- Denominator `∏_{j=1}^v (M + j)` is coprime to `p` whenever `p ∣ M` and `v < p`!
  have hden_nd : ∀ M : ℕ, p ∣ M → ¬ p ∣ ∏ j ∈ Finset.Icc 1 v, (M + j) := by
    intro M hM hdvd
    obtain ⟨j, hj, hpj⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp hdvd
    have hI := Finset.mem_Icc.mp hj
    have hpj' : p ∣ j := (Nat.dvd_add_right hM).mp hpj
    have := Nat.le_of_dvd hI.1 hpj'; omega
  set M0 := u * p
  set M1 := u * p + n * p ^ (s + 1)
  have hM0_dvd : p ∣ M0 := dvd_mul_left p u
  have hM1_dvd : p ∣ M1 := dvd_add hM0_dvd (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero s)) n)
  set P0 : ℕ := ∏ j ∈ Finset.Icc 1 (N * v), (N * M0 + j)
  set P1 : ℕ := ∏ j ∈ Finset.Icc 1 (N * v), (N * M1 + j)
  set Q0 : ℕ := ∏ j ∈ Finset.Icc 1 v, (M0 + j)
  set Q1 : ℕ := ∏ j ∈ Finset.Icc 1 v, (M1 + j)
  have hQ0_nd : ¬ p ∣ Q0 := hden_nd M0 hM0_dvd
  have hQ1_nd : ¬ p ∣ Q1 := hden_nd M1 hM1_dvd
  have hQ0_ne : (Q0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hQ0_nd (h ▸ dvd_zero p))
  have hQ1_ne : (Q1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hQ1_nd (h ▸ dvd_zero p))
  have hQ0_val : padicValRat p ((Q0 : ℚ) ^ N) = 0 := by
    rw [padicValRat.pow, padicValRat_nat_eq_zero_of_not_dvd hQ0_nd, mul_zero]
  have hQ1_val : padicValRat p ((Q1 : ℚ) ^ N) = 0 := by
    rw [padicValRat.pow, padicValRat_nat_eq_zero_of_not_dvd hQ1_nd, mul_zero]
  constructor
  · rw [hratio M0]
    change ValGe p 0 ((P0 : ℚ) / (Q0 : ℚ) ^ N)
    simpa using valGe_div_of_val (valGe_natCast P0) (pow_ne_zero N hQ0_ne) (le_of_eq hQ0_val)
  · rw [show v + u * p + n * p ^ (s + 1) = v + M1 by dsimp [M1]; omega, hratio M1, hratio M0]
    change ValGe p (s + 1 : ℕ) ((P1 : ℚ) / (Q1 : ℚ) ^ N - (P0 : ℚ) / (Q0 : ℚ) ^ N)
    have hP_cong : ((p : ℤ) ^ (s + 1)) ∣ (P1 : ℤ) - (P0 : ℤ) := by
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [P1, P0, Int.cast_sub, Int.cast_natCast]
      rw [sub_eq_zero, Nat.cast_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [M1, M0, mul_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      have hpz : ((p : ZMod (p ^ (s + 1))) ^ (s + 1)) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hpz]; ring
    have hQ_cong : ((p : ℤ) ^ (s + 1)) ∣ (Q1 : ℤ) - (Q0 : ℤ) := by
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Q1, Q0, Int.cast_sub, Int.cast_natCast]
      rw [sub_eq_zero, Nat.cast_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [M1, M0, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      have hpz : ((p : ZMod (p ^ (s + 1))) ^ (s + 1)) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hpz]; ring
    have hQ_pow_cong : ((p : ℤ) ^ (s + 1)) ∣ (Q1 : ℤ) ^ N - (Q0 : ℤ) ^ N :=
      dvd_trans hQ_cong (sub_dvd_pow_sub_pow _ _ N)
    have hnum_dvd : ((p : ℤ) ^ (s + 1)) ∣ (P1 : ℤ) * (Q0 : ℤ) ^ N - (P0 : ℤ) * (Q1 : ℤ) ^ N := by
      have h1 := dvd_mul_of_dvd_left hP_cong ((Q0 : ℤ) ^ N)
      have h2 := dvd_mul_of_dvd_right hQ_pow_cong (P0 : ℤ)
      have heq : (P1 : ℤ) * (Q0 : ℤ) ^ N - (P0 : ℤ) * (Q1 : ℤ) ^ N =
          ((P1 : ℤ) - (P0 : ℤ)) * (Q0 : ℤ) ^ N - (P0 : ℤ) * ((Q1 : ℤ) ^ N - (Q0 : ℤ) ^ N) := by ring
      rw [heq]; exact dvd_sub h1 h2
    have hcomb : (P1 : ℚ) / (Q1 : ℚ) ^ N - (P0 : ℚ) / (Q0 : ℚ) ^ N =
        (((P1 : ℤ) * (Q0 : ℤ) ^ N - (P0 : ℤ) * (Q1 : ℤ) ^ N : ℤ) : ℚ) / ((Q1 : ℚ) ^ N * (Q0 : ℚ) ^ N) := by
      push_cast; field_simp [pow_ne_zero N hQ1_ne, pow_ne_zero N hQ0_ne]
    rw [hcomb]
    have hden_val : padicValRat p ((Q1 : ℚ) ^ N * (Q0 : ℚ) ^ N) = 0 := by
      rw [padicValRat.mul (pow_ne_zero N hQ1_ne) (pow_ne_zero N hQ0_ne), hQ1_val, hQ0_val, add_zero]
    simpa using valGe_div_of_val (valGe_int_dvd hnum_dvd)
      (mul_ne_zero (pow_ne_zero N hQ1_ne) (pow_ne_zero N hQ0_ne)) (le_of_eq hden_val)

/-- **Condition `(iii)` for `B_N`** (Section 5 of Krattenthaler–Rivoal):
combines `lem10_step1`, `lem10_step2`, and `lem6_val`. -/
lemma BN_dwork_cond {p : ℕ} [hp : Fact p.Prime] (N u v n s : ℕ)
    (hu : u < p ^ s) (hv : v < p) :
    ValGe p ((s + 1 : ℕ) + padicValRat p (BN N n) - padicValRat p (BN N (v + u * p)))
      (BN N (v + u * p + n * p ^ (s + 1)) / BN N (v + u * p) - BN N (u + n * p ^ s) / BN N u) := by
  have ⟨h1int, h1⟩ := lem10_step1 (p := p) (N := N) (u := u) (v := v) (n := n) (s := s) hv
  have h2 := lem10_step2 (p := p) N u n s
  have h6 := lem6_val (p := p) (N := N) (n := n) (s := s) hu
  -- Algebraic identity:
  -- `BN(v+up+np^{s+1}) / BN(v+up) - BN(u+np^s) / BN(u)`
  -- `= (BN(u+np^s) / BN(v+up)) * [ (BN(v+up+np^{s+1})/BN(up+np^{s+1}) - BN(v+up)/BN(up)) * (BN(up+np^{s+1})/BN(u+np^s))`
  -- `                            + (BN(v+up)/BN(up)) * (BN(up+np^{s+1})/BN(u+np^s) - BN(up)/BN(u)) ]`
  have hne1 : BN N (u * p + n * p ^ (s + 1)) ≠ 0 := BN_ne_zero _ _
  have hne2 : BN N (u + n * p ^ s) ≠ 0 := BN_ne_zero _ _
  have hne3 : BN N (v + u * p) ≠ 0 := BN_ne_zero _ _
  have hne4 : BN N (u * p) ≠ 0 := BN_ne_zero _ _
  have hne5 : BN N u ≠ 0 := BN_ne_zero _ _
  have hid : BN N (v + u * p + n * p ^ (s + 1)) / BN N (v + u * p) - BN N (u + n * p ^ s) / BN N u =
      (BN N (u + n * p ^ s) / BN N (v + u * p)) *
        ((BN N (v + u * p + n * p ^ (s + 1)) / BN N (u * p + n * p ^ (s + 1)) - BN N (v + u * p) / BN N (u * p)) *
          (BN N (u * p + n * p ^ (s + 1)) / BN N (u + n * p ^ s)) +
         (BN N (v + u * p) / BN N (u * p)) *
          (BN N (u * p + n * p ^ (s + 1)) / BN N (u + n * p ^ s) - BN N (u * p) / BN N u)) := by
    field_simp [hne1, hne2, hne3, hne4, hne5]; ring
  rw [hid]
  -- Valuation of `BN(u + n p^s) / BN(v + u p)`:
  have hpref : ValGe p (padicValRat p (BN N n) - padicValRat p (BN N (v + u * p)))
      (BN N (u + n * p ^ s) / BN N (v + u * p)) := by
    have heq : BN N (u + n * p ^ s) / BN N (v + u * p) =
        (BN N u * (BN N (u + n * p ^ s) / BN N u)) / BN N (v + u * p) := by
      field_simp [hne5]
    rw [heq]
    have hnum : ValGe p (padicValRat p (BN N n)) (BN N u * (BN N (u + n * p ^ s) / BN N u)) := by
      simpa using valGe_mul (valGe_BN_zero N u) h6
    exact valGe_div_of_val hnum hne3 (le_refl _)
  -- Valuation of `BN(u p + n p^{s+1}) / BN(u + n p^s)`: equals `0`!
  have hrat0 : ValGe p 0 (BN N (u * p + n * p ^ (s + 1)) / BN N (u + n * p ^ s)) := by
    have heq : u * p + n * p ^ (s + 1) = (u + n * p ^ s) * p := by rw [pow_succ]; ring
    rw [heq]; right
    rw [padicValRat.div (BN_ne_zero _ _) (BN_ne_zero _ _), padicValRat_BN_mul_prime, sub_self]
  have hbrack : ValGe p (s + 1 : ℕ)
      ((BN N (v + u * p + n * p ^ (s + 1)) / BN N (u * p + n * p ^ (s + 1)) - BN N (v + u * p) / BN N (u * p)) *
          (BN N (u * p + n * p ^ (s + 1)) / BN N (u + n * p ^ s)) +
         (BN N (v + u * p) / BN N (u * p)) *
          (BN N (u * p + n * p ^ (s + 1)) / BN N (u + n * p ^ s) - BN N (u * p) / BN N u)) :=
    valGe_add (by simpa using valGe_mul h1 hrat0) (by simpa using valGe_mul h1int h2)
  have hm := valGe_mul hpref hbrack
  have hexp : padicValRat p (BN N n) - padicValRat p (BN N (v + u * p)) + ↑(s + 1) =
      ↑(s + 1) + padicValRat p (BN N n) - padicValRat p (BN N (v + u * p)) := by ring
  rwa [hexp] at hm

/-- The Dwork block sum `S_dwork N a K s p m`. -/
def S_dwork (N a K s p m : ℕ) : ℚ :=
  ∑ j ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s),
    if j ≤ K then BN N (a + j * p) * BN N (K - j) - BN N j * BN N (a + (K - j) * p) else 0

/-- **Lemma 10**: `S_dwork N a K s p m ∈ p^{s+1} B_N(m) ℤ_(p)` for all `a < p`! -/
theorem dwork_S_val {p : ℕ} [hp : Fact p.Prime] {N a K s m : ℕ} (ha : a < p) :
    ValGe p ((s + 1 : ℕ) + padicValRat p (BN N m)) (S_dwork N a K s p m) := by
  have h := dwork_formal_congruence (p := p) (A := BN N) (BN_zero N) (BN_ne_zero N)
    (valGe_BN_zero N) (fun u v n s' hu hv => BN_dwork_cond N u v n s' hu hv) s m (a + K * p)
  -- Show `coeff (a + K * p) (substPowQ p F * blockSeries (BN N) p m (s + 1) - F * substPowQ p (blockSeries (BN N) p m s)) = S_dwork N a K s p m`!
  suffices heq : coeff (a + K * p)
      (substPowQ p (PowerSeries.mk (BN N)) * blockSeries (BN N) p m (s + 1) -
        PowerSeries.mk (BN N) * substPowQ p (blockSeries (BN N) p m s)) = S_dwork N a K s p m by
    rwa [heq] at h
  rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  -- Evaluate Term 1: `∑ (i, l) with i + l = a + K*p, (if p ∣ i then BN(i/p) else 0) * (if m p^(s+1) ≤ l < (m+1) p^(s+1) then BN l else 0)`
  have hT1 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (a + K * p),
      coeff q.1 (substPowQ p (PowerSeries.mk (BN N))) * coeff q.2 (blockSeries (BN N) p m (s + 1))) =
      ∑ j ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s),
        if j ≤ K then BN N (a + j * p) * BN N (K - j) else 0 := by
    rw [← Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ => p ∣ q.1 ∧ m * p ^ (s + 1) ≤ q.2 ∧ q.2 < (m + 1) * p ^ (s + 1))]
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun q _ => (q.2 - a) / p) ?_ ?_ ?_ ?_
      · rintro ⟨i, l⟩ hq
        obtain ⟨hanti, ⟨r, rfl⟩, hlo, hhi⟩ := Finset.mem_filter.mp hq
        have hs := mem_antidiag.mp hanti; dsimp only at hs
        have hl_eq : l = a + (K - r) * p := by
          have hrK : r ≤ K := by nlinarith
          have : p * r + l = a + K * p := hs
          have : (K - r) * p + r * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hrK]
          linarith
        have hj_eq : (l - a) / p = K - r := by
          rw [hl_eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hp.1.pos]
        rw [hj_eq]
        have hps : 0 < p ^ s := pow_pos hp.1.pos s
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, by omega⟩
        · have : m * p ^ s * p ≤ (K - r) * p + a := by
            dsimp only at hlo; rw [pow_succ] at hlo; linarith
          by_contra hlt; have : (K - r) + 1 ≤ m * p ^ s := by omega
          nlinarith
        · have : (K - r) * p + a < (m + 1) * p ^ s * p := by
            dsimp only at hhi; rw [pow_succ] at hhi; linarith
          by_contra hge; nlinarith
      · rintro ⟨i1, l1⟩ h1 ⟨i2, l2⟩ h2 heq
        obtain ⟨ha1, ⟨r1, rfl⟩, _, _⟩ := Finset.mem_filter.mp h1
        obtain ⟨ha2, ⟨r2, rfl⟩, _, _⟩ := Finset.mem_filter.mp h2
        have hs1 := mem_antidiag.mp ha1; have hs2 := mem_antidiag.mp ha2; dsimp only at hs1 hs2 heq
        have hr1 : r1 ≤ K := by nlinarith
        have hr2 : r2 ≤ K := by nlinarith
        have hl1 : l1 = a + (K - r1) * p := by
          have : (K - r1) * p + r1 * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hr1]
          linarith
        have hl2 : l2 = a + (K - r2) * p := by
          have : (K - r2) * p + r2 * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hr2]
          linarith
        rw [hl1, hl2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
          Nat.mul_div_cancel _ hp.1.pos, Nat.mul_div_cancel _ hp.1.pos] at heq
        have : r1 = r2 := by omega
        subst this; ext <;> omega
      · intro j hj
        obtain ⟨hI, hjK⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_Ico] at hI
        refine ⟨((K - j) * p, a + j * p), Finset.mem_filter.mpr ⟨mem_antidiag.mpr ?_, ⟨K - j, by ring⟩, ?_, ?_⟩, ?_⟩
        · dsimp only
          have : (K - j) * p + j * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hjK]
          omega
        · rw [pow_succ]; nlinarith
        · rw [pow_succ]; nlinarith
        · dsimp only; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hp.1.pos]
      · rintro ⟨i, l⟩ hq
        obtain ⟨hanti, ⟨r, rfl⟩, hlo, hhi⟩ := Finset.mem_filter.mp hq
        have hs := mem_antidiag.mp hanti; dsimp only at hs
        have hrK : r ≤ K := by nlinarith
        have hl_eq : l = a + (K - r) * p := by
          have : (K - r) * p + r * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hrK]
          linarith
        have hj_eq : (l - a) / p = K - r := by
          rw [hl_eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hp.1.pos]
        rw [coeff_substPowQ, if_pos ⟨r, rfl⟩, Nat.mul_div_cancel_left r hp.1.pos, coeff_mk,
          coeff_blockSeries, if_pos ⟨hlo, hhi⟩, hj_eq, show K - (K - r) = r by omega, ← hl_eq, mul_comm]
    · rintro ⟨i, l⟩ _ hne
      rw [coeff_substPowQ, coeff_blockSeries] at hne
      by_contra hnot
      by_cases h1 : p ∣ i
      · rw [if_pos h1, if_neg (fun h => hnot ⟨h1, h⟩), mul_zero] at hne; exact hne rfl
      · rw [if_neg h1, zero_mul] at hne; exact hne rfl
  -- Evaluate Term 2: `∑ (i, l) with i + l = a + K*p, BN i * (if p ∣ l ∧ m p^s ≤ l/p < (m+1) p^s then BN(l/p) else 0)`
  have hT2 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (a + K * p),
      coeff q.1 (PowerSeries.mk (BN N)) * coeff q.2 (substPowQ p (blockSeries (BN N) p m s))) =
      ∑ j ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s),
        if j ≤ K then BN N j * BN N (a + (K - j) * p) else 0 := by
    rw [← Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ => p ∣ q.2 ∧ m * p ^ s ≤ q.2 / p ∧ q.2 / p < (m + 1) * p ^ s)]
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun q _ => q.2 / p) ?_ ?_ ?_ ?_
      · rintro ⟨i, l⟩ hq
        obtain ⟨hanti, ⟨j, rfl⟩, hlo, hhi⟩ := Finset.mem_filter.mp hq
        have hs := mem_antidiag.mp hanti; dsimp only at hs hlo hhi ⊢
        rw [Nat.mul_div_cancel_left j hp.1.pos] at hlo hhi ⊢
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
        by_contra hgt; nlinarith
      · rintro ⟨i1, l1⟩ h1 ⟨i2, l2⟩ h2 heq
        obtain ⟨ha1, ⟨j1, rfl⟩, _, _⟩ := Finset.mem_filter.mp h1
        obtain ⟨ha2, ⟨j2, rfl⟩, _, _⟩ := Finset.mem_filter.mp h2
        have hs1 := mem_antidiag.mp ha1; have hs2 := mem_antidiag.mp ha2; dsimp only at hs1 hs2 heq
        rw [Nat.mul_div_cancel_left j1 hp.1.pos, Nat.mul_div_cancel_left j2 hp.1.pos] at heq
        subst heq; ext <;> omega
      · intro j hj
        obtain ⟨hI, hjK⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_Ico] at hI
        refine ⟨(a + (K - j) * p, p * j), Finset.mem_filter.mpr ⟨mem_antidiag.mpr ?_, ⟨j, rfl⟩,
          by rw [Nat.mul_div_cancel_left j hp.1.pos]; exact hI.1,
          by rw [Nat.mul_div_cancel_left j hp.1.pos]; exact hI.2⟩,
          by dsimp only; exact Nat.mul_div_cancel_left j hp.1.pos⟩
        dsimp only
        have : (K - j) * p + j * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hjK]
        linarith
      · rintro ⟨i, l⟩ hq
        obtain ⟨hanti, ⟨j, rfl⟩, hlo, hhi⟩ := Finset.mem_filter.mp hq
        have hs := mem_antidiag.mp hanti; dsimp only at hs hlo hhi ⊢
        rw [Nat.mul_div_cancel_left j hp.1.pos] at hlo hhi ⊢
        have hjK : j ≤ K := by by_contra hgt; nlinarith
        have hi_eq : i = a + (K - j) * p := by
          have : (K - j) * p + j * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hjK]
          linarith
        rw [coeff_mk, coeff_substPowQ, if_pos ⟨j, rfl⟩, Nat.mul_div_cancel_left j hp.1.pos,
          coeff_blockSeries, if_pos ⟨hlo, hhi⟩, hi_eq, mul_comm]
    · rintro ⟨i, l⟩ _ hne
      rw [coeff_substPowQ, coeff_blockSeries] at hne
      by_contra hnot
      by_cases h1 : p ∣ l
      · rw [if_pos h1, if_neg (fun h => hnot ⟨h1, h⟩), mul_zero] at hne; exact hne rfl
      · rw [if_neg h1, mul_zero] at hne; exact hne rfl
  rw [hT1, hT2, ← Finset.sum_sub_distrib]
  unfold S_dwork
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

end Part1

section Part2A
open Finset

/-- Strict ultrametric equality: if `x ≠ 0` and `ValGe p (padicValRat p x + 1) y`,
then `x + y ≠ 0` and `padicValRat p (x + y) = padicValRat p x`. -/
lemma padicValRat_add_eq_left_of_valGe {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : x ≠ 0) (hy : ValGe p (padicValRat p x + 1) y) :
    x + y ≠ 0 ∧ padicValRat p (x + y) = padicValRat p x := by
  rcases hy with rfl | hle
  · simp [hx]
  · by_cases hy0 : y = 0
    · subst hy0; simp [hx]
    · have hlt : padicValRat p x < padicValRat p y := by omega
      have hne : x + y ≠ 0 := by
        intro h0
        have : y = -x := eq_neg_of_add_eq_zero_right h0
        rw [this, padicValRat.neg] at hlt; exact lt_irrefl _ hlt
      refine ⟨hne, le_antisymm ?_ (le_trans (le_min (le_refl _) hlt.le) (padicValRat.min_le_padicValRat_add hne))⟩
      by_contra hgt; push Not at hgt
      have hsub : x = (x + y) + (-y) := by ring
      have hm := padicValRat.min_le_padicValRat_add (p := p) (q := x + y) (r := -y) (by rwa [← hsub])
      rw [← hsub, padicValRat.neg] at hm
      omega

/-- Cancellation of a unit factor in `ValGe`: if `ValGe p k (c * x)` and `c ≠ 0` with `padicValRat p c = 0`,
then `ValGe p k x`. -/
lemma valGe_of_mul_unit {p : ℕ} [Fact p.Prime] {k : ℤ} {c x : ℚ}
    (hc : c ≠ 0) (hvc : padicValRat p c = 0) (h : ValGe p k (c * x)) : ValGe p k x := by
  have := valGe_div_of_val h hc (le_of_eq hvc)
  simpa [mul_div_cancel_left₀ _ hc] using this

/-! ### Section 2A: Basic Harmonic Number Identities & Modular Reduction `redZMod` -/

lemma harmonic_eq_sum_Icc (n : ℕ) :
    harmonic n = ∑ k ∈ Finset.Icc 1 n, (k : ℚ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

lemma harmonic_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonic n := by
  rw [harmonic_eq_sum_Icc]
  refine Finset.sum_pos (fun k hk => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  positivity

lemma harmonic_sub_one_pos {n : ℕ} (hn : 2 ≤ n) : 0 < harmonic n - 1 := by
  rw [harmonic_eq_sum_Icc]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have h2 : (2 : ℕ) ∈ (Finset.Icc 1 n).erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_Icc.mpr ⟨by decide, hn⟩⟩
  rw [← Finset.add_sum_erase _ _ h1]
  simp only [Nat.cast_one, inv_one, add_sub_cancel_left]
  refine Finset.sum_pos (fun k hk => ?_) ⟨2, h2⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1
  positivity

/-- `(n! : ℚ) * H_n` is a natural number, and for `n ≥ 2`, `(n! : ℚ) * (H_n - 1)` is a positive natural number. -/
lemma n_factorial_mul_harmonic_sub_one_nat {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ (k : ℚ) = (n.factorial : ℚ) * (harmonic n - 1) := by
  refine ⟨∑ j ∈ (Finset.Icc 1 n).erase 1, n.factorial / j, ?_, ?_⟩
  · refine Finset.sum_pos (fun j hj => ?_) ⟨2, Finset.mem_erase.mpr ⟨by decide, Finset.mem_Icc.mpr ⟨by decide, hn⟩⟩⟩
    have hI := Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) (Nat.dvd_factorial hI.1 hI.2)) hI.1
  · rw [harmonic_eq_sum_Icc]
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ h1]
    simp only [Nat.cast_one, inv_one, add_sub_cancel_left, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hI := Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2
    have hdvd : j ∣ n.factorial := Nat.dvd_factorial hI.1 hI.2
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← div_eq_mul_inv, eq_div_iff hj0]
    exact_mod_cast Nat.div_mul_cancel hdvd

lemma padicValRat_factorial_add_harmonic_sub_one_nonneg {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) :
    0 ≤ (padicValNat p n.factorial : ℤ) + padicValRat p (harmonic n - 1) := by
  obtain ⟨k, hk_pos, hk_eq⟩ := n_factorial_mul_harmonic_sub_one_nat hn
  have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : harmonic n - 1 ≠ 0 := (harmonic_sub_one_pos hn).ne'
  have hv : padicValRat p (k : ℚ) = (padicValNat p n.factorial : ℤ) + padicValRat p (harmonic n - 1) := by
    rw [hk_eq, padicValRat.mul h1 h2, padicValRat.of_nat]
  rw [← hv, padicValRat.of_nat]
  exact Int.natCast_nonneg _

/-- Splitting `harmonic J` into multiples and non-multiples of `p`. -/
lemma harmonic_split_p {p : ℕ} (hp : 0 < p) (J : ℕ) :
    harmonic J = (p : ℚ)⁻¹ * harmonic (J / p) +
      ∑ k ∈ (Finset.Icc 1 J).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹ := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 J) (fun k => p ∣ k)]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun j _ => p * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hI := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ⟨j, rfl⟩⟩
    calc p * j ≤ p * (J / p) := Nat.mul_le_mul_left p hI.2
      _ ≤ J := Nat.mul_div_le J p
  · intro j1 _ j2 _ h; exact mul_left_cancel₀ hp.ne' h
  · intro k hk
    obtain ⟨hI, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_Icc] at hI
    refine ⟨j, Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le hp).mpr (by linarith)
  · intro j _; push_cast; ring

/-- **`eq:J`**: `p * H_J - H_{J / p} ∈ p ℤ_(p)` for all primes `p` and `J : ℕ`. -/
lemma p_mul_harmonic_congr {p : ℕ} [hp : Fact p.Prime] (J : ℕ) :
    ValGe p 1 ((p : ℚ) * harmonic J - harmonic (J / p)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  have heq : (p : ℚ) * harmonic J - harmonic (J / p) =
      (p : ℚ) * ∑ k ∈ (Finset.Icc 1 J).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹ := by
    rw [harmonic_split_p hp.1.pos J]; field_simp [hp0]; ring
  rw [heq]
  apply (valGe_mul_prime_iff 0 _).mpr
  refine valGe_sum _ _ fun k hk => ?_
  obtain ⟨hI, hnd⟩ := Finset.mem_filter.mp hk
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hI).1; omega)
  simpa using valGe_inv_of_val hk0 (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd hnd))

lemma valGe_harmonic_of_lt_prime {p J : ℕ} [hp : Fact p.Prime] (hJ : J < p) :
    ValGe p 0 (harmonic J) := by
  rw [harmonic_eq_sum_Icc]
  refine valGe_sum _ _ fun k hk => ?_
  have hI := Finset.mem_Icc.mp hk
  have hnd : ¬ p ∣ k := fun hd => by have := Nat.le_of_dvd hI.1 hd; omega
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa using valGe_inv_of_val hk0 (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd hnd))

lemma valGe_harmonic_ge_neg_log {p : ℕ} [hp : Fact p.Prime] (J : ℕ) :
    ValGe p (-(Nat.log p J : ℤ)) (harmonic J) := by
  rw [harmonic_eq_sum_Icc]
  refine valGe_sum _ _ fun k hk => ?_
  have hI := Finset.mem_Icc.mp hk
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_le : padicValNat p k ≤ Nat.log p J := by
    have hdvd : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
    have hle : p ^ padicValNat p k ≤ J := le_trans (Nat.le_of_dvd hI.1 hdvd) hI.2
    exact Nat.le_log_of_pow_le hp.1.one_lt hle
  have hvr : padicValRat p (k : ℚ) ≤ (Nat.log p J : ℤ) := by
    rw [padicValRat.of_nat]; exact_mod_cast hv_le
  exact valGe_inv_of_val hk0 hvr

lemma valGe_harmonic_div_of_valGe {p J : ℕ} [hp : Fact p.Prime] (h : ValGe p 1 (harmonic J)) :
    ValGe p 1 (harmonic (J / p)) := by
  have heq : harmonic (J / p) = (p : ℚ) * harmonic J - ((p : ℚ) * harmonic J - harmonic (J / p)) := by ring
  rw [heq]
  have h1 : ValGe p 2 ((p : ℚ) * harmonic J) := (valGe_mul_prime_iff 1 _).mpr h
  exact valGe_sub (valGe_of_le (by omega) h1) (p_mul_harmonic_congr J)

lemma valGe_harmonic_div_of_valGe_sub_one {p J : ℕ} [hp : Fact p.Prime]
    (h : ValGe p 1 (harmonic J - 1)) : ValGe p 1 (harmonic (J / p)) := by
  have heq : harmonic (J / p) =
      (p : ℚ) * (harmonic J - 1) + (p : ℚ) - ((p : ℚ) * harmonic J - harmonic (J / p)) := by ring
  rw [heq]
  have h1 : ValGe p 2 ((p : ℚ) * (harmonic J - 1)) := (valGe_mul_prime_iff 1 _).mpr h
  have hp1 : ValGe p 1 (p : ℚ) := by right; rw [padicValRat.self hp.1.one_lt]
  exact valGe_sub (valGe_add (valGe_of_le (by omega) h1) hp1) (p_mul_harmonic_congr J)

/-! #### Modular Reduction `redZMod` on `ℤ_(p)` to `ZMod (p ^ M)` -/

/-- Reduce a `p`-integral rational number to `ZMod (p ^ M)`. -/
def redZMod (p M : ℕ) (x : ℚ) : ZMod (p ^ M) :=
  (x.num : ZMod (p ^ M)) * ((x.den : ZMod (p ^ M))⁻¹)

private lemma zmod_natCast_mul_inv_eq_one {p M b : ℕ} [hp : Fact p.Prime] (hnd : ¬ p ∣ b) :
    (b : ZMod (p ^ M)) * (b : ZMod (p ^ M))⁻¹ = 1 := by
  have hcop : Nat.Coprime b (p ^ M) :=
    (hp.1.coprime_iff_not_dvd.mpr hnd).symm.pow_right M
  exact ZMod.coe_mul_inv_eq_one b hcop

lemma redZMod_eq_of_div {p M : ℕ} [hp : Fact p.Prime] {a : ℤ} {b : ℕ} (hb : ¬ p ∣ b) :
    redZMod p M ((a : ℚ) / (b : ℚ)) = (a : ZMod (p ^ M)) * (b : ZMod (p ^ M))⁻¹ := by
  set x : ℚ := (a : ℚ) / (b : ℚ)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p))
  have hx_val : ValGe p 0 x := by
    simpa using valGe_div_of_val (valGe_intCast a) hb0 (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd hb))
  have hden_nd : ¬ p ∣ x.den := not_dvd_den_of_valGe_zero hx_val
  have hcross_q : (a : ℚ) * (x.den : ℚ) = (x.num : ℚ) * (b : ℚ) := by
    have h1 : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den x
    have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    field_simp [hb0, hden0] at h1; linarith
  have hcross_z : a * (x.den : ℤ) = x.num * (b : ℤ) := by exact_mod_cast hcross_q
  have hcross_zm : (a : ZMod (p ^ M)) * (x.den : ZMod (p ^ M)) = (x.num : ZMod (p ^ M)) * (b : ZMod (p ^ M)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ M)) hcross_z
    simpa using this
  have hbu := zmod_natCast_mul_inv_eq_one (p := p) (M := M) hb
  have hdu := zmod_natCast_mul_inv_eq_one (p := p) (M := M) hden_nd
  unfold redZMod
  calc (x.num : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))⁻¹
      = (x.num : ZMod (p ^ M)) * ((b : ZMod (p ^ M)) * (b : ZMod (p ^ M))⁻¹) * (x.den : ZMod (p ^ M))⁻¹ := by
        rw [hbu, mul_one]
    _ = ((x.num : ZMod (p ^ M)) * (b : ZMod (p ^ M))) * (x.den : ZMod (p ^ M))⁻¹ * (b : ZMod (p ^ M))⁻¹ := by ring
    _ = ((a : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))) * (x.den : ZMod (p ^ M))⁻¹ * (b : ZMod (p ^ M))⁻¹ := by
        rw [hcross_zm]
    _ = (a : ZMod (p ^ M)) * ((x.den : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))⁻¹) * (b : ZMod (p ^ M))⁻¹ := by ring
    _ = (a : ZMod (p ^ M)) * (b : ZMod (p ^ M))⁻¹ := by rw [hdu, mul_one]

lemma redZMod_add {p M : ℕ} [hp : Fact p.Prime] {x y : ℚ}
    (hx : ValGe p 0 x) (hy : ValGe p 0 y) :
    redZMod p M (x + y) = redZMod p M x + redZMod p M y := by
  have hdx : ¬ p ∣ x.den := not_dvd_den_of_valGe_zero hx
  have hdy : ¬ p ∣ y.den := not_dvd_den_of_valGe_zero hy
  have hdxy : ¬ p ∣ x.den * y.den := fun h => (hp.1.dvd_mul.mp h).elim hdx hdy
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hxy : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; field_simp [hx0, hy0]
  rw [hxy, redZMod_eq_of_div hdxy]
  have hux := zmod_natCast_mul_inv_eq_one (p := p) (M := M) hdx
  have huy := zmod_natCast_mul_inv_eq_one (p := p) (M := M) hdy
  have huxy := zmod_natCast_mul_inv_eq_one (p := p) (M := M) hdxy
  have hinv : ((x.den * y.den : ℕ) : ZMod (p ^ M))⁻¹ =
      (x.den : ZMod (p ^ M))⁻¹ * (y.den : ZMod (p ^ M))⁻¹ := by
    calc ((x.den * y.den : ℕ) : ZMod (p ^ M))⁻¹
        = ((x.den * y.den : ℕ) : ZMod (p ^ M))⁻¹ * ((x.den : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))⁻¹) *
            ((y.den : ZMod (p ^ M)) * (y.den : ZMod (p ^ M))⁻¹) := by rw [hux, huy, mul_one, mul_one]
      _ = (((x.den * y.den : ℕ) : ZMod (p ^ M)) * ((x.den * y.den : ℕ) : ZMod (p ^ M))⁻¹) *
            ((x.den : ZMod (p ^ M))⁻¹ * (y.den : ZMod (p ^ M))⁻¹) := by push_cast; ring
      _ = (x.den : ZMod (p ^ M))⁻¹ * (y.den : ZMod (p ^ M))⁻¹ := by rw [huxy, one_mul]
  rw [hinv]; push_cast; unfold redZMod
  calc ((x.num : ZMod (p ^ M)) * (y.den : ZMod (p ^ M)) + (y.num : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))) *
        ((x.den : ZMod (p ^ M))⁻¹ * (y.den : ZMod (p ^ M))⁻¹)
      = (x.num : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))⁻¹ * ((y.den : ZMod (p ^ M)) * (y.den : ZMod (p ^ M))⁻¹) +
        (y.num : ZMod (p ^ M)) * (y.den : ZMod (p ^ M))⁻¹ * ((x.den : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))⁻¹) := by ring
    _ = (x.num : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))⁻¹ +
        (y.num : ZMod (p ^ M)) * (y.den : ZMod (p ^ M))⁻¹ := by rw [hux, huy, mul_one, mul_one]

lemma redZMod_sum {ι : Type*} {p M : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ValGe p 0 (f i)) :
    redZMod p M (∑ i ∈ s, f i) = ∑ i ∈ s, redZMod p M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redZMod]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      redZMod_add (hf a (Finset.mem_insert_self a s))
        (valGe_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma redZMod_eq_zero_iff {p M : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : ValGe p 0 x) :
    redZMod p M x = 0 ↔ ValGe p M x := by
  have hdx : ¬ p ∣ x.den := not_dvd_den_of_valGe_zero hx
  have hux := zmod_natCast_mul_inv_eq_one (p := p) (M := M) hdx
  have hnum_iff : redZMod p M x = 0 ↔ (x.num : ZMod (p ^ M)) = 0 := by
    unfold redZMod
    constructor
    · intro h0
      calc (x.num : ZMod (p ^ M))
          = (x.num : ZMod (p ^ M)) * ((x.den : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))⁻¹) := by rw [hux, mul_one]
        _ = ((x.num : ZMod (p ^ M)) * (x.den : ZMod (p ^ M))⁻¹) * (x.den : ZMod (p ^ M)) := by ring
        _ = 0 := by rw [h0, zero_mul]
    · intro h0; rw [h0, zero_mul]
  rw [hnum_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hden_val : padicValRat p (x.den : ℚ) = 0 := padicValRat_nat_eq_zero_of_not_dvd hdx
  constructor
  · intro hdvd
    rw [← Rat.num_div_den x]
    have hnum_val : ValGe p M (x.num : ℚ) := valGe_int_dvd (by simpa using hdvd)
    simpa using valGe_div_of_val hnum_val hden0 (le_of_eq hden_val)
  · intro hval
    rcases hval with rfl | hle
    · simp
    · by_cases hx0 : x = 0
      · subst hx0; simp
      · have hnum0 : (x.num : ℚ) ≠ 0 := fun h => hx0 (by rw [← Rat.num_div_den x, h, zero_div])
        have hvn : (M : ℤ) ≤ padicValRat p (x.num : ℚ) := by
          conv_rhs at hle => rw [← Rat.num_div_den x]
          rw [padicValRat.div hnum0 hden0, hden_val, sub_zero] at hle; exact hle
        rw [padicValRat.of_int] at hvn
        have hvn' : M ≤ padicValNat p x.num.natAbs := by exact_mod_cast hvn
        have hd1 : p ^ M ∣ x.num.natAbs :=
          dvd_trans (pow_dvd_pow p hvn') pow_padicValNat_dvd
        have hd2 : ((p ^ M : ℕ) : ℤ) ∣ (x.num.natAbs : ℤ) := Int.ofNat_dvd.mpr hd1
        exact Int.dvd_natAbs.mp hd2

/-- Computable `ZMod (p ^ M)` representation of `p^d * (H_L - c)` when `Nat.log p L ≤ d`. -/
def harmonicZMod (p d M L c : ℕ) : ZMod (p ^ M) :=
  (∑ k ∈ Finset.Icc 1 L,
    ((p ^ (d - padicValNat p k) : ℕ) : ZMod (p ^ M)) *
      ((k / p ^ padicValNat p k : ℕ) : ZMod (p ^ M))⁻¹) -
  ((c * p ^ d : ℕ) : ZMod (p ^ M))

lemma valGe_harmonic_sub_nat_iff_harmonicZMod {p d t L c : ℕ} [hp : Fact p.Prime]
    (hd : Nat.log p L ≤ d) :
    ValGe p t (harmonic L - (c : ℚ)) ↔ harmonicZMod p d (d + t) L c = 0 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  have hpd_val : padicValRat p ((p : ℚ) ^ d) = d := by
    rw [padicValRat.pow, padicValRat.self hp.1.one_lt, mul_one]
  -- `ValGe p t (H_L - c) ↔ ValGe p (d + t) (p^d * (H_L - c))`
  have hscale : ValGe p t (harmonic L - (c : ℚ)) ↔
      ValGe p ((d + t : ℕ) : ℤ) ((p : ℚ) ^ d * (harmonic L - (c : ℚ))) := by
    constructor
    · intro h
      have h1 : ValGe p d ((p : ℚ) ^ d) := by right; rw [hpd_val]
      have hm := valGe_mul h1 h; simpa [Nat.cast_add] using hm
    · intro h
      have h1 := valGe_div_of_val h (pow_ne_zero d hp0) (le_of_eq hpd_val)
      have hrew : (p : ℚ) ^ d * (harmonic L - (c : ℚ)) / (p : ℚ) ^ d = harmonic L - (c : ℚ) :=
        mul_div_cancel_left₀ _ (pow_ne_zero d hp0)
      rw [hrew] at h1
      have hexp : ((d + t : ℕ) : ℤ) - (d : ℤ) = (t : ℤ) := by push_cast; omega
      rwa [hexp] at h1
  rw [hscale]
  -- Express `p^d * (H_L - c)` as a sum of `p`-integral terms!
  have hterm_eq : ∀ k ∈ Finset.Icc 1 L,
      (p : ℚ) ^ d * (k : ℚ)⁻¹ =
        (((p ^ (d - padicValNat p k) : ℕ) : ℤ) : ℚ) / ((k / p ^ padicValNat p k : ℕ) : ℚ) := by
    intro k hk
    have hI := Finset.mem_Icc.mp hk
    set v := padicValNat p k
    have hv_dvd : p ^ v ∣ k := pow_padicValNat_dvd
    have hv_le : v ≤ d := le_trans (Nat.le_log_of_pow_le hp.1.one_lt (le_trans (Nat.le_of_dvd hI.1 hv_dvd) hI.2)) hd
    have hk_eq : k = p ^ v * (k / p ^ v) := (Nat.mul_div_cancel' hv_dvd).symm
    have hu0 : ((k / p ^ v : ℕ) : ℚ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr; intro h0; rw [h0, mul_zero] at hk_eq; have := hI.1; omega
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hI.1; omega)
    rw [Int.cast_natCast, ← div_eq_mul_inv, div_eq_div_iff hk0 hu0]
    have hnat : p ^ d * (k / p ^ v) = p ^ (d - v) * k := by
      conv_lhs => rw [show d = (d - v) + v by omega, pow_add, mul_assoc, ← hk_eq]
    exact_mod_cast hnat
  have hterm_nd : ∀ k ∈ Finset.Icc 1 L, ¬ p ∣ (k / p ^ padicValNat p k) := by
    intro k hk
    have hI := Finset.mem_Icc.mp hk
    have hk0 : k ≠ 0 := by have := hI.1; omega
    simpa [Nat.factorization_def k hp.1] using Nat.not_dvd_ordCompl hp.1 hk0
  have hterm_int : ∀ k ∈ Finset.Icc 1 L, ValGe p 0 ((p : ℚ) ^ d * (k : ℚ)⁻¹) := by
    intro k hk
    rw [hterm_eq k hk]
    have hnd := hterm_nd k hk
    have hu0 : ((k / p ^ padicValNat p k : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (fun h => hnd (h ▸ dvd_zero p))
    rw [Int.cast_natCast]
    simpa using valGe_div_of_val (valGe_natCast (p ^ (d - padicValNat p k))) hu0
      (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd hnd))
  have hfull_eq : (p : ℚ) ^ d * (harmonic L - (c : ℚ)) =
      (∑ k ∈ Finset.Icc 1 L, (p : ℚ) ^ d * (k : ℚ)⁻¹) + ((-(c * p ^ d : ℕ) : ℤ) : ℚ) := by
    rw [harmonic_eq_sum_Icc, mul_sub, Finset.mul_sum]; push_cast; ring
  have hfull_int : ValGe p 0 ((p : ℚ) ^ d * (harmonic L - (c : ℚ))) := by
    rw [hfull_eq]
    exact valGe_add (valGe_sum _ _ hterm_int) (valGe_intCast _)
  rw [← redZMod_eq_zero_iff (M := d + t) hfull_int]
  have hred : redZMod p (d + t) ((p : ℚ) ^ d * (harmonic L - (c : ℚ))) = harmonicZMod p d (d + t) L c := by
    rw [hfull_eq, redZMod_add (valGe_sum _ _ hterm_int) (valGe_intCast _),
      redZMod_sum _ _ hterm_int]
    unfold harmonicZMod
    have h1 : (∑ k ∈ Finset.Icc 1 L, redZMod p (d + t) ((p : ℚ) ^ d * (k : ℚ)⁻¹)) =
        ∑ k ∈ Finset.Icc 1 L,
          ((p ^ (d - padicValNat p k) : ℕ) : ZMod (p ^ (d + t))) *
            ((k / p ^ padicValNat p k : ℕ) : ZMod (p ^ (d + t)))⁻¹ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hterm_eq k hk, redZMod_eq_of_div (hterm_nd k hk), Int.cast_natCast]
    have h2 : redZMod p (d + t) (((-(c * p ^ d : ℕ) : ℤ) : ℚ)) = -((c * p ^ d : ℕ) : ZMod (p ^ (d + t))) := by
      have hnd1 : ¬ p ∣ 1 := hp.1.not_dvd_one
      have hdiv1 : (((-(c * p ^ d : ℕ) : ℤ) : ℚ)) = ((-(c * p ^ d : ℕ) : ℤ) : ℚ) / ((1 : ℕ) : ℚ) := by simp
      rw [hdiv1, redZMod_eq_of_div hnd1]; simp
    rw [h1, h2, sub_eq_add_neg]
  rw [hred]

/-! ### Section 2B: Exact Harmonic Valuation Lemmas (`p = 2, 3, 5` and `p ≤ L`) -/

/-- **Lemma `H_L`**: for all `L ≥ 1`, `v_2(H_L) = -⌊log_2 L⌋`. -/
lemma padicValRat_harmonic_two {L : ℕ} (hL : 1 ≤ L) :
    padicValRat 2 (harmonic L) = -(Nat.log 2 L : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set m := Nat.log 2 L
  have h2m_le : 2 ^ m ≤ L := Nat.pow_log_le_self 2 (by omega)
  have h2m_lt : L < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hmem : 2 ^ m ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨pow_pos (by decide : 0 < 2) m, h2m_le⟩
  rw [harmonic_eq_sum_Icc, ← Finset.add_sum_erase _ _ hmem]
  have hx0 : ((2 ^ m : ℕ) : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero m (by decide)))
  have hxv : padicValRat 2 (((2 ^ m : ℕ) : ℚ)⁻¹) = -(m : ℤ) := by
    rw [padicValRat.inv, padicValRat.of_nat, padicValNat.prime_pow]
  have hrest : ValGe 2 (padicValRat 2 (((2 ^ m : ℕ) : ℚ)⁻¹) + 1)
      (∑ k ∈ (Finset.Icc 1 L).erase (2 ^ m), (k : ℚ)⁻¹) := by
    rw [hxv]
    refine valGe_sum _ _ fun k hk => ?_
    have hne := (Finset.mem_erase.mp hk).1
    have hI := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
    have hvk_lt : padicValNat 2 k < m := by
      by_contra hge; push Not at hge
      have hdvd : 2 ^ m ∣ k := dvd_trans (pow_dvd_pow 2 hge) pow_padicValNat_dvd
      obtain ⟨q, rfl⟩ := hdvd
      have hq1 : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        subst hq0; simp at hI
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have hq1' : q = 1 := by omega
        subst hq1'; simp at hne
      have : 2 ^ (m + 1) ≤ 2 ^ m * q := by rw [pow_succ]; nlinarith
      omega
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hvr : padicValRat 2 (k : ℚ) ≤ (m : ℤ) - 1 := by rw [padicValRat.of_nat]; omega
    have hv := valGe_inv_of_val hk0 hvr
    have hexp : -((m : ℤ) - 1) = -(m : ℤ) + 1 := by ring
    rwa [hexp] at hv
  rw [(padicValRat_add_eq_left_of_valGe hx0 hrest).2, hxv]

/-- **Lemma `H_L2`**: for all `L ≥ 2`, `v_2(H_L - 1) = -⌊log_2 L⌋ ≤ -1`. -/
lemma padicValRat_harmonic_sub_one_two {L : ℕ} (hL : 2 ≤ L) :
    padicValRat 2 (harmonic L - 1) = -(Nat.log 2 L : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlog : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) (by simpa using hL)
  have hx0 : harmonic L ≠ 0 := (harmonic_pos_of_pos (by omega)).ne'
  have hxv : padicValRat 2 (harmonic L) = -(Nat.log 2 L : ℤ) := padicValRat_harmonic_two (by omega)
  have hy : ValGe 2 (padicValRat 2 (harmonic L) + 1) (-1 : ℚ) := by
    rw [hxv]; right; simp; omega
  rw [sub_eq_add_neg, (padicValRat_add_eq_left_of_valGe hx0 hy).2, hxv]

/-! #### Exact `p = 3` and `p = 5` Classification via `checkHarmonicZModList` -/

private lemma harmonicZMod_ne_zero_of_check {p d M e c maxL : ℕ} [hp : Fact p.Prime]
    {targets : List ℕ}
    (hchk : checkHarmonicZModList p d M e c maxL targets = true)
    {L : ℕ} (hLle : L ≤ maxL) (hLmem : L ∈ targets) :
    harmonicZMod p d M L c ≠ 0 := by
  obtain ⟨hinv, hpred⟩ := checkPrefix_spec (p ^ M) (hzmInvCheck p M e) (hzmTerm p d M e)
    (fun L acc => !(targets.elem L) || (acc != (c * p ^ d) % (p ^ M))) maxL 0 0 hchk
  have hpredL := hpred L (Nat.zero_le L) (by omega)
  have helem : targets.elem L = true := List.elem_eq_true_of_mem hLmem
  simp only [helem, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq, zero_add] at hpredL
  have hsum_eq : harmonicZMod p d M L c =
      (((∑ t ∈ Finset.Ioc 0 L, hzmTerm p d M e t) % (p ^ M) : ℕ) : ZMod (p ^ M)) -
      (((c * p ^ d) % (p ^ M) : ℕ) : ZMod (p ^ M)) := by
    unfold harmonicZMod
    rw [ZMod.natCast_mod _ (p ^ M), ZMod.natCast_mod _ (p ^ M), Nat.cast_sum]
    congr 1
    have hI : Finset.Icc 1 L = Finset.Ioc 0 L := by ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hI]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkI := Finset.mem_Ioc.mp hk
    have hvp : vpNat p k = padicValNat p k := vpNat_eq_padicValNat (by omega)
    have hk0 : k ≠ 0 := by have := hkI.1; omega
    have hnd : ¬ p ∣ (k / p ^ padicValNat p k) := by
      simpa [Nat.factorization_def k hp.1] using Nat.not_dvd_ordCompl hp.1 hk0
    have hinvk := hinv k hkI.1 (by omega)
    simp only [hzmInvCheck, hvp, beq_iff_eq] at hinvk
    have hinv_eq := zmod_inv_eq_of_mul_mod_eq_one (p := p) (M := M) hnd hinvk
    simp only [hzmTerm, hvp, ZMod.natCast_mod, Nat.cast_mul, hinv_eq]
  rw [hsum_eq]
  intro h0
  have heq : (((∑ t ∈ Finset.Ioc 0 L, hzmTerm p d M e t) % (p ^ M) : ℕ) : ZMod (p ^ M)) =
      (((c * p ^ d) % (p ^ M) : ℕ) : ZMod (p ^ M)) := sub_eq_zero.mp h0
  have hval := congrArg ZMod.val heq
  have hpm : 0 < p ^ M := pow_pos hp.1.pos M
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hpm), ZMod.val_natCast_of_lt (Nat.mod_lt _ hpm)] at hval
  exact hpredL hval

private lemma hzm3_J3_step :
    ∀ m ∈ ({1, 6, 8, 21, 23, 66, 67, 68} : Finset ℕ), harmonicZMod 3 4 5 m 0 ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro m hm
  have hle : m ≤ 68 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  have hmem : m ∈ ([1, 6, 8, 21, 23, 66, 67, 68] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; exact hm
  exact harmonicZMod_ne_zero_of_check hzm3_J3_check hle hmem

private lemma hzm3_sub1_neg :
    ∀ L ∈ ({2, 6, 7, 8, 21, 22, 23, 67} : Finset ℕ), harmonicZMod 3 4 5 L 1 ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro L hL
  have hle : L ≤ 67 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hL; omega
  have hmem : L ∈ ([2, 6, 7, 8, 21, 22, 23, 67] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hL ⊢; exact hL
  exact harmonicZMod_ne_zero_of_check hzm3_sub1_neg_check hle hmem

private lemma hzm3_sub1_66_68 :
    harmonicZMod 3 4 6 66 1 ≠ 0 ∧ harmonicZMod 3 4 6 68 1 ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨harmonicZMod_ne_zero_of_check hzm3_sub1_66_68_check (by omega) (by simp),
         harmonicZMod_ne_zero_of_check hzm3_sub1_66_68_check (by omega) (by simp)⟩

private lemma hzm5_J5_step :
    ∀ m ∈ ({1, 2, 3, 21, 22, 23, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124} : Finset ℕ),
      harmonicZMod 5 3 4 m 0 ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro m hm
  have hle : m ≤ 124 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  have hmem : m ∈ ([1, 2, 3, 21, 22, 23, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; exact hm
  exact harmonicZMod_ne_zero_of_check hzm5_J5_check hle hmem

private lemma hzm5_sub1_neg :
    ∀ L ∈ ({2, 4, 20, 22, 24, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124} : Finset ℕ),
      harmonicZMod 5 3 4 L 1 ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro L hL
  have hle : L ≤ 124 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hL; omega
  have hmem : L ∈ ([2, 4, 20, 22, 24, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hL ⊢; exact hL
  exact harmonicZMod_ne_zero_of_check hzm5_sub1_neg_check hle hmem

private lemma hzm5_sub1_3_21_23 :
    harmonicZMod 5 3 5 3 1 ≠ 0 ∧ harmonicZMod 5 3 5 21 1 ≠ 0 ∧ harmonicZMod 5 3 5 23 1 ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨harmonicZMod_ne_zero_of_check hzm5_sub1_3_21_23_check (by omega) (by simp),
         harmonicZMod_ne_zero_of_check hzm5_sub1_3_21_23_check (by omega) (by simp),
         harmonicZMod_ne_zero_of_check hzm5_sub1_3_21_23_check (by omega) (by simp)⟩

/-- **Lemma `3`**: `1 ≤ m` and `v_3(H_m) ≥ 1` implies `m ∈ {2, 7, 22}`. -/
lemma J3_classify {m : ℕ} (hm : 1 ≤ m) (h : ValGe 3 1 (harmonic m)) :
    m ∈ ({2, 7, 22} : Finset ℕ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hlt : m < 3
    · have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl
      · exfalso
        have hlog : Nat.log 3 1 ≤ 4 := by decide
        have hz := (valGe_harmonic_sub_nat_iff_harmonicZMod (p := 3) (d := 4) (t := 1) (L := 1) (c := 0) hlog).mp (by simpa using h)
        exact hzm3_J3_step 1 (by decide) hz
      · decide
    · have hdiv_pos : 1 ≤ m / 3 := by omega
      have hdiv_lt : m / 3 < m := Nat.div_lt_self (by omega) (by decide)
      have hdiv_mem := ih (m / 3) hdiv_lt hdiv_pos (valGe_harmonic_div_of_valGe h)
      have hcases : m ∈ ({6, 7, 8, 21, 22, 23, 66, 67, 68} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv_mem ⊢; omega
      by_cases hhit : m = 7 ∨ m = 22
      · rcases hhit with rfl | rfl <;> decide
      · exfalso
        have hbad : m ∈ ({1, 6, 8, 21, 23, 66, 67, 68} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcases ⊢; omega
        have hlog : Nat.log 3 m ≤ 4 :=
          le_trans (Nat.log_mono_right (show m ≤ 68 by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hcases; omega)) (by decide)
        have hz := (valGe_harmonic_sub_nat_iff_harmonicZMod (p := 3) (d := 4) (t := 1) (c := 0) hlog).mp (by simpa using h)
        exact hzm3_J3_step m hbad hz

/-- **Lemma `32`**: for `L ≥ 2`, if `v_3(H_L - 1) ≥ 1`, then `L ∈ {66, 68}` and `v_3(H_L - 1) = 1`. -/
lemma lem_32 {L : ℕ} (hL : 2 ≤ L) (h : ValGe 3 1 (harmonic L - 1)) :
    (L = 66 ∨ L = 68) ∧ padicValRat 3 (harmonic L - 1) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hL_mem : L = 66 ∨ L = 68 := by
    by_cases hlt : L < 3
    · have : L = 2 := by omega
      subst this
      exfalso
      have hz := (valGe_harmonic_sub_nat_iff_harmonicZMod (p := 3) (d := 4) (t := 1) (L := 2) (c := 1) (by decide)).mp (by simpa using h)
      exact hzm3_sub1_neg 2 (by decide) hz
    · have hdiv_mem := J3_classify (by omega) (valGe_harmonic_div_of_valGe_sub_one h)
      have hcases : L ∈ ({6, 7, 8, 21, 22, 23, 66, 67, 68} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv_mem ⊢; omega
      by_cases hhit : L = 66 ∨ L = 68
      · exact hhit
      · exfalso
        have hbad : L ∈ ({2, 6, 7, 8, 21, 22, 23, 67} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcases ⊢; omega
        have hlog : Nat.log 3 L ≤ 4 :=
          le_trans (Nat.log_mono_right (show L ≤ 68 by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hcases; omega)) (by decide)
        have hz := (valGe_harmonic_sub_nat_iff_harmonicZMod (p := 3) (d := 4) (t := 1) (c := 1) hlog).mp (by simpa using h)
        exact hzm3_sub1_neg L hbad hz
  refine ⟨hL_mem, ?_⟩
  have hne : harmonic L - 1 ≠ 0 := (harmonic_sub_one_pos hL).ne'
  have hge : 1 ≤ padicValRat 3 (harmonic L - 1) := (valGe_iff_of_ne_zero hne).mp h
  have hnot2 : ¬ ValGe 3 2 (harmonic L - 1) := by
    intro h2
    rcases hL_mem with rfl | rfl
    · exact hzm3_sub1_66_68.1 ((valGe_harmonic_sub_nat_iff_harmonicZMod (p := 3) (d := 4) (t := 2) (c := 1) (by decide)).mp (by simpa using h2))
    · exact hzm3_sub1_66_68.2 ((valGe_harmonic_sub_nat_iff_harmonicZMod (p := 3) (d := 4) (t := 2) (c := 1) (by decide)).mp (by simpa using h2))
  have hlt2 : padicValRat 3 (harmonic L - 1) < 2 := by
    by_contra hge2; push Not at hge2; exact hnot2 (Or.inr hge2)
  omega

/-- **Lemma `5`**: `1 ≤ m` and `v_5(H_m) ≥ 1` implies `m ∈ {4, 20, 24}`. -/
lemma J5_classify {m : ℕ} (hm : 1 ≤ m) (h : ValGe 5 1 (harmonic m)) :
    m ∈ ({4, 20, 24} : Finset ℕ) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hlt : m < 5
    · by_cases hm4 : m = 4
      · subst hm4; decide
      · exfalso
        have hbad : m ∈ ({1, 2, 3, 21, 22, 23, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hlog : Nat.log 5 m ≤ 3 := le_trans (Nat.log_mono_right (by omega : m ≤ 124)) (by decide)
        have hz := (valGe_harmonic_sub_nat_iff_harmonicZMod (p := 5) (d := 3) (t := 1) (c := 0) hlog).mp (by simpa using h)
        exact hzm5_J5_step m hbad hz
    · have hdiv_mem := ih (m / 5) (Nat.div_lt_self (by omega) (by decide)) (by omega) (valGe_harmonic_div_of_valGe h)
      have hcases : m ∈ ({20, 21, 22, 23, 24, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv_mem ⊢; omega
      by_cases hhit : m = 20 ∨ m = 24
      · rcases hhit with rfl | rfl <;> decide
      · exfalso
        have hbad : m ∈ ({1, 2, 3, 21, 22, 23, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcases ⊢; omega
        have hlog : Nat.log 5 m ≤ 3 :=
          le_trans (Nat.log_mono_right (show m ≤ 124 by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hcases; omega)) (by decide)
        have hz := (valGe_harmonic_sub_nat_iff_harmonicZMod (p := 5) (d := 3) (t := 1) (c := 0) hlog).mp (by simpa using h)
        exact hzm5_J5_step m hbad hz

/-- **Lemma `52`**: for `L ≥ 2`, if `v_5(H_L - 1) ≥ 1`, then `L ∈ {3, 21, 23}` and `v_5(H_L - 1) = 1`. -/
lemma lem_52 {L : ℕ} (hL : 2 ≤ L) (h : ValGe 5 1 (harmonic L - 1)) :
    (L = 3 ∨ L = 21 ∨ L = 23) ∧ padicValRat 5 (harmonic L - 1) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hL_mem : L = 3 ∨ L = 21 ∨ L = 23 := by
    by_cases hlt : L < 5
    · by_cases h3 : L = 3
      · left; exact h3
      · exfalso
        have hbad : L ∈ ({2, 4, 20, 22, 24, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hlog : Nat.log 5 L ≤ 3 := le_trans (Nat.log_mono_right (by omega : L ≤ 124)) (by decide)
        have hz := (valGe_harmonic_sub_nat_iff_harmonicZMod (p := 5) (d := 3) (t := 1) (c := 1) hlog).mp (by simpa using h)
        exact hzm5_sub1_neg L hbad hz
    · have hdiv_mem := J5_classify (by omega) (valGe_harmonic_div_of_valGe_sub_one h)
      have hcases : L ∈ ({20, 21, 22, 23, 24, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv_mem ⊢; omega
      by_cases hhit : L = 21 ∨ L = 23
      · right; exact hhit
      · exfalso
        have hbad : L ∈ ({2, 4, 20, 22, 24, 100, 101, 102, 103, 104, 120, 121, 122, 123, 124} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcases ⊢; omega
        have hlog : Nat.log 5 L ≤ 3 :=
          le_trans (Nat.log_mono_right (show L ≤ 124 by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hcases; omega)) (by decide)
        have hz := (valGe_harmonic_sub_nat_iff_harmonicZMod (p := 5) (d := 3) (t := 1) (c := 1) hlog).mp (by simpa using h)
        exact hzm5_sub1_neg L hbad hz
  refine ⟨hL_mem, ?_⟩
  have hne : harmonic L - 1 ≠ 0 := (harmonic_sub_one_pos hL).ne'
  have hge : 1 ≤ padicValRat 5 (harmonic L - 1) := (valGe_iff_of_ne_zero hne).mp h
  have hnot2 : ¬ ValGe 5 2 (harmonic L - 1) := by
    intro h2
    rcases hL_mem with rfl | rfl | rfl
    · exact hzm5_sub1_3_21_23.1 ((valGe_harmonic_sub_nat_iff_harmonicZMod (p := 5) (d := 3) (t := 2) (c := 1) (by decide)).mp (by simpa using h2))
    · exact hzm5_sub1_3_21_23.2.1 ((valGe_harmonic_sub_nat_iff_harmonicZMod (p := 5) (d := 3) (t := 2) (c := 1) (by decide)).mp (by simpa using h2))
    · exact hzm5_sub1_3_21_23.2.2 ((valGe_harmonic_sub_nat_iff_harmonicZMod (p := 5) (d := 3) (t := 2) (c := 1) (by decide)).mp (by simpa using h2))
  have hlt2 : padicValRat 5 (harmonic L - 1) < 2 := by
    by_contra hge2; push Not at hge2; exact hnot2 (Or.inr hge2)
  omega

/-- For odd prime `p`, `∑_{k=1}^{q p + r} [p ∤ k] k⁻¹ ≡ H_r (mod p)` when `r < p`. -/
lemma harmonic_coprime_sum_congr_mod_p {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (q r : ℕ) (hr : r < p) :
    ValGe p 1 ((∑ k ∈ (Finset.Icc 1 (q * p + r)).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹) - harmonic r) := by
  -- Split `Icc 1 (q * p + r)` into `[1, q*p]` and `(q*p, q*p + r]`!
  have hpart : (Finset.Icc 1 (q * p + r)).filter (fun k => ¬ p ∣ k) =
      (Finset.Icc 1 (q * p)).filter (fun k => ¬ p ∣ k) ∪
      (Finset.Icc (q * p + 1) (q * p + r)).filter (fun k => ¬ p ∣ k) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint ((Finset.Icc 1 (q * p)).filter (fun k => ¬ p ∣ k))
      ((Finset.Icc (q * p + 1) (q * p + r)).filter (fun k => ¬ p ∣ k)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
  rw [hpart, Finset.sum_union hdisj, add_sub_assoc]
  apply valGe_add
  · -- First part: `∑_{k ≤ q*p, p ∤ k} k⁻¹ = ∑_{m=0}^{q-1} ∑_{a=1}^{p-1} (m*p + a)⁻¹ ∈ p ℤ_(p)`!
    have hblocks : (∑ k ∈ (Finset.Icc 1 (q * p)).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹) =
        ∑ m ∈ Finset.range q, ∑ a ∈ Finset.Icc 1 (p - 1), ((m * p + a : ℕ) : ℚ)⁻¹ := by
      rw [Finset.sum_sigma']
      symm
      refine Finset.sum_bij (fun x _ => x.1 * p + x.2) ?_ ?_ ?_ ?_
      · rintro ⟨m, a⟩ hx
        obtain ⟨hm, ha⟩ := Finset.mem_sigma.mp hx
        dsimp only at hm ha ⊢; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt ?_⟩, ?_⟩
        · calc m * p + a ≤ m * p + (p - 1) := by omega
            _ < (m + 1) * p := by
              have hmul : (m + 1) * p = m * p + p := by ring
              omega
            _ ≤ q * p := Nat.mul_le_mul_right p (by omega)
        · intro hd
          have hda : p ∣ a := (Nat.dvd_add_right (dvd_mul_left p m)).mp hd
          have := Nat.le_of_dvd ha.1 hda
          omega
      · rintro ⟨m1, a1⟩ h1 ⟨m2, a2⟩ h2 heq
        have ha1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp h1).2
        have ha2 := Finset.mem_Icc.mp (Finset.mem_sigma.mp h2).2
        dsimp only at ha1 ha2 heq
        have hm : m1 = m2 := by
          have d1 : (m1 * p + a1) / p = m1 := by
            rw [Nat.add_div_of_dvd_right (dvd_mul_left p m1), Nat.mul_div_cancel _ hp.1.pos,
              Nat.div_eq_of_lt (by omega), add_zero]
          have d2 : (m2 * p + a2) / p = m2 := by
            rw [Nat.add_div_of_dvd_right (dvd_mul_left p m2), Nat.mul_div_cancel _ hp.1.pos,
              Nat.div_eq_of_lt (by omega), add_zero]
          rw [← d1, heq, d2]
        subst hm; have : a1 = a2 := by omega
        subst this; rfl
      · intro k hk
        obtain ⟨hI, hnd⟩ := Finset.mem_filter.mp hk
        rw [Finset.mem_Icc] at hI
        have hmod_pos : 1 ≤ k % p := by
          by_contra h0; exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
        have hmod_lt : k % p < p := Nat.mod_lt k hp.1.pos
        refine ⟨⟨k / p, k % p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_Icc.mpr ⟨hmod_pos, by dsimp only; omega⟩⟩, ?_⟩
        · have h1 : k < q * p := by
            by_contra hge
            have hkq : k = q * p := by omega
            subst hkq; exact hnd (dvd_mul_left p q)
          exact (Nat.div_lt_iff_lt_mul hp.1.pos).mpr h1
        · dsimp only; rw [mul_comm]; exact Nat.div_add_mod k p
      · rintro ⟨m, a⟩ _; rfl
    rw [hblocks]
    refine valGe_sum _ _ fun m _ => ?_
    -- Pair `a` with `p - a`: `2 * ∑_{a=1}^{p-1} (mp + a)⁻¹ = ∑ (2m+1)*p / ((mp+a)(mp+p-a)) ∈ p ℤ_(p)`!
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    have h2v : padicValRat p (2 : ℚ) = 0 := padicValRat_nat_eq_zero_of_not_dvd (by
      intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
    apply valGe_of_mul_unit h2ne h2v
    have hpair : (2 : ℚ) * ∑ a ∈ Finset.Icc 1 (p - 1), ((m * p + a : ℕ) : ℚ)⁻¹ =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          ((p : ℚ) * ((2 * m + 1 : ℕ) : ℚ)) / (((m * p + a : ℕ) : ℚ) * ((m * p + (p - a) : ℕ) : ℚ)) := by
      have hrev : (∑ a ∈ Finset.Icc 1 (p - 1), ((m * p + a : ℕ) : ℚ)⁻¹) =
          ∑ a ∈ Finset.Icc 1 (p - 1), ((m * p + (p - a) : ℕ) : ℚ)⁻¹ := by
        refine Finset.sum_bij (fun a _ => p - a) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
        · intro a1 h1 a2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
        · intro b hb; exact ⟨p - b, by rw [Finset.mem_Icc] at hb ⊢; omega, by rw [Finset.mem_Icc] at hb; omega⟩
        · intro a ha; have hI := Finset.mem_Icc.mp ha; rw [Nat.sub_sub_self (by omega)]
      rw [two_mul]
      conv_lhs => rhs; rw [hrev]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hI := Finset.mem_Icc.mp ha
      have h1 : ((m * p + a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((m * p + (p - a) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum_nat : (m * p + (p - a)) + (m * p + a) = p * (2 * m + 1) := by
        have : (p - a) + a = p := Nat.sub_add_cancel (by omega)
        linarith
      have hsum_q : ((m * p + (p - a) : ℕ) : ℚ) + ((m * p + a : ℕ) : ℚ) = (p : ℚ) * ((2 * m + 1 : ℕ) : ℚ) := by
        exact_mod_cast hsum_nat
      field_simp [h1, h2]; linarith
    rw [hpair]
    refine valGe_sum _ _ fun a ha => ?_
    have hI := Finset.mem_Icc.mp ha
    have hnd1 : ¬ p ∣ (m * p + a) := fun hd => by
      have := Nat.le_of_dvd hI.1 ((Nat.dvd_add_right (dvd_mul_left p m)).mp hd); omega
    have hnd2 : ¬ p ∣ (m * p + (p - a)) := fun hd => by
      have := Nat.le_of_dvd (by omega : 0 < p - a) ((Nat.dvd_add_right (dvd_mul_left p m)).mp hd); omega
    have hnd12 : ¬ p ∣ (m * p + a) * (m * p + (p - a)) := fun hd => (hp.1.dvd_mul.mp hd).elim hnd1 hnd2
    have hden0 : (((m * p + a : ℕ) : ℚ) * ((m * p + (p - a) : ℕ) : ℚ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hden_val : padicValRat p (((m * p + a : ℕ) : ℚ) * ((m * p + (p - a) : ℕ) : ℚ)) = 0 := by
      rw [← Nat.cast_mul]; exact padicValRat_nat_eq_zero_of_not_dvd hnd12
    have hnum_val : ValGe p 1 ((p : ℚ) * ((2 * m + 1 : ℕ) : ℚ)) :=
      (valGe_mul_prime_iff 0 _).mpr (valGe_natCast _)
    simpa using valGe_div_of_val hnum_val hden0 (le_of_eq hden_val)
  · -- Tail part: `∑_{a=1}^r ((qp + a)⁻¹ - a⁻¹) = ∑ (-q*p / (a*(qp+a))) ∈ p ℤ_(p)`!
    have htail : (∑ k ∈ (Finset.Icc (q * p + 1) (q * p + r)).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹) =
        ∑ a ∈ Finset.Icc 1 r, ((q * p + a : ℕ) : ℚ)⁻¹ := by
      symm
      refine Finset.sum_bij (fun a _ => q * p + a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hd => ?_⟩
        have := Nat.le_of_dvd ha.1 ((Nat.dvd_add_right (dvd_mul_left p q)).mp hd); omega
      · intro a1 _ a2 _ h; omega
      · intro k hk
        obtain ⟨hI, _⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_Icc] at hI
        exact ⟨k - q * p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a _; rfl
    rw [htail, harmonic_eq_sum_Icc, ← Finset.sum_sub_distrib]
    refine valGe_sum _ _ fun a ha => ?_
    have hI := Finset.mem_Icc.mp ha
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqa0 : ((q * p + a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : ((q * p + a : ℕ) : ℚ)⁻¹ - (a : ℚ)⁻¹ =
        (-((p : ℚ) * (q : ℚ))) / ((a : ℚ) * ((q * p + a : ℕ) : ℚ)) := by
      push_cast; field_simp [ha0, hqa0]; ring
    rw [heq]
    have hnd1 : ¬ p ∣ a := fun hd => by have := Nat.le_of_dvd hI.1 hd; omega
    have hnd2 : ¬ p ∣ (q * p + a) := fun hd => hnd1 ((Nat.dvd_add_right (dvd_mul_left p q)).mp hd)
    have hnd12 : ¬ p ∣ a * (q * p + a) := fun hd => (hp.1.dvd_mul.mp hd).elim hnd1 hnd2
    have hden_val : padicValRat p ((a : ℚ) * ((q * p + a : ℕ) : ℚ)) = 0 := by
      rw [← Nat.cast_mul]; exact padicValRat_nat_eq_zero_of_not_dvd hnd12
    have hnum_val : ValGe p 1 (-((p : ℚ) * (q : ℚ))) :=
      valGe_neg ((valGe_mul_prime_iff 0 _).mpr (valGe_natCast _))
    simpa using valGe_div_of_val hnum_val (mul_ne_zero ha0 hqa0) (le_of_eq hden_val)

private lemma modP_ne_zero_of_check {p e c0 : ℕ} [hp : Fact p.Prime] (hndc : ¬ p ∣ c0)
    (hchk : checkModP p e c0 = true) :
    ∀ r ∈ Finset.range p,
      ((c0 : ZMod p)⁻¹ - 1 + ∑ k ∈ Finset.Icc 1 r, (k : ZMod p)⁻¹) ≠ 0 := by
  simp only [checkModP, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hc0, hpref⟩ := hchk
  obtain ⟨hinv, hpred⟩ := checkPrefix_spec p (fun k => (k * invMod p e k) % p == 1)
    (fun k => invMod p e k) (fun _ acc => acc != 0) (p - 1) 0 ((invMod p e c0 + (p - 1)) % p) hpref
  intro r hr
  have hr_lt := Finset.mem_range.mp hr
  have hpredr := hpred r (Nat.zero_le r) (by have := hp.1.pos; omega)
  simp only [bne_iff_ne, ne_eq] at hpredr
  have hinv_prime : ∀ u inv : ℕ, ¬ p ∣ u → (u * inv) % p = 1 → (u : ZMod p)⁻¹ = (inv : ZMod p) := by
    intro u inv hnd hmul
    have hu0 : (u : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
    have h1 : (u : ZMod p) * (inv : ZMod p) = 1 := by
      have : ((u * inv : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [← ZMod.natCast_mod (u * inv) p, hmul]
      simpa using this
    exact (inv_eq_of_mul_eq_one_right h1)
  have hc0_inv : (c0 : ZMod p)⁻¹ = (invMod p e c0 : ZMod p) := hinv_prime c0 (invMod p e c0) hndc hc0
  have hsum : ((c0 : ZMod p)⁻¹ - 1 + ∑ k ∈ Finset.Icc 1 r, (k : ZMod p)⁻¹) =
      ((((invMod p e c0 + (p - 1)) % p + ∑ t ∈ Finset.Ioc 0 r, invMod p e t) % p : ℕ) : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sum,
      Nat.cast_sub hp.1.pos, ZMod.natCast_self, zero_sub, hc0_inv]
    have hI : Finset.Icc 1 r = Finset.Ioc 0 r := by ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hI]
    have hterms : (∑ k ∈ Finset.Ioc 0 r, (k : ZMod p)⁻¹) = ∑ k ∈ Finset.Ioc 0 r, (invMod p e k : ZMod p) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkI := Finset.mem_Ioc.mp hk
      have hnd : ¬ p ∣ k := fun hd => by have := Nat.le_of_dvd hkI.1 hd; omega
      have hinvk := hinv k hkI.1 (by omega)
      simp only [beq_iff_eq] at hinvk
      exact hinv_prime k (invMod p e k) hnd hinvk
    rw [hterms]; ring
  rw [hsum]
  intro h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.1.pos), ZMod.val_zero] at hval
  exact hpredr hval

private lemma mod11_q3_ne_zero :
    ∀ r ∈ Finset.range 11,
      ((6 : ZMod 11)⁻¹ - 1 + ∑ k ∈ Finset.Icc 1 r, (k : ZMod 11)⁻¹) ≠ 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact modP_ne_zero_of_check (by decide) mod11_check

private lemma mod137_q5_ne_zero :
    ∀ r ∈ Finset.range 137,
      ((60 : ZMod 137)⁻¹ - 1 + ∑ k ∈ Finset.Icc 1 r, (k : ZMod 137)⁻¹) ≠ 0 := by
  have : Fact (Nat.Prime 137) := ⟨by decide⟩
  exact modP_ne_zero_of_check (by decide) mod137_check

/-- **Lemma `p<L2`**: if `p` is prime, `2 ≤ L`, `p ≤ L`, and `ValGe p 1 (H_L - 1)`, then:
`p ≠ 2`, `4 * p ≤ L`, and if `p ≠ 5` then `6 * p ≤ L`. -/
lemma lem_p_lt_L2 {p L : ℕ} [hp : Fact p.Prime] (hL2 : 2 ≤ L) (hpL : p ≤ L)
    (h : ValGe p 1 (harmonic L - 1)) :
    3 ≤ p ∧ 4 * p ≤ L ∧ (p ≠ 5 → 6 * p ≤ L) := by
  have hp3 : 3 ≤ p := by
    by_contra hlt
    have hp2 : p = 2 := by have := hp.1.two_le; omega
    subst hp2
    have hv := padicValRat_harmonic_sub_one_two hL2
    have hlog : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) (by simpa using hL2)
    have hge := (valGe_iff_of_ne_zero (harmonic_sub_one_pos hL2).ne').mp h
    rw [hv] at hge; omega
  have hdiv : ValGe p 1 (harmonic (L / p)) := valGe_harmonic_div_of_valGe_sub_one h
  set q := L / p
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by simpa using hpL)
  -- Helper: exclude `q = 1, 2, 3, 4, 5` except `p = 5, q = 4`!
  have hq_ne1 : q ≠ 1 := by
    intro hq; rw [hq] at hdiv
    have : harmonic 1 = 1 := by simp [harmonic_eq_sum_Icc]
    rw [this] at hdiv
    have := (valGe_iff_of_ne_zero one_ne_zero).mp hdiv; simp at this
  have hq_ne2 : q ≠ 2 := by
    intro hq; rw [hq] at hdiv
    have hH2 : harmonic 2 = (3 : ℚ) / 2 := by
      rw [harmonic_eq_sum_Icc]; norm_num [Finset.sum_Icc_succ_top]
    rw [hH2] at hdiv
    have h3 : p = 3 := by
      by_contra hpne3
      have hnd3 : ¬ p ∣ 3 := fun hd => hpne3 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three).mp hd)
      have hnd2 : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
      have hv : padicValRat p ((3 : ℚ) / 2) = 0 := by
        rw [padicValRat.div (by norm_num) (by norm_num),
          show padicValRat p (3 : ℚ) = 0 by simpa using padicValRat_nat_eq_zero_of_not_dvd hnd3,
          show padicValRat p (2 : ℚ) = 0 by simpa using padicValRat_nat_eq_zero_of_not_dvd hnd2, sub_self]
      have hge := (valGe_iff_of_ne_zero (by norm_num : (3 : ℚ) / 2 ≠ 0)).mp hdiv
      rw [hv] at hge; omega
    subst h3
    have ⟨h66, _⟩ := lem_32 hL2 h
    have : 66 / 3 ≤ q := Nat.div_le_div_right (by omega)
    omega
  have hq_ne3 : q ≠ 3 := by
    intro hq; rw [hq] at hdiv
    have hH3 : harmonic 3 = (11 : ℚ) / 6 := by
      rw [harmonic_eq_sum_Icc]; norm_num [Finset.sum_Icc_succ_top]
    rw [hH3] at hdiv
    have h11 : p = 11 := by
      by_contra hpne11
      have hnd11 : ¬ p ∣ 11 := fun hd => hpne11 ((Nat.prime_dvd_prime_iff_eq hp.1 (by decide)).mp hd)
      have hnd6 : ¬ p ∣ 6 := by
        intro hd
        have : p ∣ 2 * 3 := hd
        rcases hp.1.dvd_mul.mp this with h2 | h3
        · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
        · have hp3' : p = 3 := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three).mp h3
          subst hp3'
          have ⟨h66, _⟩ := lem_32 hL2 h; omega
      have hv : padicValRat p ((11 : ℚ) / 6) = 0 := by
        rw [padicValRat.div (by norm_num) (by norm_num),
          show padicValRat p (11 : ℚ) = 0 by simpa using padicValRat_nat_eq_zero_of_not_dvd hnd11,
          show padicValRat p (6 : ℚ) = 0 by simpa using padicValRat_nat_eq_zero_of_not_dvd hnd6, sub_self]
      have hge := (valGe_iff_of_ne_zero (by norm_num : (11 : ℚ) / 6 ≠ 0)).mp hdiv
      rw [hv] at hge; omega
    subst h11
    -- `L = 3 * 11 + r` with `r < 11`: reduce `H_L - 1 = 1/6 - 1 + ∑_{k ≤ L, 11 ∤ k} k⁻¹` mod 11!
    set r := L % 11
    have hr : r < 11 := Nat.mod_lt L (by decide)
    have hL_eq : L = 3 * 11 + r := by
      have := Nat.div_add_mod L 11; dsimp only [q, r] at hq ⊢; omega
    have hsplit : harmonic L - 1 =
        (((1 : ℚ) / 6 - 1 + harmonic r)) +
        ((∑ k ∈ (Finset.Icc 1 (3 * 11 + r)).filter (fun k => ¬ 11 ∣ k), (k : ℚ)⁻¹) - harmonic r) := by
      have hs := harmonic_split_p (p := 11) (by decide) L
      rw [show L / 11 = 3 from hq, hH3, hL_eq] at hs
      rw [hL_eq, hs]; ring
    have hcong := harmonic_coprime_sum_congr_mod_p (p := 11) (by decide) 3 r hr
    have hval1 : ValGe 11 1 ((1 : ℚ) / 6 - 1 + harmonic r) := by
      have heq : (1 : ℚ) / 6 - 1 + harmonic r =
          (harmonic L - 1) - ((∑ k ∈ (Finset.Icc 1 (3 * 11 + r)).filter (fun k => ¬ 11 ∣ k), (k : ℚ)⁻¹) - harmonic r) := by
        linarith
      rw [heq]; exact valGe_sub h hcong
    have hz : redZMod 11 1 ((1 : ℚ) / 6 - 1 + harmonic r) = 0 :=
      (redZMod_eq_zero_iff (valGe_of_le (by omega) hval1)).mpr hval1
    have hred_eq : redZMod 11 1 ((1 : ℚ) / 6 - 1 + harmonic r) =
        (6 : ZMod 11)⁻¹ - 1 + ∑ k ∈ Finset.Icc 1 r, (k : ZMod 11)⁻¹ := by
      have h6int : ValGe 11 0 ((1 : ℚ) / 6) := by
        simpa using valGe_div_of_val valGe_one (by norm_num : (6 : ℚ) ≠ 0)
          (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd (p := 11) (n := 6) (by decide)))
      have hrint : ValGe 11 0 (harmonic r) := valGe_harmonic_of_lt_prime hr
      rw [sub_eq_add_neg, redZMod_add (valGe_add h6int (valGe_neg valGe_one)) hrint,
        redZMod_add h6int (valGe_neg valGe_one)]
      have r1 : redZMod 11 1 ((1 : ℚ) / 6) = (6 : ZMod 11)⁻¹ := by
        have := redZMod_eq_of_div (p := 11) (M := 1) (a := 1) (b := 6) (by decide); simpa using this
      have r2 : redZMod 11 1 (-1 : ℚ) = -1 := by
        have := redZMod_eq_of_div (p := 11) (M := 1) (a := -1) (b := 1) (by decide); simpa using this
      have r3 : redZMod 11 1 (harmonic r) = ∑ k ∈ Finset.Icc 1 r, (k : ZMod 11)⁻¹ := by
        rw [harmonic_eq_sum_Icc, redZMod_sum]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hI := Finset.mem_Icc.mp hk
          have hnd : ¬ 11 ∣ k := fun hd => by have := Nat.le_of_dvd hI.1 hd; omega
          have := redZMod_eq_of_div (p := 11) (M := 1) (a := 1) (b := k) hnd
          simpa [one_div] using this
        · intro k hk
          have hI := Finset.mem_Icc.mp hk
          have hnd : ¬ 11 ∣ k := fun hd => by have := Nat.le_of_dvd hI.1 hd; omega
          simpa using valGe_inv_of_val (Nat.cast_ne_zero.mpr (by omega))
            (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd hnd))
      rw [r1, r2, r3]; ring
    rw [hred_eq] at hz
    exact mod11_q3_ne_zero r (Finset.mem_range.mpr hr) hz
  have hq4_imp5 : q = 4 → p = 5 := by
    intro hq; rw [hq] at hdiv
    have hH4 : harmonic 4 = (25 : ℚ) / 12 := by
      rw [harmonic_eq_sum_Icc]; norm_num [Finset.sum_Icc_succ_top]
    rw [hH4] at hdiv
    by_contra hpne5
    have hnd25 : ¬ p ∣ 25 := fun hd => hpne5 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_five).mp (hp.1.dvd_of_dvd_pow (show p ∣ 5 ^ 2 from hd)))
    have hnd12 : ¬ p ∣ 12 := by
      intro hd
      have : p ∣ 2 ^ 2 * 3 := hd
      rcases hp.1.dvd_mul.mp this with h2 | h3
      · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.1.dvd_of_dvd_pow h2); omega
      · have hp3' : p = 3 := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three).mp h3
        subst hp3'
        have ⟨h66, _⟩ := lem_32 hL2 h; omega
    have hv : padicValRat p ((25 : ℚ) / 12) = 0 := by
      rw [padicValRat.div (by norm_num) (by norm_num),
        show padicValRat p (25 : ℚ) = 0 by simpa using padicValRat_nat_eq_zero_of_not_dvd hnd25,
        show padicValRat p (12 : ℚ) = 0 by simpa using padicValRat_nat_eq_zero_of_not_dvd hnd12, sub_self]
    have hge := (valGe_iff_of_ne_zero (by norm_num : (25 : ℚ) / 12 ≠ 0)).mp hdiv
    rw [hv] at hge; omega
  have hq_ne5 : q ≠ 5 := by
    intro hq; rw [hq] at hdiv
    have hH5 : harmonic 5 = (137 : ℚ) / 60 := by
      rw [harmonic_eq_sum_Icc]; norm_num [Finset.sum_Icc_succ_top]
    rw [hH5] at hdiv
    have h137 : p = 137 := by
      by_contra hpne137
      have hnd137 : ¬ p ∣ 137 := fun hd => hpne137 ((Nat.prime_dvd_prime_iff_eq hp.1 (by decide)).mp hd)
      have hnd60 : ¬ p ∣ 60 := by
        intro hd
        have : p ∣ 2 ^ 2 * (3 * 5) := hd
        rcases hp.1.dvd_mul.mp this with h2 | h35
        · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.1.dvd_of_dvd_pow h2); omega
        · rcases hp.1.dvd_mul.mp h35 with h3 | h5
          · have hp3' : p = 3 := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three).mp h3
            subst hp3'; have ⟨h66, _⟩ := lem_32 hL2 h; omega
          · have hp5' : p = 5 := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_five).mp h5
            subst hp5'; have ⟨h5c, _⟩ := lem_52 hL2 h; omega
      have hv : padicValRat p ((137 : ℚ) / 60) = 0 := by
        rw [padicValRat.div (by norm_num) (by norm_num),
          show padicValRat p (137 : ℚ) = 0 by simpa using padicValRat_nat_eq_zero_of_not_dvd hnd137,
          show padicValRat p (60 : ℚ) = 0 by simpa using padicValRat_nat_eq_zero_of_not_dvd hnd60, sub_self]
      have hge := (valGe_iff_of_ne_zero (by norm_num : (137 : ℚ) / 60 ≠ 0)).mp hdiv
      rw [hv] at hge; omega
    subst h137
    set r := L % 137
    have hr : r < 137 := Nat.mod_lt L (by decide)
    have hL_eq : L = 5 * 137 + r := by
      have := Nat.div_add_mod L 137; dsimp only [q, r] at hq ⊢; omega
    have hsplit : harmonic L - 1 =
        (((1 : ℚ) / 60 - 1 + harmonic r)) +
        ((∑ k ∈ (Finset.Icc 1 (5 * 137 + r)).filter (fun k => ¬ 137 ∣ k), (k : ℚ)⁻¹) - harmonic r) := by
      have hs := harmonic_split_p (p := 137) (by decide) L
      rw [show L / 137 = 5 from hq, hH5, hL_eq] at hs
      rw [hL_eq, hs]; ring
    have hcong := harmonic_coprime_sum_congr_mod_p (p := 137) (by decide) 5 r hr
    have hval1 : ValGe 137 1 ((1 : ℚ) / 60 - 1 + harmonic r) := by
      have heq : (1 : ℚ) / 60 - 1 + harmonic r =
          (harmonic L - 1) - ((∑ k ∈ (Finset.Icc 1 (5 * 137 + r)).filter (fun k => ¬ 137 ∣ k), (k : ℚ)⁻¹) - harmonic r) := by
        linarith
      rw [heq]; exact valGe_sub h hcong
    have hz : redZMod 137 1 ((1 : ℚ) / 60 - 1 + harmonic r) = 0 :=
      (redZMod_eq_zero_iff (valGe_of_le (by omega) hval1)).mpr hval1
    have hred_eq : redZMod 137 1 ((1 : ℚ) / 60 - 1 + harmonic r) =
        (60 : ZMod 137)⁻¹ - 1 + ∑ k ∈ Finset.Icc 1 r, (k : ZMod 137)⁻¹ := by
      have h60int : ValGe 137 0 ((1 : ℚ) / 60) := by
        simpa using valGe_div_of_val valGe_one (by norm_num : (60 : ℚ) ≠ 0)
          (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd (p := 137) (n := 60) (by decide)))
      have hrint : ValGe 137 0 (harmonic r) := valGe_harmonic_of_lt_prime hr
      rw [sub_eq_add_neg, redZMod_add (valGe_add h60int (valGe_neg valGe_one)) hrint,
        redZMod_add h60int (valGe_neg valGe_one)]
      have r1 : redZMod 137 1 ((1 : ℚ) / 60) = (60 : ZMod 137)⁻¹ := by
        have := redZMod_eq_of_div (p := 137) (M := 1) (a := 1) (b := 60) (by decide); simpa using this
      have r2 : redZMod 137 1 (-1 : ℚ) = -1 := by
        have := redZMod_eq_of_div (p := 137) (M := 1) (a := -1) (b := 1) (by decide); simpa using this
      have r3 : redZMod 137 1 (harmonic r) = ∑ k ∈ Finset.Icc 1 r, (k : ZMod 137)⁻¹ := by
        rw [harmonic_eq_sum_Icc, redZMod_sum]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hI := Finset.mem_Icc.mp hk
          have hnd : ¬ 137 ∣ k := fun hd => by have := Nat.le_of_dvd hI.1 hd; omega
          have := redZMod_eq_of_div (p := 137) (M := 1) (a := 1) (b := k) hnd
          simpa [one_div] using this
        · intro k hk
          have hI := Finset.mem_Icc.mp hk
          have hnd : ¬ 137 ∣ k := fun hd => by have := Nat.le_of_dvd hI.1 hd; omega
          simpa using valGe_inv_of_val (Nat.cast_ne_zero.mpr (by omega))
            (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd hnd))
      rw [r1, r2, r3]; ring
    rw [hred_eq] at hz
    exact mod137_q5_ne_zero r (Finset.mem_range.mpr hr) hz
  have hq4 : 4 ≤ q := by omega
  refine ⟨hp3, ?_, ?_⟩
  · calc 4 * p ≤ q * p := Nat.mul_le_mul_right p hq4
      _ ≤ L := Nat.div_mul_le_self L p
  · intro hpne5
    have hq6 : 6 ≤ q := by
      by_contra hlt
      have hq4' : q = 4 := by omega
      exact hpne5 (hq4_imp5 hq4')
    calc 6 * p ≤ q * p := Nat.mul_le_mul_right p hq6
      _ ≤ L := Nat.div_mul_le_self L p

/-! ### Section 2C: Wolstenholme Congruences (`lem_W1`, `cor_W2`, `lem_W3`, `lem_congH2`) -/

private lemma sum_sq_range_eq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, k ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ n =>
      have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have h2 : 2 * (n + 1 + 1) - 1 = 2 * n + 3 := by omega
      simp only [Nat.add_sub_cancel, h1, h2]; ring

private lemma sum_sq_zmod_prime_pow_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (s : ℕ) :
    (∑ a ∈ (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a), ((a : ZMod (p ^ s))⁻¹) ^ 2) = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : Subsingleton (ZMod (p ^ 0)) := by simp; infer_instance
    exact Subsingleton.elim _ _
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.1.ne_zero⟩
  -- Bijection `a ↦ (a⁻¹ : ZMod (p^s)).val` maps `{a < p^s | ¬ p ∣ a}` onto itself!
  have hbij : (∑ a ∈ (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a), ((a : ZMod (p ^ s))⁻¹) ^ 2) =
      ∑ a ∈ (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a), (a : ZMod (p ^ s)) ^ 2 := by
    refine Finset.sum_bij (fun a _ => ((a : ZMod (p ^ s))⁻¹).val) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨_, hnd⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      intro hdvd
      have hu := zmod_natCast_mul_inv_eq_one (p := p) (M := s) hnd
      have hpd : p ∣ p ^ s := dvd_pow_self p hs.ne'
      have hz : ((a : ZMod (p ^ s))⁻¹).val * a % p = 0 := by
        rw [Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_mul, Nat.zero_mod]
      have h1 : (((a : ZMod (p ^ s))⁻¹).val : ZMod (p ^ s)) * (a : ZMod (p ^ s)) = 1 := by
        rw [ZMod.natCast_zmod_val, mul_comm]; exact hu
      have h1' : ((((a : ZMod (p ^ s))⁻¹).val * a : ℕ) : ZMod (p ^ s)) = 1 := by simpa using h1
      have h2 : ((((a : ZMod (p ^ s))⁻¹).val * a : ℕ) : ℤ) - 1 =
          ((((a : ZMod (p ^ s))⁻¹).val * a : ℕ) : ℤ) - 1 := rfl
      have hmod : ((p ^ s : ℕ) : ℤ) ∣ ((((a : ZMod (p ^ s))⁻¹).val * a : ℕ) : ℤ) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [← Nat.cast_mul, h1', sub_self]
      have hmod_p : (p : ℤ) ∣ ((((a : ZMod (p ^ s))⁻¹).val * a : ℕ) : ℤ) - 1 :=
        dvd_trans (Int.ofNat_dvd.mpr hpd) hmod
      have hmod_p0 : (p : ℤ) ∣ ((((a : ZMod (p ^ s))⁻¹).val * a : ℕ) : ℤ) :=
        Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left hdvd a)
      have h1dvd : (p : ℤ) ∣ 1 := by
        have := dvd_sub hmod_p0 hmod_p; simpa using this
      exact hp.1.not_dvd_one (Int.ofNat_dvd.mp h1dvd)
    · intro a1 h1 a2 h2 heq
      have hlt1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      have hnd1 := (Finset.mem_filter.mp h1).2
      have hnd2 := (Finset.mem_filter.mp h2).2
      have hinv : (a1 : ZMod (p ^ s))⁻¹ = (a2 : ZMod (p ^ s))⁻¹ := ZMod.val_injective _ heq
      have ha : (a1 : ZMod (p ^ s)) = (a2 : ZMod (p ^ s)) := by
        calc (a1 : ZMod (p ^ s))
            = (a1 : ZMod (p ^ s)) * ((a2 : ZMod (p ^ s))⁻¹ * (a2 : ZMod (p ^ s))) := by
              rw [mul_comm _ (a2 : ZMod (p ^ s)), zmod_natCast_mul_inv_eq_one hnd2, mul_one]
          _ = ((a1 : ZMod (p ^ s)) * (a1 : ZMod (p ^ s))⁻¹) * (a2 : ZMod (p ^ s)) := by rw [← hinv]; ring
          _ = (a2 : ZMod (p ^ s)) := by rw [zmod_natCast_mul_inv_eq_one hnd1, one_mul]
      have := congrArg ZMod.val ha
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this
    · intro b hb
      obtain ⟨hlt, hnd⟩ := Finset.mem_filter.mp hb
      have hcop : Nat.Coprime b (p ^ s) := (hp.1.coprime_iff_not_dvd.mpr hnd).symm.pow_right s
      let u := ZMod.unitOfCoprime b hcop
      have hu_val : (u : ZMod (p ^ s)) = (b : ZMod (p ^ s)) := ZMod.coe_unitOfCoprime b hcop
      have huinv_nd : ¬ p ∣ ((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)).val := by
        intro hdvd
        have hcop' := ZMod.val_coe_unit_coprime u⁻¹
        exact hp.1.not_dvd_one (hcop' ▸ Nat.dvd_gcd hdvd (dvd_pow_self p hs.ne'))
      refine ⟨((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)).val,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), huinv_nd⟩, ?_⟩
      have hinv_eq : ((((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)).val : ZMod (p ^ s)))⁻¹ = (b : ZMod (p ^ s)) := by
        rw [ZMod.natCast_zmod_val]
        have h1 : ((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) * (b : ZMod (p ^ s)) = 1 := by
          rw [← hu_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        have h2 := zmod_natCast_mul_inv_eq_one (p := p) (M := s) huinv_nd
        rw [ZMod.natCast_zmod_val] at h2
        calc (((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)))⁻¹
            = (((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)))⁻¹ *
                (((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) * (b : ZMod (p ^ s))) := by rw [h1, mul_one]
          _ = (((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) *
                (((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)))⁻¹) * (b : ZMod (p ^ s)) := by ring
          _ = (b : ZMod (p ^ s)) := by rw [h2, one_mul]
      rw [hinv_eq, ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)]
    · intro a _; rw [ZMod.natCast_zmod_val]
  rw [hbij]
  -- Cancel `6` (coprime to `p ≥ 5`): `6 * ∑_{a < p^s, p ∤ a} a^2 = 6 * ∑_{a < p^s} a^2 - 6 * p^2 * ∑_{j < p^(s-1)} j^2 ≡ 0 (mod p^s)`!
  have hnd6 : ¬ p ∣ 6 := by
    intro hd
    rcases hp.1.dvd_mul.mp (show p ∣ 2 * 3 from hd) with h2 | h3
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
  have h6u : (6 : ZMod (p ^ s)) * (6 : ZMod (p ^ s))⁻¹ = 1 := by
    simpa using zmod_natCast_mul_inv_eq_one (p := p) (M := s) hnd6
  suffices h6 : (6 : ZMod (p ^ s)) *
      ∑ a ∈ (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a), (a : ZMod (p ^ s)) ^ 2 = 0 by
    set X := ∑ a ∈ (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a), (a : ZMod (p ^ s)) ^ 2
    calc X = ((6 : ZMod (p ^ s)) * (6 : ZMod (p ^ s))⁻¹) * X := by rw [h6u, one_mul]
      _ = (6 : ZMod (p ^ s))⁻¹ * ((6 : ZMod (p ^ s)) * X) := by ring
      _ = 0 := by rw [h6, mul_zero]
  have hsplit : (∑ a ∈ Finset.range (p ^ s), (a : ZMod (p ^ s)) ^ 2) =
      (∑ a ∈ (Finset.range (p ^ s)).filter (fun a => p ∣ a), (a : ZMod (p ^ s)) ^ 2) +
      (∑ a ∈ (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a), (a : ZMod (p ^ s)) ^ 2) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have htot : (6 : ZMod (p ^ s)) * ∑ a ∈ Finset.range (p ^ s), (a : ZMod (p ^ s)) ^ 2 = 0 := by
    have hnat : ((6 * ∑ a ∈ Finset.range (p ^ s), a ^ 2 : ℕ) : ZMod (p ^ s)) = 0 := by
      rw [sum_sq_range_eq, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    simpa [Nat.cast_sum] using hnat
  have hmult : (6 : ZMod (p ^ s)) *
      ∑ a ∈ (Finset.range (p ^ s)).filter (fun a => p ∣ a), (a : ZMod (p ^ s)) ^ 2 = 0 := by
    have hreidx : (∑ a ∈ (Finset.range (p ^ s)).filter (fun a => p ∣ a), (a : ZMod (p ^ s)) ^ 2) =
        ((p : ZMod (p ^ s)) ^ 2) * ∑ j ∈ Finset.range (p ^ (s - 1)), (j : ZMod (p ^ s)) ^ 2 := by
      rw [Finset.mul_sum]; symm
      refine Finset.sum_bij (fun j _ => p * j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨j, rfl⟩⟩
        calc p * j < p * p ^ (s - 1) := Nat.mul_lt_mul_of_pos_left hj hp.1.pos
          _ = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
      · intro j1 _ j2 _ h; exact mul_left_cancel₀ hp.1.ne_zero h
      · intro a ha
        obtain ⟨hlt, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp ha; rw [Finset.mem_range] at hlt
        refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        have hps : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
        rw [hps] at hlt; exact lt_of_mul_lt_mul_left hlt (Nat.zero_le p)
      · intro j _; push_cast; ring
    rw [hreidx]
    have hnat : ((p ^ 2 * (6 * ∑ j ∈ Finset.range (p ^ (s - 1)), j ^ 2) : ℕ) : ZMod (p ^ s)) = 0 := by
      rw [sum_sq_range_eq, ZMod.natCast_eq_zero_iff]
      have hdvd : p ^ s ∣ p ^ 2 * p ^ (s - 1) := by
        rw [← pow_add]; exact pow_dvd_pow p (by omega)
      exact dvd_trans hdvd (by
        rw [← mul_assoc, ← mul_assoc]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have : (6 : ZMod (p ^ s)) * ((p : ZMod (p ^ s)) ^ 2 * ∑ j ∈ Finset.range (p ^ (s - 1)), (j : ZMod (p ^ s)) ^ 2) =
        ((p ^ 2 * (6 * ∑ j ∈ Finset.range (p ^ (s - 1)), j ^ 2) : ℕ) : ZMod (p ^ s)) := by
      push_cast; ring
    rw [this, hnat]
  have h6s : (6 : ZMod (p ^ s)) *
      (∑ a ∈ (Finset.range (p ^ s)).filter (fun a => p ∣ a), (a : ZMod (p ^ s)) ^ 2) +
      (6 : ZMod (p ^ s)) *
      (∑ a ∈ (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a), (a : ZMod (p ^ s)) ^ 2) = 0 := by
    rw [← mul_add, ← hsplit, htot]
  rw [hmult, zero_add] at h6s; exact h6s

/-- Unified Wolstenholme block lemma: for `p ≥ 5` prime and `s ≥ 1`,
`∑_{a < p^s, p ∤ a} 1 / (m * p^s + a) ∈ p^(2*s) ℤ_(p)`. -/
lemma wolstenholme_block {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (s : ℕ) (hs : 1 ≤ s) (m : ℕ) :
    ValGe p (2 * s : ℕ)
      (∑ a ∈ (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a), ((m * p ^ s + a : ℕ) : ℚ)⁻¹) := by
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have h2v : padicValRat p (2 : ℚ) = 0 := padicValRat_nat_eq_zero_of_not_dvd (by
    intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
  apply valGe_of_mul_unit h2ne h2v
  set S := (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a)
  have hpair : (2 : ℚ) * ∑ a ∈ S, ((m * p ^ s + a : ℕ) : ℚ)⁻¹ =
      ((p : ℚ) ^ s * ((2 * m + 1 : ℕ) : ℚ)) *
        ∑ a ∈ S, (((m * p ^ s + a : ℕ) : ℚ) * ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ))⁻¹ := by
    have hrev : (∑ a ∈ S, ((m * p ^ s + a : ℕ) : ℚ)⁻¹) =
        ∑ a ∈ S, ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun a _ => p ^ s - a) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨hlt, hnd⟩ := Finset.mem_filter.mp ha; rw [Finset.mem_range] at hlt
        have ha1 : 1 ≤ a := by
          by_contra h0
          have ha0 : a = 0 := by omega
          subst ha0; exact hnd (dvd_zero p)
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hd => hnd ?_⟩
        have hps : p ∣ p ^ s := dvd_pow_self p (by omega)
        have : a = p ^ s - (p ^ s - a) := by omega
        rw [this]; exact Nat.dvd_sub hps hd
      · intro a1 h1 a2 h2 heq
        have hlt1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
        omega
      · intro b hb
        obtain ⟨hlt, hnd⟩ := Finset.mem_filter.mp hb; rw [Finset.mem_range] at hlt
        have hb1 : 1 ≤ b := by
          by_contra h0
          have hb0 : b = 0 := by omega
          subst hb0; exact hnd (dvd_zero p)
        refine ⟨p ^ s - b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hd => hnd ?_⟩, by omega⟩
        have hps : p ∣ p ^ s := dvd_pow_self p (by omega)
        have : b = p ^ s - (p ^ s - b) := by omega
        rw [this]; exact Nat.dvd_sub hps hd
      · intro a ha
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        rw [Nat.sub_sub_self (by omega)]
    rw [two_mul]
    conv_lhs => rhs; rw [hrev]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hlt, hnd⟩ := Finset.mem_filter.mp ha; rw [Finset.mem_range] at hlt
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0; exact hnd (dvd_zero p)
    have h1 : ((m * p ^ s + a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_nat : (m * p ^ s + (p ^ s - a)) + (m * p ^ s + a) = p ^ s * (2 * m + 1) := by
      have : (p ^ s - a) + a = p ^ s := Nat.sub_add_cancel (by omega)
      linarith
    have hsum_q : ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ) + ((m * p ^ s + a : ℕ) : ℚ) =
        (p : ℚ) ^ s * ((2 * m + 1 : ℕ) : ℚ) := by exact_mod_cast hsum_nat
    field_simp [h1, h2]; linarith
  rw [hpair]
  -- Show the inner sum has `ValGe p s` by reducing mod `p^s` via `redZMod`!
  have hinner_int : ∀ a ∈ S,
      ValGe p 0 ((((m * p ^ s + a : ℕ) : ℚ) * ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ))⁻¹) := by
    intro a ha
    obtain ⟨hlt, hnd⟩ := Finset.mem_filter.mp ha; rw [Finset.mem_range] at hlt
    have hps : p ∣ p ^ s := dvd_pow_self p (by omega)
    have hnd1 : ¬ p ∣ m * p ^ s + a := fun hd => hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hps m)).mp hd)
    have hnd2 : ¬ p ∣ m * p ^ s + (p ^ s - a) := fun hd => by
      have hda : p ∣ p ^ s - a := (Nat.dvd_add_right (dvd_mul_of_dvd_right hps m)).mp hd
      have : a = p ^ s - (p ^ s - a) := by omega
      exact hnd (this ▸ Nat.dvd_sub hps hda)
    have hnd12 : ¬ p ∣ (m * p ^ s + a) * (m * p ^ s + (p ^ s - a)) := fun hd => (hp.1.dvd_mul.mp hd).elim hnd1 hnd2
    have hden0 : (((m * p ^ s + a : ℕ) : ℚ) * ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ)) ≠ 0 := by
      rw [← Nat.cast_mul]; exact Nat.cast_ne_zero.mpr (fun h => hnd12 (h ▸ dvd_zero p))
    have hv0 : padicValRat p (((m * p ^ s + a : ℕ) : ℚ) * ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ)) = 0 := by
      rw [← Nat.cast_mul]; exact padicValRat_nat_eq_zero_of_not_dvd hnd12
    simpa using valGe_inv_of_val hden0 (le_of_eq hv0)
  have hinner_val : ValGe p s
      (∑ a ∈ S, (((m * p ^ s + a : ℕ) : ℚ) * ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ))⁻¹) := by
    rw [← redZMod_eq_zero_iff (valGe_sum S _ hinner_int), redZMod_sum S _ hinner_int]
    have hred_eq : (∑ a ∈ S, redZMod p s ((((m * p ^ s + a : ℕ) : ℚ) * ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ))⁻¹)) =
        - ∑ a ∈ S, ((a : ZMod (p ^ s))⁻¹) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨hlt, hnd⟩ := Finset.mem_filter.mp ha; rw [Finset.mem_range] at hlt
      have hps : p ∣ p ^ s := dvd_pow_self p (by omega)
      have hnd1 : ¬ p ∣ m * p ^ s + a := fun hd => hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hps m)).mp hd)
      have hnd2 : ¬ p ∣ m * p ^ s + (p ^ s - a) := fun hd => by
        have hda : p ∣ p ^ s - a := (Nat.dvd_add_right (dvd_mul_of_dvd_right hps m)).mp hd
        have : a = p ^ s - (p ^ s - a) := by omega
        exact hnd (this ▸ Nat.dvd_sub hps hda)
      have hnd12 : ¬ p ∣ (m * p ^ s + a) * (m * p ^ s + (p ^ s - a)) := fun hd => (hp.1.dvd_mul.mp hd).elim hnd1 hnd2
      have hdiv : ((((m * p ^ s + a : ℕ) : ℚ) * ((m * p ^ s + (p ^ s - a) : ℕ) : ℚ))⁻¹) =
          ((1 : ℤ) : ℚ) / (((m * p ^ s + a) * (m * p ^ s + (p ^ s - a)) : ℕ) : ℚ) := by push_cast; rw [one_div]
      rw [hdiv, redZMod_eq_of_div hnd12]
      have hmod_den : (((m * p ^ s + a) * (m * p ^ s + (p ^ s - a)) : ℕ) : ZMod (p ^ s)) = -((a : ZMod (p ^ s)) ^ 2) := by
        have h1 : ((m * p ^ s + a : ℕ) : ZMod (p ^ s)) = (a : ZMod (p ^ s)) := by
          push_cast; rw [← Nat.cast_pow, ZMod.natCast_self]; ring
        have h2 : ((m * p ^ s + (p ^ s - a) : ℕ) : ZMod (p ^ s)) = -(a : ZMod (p ^ s)) := by
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
            Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        rw [Nat.cast_mul, h1, h2]; ring
      have hua := zmod_natCast_mul_inv_eq_one (p := p) (M := s) hnd
      have hu12 := zmod_natCast_mul_inv_eq_one (p := p) (M := s) hnd12
      rw [Int.cast_one, one_mul]
      calc (((m * p ^ s + a) * (m * p ^ s + (p ^ s - a)) : ℕ) : ZMod (p ^ s))⁻¹
          = (((m * p ^ s + a) * (m * p ^ s + (p ^ s - a)) : ℕ) : ZMod (p ^ s))⁻¹ *
              ((a : ZMod (p ^ s)) * (a : ZMod (p ^ s))⁻¹) * ((a : ZMod (p ^ s)) * (a : ZMod (p ^ s))⁻¹) := by
            rw [hua, mul_one, mul_one]
        _ = -((((m * p ^ s + a) * (m * p ^ s + (p ^ s - a)) : ℕ) : ZMod (p ^ s)) *
              (((m * p ^ s + a) * (m * p ^ s + (p ^ s - a)) : ℕ) : ZMod (p ^ s))⁻¹) *
              ((a : ZMod (p ^ s))⁻¹) ^ 2 := by rw [hmod_den]; ring
        _ = -((a : ZMod (p ^ s))⁻¹) ^ 2 := by rw [hu12]; ring
    rw [hred_eq, sum_sq_zmod_prime_pow_eq_zero hp5 s, neg_zero]
  have hpref : ValGe p s ((p : ℚ) ^ s * ((2 * m + 1 : ℕ) : ℚ)) := by
    have h1 : ValGe p s ((p : ℚ) ^ s) := by simpa [zpow_natCast] using valGe_zpow_prime (p := p) (s : ℤ)
    have hm := valGe_mul h1 (valGe_natCast (p := p) (2 * m + 1))
    simpa using hm
  have hm := valGe_mul hpref hinner_val
  have hexp : (s : ℤ) + (s : ℤ) = ((2 * s : ℕ) : ℤ) := by push_cast; ring
  rwa [hexp] at hm

/-- **Wolstenholme's Theorem (`W1` at `m = 0`)**: for `p ≥ 5` prime, `H_{p - 1} ∈ p^2 ℤ_(p)`. -/
lemma valGe_harmonic_pred_prime {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ValGe p 2 (harmonic (p - 1)) := by
  have h := wolstenholme_block hp5 1 (le_refl 1) 0
  have heq : (∑ a ∈ (Finset.range (p ^ 1)).filter (fun a => ¬ p ∣ a), ((0 * p ^ 1 + a : ℕ) : ℚ)⁻¹) =
      harmonic (p - 1) := by
    rw [harmonic_eq_sum_Icc]
    refine Finset.sum_congr ?_ (fun a _ => by simp)
    ext a; simp only [pow_one, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hlt, hnd⟩
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0; exact hnd (dvd_zero p)
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, fun hd => by have := Nat.le_of_dvd h1 hd; omega⟩
  rw [heq] at h; simpa using h

/-- **Corollary `W2` & Lemma `W3` unified**: for `p ≥ 5` prime, `s ≥ 1`, and `M : ℕ`,
`p * H_{M * p^s} - H_{M * p^(s-1)} ∈ p^(2*s + 1) ℤ_(p)`!
(`s = 1` gives `p * H_{M * p} - H_M ∈ p^3 ℤ_(p)`; `s = 2` gives `p * H_{M * p^2} - H_{M * p} ∈ p^5 ℤ_(p)`!) -/
lemma wolstenholme_harmonic_mul_pow {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (s : ℕ) (hs : 1 ≤ s) (M : ℕ) :
    ValGe p (2 * s + 1 : ℕ) ((p : ℚ) * harmonic (M * p ^ s) - harmonic (M * p ^ (s - 1))) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  have hdiv : (M * p ^ s) / p = M * p ^ (s - 1) := by
    rw [show p ^ s = p ^ (s - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hs], ← mul_assoc,
      Nat.mul_div_cancel _ hp.1.pos]
  have heq : (p : ℚ) * harmonic (M * p ^ s) - harmonic (M * p ^ (s - 1)) =
      (p : ℚ) * ∑ k ∈ (Finset.Icc 1 (M * p ^ s)).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹ := by
    rw [harmonic_split_p hp.1.pos (M * p ^ s), hdiv]; field_simp [hp0]; ring
  rw [heq]
  have hcast : ((2 * s + 1 : ℕ) : ℤ) = ((2 * s : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [hcast, valGe_mul_prime_iff]
  have hblocks : (∑ k ∈ (Finset.Icc 1 (M * p ^ s)).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹) =
      ∑ m ∈ Finset.range M,
        ∑ a ∈ (Finset.range (p ^ s)).filter (fun a => ¬ p ∣ a), ((m * p ^ s + a : ℕ) : ℚ)⁻¹ := by
    rw [Finset.sum_sigma']
    symm
    have hps : 0 < p ^ s := pow_pos hp.1.pos s
    have hpd : p ∣ p ^ s := dvd_pow_self p (by omega)
    refine Finset.sum_bij (fun x _ => x.1 * p ^ s + x.2) ?_ ?_ ?_ ?_
    · rintro ⟨m, a⟩ hx
      obtain ⟨hm, ha⟩ := Finset.mem_sigma.mp hx
      dsimp only at hm ha ⊢; rw [Finset.mem_range] at hm
      obtain ⟨ha_lt, hnd⟩ := Finset.mem_filter.mp ha; rw [Finset.mem_range] at ha_lt
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0; exact hnd (dvd_zero p)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt ?_⟩, ?_⟩
      · calc m * p ^ s + a < m * p ^ s + p ^ s := by omega
          _ = (m + 1) * p ^ s := by ring
          _ ≤ M * p ^ s := Nat.mul_le_mul_right _ (by omega)
      · intro hd; exact hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpd m)).mp hd)
    · rintro ⟨m1, a1⟩ h1 ⟨m2, a2⟩ h2 heq
      have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1
      have ha2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).1
      dsimp only at ha1 ha2 heq
      have hm : m1 = m2 := by
        have d1 : (m1 * p ^ s + a1) / p ^ s = m1 := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hps, Nat.div_eq_of_lt ha1, add_zero]
        have d2 : (m2 * p ^ s + a2) / p ^ s = m2 := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hps, Nat.div_eq_of_lt ha2, add_zero]
        rw [← d1, heq, d2]
      subst hm; have : a1 = a2 := by omega
      subst this; rfl
    · intro k hk
      obtain ⟨hI, hnd⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_Icc] at hI
      have hlt : k < M * p ^ s := by
        by_contra hge
        have hkM : k = M * p ^ s := by omega
        subst hkM; exact hnd (dvd_mul_of_dvd_right hpd M)
      refine ⟨⟨k / p ^ s, k % p ^ s⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hps).mpr hlt),
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hps), fun hd => hnd ?_⟩⟩, ?_⟩
      · have h1 := Nat.div_add_mod k (p ^ s)
        rw [← h1]; exact dvd_add (dvd_mul_of_dvd_left hpd _) hd
      · dsimp only; rw [mul_comm]; exact Nat.div_add_mod k (p ^ s)
    · rintro ⟨m, a⟩ _; rfl
  rw [hblocks]
  exact valGe_sum _ _ fun m _ => wolstenholme_block hp5 s hs m

/-- **Corollary `W2` for `p = 3`**: `3 * H_{3 * M} - H_M ∈ 3^2 ℤ_3`. -/
lemma cor_W2_three (M : ℕ) :
    ValGe 3 2 ((3 : ℚ) * harmonic (M * 3) - harmonic M) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcong := harmonic_coprime_sum_congr_mod_p (p := 3) (le_refl 3) M 0 (by decide)
  have heq : (3 : ℚ) * harmonic (M * 3) - harmonic M =
      (3 : ℚ) * ((∑ k ∈ (Finset.Icc 1 (M * 3 + 0)).filter (fun k => ¬ 3 ∣ k), (k : ℚ)⁻¹) - harmonic 0) := by
    have hs := harmonic_split_p (p := 3) (by decide) (M * 3)
    rw [Nat.mul_div_cancel _ (by decide : 0 < 3)] at hs
    rw [hs]; simp only [add_zero, harmonic_zero, sub_zero]; ring
  rw [heq]; exact (valGe_mul_prime_iff 1 _).mpr hcong

/-- **Lemma `congH2` (exact identity mod `p^4`)**: for `p ≥ 5` prime and `N ≥ 1`,
`p * (H_{p N} - H_p) - (H_N - 1) - p * (N^2 - 1) * H_{p - 1} ∈ p^4 ℤ_(p)`. -/
lemma lem_congH2_exact {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (N : ℕ) :
    ValGe p 4 ((p : ℚ) * harmonic (N * p) - harmonic N - (p : ℚ) * ((N : ℚ) ^ 2) * harmonic (p - 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  -- Define `S_d = ∑_{a=1}^{p-1} (a : ℚ)⁻¹ ^ d` for `d = 1, 2, 3`.
  set I := Finset.Icc 1 (p - 1)
  set S2 : ℚ := ∑ a ∈ I, ((a : ℚ)⁻¹) ^ 2
  set S3 : ℚ := ∑ a ∈ I, ((a : ℚ)⁻¹) ^ 3
  -- Helper: `a ∈ I` implies `¬ p ∣ a` and `ValGe p 0 (a : ℚ)⁻¹`.
  have ha_nd : ∀ a ∈ I, ¬ p ∣ a := fun a ha hd => by
    have hI := Finset.mem_Icc.mp ha; have := Nat.le_of_dvd hI.1 hd; omega
  have ha_inv : ∀ a ∈ I, ValGe p 0 ((a : ℚ)⁻¹) := fun a ha => by
    have hI := Finset.mem_Icc.mp ha
    simpa using valGe_inv_of_val (Nat.cast_ne_zero.mpr (by omega))
      (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd (ha_nd a ha)))
  -- Fact 1: `S3 ∈ p ℤ_(p)` (pairing `a` with `p - a`!).
  have hS3 : ValGe p 1 S3 := by
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    have h2v : padicValRat p (2 : ℚ) = 0 := padicValRat_nat_eq_zero_of_not_dvd (by
      intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
    apply valGe_of_mul_unit h2ne h2v
    have hrev : S3 = ∑ a ∈ I, (((p - a : ℕ) : ℚ)⁻¹) ^ 3 := by
      refine Finset.sum_bij (fun a _ => p - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a1 h1 a2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
      · intro b hb; exact ⟨p - b, by rw [Finset.mem_Icc] at hb ⊢; omega, by rw [Finset.mem_Icc] at hb; omega⟩
      · intro a ha; have hI := Finset.mem_Icc.mp ha; rw [Nat.sub_sub_self (by omega)]
    have hpair : (2 : ℚ) * S3 = ∑ a ∈ I, (((a : ℚ)⁻¹) ^ 3 + (((p - a : ℕ) : ℚ)⁻¹) ^ 3) := by
      rw [two_mul]; conv_lhs => rhs; rw [hrev]
      rw [← Finset.sum_add_distrib]
    rw [hpair]
    refine valGe_sum I _ fun a ha => ?_
    have hI := Finset.mem_Icc.mp ha
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpa0 : ((p - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpa_eq : ((p - a : ℕ) : ℚ) = (p : ℚ) - (a : ℚ) := Nat.cast_sub (by omega)
    have hid : ((a : ℚ)⁻¹) ^ 3 + (((p - a : ℕ) : ℚ)⁻¹) ^ 3 =
        (p : ℚ) * ((p : ℚ) ^ 2 - 3 * (p : ℚ) * (a : ℚ) + 3 * (a : ℚ) ^ 2) *
          (((a : ℚ)⁻¹) ^ 3 * (((p - a : ℕ) : ℚ)⁻¹) ^ 3) := by
      rw [hpa_eq] at hpa0 ⊢; field_simp [ha0, hpa0]; ring
    rw [hid]
    have hpa_inv : ValGe p 0 (((p - a : ℕ) : ℚ)⁻¹) := ha_inv (p - a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hinv3 : ValGe p 0 (((a : ℚ)⁻¹) ^ 3 * (((p - a : ℕ) : ℚ)⁻¹) ^ 3) := by
      have h1 : ValGe p 0 (((a : ℚ)⁻¹) ^ 3) := by
        rw [show ((a : ℚ)⁻¹) ^ 3 = (a : ℚ)⁻¹ * ((a : ℚ)⁻¹ * (a : ℚ)⁻¹) by ring]
        simpa using valGe_mul (ha_inv a ha) (valGe_mul (ha_inv a ha) (ha_inv a ha))
      have h2 : ValGe p 0 ((((p - a : ℕ) : ℚ)⁻¹) ^ 3) := by
        rw [show (((p - a : ℕ) : ℚ)⁻¹) ^ 3 = ((p - a : ℕ) : ℚ)⁻¹ * (((p - a : ℕ) : ℚ)⁻¹ * ((p - a : ℕ) : ℚ)⁻¹) by ring]
        simpa using valGe_mul hpa_inv (valGe_mul hpa_inv hpa_inv)
      simpa using valGe_mul h1 h2
    have hpoly : ValGe p 0 ((p : ℚ) ^ 2 - 3 * (p : ℚ) * (a : ℚ) + 3 * (a : ℚ) ^ 2) := by
      have : (p : ℚ) ^ 2 - 3 * (p : ℚ) * (a : ℚ) + 3 * (a : ℚ) ^ 2 =
          (((p : ℤ) ^ 2 - 3 * (p : ℤ) * (a : ℤ) + 3 * (a : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; ring
      rw [this]; exact valGe_intCast _
    have h1 := valGe_mul ((valGe_mul_prime_iff 0 _).mpr hpoly) hinv3
    simpa using h1
  -- Fact 2: `2 * H_{p - 1} + p * S2 ∈ p^3 ℤ_(p)`!
  have h2H_pS2 : ValGe p 3 (2 * harmonic (p - 1) + (p : ℚ) * S2) := by
    have hrev : harmonic (p - 1) = ∑ a ∈ I, ((p - a : ℕ) : ℚ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      refine Finset.sum_bij (fun a _ => p - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a1 h1 a2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
      · intro b hb; exact ⟨p - b, by rw [Finset.mem_Icc] at hb ⊢; omega, by rw [Finset.mem_Icc] at hb; omega⟩
      · intro a ha; have hI := Finset.mem_Icc.mp ha; rw [Nat.sub_sub_self (by omega)]
    have h2H : 2 * harmonic (p - 1) = ∑ a ∈ I, ((a : ℚ)⁻¹ + ((p - a : ℕ) : ℚ)⁻¹) := by
      rw [two_mul]
      conv_lhs => lhs; rw [harmonic_eq_sum_Icc]
      conv_lhs => rhs; rw [hrev]
      rw [Finset.sum_add_distrib]
    have heq : 2 * harmonic (p - 1) + (p : ℚ) * S2 =
        (p : ℚ) ^ 2 * (-S3 + (p : ℚ) * ∑ a ∈ I, ((a : ℚ)⁻¹) ^ 3 * ((p - a : ℕ) : ℚ)⁻¹) := by
      rw [h2H, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hrhs : (p : ℚ) ^ 2 * (-S3 + (p : ℚ) * ∑ a ∈ I, ((a : ℚ)⁻¹) ^ 3 * ((p - a : ℕ) : ℚ)⁻¹) =
          ∑ a ∈ I, (p : ℚ) ^ 2 * (-((a : ℚ)⁻¹) ^ 3 + (p : ℚ) * (((a : ℚ)⁻¹) ^ 3 * ((p - a : ℕ) : ℚ)⁻¹)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      rw [hrhs]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hI := Finset.mem_Icc.mp ha
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpa0 : ((p - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpa_eq : ((p - a : ℕ) : ℚ) = (p : ℚ) - (a : ℚ) := Nat.cast_sub (by omega)
      rw [hpa_eq] at hpa0 ⊢; field_simp [ha0, hpa0]; ring
    rw [heq]
    have hp2 : ValGe p 2 ((p : ℚ) ^ 2) := by simpa [zpow_natCast] using valGe_zpow_prime (p := p) 2
    have hsum0 : ValGe p 0 (∑ a ∈ I, ((a : ℚ)⁻¹) ^ 3 * ((p - a : ℕ) : ℚ)⁻¹) := by
      refine valGe_sum I _ fun a ha => ?_
      have hI := Finset.mem_Icc.mp ha
      have h1 : ValGe p 0 (((a : ℚ)⁻¹) ^ 3) := by
        rw [show ((a : ℚ)⁻¹) ^ 3 = (a : ℚ)⁻¹ * ((a : ℚ)⁻¹ * (a : ℚ)⁻¹) by ring]
        simpa using valGe_mul (ha_inv a ha) (valGe_mul (ha_inv a ha) (ha_inv a ha))
      have h2 := ha_inv (p - a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simpa using valGe_mul h1 h2
    have hbr : ValGe p 1 (-S3 + (p : ℚ) * ∑ a ∈ I, ((a : ℚ)⁻¹) ^ 3 * ((p - a : ℕ) : ℚ)⁻¹) :=
      valGe_add (valGe_neg hS3) ((valGe_mul_prime_iff 0 _).mpr hsum0)
    simpa using valGe_mul hp2 hbr
  -- Now rewrite `p * H_{N * p} - H_N = p * ∑_{m=0}^{N-1} ∑_{a=1}^{p-1} (m*p + a)⁻¹`!
  have hsplit : (p : ℚ) * harmonic (N * p) - harmonic N =
      (p : ℚ) * ∑ m ∈ Finset.range N, ∑ a ∈ I, ((m * p + a : ℕ) : ℚ)⁻¹ := by
    have hs := harmonic_split_p hp.1.pos (N * p)
    rw [Nat.mul_div_cancel _ hp.1.pos] at hs
    have h1 : (p : ℚ) * harmonic (N * p) - harmonic N =
        (p : ℚ) * ∑ k ∈ (Finset.Icc 1 (N * p)).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹ := by
      rw [hs]; field_simp [hp0]; ring
    rw [h1]; congr 1
    rw [Finset.sum_sigma']; symm
    refine Finset.sum_bij (fun x _ => x.1 * p + x.2) ?_ ?_ ?_ ?_
    · rintro ⟨m, a⟩ hx
      obtain ⟨hm, ha⟩ := Finset.mem_sigma.mp hx
      dsimp only at hm ha ⊢; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt ?_⟩, fun hd => ?_⟩
      · calc m * p + a < m * p + p := by omega
          _ = (m + 1) * p := by ring
          _ ≤ N * p := Nat.mul_le_mul_right p (by omega)
      · have := Nat.le_of_dvd ha.1 ((Nat.dvd_add_right (dvd_mul_left p m)).mp hd); omega
    · rintro ⟨m1, a1⟩ h1 ⟨m2, a2⟩ h2 heq
      have ha1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp h1).2
      have ha2 := Finset.mem_Icc.mp (Finset.mem_sigma.mp h2).2
      dsimp only at ha1 ha2 heq
      have hm : m1 = m2 := by
        have d1 : (m1 * p + a1) / p = m1 := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_left p m1), Nat.mul_div_cancel _ hp.1.pos,
            Nat.div_eq_of_lt (by omega), add_zero]
        have d2 : (m2 * p + a2) / p = m2 := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_left p m2), Nat.mul_div_cancel _ hp.1.pos,
            Nat.div_eq_of_lt (by omega), add_zero]
        rw [← d1, heq, d2]
      subst hm; have : a1 = a2 := by omega
      subst this; rfl
    · intro k hk
      obtain ⟨hI, hnd⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_Icc] at hI
      have hlt : k < N * p := by
        by_contra hge
        have hkN : k = N * p := by omega
        subst hkN; exact hnd (dvd_mul_left p N)
      have hmod_pos : 1 ≤ k % p := by
        by_contra h0; exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
      have hmod_lt : k % p < p := Nat.mod_lt k hp.1.pos
      refine ⟨⟨k / p, k % p⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.1.pos).mpr hlt),
         Finset.mem_Icc.mpr ⟨hmod_pos, by dsimp only; omega⟩⟩, ?_⟩
      dsimp only; rw [mul_comm]; exact Nat.div_add_mod k p
    · rintro ⟨m, a⟩ _; rfl
  rw [hsplit]
  have hfactor : (p : ℚ) * (∑ m ∈ Finset.range N, ∑ a ∈ I, ((m * p + a : ℕ) : ℚ)⁻¹) -
      (p : ℚ) * (N : ℚ) ^ 2 * harmonic (p - 1) =
      (p : ℚ) * ((∑ m ∈ Finset.range N, ∑ a ∈ I, ((m * p + a : ℕ) : ℚ)⁻¹) - (N : ℚ) ^ 2 * harmonic (p - 1)) := by ring
  rw [hfactor]
  apply (valGe_mul_prime_iff 3 _).mpr
  -- Expand `(m*p + a)⁻¹ = a⁻¹ - m*p*a⁻² + m^2*p^2*a⁻³ - m^3*p^3 / (a^3 * (m*p + a))`!
  have hexpand : ∀ (m : ℕ), ∀ a ∈ I,
      ((m * p + a : ℕ) : ℚ)⁻¹ =
        (a : ℚ)⁻¹ - (m : ℚ) * (p : ℚ) * ((a : ℚ)⁻¹) ^ 2 +
        (m : ℚ) ^ 2 * (p : ℚ) ^ 2 * ((a : ℚ)⁻¹) ^ 3 -
        (m : ℚ) ^ 3 * (p : ℚ) ^ 3 * (((a : ℚ)⁻¹) ^ 3 * ((m * p + a : ℕ) : ℚ)⁻¹) := by
    intro m a ha
    have hI := Finset.mem_Icc.mp ha
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hma0 : ((m * p + a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hma0 ⊢; field_simp [ha0, hma0]; ring
  have hsum_m : ∀ K : ℕ, (∑ m ∈ Finset.range K, (m : ℚ)) = (K : ℚ) * ((K : ℚ) - 1) / 2 := by
    intro K
    induction K with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hrew : (∑ m ∈ Finset.range N, ∑ a ∈ I, ((m * p + a : ℕ) : ℚ)⁻¹) - (N : ℚ) ^ 2 * harmonic (p - 1) =
      (-((N : ℚ) * ((N : ℚ) - 1) / 2) * (2 * harmonic (p - 1) + (p : ℚ) * S2)) +
      ((∑ m ∈ Finset.range N, (m : ℚ) ^ 2) * (p : ℚ) ^ 2 * S3) -
      ((p : ℚ) ^ 3 * ∑ m ∈ Finset.range N, ∑ a ∈ I,
        (m : ℚ) ^ 3 * (((a : ℚ)⁻¹) ^ 3 * ((m * p + a : ℕ) : ℚ)⁻¹)) := by
    have hinner : ∀ m ∈ Finset.range N,
        (∑ a ∈ I, ((m * p + a : ℕ) : ℚ)⁻¹) =
          harmonic (p - 1) - (m : ℚ) * (p : ℚ) * S2 + (m : ℚ) ^ 2 * (p : ℚ) ^ 2 * S3 -
          (p : ℚ) ^ 3 * ∑ a ∈ I, (m : ℚ) ^ 3 * (((a : ℚ)⁻¹) ^ 3 * ((m * p + a : ℕ) : ℚ)⁻¹) := by
      intro m _
      rw [Finset.sum_congr rfl (hexpand m), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← harmonic_eq_sum_Icc, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_m N]
    ring
  rw [hrew]
  -- All 3 terms have `ValGe p 3`!
  have hT1 : ValGe p 3 (-((N : ℚ) * ((N : ℚ) - 1) / 2) * (2 * harmonic (p - 1) + (p : ℚ) * S2)) := by
    have hhalf_int : ValGe p 0 (-((N : ℚ) * ((N : ℚ) - 1) / 2)) := by
      have h2v : padicValRat p (2 : ℚ) = 0 := padicValRat_nat_eq_zero_of_not_dvd (by
        intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
      have hnum : ValGe p 0 ((N : ℚ) * ((N : ℚ) - 1)) := by
        simpa using valGe_mul (valGe_natCast N) (valGe_sub (valGe_natCast N) valGe_one)
      exact valGe_neg (by simpa using valGe_div_of_val hnum (by norm_num) (le_of_eq h2v))
    simpa using valGe_mul hhalf_int h2H_pS2
  have hT2 : ValGe p 3 ((∑ m ∈ Finset.range N, (m : ℚ) ^ 2) * (p : ℚ) ^ 2 * S3) := by
    have hsum_int : ValGe p 0 (∑ m ∈ Finset.range N, (m : ℚ) ^ 2) :=
      valGe_sum _ _ fun m _ => by simpa [sq] using valGe_mul (valGe_natCast m) (valGe_natCast m)
    have hp2 : ValGe p 2 ((p : ℚ) ^ 2) := by simpa [zpow_natCast] using valGe_zpow_prime (p := p) 2
    have h1 := valGe_mul hsum_int hp2
    have h2 := valGe_mul h1 hS3
    simpa using h2
  have hT3 : ValGe p 3 ((p : ℚ) ^ 3 * ∑ m ∈ Finset.range N, ∑ a ∈ I,
      (m : ℚ) ^ 3 * (((a : ℚ)⁻¹) ^ 3 * ((m * p + a : ℕ) : ℚ)⁻¹)) := by
    have hp3 : ValGe p 3 ((p : ℚ) ^ 3) := by simpa [zpow_natCast] using valGe_zpow_prime (p := p) 3
    have hsum0 : ValGe p 0 (∑ m ∈ Finset.range N, ∑ a ∈ I,
        (m : ℚ) ^ 3 * (((a : ℚ)⁻¹) ^ 3 * ((m * p + a : ℕ) : ℚ)⁻¹)) := by
      refine valGe_sum _ _ fun m _ => valGe_sum I _ fun a ha => ?_
      have hI := Finset.mem_Icc.mp ha
      have hnd_ma : ¬ p ∣ (m * p + a) := fun hd => ha_nd a ha ((Nat.dvd_add_right (dvd_mul_left p m)).mp hd)
      have hma_inv : ValGe p 0 (((m * p + a : ℕ) : ℚ)⁻¹) := by
        simpa using valGe_inv_of_val (Nat.cast_ne_zero.mpr (by omega))
          (le_of_eq (padicValRat_nat_eq_zero_of_not_dvd hnd_ma))
      have hm3 : ValGe p 0 ((m : ℚ) ^ 3) := by
        have : (m : ℚ) ^ 3 = ((m ^ 3 : ℕ) : ℚ) := by push_cast; rfl
        rw [this]; exact valGe_natCast _
      have ha3 : ValGe p 0 (((a : ℚ)⁻¹) ^ 3) := by
        rw [show ((a : ℚ)⁻¹) ^ 3 = (a : ℚ)⁻¹ * ((a : ℚ)⁻¹ * (a : ℚ)⁻¹) by ring]
        simpa using valGe_mul (ha_inv a ha) (valGe_mul (ha_inv a ha) (ha_inv a ha))
      simpa using valGe_mul hm3 (valGe_mul ha3 hma_inv)
    simpa using valGe_mul hp3 hsum0
  exact valGe_sub (valGe_add hT1 hT2) hT3

/-- **Lemma `congH2` (consequence)**: for `p ≥ 5` prime and `N ≥ 1`, if
`3 ≤ padicValRat p (harmonic (p - 1)) ∨ N % p = 1 ∨ (N + 1) % p = 0`,
then `p * (H_{p N} - H_p) - (H_N - 1) ∈ p^4 ℤ_(p)`. -/
lemma lem_congH2 {p N : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hcond : 3 ≤ padicValRat p (harmonic (p - 1)) ∨ N % p = 1 ∨ (N + 1) % p = 0) :
    ValGe p 4 ((p : ℚ) * (harmonic (N * p) - harmonic p) - (harmonic N - 1)) := by
  have hN := lem_congH2_exact hp5 N
  have h1 := lem_congH2_exact hp5 1
  have hH1 : harmonic 1 = 1 := by simp [harmonic_eq_sum_Icc]
  rw [one_mul, hH1, Nat.cast_one, one_pow, mul_one] at h1
  have hdiff := valGe_sub hN h1
  have heq : (p : ℚ) * (harmonic (N * p) - harmonic p) - (harmonic N - 1) =
      ((p : ℚ) * harmonic (N * p) - harmonic N - (p : ℚ) * (N : ℚ) ^ 2 * harmonic (p - 1)) -
      ((p : ℚ) * harmonic p - 1 - (p : ℚ) * harmonic (p - 1)) +
      (p : ℚ) * ((N : ℚ) ^ 2 - 1) * harmonic (p - 1) := by ring
  rw [heq]
  apply valGe_add hdiff
  have hrem : ValGe p 4 ((p : ℚ) * ((N : ℚ) ^ 2 - 1) * harmonic (p - 1)) := by
    rcases hcond with hwol | hmod
    · have hp1 : ValGe p 1 (p : ℚ) := by right; rw [padicValRat.self hp.1.one_lt]
      have hN2 : ValGe p 0 ((N : ℚ) ^ 2 - 1) :=
        valGe_sub (by simpa [sq] using valGe_mul (valGe_natCast N) (valGe_natCast N)) valGe_one
      have hH3 : ValGe p 3 (harmonic (p - 1)) := Or.inr hwol
      simpa using valGe_mul (valGe_mul hp1 hN2) hH3
    · have hp1 : ValGe p 1 (p : ℚ) := by right; rw [padicValRat.self hp.1.one_lt]
      have hH2 : ValGe p 2 (harmonic (p - 1)) := valGe_harmonic_pred_prime hp5
      have hdvd : (p : ℤ) ∣ (N : ℤ) ^ 2 - 1 := by
        have hfac : (N : ℤ) ^ 2 - 1 = ((N : ℤ) - 1) * ((N : ℤ) + 1) := by ring
        rw [hfac]
        rcases hmod with h1 | h2
        · apply dvd_mul_of_dvd_left
          have hdm := Nat.div_add_mod N p
          rw [h1] at hdm
          have hdm_z : (p : ℤ) * (N / p : ℤ) + 1 = (N : ℤ) := by exact_mod_cast hdm
          exact ⟨(N / p : ℤ), by omega⟩
        · apply dvd_mul_of_dvd_right
          exact_mod_cast Nat.dvd_of_mod_eq_zero h2
      have hN2 : ValGe p 1 ((N : ℚ) ^ 2 - 1) := by
        have := valGe_int_dvd (p := p) (k := 1) (by simpa using hdvd)
        simpa using this
      have hm := valGe_mul (valGe_mul hp1 hN2) hH2
      simpa using hm
  exact hrem

/-! ### Section 2D: Construction of the Exact Exponent `u = N! * omegaFactor N` -/

/-- Exact match to `OMA.S_oeis_a131658.omega`. -/
def omegaKR (p n : ℕ) : ℤ :=
  if 3 ≤ padicValRat p (harmonic (p - 1)) ∨ n % p = 1 ∨ (n + 1) % p = 0 then 1 else 0

/-- Exact match to `OMA.S_oeis_a131658.omegaFactor`. -/
def omegaFactorKR (n : ℕ) : ℚ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
    (p : ℚ) ^ min (2 + omegaKR p n) (padicValRat p (harmonic n - 1))

lemma omegaKR_nonneg (p n : ℕ) : 0 ≤ omegaKR p n := by
  unfold omegaKR; split_ifs <;> omega

lemma omegaKR_le_one (p n : ℕ) : omegaKR p n ≤ 1 := by
  unfold omegaKR; split_ifs <;> omega

/-- For `n ≥ 2`, there exists `u > 0` with `(u : ℚ) = n! * omegaFactorKR n` and exact `p`-adic valuations! -/
lemma exists_u_omegaFactor {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : ℕ, 0 < u ∧ (u : ℚ) = (n.factorial : ℚ) * omegaFactorKR n ∧
      (∀ p : ℕ, p.Prime → n < p → padicValNat p u = 0) ∧
      (∀ p : ℕ, p.Prime → p ≤ n →
        (padicValNat p u : ℤ) = (padicValNat p n.factorial : ℤ) +
          min (2 + omegaKR p n) (padicValRat p (harmonic n - 1))) := by
  set P := (Finset.range (n + 1)).filter Nat.Prime
  let τ : ℕ → ℤ := fun p =>
    (padicValNat p n.factorial : ℤ) + min (2 + omegaKR p n) (padicValRat p (harmonic n - 1))
  have hτ_nonneg : ∀ p ∈ P, 0 ≤ τ p := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have : Fact p.Prime := ⟨hp_prime⟩
    have h1 := padicValRat_factorial_add_harmonic_sub_one_nonneg (p := p) hn
    have h2 : 0 ≤ 2 + omegaKR p n := by have := omegaKR_nonneg p n; omega
    dsimp only [τ]; omega
  let u : ℕ := ∏ p ∈ P, p ^ (τ p).toNat
  have hu_pos : 0 < u := by
    refine Finset.prod_pos fun p hp => ?_
    exact pow_pos (Finset.mem_filter.mp hp).2.pos _
  -- Factor `n!` into prime powers over `P`!
  have hfac_prod : (n.factorial : ℚ) = ∏ p ∈ P, (p : ℚ) ^ (padicValNat p n.factorial : ℤ) := by
    have hnat : n.factorial = ∏ p ∈ P, p ^ padicValNat p n.factorial := by
      have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne]
      rw [Finsupp.prod]
      have hcongr : (∏ p ∈ n.factorial.factorization.support, p ^ n.factorial.factorization p) =
          ∏ p ∈ n.factorial.factorization.support, p ^ padicValNat p n.factorial := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Nat.support_factorization n.factorial ▸ hp)).1
        rw [Nat.factorization_def _ hp_prime]
      rw [hcongr]
      refine Finset.prod_subset ?_ ?_
      · intro p hp
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp.1⟩
        have hle : p ≤ n := hp.1.dvd_factorial.mp hp.2.1
        omega
      · intro p hp hnot
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hnot
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
        have hnd : ¬ p ∣ n.factorial := fun hd => hnot ⟨hp_prime, hd, hne⟩
        rw [padicValNat.eq_zero_of_not_dvd hnd, pow_zero]
    conv_lhs => rw [hnat]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow, zpow_natCast]
  have hu_eq : (u : ℚ) = (n.factorial : ℚ) * omegaFactorKR n := by
    rw [hfac_prod, omegaFactorKR, ← Finset.prod_mul_distrib]
    dsimp only [u]; rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (hτ_nonneg p hp), ← zpow_add₀ hp0]
  -- Compute `padicValNat q u` for any prime `q`:
  have hval_u : ∀ q : ℕ, q.Prime →
      padicValNat q u = if q ∈ P then (τ q).toNat else 0 := by
    intro q hq
    have : Fact q.Prime := ⟨hq⟩
    have hprod_val : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ S, f p ≠ 0) →
        padicValNat q (∏ p ∈ S, f p) = ∑ p ∈ S, padicValNat q (f p) := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          padicValNat.mul (hf a (Finset.mem_insert_self a S))
            (Finset.prod_ne_zero_iff.mpr fun p hp => hf p (Finset.mem_insert_of_mem hp)),
          ih fun p hp => hf p (Finset.mem_insert_of_mem hp)]
    dsimp only [u]
    rw [hprod_val P (fun p => p ^ (τ p).toNat) (fun p hp => pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero)]
    have hterm : ∀ p ∈ P, padicValNat q (p ^ (τ p).toNat) = if p = q then (τ p).toNat else 0 := by
      intro p hp
      have hp_prime := (Finset.mem_filter.mp hp).2
      rw [← Nat.factorization_def _ hq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_def _ hq]
      split_ifs with heq
      · subst heq; rw [padicValNat.self hq.one_lt, mul_one]
      · have hnd : ¬ q ∣ p := fun hd => heq ((Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hd).symm
        rw [padicValNat.eq_zero_of_not_dvd hnd, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hqP : q ∈ P
    · rw [if_pos hqP, Finset.sum_eq_single q]
      · rw [if_pos rfl]
      · intro p _ hne; rw [if_neg hne]
      · intro h; exact absurd hqP h
    · rw [if_neg hqP]; apply Finset.sum_eq_zero; intro p hp
      rw [if_neg (fun heq : p = q => hqP (heq ▸ hp))]
  refine ⟨u, hu_pos, hu_eq, ?_, ?_⟩
  · intro p hp hgt
    rw [hval_u p hp, if_neg]
    intro hmem; have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1; omega
  · intro p hp hle
    have hmem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    rw [hval_u p hp, if_pos hmem, Int.toNat_of_nonneg (hτ_nonneg p hmem)]

end Part2A

section Part2B
open Finset PowerSeries

lemma harmonic_diff_eq_sum (A B : ℕ) :
    harmonic (A + B) - harmonic A = ∑ ε ∈ Finset.Icc 1 B, ((A + ε : ℕ) : ℚ)⁻¹ := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  have hpart : Finset.Icc 1 (A + B) = Finset.Icc 1 A ∪ Finset.Icc (A + 1) (A + B) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) (A + B)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]
  symm
  refine Finset.sum_bij (fun ε _ => A + ε) ?_ ?_ ?_ ?_
  · intro ε hε; rw [Finset.mem_Icc] at hε ⊢; omega
  · intro e1 _ e2 _ h; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - A, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro ε _; rfl

/-! ### Section 2E: Pure-`ℕ` Legendre Valuation Bounds for `BN` (`lem12_weak`, `lem_B1`, `cor_C1`, `lem12_full`, `lem12_regimeC`) -/

private lemma nat_mul_div_le (N m d : ℕ) : N * (m / d) ≤ (N * m) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le hd]
    calc N * (m / d) * d = N * (m / d * d) := by ring
      _ ≤ N * m := Nat.mul_le_mul_left N (Nat.div_mul_le_self m d)

private lemma add_mul_div_pow_succ {p a j l : ℕ} (ha : a < p) (hl : 1 ≤ l) :
    (a + p * j) / p ^ l = j / p ^ (l - 1) := by
  have hp : 0 < p := by omega
  have hpl : p ^ l = p * p ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel hl]
  rw [hpl, ← Nat.div_div_eq_div_mul, Nat.add_div_of_dvd_left (dvd_mul_right p j),
    Nat.div_eq_of_lt ha, zero_add, Nat.mul_div_cancel_left j hp]

/-- Core pure-`ℕ` carry lemma (Krattenthaler–Rivoal Sec. 4.1):
for `1 ≤ L ≤ N`, `a < p`, `1 ≤ ε ≤ L * a / p`, and `1 ≤ l ≤ padicValNat p (L * j + ε) + 1`,
the `l`-th Legendre summand of `BN N (a + p * j)` is at least `1`! -/
lemma BN_legendre_term_ge_one {p N L a j ε l : ℕ} [hp : Fact p.Prime]
    (hL1 : 1 ≤ L) (hLN : L ≤ N) (ha : a < p) (hε1 : 1 ≤ ε) (hε2 : ε ≤ L * a / p)
    (hl1 : 1 ≤ l) (hl2 : l ≤ padicValNat p (L * j + ε) + 1) :
    N * ((a + p * j) / p ^ l) + 1 ≤ (N * (a + p * j)) / p ^ l := by
  have hdvd : p ^ (l - 1) ∣ L * j + ε :=
    dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
  set q := (L * j + ε) / p ^ (l - 1)
  have hq_eq : q * p ^ (l - 1) = L * j + ε := Nat.div_mul_cancel hdvd
  have hndL : ¬ L ∣ q := by
    intro hLq
    have hL_dvd : L ∣ L * j + ε := hq_eq ▸ dvd_mul_of_dvd_left hLq _
    have hLε : L ∣ ε := (Nat.dvd_add_right (dvd_mul_right L j)).mp hL_dvd
    have hLleε : L ≤ ε := Nat.le_of_dvd hε1 hLε
    have h1 : L * p ≤ ε * p := Nat.mul_le_mul_right p hLleε
    have h2 : ε * p ≤ L * a := (Nat.le_div_iff_mul_le hp.1.pos).mp hε2
    nlinarith
  set r := q / L
  set s := q % L
  have hs1 : 1 ≤ s := by
    by_contra h0; exact hndL (Nat.dvd_of_mod_eq_zero (by omega))
  have hs_lt : s < L := Nat.mod_lt q hL1
  have hq_rs : q = r * L + s := by have := Nat.div_add_mod q L; dsimp only [r, s]; linarith
  -- Upper bound `(a + p * j) / p^l = j / p^(l - 1) ≤ r`:
  have hupper : (a + p * j) / p ^ l ≤ r := by
    rw [add_mul_div_pow_succ ha hl1]
    have hpl1 : 0 < p ^ (l - 1) := pow_pos hp.1.pos _
    have hlt_mul : L * j < L * ((r + 1) * p ^ (l - 1)) := by
      have h1 : L * j < L * j + ε := by omega
      have h2 : q < (r + 1) * L := by rw [hq_rs]; nlinarith
      calc L * j < q * p ^ (l - 1) := by linarith
        _ < ((r + 1) * L) * p ^ (l - 1) := Nat.mul_lt_mul_of_pos_right h2 hpl1
        _ = L * ((r + 1) * p ^ (l - 1)) := by ring
    have hj_lt : j < (r + 1) * p ^ (l - 1) := lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le L)
    have hdiv_lt : j / p ^ (l - 1) < r + 1 := (Nat.div_lt_iff_lt_mul hpl1).mpr hj_lt
    omega
  -- Lower bound `(N * (a + p * j)) / p^l ≥ N * r + 1`:
  have hlower : N * r + 1 ≤ (N * (a + p * j)) / p ^ l := by
    have hpl : p ^ l = p * p ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel hl1]
    have hεp : p * ε ≤ L * a := by
      have := (Nat.le_div_iff_mul_le hp.1.pos).mp hε2; linarith
    have hL_ge : (r * L + s) * p ^ l ≤ L * (a + p * j) := by
      calc (r * L + s) * p ^ l = q * (p * p ^ (l - 1)) := by rw [← hq_rs, hpl]
        _ = p * (q * p ^ (l - 1)) := by ring
        _ = p * (L * j + ε) := by rw [hq_eq]
        _ = L * (p * j) + p * ε := by ring
        _ ≤ L * (p * j) + L * a := Nat.add_le_add_left hεp _
        _ = L * (a + p * j) := by ring
    have hNL : L * ((N * r + 1) * p ^ l) ≤ L * (N * (a + p * j)) := by
      have hNs : L ≤ N * s := calc L = L * 1 := (mul_one L).symm
        _ ≤ N * s := Nat.mul_le_mul hLN hs1
      calc L * ((N * r + 1) * p ^ l) = (N * r * L + L) * p ^ l := by ring
        _ ≤ (N * r * L + N * s) * p ^ l := Nat.mul_le_mul_right _ (Nat.add_le_add_left hNs _)
        _ = N * ((r * L + s) * p ^ l) := by ring
        _ ≤ N * (L * (a + p * j)) := Nat.mul_le_mul_left N hL_ge
        _ = L * (N * (a + p * j)) := by ring
    have hge : (N * r + 1) * p ^ l ≤ N * (a + p * j) := le_of_mul_le_mul_left hNL hL1
    exact (Nat.le_div_iff_mul_le (pow_pos hp.1.pos l)).mpr hge
  have : N * ((a + p * j) / p ^ l) ≤ N * r := Nat.mul_le_mul_left N hupper
  omega

/-- **Weak Lemma 12 (`eq:congrconj2`)**: for `1 ≤ L ≤ N`, `a < p`, `j : ℕ`,
`BN N (a + p * j) * (H_{L j + ⌊L a / p⌋} - H_{L j}) ∈ p ℤ_(p)`. -/
lemma lem12_weak {p N L a j : ℕ} [hp : Fact p.Prime] (hL1 : 1 ≤ L) (hLN : L ≤ N) (ha : a < p) :
    ValGe p 1 (BN N (a + p * j) * (harmonic (L * j + L * a / p) - harmonic (L * j))) := by
  rw [harmonic_diff_eq_sum, Finset.mul_sum]
  refine valGe_sum _ _ fun ε hε => ?_
  have hI := Finset.mem_Icc.mp hε
  set d := padicValNat p (L * j + ε)
  set b := max (max (Nat.log p (N * (a + p * j))) (Nat.log p (a + p * j))) (d + 1) + 2
  have hv_BN : (d + 1 : ℤ) ≤ padicValRat p (BN N (a + p * j)) := by
    rw [padicValRat_BN_eq_sum N (a + p * j) b (by omega) (by omega)]
    have hsub : Finset.Ico 1 (d + 2) ⊆ Finset.Ico 1 b := Finset.Ico_subset_Ico_right (by omega)
    have hnonneg : ∀ l ∈ Finset.Ico 1 b, (0 : ℤ) ≤ (((N * (a + p * j)) / p ^ l : ℕ) : ℤ) - (N : ℤ) * (((a + p * j) / p ^ l : ℕ) : ℤ) := by
      intro l _
      have := nat_mul_div_le N (a + p * j) (p ^ l)
      omega
    have hle1 : (∑ l ∈ Finset.Ico 1 (d + 2), (1 : ℤ)) ≤
        ∑ l ∈ Finset.Ico 1 (d + 2), ((((N * (a + p * j)) / p ^ l : ℕ) : ℤ) - (N : ℤ) * (((a + p * j) / p ^ l : ℕ) : ℤ)) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hlI := Finset.mem_Ico.mp hl
      have h1 := BN_legendre_term_ge_one (p := p) (j := j) hL1 hLN ha hI.1 hI.2 hlI.1 (by omega)
      omega
    have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l hl _ => hnonneg l hl)
    simp only [Finset.sum_const, Nat.card_Ico, show d + 2 - 1 = d + 1 by omega, nsmul_eq_mul, mul_one] at hle1
    have hcard : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; rfl
    linarith [le_trans hle1 hle2]
  have hBN_val : ValGe p (d + 1 : ℤ) (BN N (a + p * j)) := Or.inr hv_BN
  have hden0 : ((L * j + ε : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv_val : ValGe p (-(d : ℤ)) (((L * j + ε : ℕ) : ℚ)⁻¹) :=
    valGe_inv_of_val hden0 (by rw [padicValRat.of_nat])
  have hm := valGe_mul hBN_val hinv_val
  have hexp : (d + 1 : ℤ) + (-(d : ℤ)) = 1 := by ring
  rwa [hexp] at hm

/-- **Lemma `B1`**: for `2 ≤ a < p`, `v_p(BN N a) ≥ ⌊N / p⌋ + v_p(N!)`. -/
lemma lem_B1 {p N a : ℕ} [hp : Fact p.Prime] (ha2 : 2 ≤ a) (hap : a < p) :
    ((N / p : ℕ) : ℤ) + (padicValNat p N.factorial : ℤ) ≤ padicValRat p (BN N a) := by
  set b := max (Nat.log p (N * a)) (Nat.log p N) + 2
  have hb1 : Nat.log p (N * a) < b := by omega
  have hb2 : Nat.log p a < b := by
    rw [Nat.log_eq_zero_iff.mpr (Or.inl hap)]; omega
  have hb3 : Nat.log p N < b := by omega
  rw [padicValRat_BN_eq_sum N a b hb1 hb2, padicValNat_factorial hb3]
  have hzero : ∀ i ∈ Finset.Ico 1 b, a / p ^ i = 0 := by
    intro i hi
    have hi1 := (Finset.mem_Ico.mp hi).1
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hap (Nat.le_self_pow (by omega) p))
  have hsum_eq : (∑ i ∈ Finset.Ico 1 b, ((((N * a) / p ^ i : ℕ) : ℤ) - (N : ℤ) * ((a / p ^ i : ℕ) : ℤ))) =
      ∑ i ∈ Finset.Ico 1 b, (((N * a) / p ^ i : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun i hi => by rw [hzero i hi]; simp
  rw [hsum_eq, Nat.cast_sum]
  have h1 : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hfirst : ((N / p : ℕ) : ℤ) + ((N / p ^ 1 : ℕ) : ℤ) ≤ (((N * a) / p ^ 1 : ℕ) : ℤ) := by
    rw [pow_one]
    have : 2 * (N / p) ≤ (N * a) / p := by
      rw [Nat.le_div_iff_mul_le hp.1.pos]
      calc 2 * (N / p) * p = 2 * (N / p * p) := by ring
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N p)
        _ = N * 2 := by ring
        _ ≤ N * a := Nat.mul_le_mul_left N ha2
    omega
  have hrest : (∑ i ∈ Finset.Ico 2 b, ((N / p ^ i : ℕ) : ℤ)) ≤
      ∑ i ∈ Finset.Ico 2 b, (((N * a) / p ^ i : ℕ) : ℤ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have : N / p ^ i ≤ (N * a) / p ^ i := Nat.div_le_div_right (Nat.le_mul_of_pos_right N (by omega))
    exact_mod_cast this
  linarith

/-- **Core `j ≥ 1` Legendre decomposition** (`eq:ungl1..eq:ungl3` for a single `ε`):
for `1 ≤ L ≤ N`, `1 ≤ a < p`, `1 ≤ j`, `1 ≤ ε ≤ L * a / p`, with `d = padicValNat p (L * j + ε)` and `T2 = Nat.log p (a + p * j)`:
`v_p(BN N (a + p * j)) ≥ ⌊N * a / p⌋ + (min (d + 1) T2 - 1) + v_p(N!) + (⌊N * (a + p * j) / p^(T2 + 1)⌋ - ⌊N / p⌋)`! -/
lemma BN_j_pos_decomp {p N L a j ε : ℕ} [hp : Fact p.Prime]
    (hL1 : 1 ≤ L) (hLN : L ≤ N) (ha1 : 1 ≤ a) (hap : a < p) (hj : 1 ≤ j)
    (hε1 : 1 ≤ ε) (hε2 : ε ≤ L * a / p) :
    ((N * a / p : ℕ) : ℤ) + ((min (padicValNat p (L * j + ε) + 1) (Nat.log p (a + p * j)) : ℕ) : ℤ) - 1 +
      (padicValNat p N.factorial : ℤ) +
      (((N * (a + p * j)) / p ^ (Nat.log p (a + p * j) + 1) : ℕ) : ℤ) - ((N / p : ℕ) : ℤ) ≤
    padicValRat p (BN N (a + p * j)) := by
  set m := a + p * j
  set d := padicValNat p (L * j + ε)
  set T2 := Nat.log p m
  have hm_ge_p : p ≤ m := by dsimp only [m]; nlinarith
  have hT2_pos : 1 ≤ T2 := Nat.le_log_of_pow_le hp.1.one_lt (by simpa using hm_ge_p)
  set K := min (d + 1) T2
  have hK1 : 1 ≤ K := by omega
  set b := max (Nat.log p (N * m)) (T2 + Nat.log p N + 2) + 2
  have hb1 : Nat.log p (N * m) < b := by omega
  have hb2 : Nat.log p m < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.le_mul_of_pos_left m (by omega))) hb1
  rw [padicValRat_BN_eq_sum N m b hb1 hb2]
  let f : ℕ → ℤ := fun l => (((N * m) / p ^ l : ℕ) : ℤ) - (N : ℤ) * ((m / p ^ l : ℕ) : ℤ)
  have hf_nonneg : ∀ l, 0 ≤ f l := fun l => by
    dsimp only [f]; have := nat_mul_div_le N m (p ^ l); omega
  -- Split `Ico 1 b` into `{1}`, `Ico 2 (K + 1)`, `Ico (K + 1) (T2 + 1)`, `Ico (T2 + 1) b`:
  have hsum_split : (∑ l ∈ Finset.Ico 1 b, f l) =
      f 1 + (∑ l ∈ Finset.Ico 2 (K + 1), f l) + (∑ l ∈ Finset.Ico (K + 1) (T2 + 1), f l) +
      (∑ l ∈ Finset.Ico (T2 + 1) b, f l) := by
    have h12 : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h12, Finset.sum_insert (by simp)]
    have h2K : (∑ l ∈ Finset.Ico 2 (K + 1), f l) + (∑ l ∈ Finset.Ico (K + 1) (T2 + 1), f l) =
        ∑ l ∈ Finset.Ico 2 (T2 + 1), f l := Finset.sum_Ico_consecutive f (by omega) (by omega)
    have h2T : (∑ l ∈ Finset.Ico 2 (T2 + 1), f l) + (∑ l ∈ Finset.Ico (T2 + 1) b, f l) =
        ∑ l ∈ Finset.Ico 2 b, f l := Finset.sum_Ico_consecutive f (by omega) (by omega)
    linarith
  change ((N * a / p : ℕ) : ℤ) + (K : ℤ) - 1 + (padicValNat p N.factorial : ℤ) +
      (((N * m) / p ^ (T2 + 1) : ℕ) : ℤ) - ((N / p : ℕ) : ℤ) ≤ ∑ l ∈ Finset.Ico 1 b, f l
  rw [hsum_split]
  -- Piece 1: `f 1 = N * a / p`!
  have hP1 : f 1 = ((N * a / p : ℕ) : ℤ) := by
    dsimp only [f, m]; rw [pow_one]
    have h1 : (N * (a + p * j)) / p = N * a / p + N * j := by
      rw [mul_add, show N * (p * j) = (N * j) * p by ring,
        Nat.add_div_of_dvd_left (dvd_mul_left p (N * j)), Nat.mul_div_cancel _ hp.1.pos]
    have h2 : (a + p * j) / p = j := by
      rw [Nat.add_div_of_dvd_left (dvd_mul_right p j), Nat.div_eq_of_lt hap,
        Nat.mul_div_cancel_left j hp.1.pos, zero_add]
    rw [h1, h2]; push_cast; ring
  -- Piece 2: `∑_{l=2}^K f l ≥ K - 1` by `BN_legendre_term_ge_one`!
  have hP2 : (K : ℤ) - 1 ≤ ∑ l ∈ Finset.Ico 2 (K + 1), f l := by
    have hle : (∑ l ∈ Finset.Ico 2 (K + 1), (1 : ℤ)) ≤ ∑ l ∈ Finset.Ico 2 (K + 1), f l := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hlI := Finset.mem_Ico.mp hl
      have h1 := BN_legendre_term_ge_one (p := p) (j := j) (l := l) hL1 hLN hap hε1 hε2 (by omega) (by omega)
      dsimp only [f, m]; omega
    simp only [Finset.sum_const, Nat.card_Ico, show K + 1 - 2 = K - 1 by omega, nsmul_eq_mul, mul_one] at hle
    have : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
    linarith
  -- Piece 3: `∑_{l=K+1}^{T2} f l ≥ 0`!
  have hP3 : 0 ≤ ∑ l ∈ Finset.Ico (K + 1) (T2 + 1), f l :=
    Finset.sum_nonneg fun l _ => hf_nonneg l
  -- Piece 4: `∑_{l=T2+1}^{b-1} f l ≥ v_p(N!) + (N*m / p^(T2+1) - N / p)`!
  have hP4 : (padicValNat p N.factorial : ℤ) + (((N * m) / p ^ (T2 + 1) : ℕ) : ℤ) - ((N / p : ℕ) : ℤ) ≤
      ∑ l ∈ Finset.Ico (T2 + 1) b, f l := by
    have hm_ge : p ^ T2 ≤ m := Nat.pow_log_le_self p (by omega)
    have hm_lt : m < p ^ (T2 + 1) := Nat.lt_pow_succ_log_self hp.1.one_lt m
    have hzero : ∀ l ∈ Finset.Ico (T2 + 1) b, m / p ^ l = 0 := fun l hl =>
      Nat.div_eq_of_lt (lt_of_lt_of_le hm_lt (pow_le_pow_right₀ hp.1.pos (Finset.mem_Ico.mp hl).1))
    have hreidx : (∑ l ∈ Finset.Ico (T2 + 1) b, f l) =
        ∑ r ∈ Finset.Ico 1 (b - T2), (((N * m) / p ^ (T2 + r) : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun l _ => l - T2) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Ico] at hl ⊢; omega
      · intro l1 h1 l2 h2 h; rw [Finset.mem_Ico] at h1 h2; omega
      · intro r hr; rw [Finset.mem_Ico] at hr; exact ⟨T2 + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l hl
        have hlI := Finset.mem_Ico.mp hl
        dsimp only [f]; rw [hzero l hl, Nat.cast_zero, mul_zero, sub_zero,
          show T2 + (l - T2) = l by omega]
    rw [hreidx]
    have hlogN : Nat.log p N < b - T2 := by omega
    rw [padicValNat_factorial hlogN, Nat.cast_sum]
    have h1 : Finset.Ico 1 (b - T2) = insert 1 (Finset.Ico 2 (b - T2)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), pow_one]
    have htail : (∑ r ∈ Finset.Ico 2 (b - T2), ((N / p ^ r : ℕ) : ℤ)) ≤
        ∑ r ∈ Finset.Ico 2 (b - T2), (((N * m) / p ^ (T2 + r) : ℕ) : ℤ) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hdiv_le : N / p ^ r ≤ (N * m) / p ^ (T2 + r) := by
        rw [pow_add, ← Nat.div_div_eq_div_mul]
        apply Nat.div_le_div_right
        exact (Nat.le_div_iff_mul_le (pow_pos hp.1.pos T2)).mpr (Nat.mul_le_mul_left N hm_ge)
      exact_mod_cast hdiv_le
    linarith
  linarith

/-- **Corollary `C1`**: for `m ≥ 2` with `¬ p ∣ m`, `v_p(BN N m) ≥ ⌊N / p⌋ + v_p(N!)`. -/
lemma cor_C1 {p N m : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N) (hm : 2 ≤ m) (hnd : ¬ p ∣ m) :
    ((N / p : ℕ) : ℤ) + (padicValNat p N.factorial : ℤ) ≤ padicValRat p (BN N m) := by
  set a := m % p
  set j := m / p
  have ha1 : 1 ≤ a := by
    by_contra h0; exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
  have hap : a < p := Nat.mod_lt m hp.1.pos
  have hm_eq : m = a + p * j := by have := Nat.div_add_mod m p; dsimp only [a, j]; linarith
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · have ha2 : 2 ≤ a := by rw [hj0] at hm_eq; omega
    rw [hm_eq, hj0, mul_zero, add_zero]
    exact lem_B1 ha2 hap
  · -- `j ≥ 1`: take `l = 1` (`N * a / p ≥ N / p`) + `l ≥ T2 + 1` (`≥ v_p(N!)`)!
    set T2 := Nat.log p m
    have hm_ge_p : p ≤ m := by
      rw [hm_eq]
      calc p = p * 1 := (mul_one p).symm
        _ ≤ p * j := Nat.mul_le_mul_left p hjpos
        _ ≤ a + p * j := Nat.le_add_left _ _
    have hT2_pos : 1 ≤ T2 := Nat.le_log_of_pow_le hp.1.one_lt (by simpa using hm_ge_p)
    set b := max (Nat.log p (N * m)) (T2 + Nat.log p N + 2) + 2
    have hb1 : Nat.log p (N * m) < b := by omega
    have hb2 : Nat.log p m < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.le_mul_of_pos_left m hN)) hb1
    rw [padicValRat_BN_eq_sum N m b hb1 hb2]
    let f : ℕ → ℤ := fun l => (((N * m) / p ^ l : ℕ) : ℤ) - (N : ℤ) * ((m / p ^ l : ℕ) : ℤ)
    have hf_nonneg : ∀ l, 0 ≤ f l := fun l => by
      dsimp only [f]; have := nat_mul_div_le N m (p ^ l); omega
    have hsum_split : (∑ l ∈ Finset.Ico 1 b, f l) =
        f 1 + (∑ l ∈ Finset.Ico 2 (T2 + 1), f l) + (∑ l ∈ Finset.Ico (T2 + 1) b, f l) := by
      have h12 : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h12, Finset.sum_insert (by simp)]
      have h2T := Finset.sum_Ico_consecutive f (show 2 ≤ T2 + 1 by omega) (show T2 + 1 ≤ b by omega)
      linarith
    change ((N / p : ℕ) : ℤ) + (padicValNat p N.factorial : ℤ) ≤ ∑ l ∈ Finset.Ico 1 b, f l
    rw [hsum_split]
    have hP1 : ((N / p : ℕ) : ℤ) ≤ f 1 := by
      dsimp only [f]; rw [hm_eq, pow_one]
      have h1 : (N * (a + p * j)) / p = N * a / p + N * j := by
        rw [mul_add, show N * (p * j) = (N * j) * p by ring,
          Nat.add_div_of_dvd_left (dvd_mul_left p (N * j)), Nat.mul_div_cancel _ hp.1.pos]
      have h2 : (a + p * j) / p = j := by
        rw [Nat.add_div_of_dvd_left (dvd_mul_right p j), Nat.div_eq_of_lt hap,
          Nat.mul_div_cancel_left j hp.1.pos, zero_add]
      rw [h1, h2, Nat.cast_add, Nat.cast_mul]
      have hle : N / p ≤ N * a / p := Nat.div_le_div_right (Nat.le_mul_of_pos_right N ha1)
      have hle_z : ((N / p : ℕ) : ℤ) ≤ ((N * a / p : ℕ) : ℤ) := by exact_mod_cast hle
      linarith
    have hP2 : 0 ≤ ∑ l ∈ Finset.Ico 2 (T2 + 1), f l := Finset.sum_nonneg fun l _ => hf_nonneg l
    have hP3 : (padicValNat p N.factorial : ℤ) ≤ ∑ l ∈ Finset.Ico (T2 + 1) b, f l := by
      have hm_ge : p ^ T2 ≤ m := Nat.pow_log_le_self p (by omega)
      have hm_lt : m < p ^ (T2 + 1) := Nat.lt_pow_succ_log_self hp.1.one_lt m
      have hzero : ∀ l ∈ Finset.Ico (T2 + 1) b, m / p ^ l = 0 := fun l hl =>
        Nat.div_eq_of_lt (lt_of_lt_of_le hm_lt (pow_le_pow_right₀ hp.1.pos (Finset.mem_Ico.mp hl).1))
      have hreidx : (∑ l ∈ Finset.Ico (T2 + 1) b, f l) =
          ∑ r ∈ Finset.Ico 1 (b - T2), (((N * m) / p ^ (T2 + r) : ℕ) : ℤ) := by
        refine Finset.sum_bij (fun l _ => l - T2) ?_ ?_ ?_ ?_
        · intro l hl; rw [Finset.mem_Ico] at hl ⊢; omega
        · intro l1 h1 l2 h2 h; rw [Finset.mem_Ico] at h1 h2; omega
        · intro r hr; rw [Finset.mem_Ico] at hr; exact ⟨T2 + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro l hl
          have hlI := Finset.mem_Ico.mp hl
          dsimp only [f]; rw [hzero l hl, Nat.cast_zero, mul_zero, sub_zero, show T2 + (l - T2) = l by omega]
      rw [hreidx, padicValNat_factorial (show Nat.log p N < b - T2 by omega), Nat.cast_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hdiv_le : N / p ^ r ≤ (N * m) / p ^ (T2 + r) := by
        rw [pow_add, ← Nat.div_div_eq_div_mul]
        apply Nat.div_le_div_right
        exact (Nat.le_div_iff_mul_le (pow_pos hp.1.pos T2)).mpr (Nat.mul_le_mul_left N hm_ge)
      exact_mod_cast hdiv_le
    linarith

/-! #### Elementary `Nat.log` Inequalities & Exact `v_p(H_N)` for Small `N / p` -/

private lemma nat_log_eq_succ_div {p N : ℕ} (hp2 : 2 ≤ p) (hN : p ≤ N) :
    Nat.log p N = Nat.log p (N / p) + 1 := by
  have hp1 : 1 < p := by omega
  have hpos : 0 < p := by omega
  have hdiv_pos : 1 ≤ N / p := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hN)
  apply le_antisymm
  · have hlt : N < p ^ (Nat.log p (N / p) + 2) := by
      have h1 : N / p < p ^ (Nat.log p (N / p) + 1) := Nat.lt_pow_succ_log_self hp1 (N / p)
      have h2 := Nat.div_add_mod N p
      have h3 := Nat.mod_lt N hpos
      have h4 : p ^ (Nat.log p (N / p) + 2) = p * p ^ (Nat.log p (N / p) + 1) := by rw [pow_succ']
      nlinarith
    have := Nat.log_lt_of_lt_pow (by omega : N ≠ 0) hlt
    omega
  · apply Nat.le_log_of_pow_le hp1
    have h1 : p ^ Nat.log p (N / p) ≤ N / p := Nat.pow_log_le_self p (by omega)
    rw [pow_succ']
    calc p * p ^ Nat.log p (N / p) ≤ p * (N / p) := Nat.mul_le_mul_left p h1
      _ ≤ N := Nat.mul_div_le N p

private lemma nat_log_add_mul_eq {p a j : ℕ} (hp2 : 2 ≤ p) (hap : a < p) (hj : 1 ≤ j) :
    Nat.log p (a + p * j) = Nat.log p j + 1 := by
  have h1 : p ≤ a + p * j := by nlinarith
  rw [nat_log_eq_succ_div hp2 h1]
  have hdiv : (a + p * j) / p = j := by
    rw [Nat.add_div_of_dvd_left (dvd_mul_right p j), Nat.div_eq_of_lt hap,
      Nat.mul_div_cancel_left j (by omega), zero_add]
  rw [hdiv]

private lemma log_bound_p3 {p k : ℕ} (hp3 : 3 ≤ p) (hk2 : 2 ≤ k) :
    Nat.log p k + 2 ≤ k := by
  set d := Nat.log p k
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · omega
  · have hpk : p ^ d ≤ k := Nat.pow_log_le_self p (by omega)
    have h3 : 3 ^ d ≤ p ^ d := Nat.pow_le_pow_left hp3 d
    have hind : ∀ r : ℕ, 1 ≤ r → r + 2 ≤ 3 ^ r := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr'
        · decide
        · have := ih hr'; rw [pow_succ]; omega
    exact le_trans (hind d hdpos) (le_trans h3 hpk)

private lemma log_bound_p3_ge4 {p k : ℕ} (hp3 : 3 ≤ p) (hk3 : 3 ≤ k) (hnot : ¬ (p = 3 ∧ k = 3)) :
    Nat.log p k + 3 ≤ k := by
  set d := Nat.log p k
  rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with hd0 | hd1 | hd2
  · omega
  · have hpk : p ^ d ≤ k := Nat.pow_log_le_self p (by omega)
    rw [hd1, pow_one] at hpk; omega
  · have hpk : p ^ d ≤ k := Nat.pow_log_le_self p (by omega)
    have h3 : 3 ^ d ≤ p ^ d := Nat.pow_le_pow_left hp3 d
    have hind : ∀ r : ℕ, 2 ≤ r → r + 3 ≤ 3 ^ r := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
        · decide
        · have := ih hr2; rw [pow_succ]; omega
    exact le_trans (hind d hd2) (le_trans h3 hpk)

private lemma log_bound_p7 {p k : ℕ} (hp7 : 7 ≤ p) (hk6 : 6 ≤ k) :
    Nat.log p k + 6 ≤ k := by
  set d := Nat.log p k
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · omega
  · have hpk : p ^ d ≤ k := Nat.pow_log_le_self p (by omega)
    have h7 : 7 ^ d ≤ p ^ d := Nat.pow_le_pow_left hp7 d
    have hind : ∀ r : ℕ, 1 ≤ r → r + 6 ≤ 7 ^ r := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr'
        · decide
        · have := ih hr'; rw [pow_succ]; omega
    exact le_trans (hind d hdpos) (le_trans h7 hpk)

/-- Exact `v_p(H_N) = -1` when `p ≤ N < 2 * p`. -/
lemma padicValRat_harmonic_of_lt_2p {p N : ℕ} [hp : Fact p.Prime] (h1 : p ≤ N) (h2 : N < 2 * p) :
    padicValRat p (harmonic N) = -1 := by
  have hmem : p ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hp.1.pos, h1⟩
  rw [harmonic_eq_sum_Icc, ← Finset.add_sum_erase _ _ hmem]
  have hx0 : (p : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hp.1.ne_zero)
  have hxv : padicValRat p (p : ℚ)⁻¹ = -1 := by
    rw [padicValRat.inv, padicValRat.self hp.1.one_lt]
  have hrest : ValGe p (padicValRat p (p : ℚ)⁻¹ + 1) (∑ k ∈ (Finset.Icc 1 N).erase p, (k : ℚ)⁻¹) := by
    rw [hxv, neg_add_cancel]
    refine valGe_sum _ _ fun k hk => ?_
    have hne := (Finset.mem_erase.mp hk).1
    have hI := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
    have hnd : ¬ p ∣ k := by
      rintro ⟨q, rfl⟩
      have hq1 : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        subst hq0; simp at hI
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have hq1' : q = 1 := by omega
        subst hq1'; simp at hne
      nlinarith
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv0 : padicValRat p (k : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]; rfl
    simpa using valGe_inv_of_val hk0 (le_of_eq hv0)
  rw [(padicValRat_add_eq_left_of_valGe hx0 hrest).2, hxv]

/-- Exact `v_p(H_N) = -1` when `p ≥ 5` and `2 * p ≤ N < 3 * p`. -/
lemma padicValRat_harmonic_of_lt_3p {p N : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (h1 : 2 * p ≤ N) (h2 : N < 3 * p) :
    padicValRat p (harmonic N) = -1 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  have hmem1 : p ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hp.1.pos, by omega⟩
  have hmem2 : 2 * p ∈ (Finset.Icc 1 N).erase p :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, h1⟩⟩
  rw [harmonic_eq_sum_Icc, ← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2, ← add_assoc]
  have hpair : (p : ℚ)⁻¹ + ((2 * p : ℕ) : ℚ)⁻¹ = (3 : ℚ) / (2 * (p : ℚ)) := by
    push_cast; field_simp [hp0]; ring
  rw [hpair]
  have hx0 : (3 : ℚ) / (2 * (p : ℚ)) ≠ 0 := by positivity
  have hnd3 : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega
  have hnd2 : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have hxv : padicValRat p ((3 : ℚ) / (2 * (p : ℚ))) = -1 := by
    rw [padicValRat.div (by norm_num) (mul_ne_zero (by norm_num) hp0),
      padicValRat.mul (by norm_num) hp0, padicValRat.self hp.1.one_lt,
      show padicValRat p (3 : ℚ) = 0 by
        rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd3]; rfl,
      show padicValRat p (2 : ℚ) = 0 by
        rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd2]; rfl]
    omega
  have hrest : ValGe p (padicValRat p ((3 : ℚ) / (2 * (p : ℚ))) + 1)
      (∑ k ∈ ((Finset.Icc 1 N).erase p).erase (2 * p), (k : ℚ)⁻¹) := by
    rw [hxv, neg_add_cancel]
    refine valGe_sum _ _ fun k hk => ?_
    have hne2 := (Finset.mem_erase.mp hk).1
    have hk' := (Finset.mem_erase.mp hk).2
    have hne1 := (Finset.mem_erase.mp hk').1
    have hI := Finset.mem_Icc.mp (Finset.mem_erase.mp hk').2
    have hnd : ¬ p ∣ k := by
      rintro ⟨q, rfl⟩
      have hq3 : 3 ≤ q := by
        by_contra hlt
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
        · simp at hI
        · simp at hne1
        · rw [mul_comm] at hne2; exact hne2 rfl
      nlinarith
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv0 : padicValRat p (k : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]; rfl
    simpa using valGe_inv_of_val hk0 (le_of_eq hv0)
  rw [(padicValRat_add_eq_left_of_valGe hx0 hrest).2, hxv]

/-- Exact `v_3(H_N) = -2` for `9 ≤ N ≤ 11`. -/
lemma padicValRat_harmonic_three_9_11 {N : ℕ} (h1 : 9 ≤ N) (h2 : N ≤ 11) :
    padicValRat 3 (harmonic N) = -2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmem : (9 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by decide, h1⟩
  rw [harmonic_eq_sum_Icc, ← Finset.add_sum_erase _ _ hmem]
  have hx0 : ((9 : ℕ) : ℚ)⁻¹ ≠ 0 := by norm_num
  have hxv : padicValRat 3 (((9 : ℕ) : ℚ)⁻¹) = -2 := by
    rw [padicValRat.inv, padicValRat.of_nat, show (9 : ℕ) = 3 ^ 2 by rfl, padicValNat.prime_pow]; rfl
  have hrest : ValGe 3 (padicValRat 3 (((9 : ℕ) : ℚ)⁻¹) + 1) (∑ k ∈ (Finset.Icc 1 N).erase 9, (k : ℚ)⁻¹) := by
    rw [hxv]
    refine valGe_sum _ _ fun k hk => ?_
    have hne := (Finset.mem_erase.mp hk).1
    have hI := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
    have hv_le : padicValNat 3 k ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hdvd : 9 ∣ k := dvd_trans (pow_dvd_pow 3 hgt) pow_padicValNat_dvd
      obtain ⟨q, rfl⟩ := hdvd
      have hq1 : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        subst hq0; simp at hI
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have hq1' : q = 1 := by omega
        subst hq1'; simp at hne
      omega
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hvr : padicValRat 3 (k : ℚ) ≤ (1 : ℤ) := by rw [padicValRat.of_nat]; exact_mod_cast hv_le
    exact valGe_inv_of_val hk0 hvr
  rw [(padicValRat_add_eq_left_of_valGe hx0 hrest).2, hxv]

/-- **Full Lemma 12 for `L = N ≥ p`** (Regime B):
`BN N (a + p * j) * (H_{N j + ⌊N a / p⌋} - H_{N j}) ∈ p * N! * p^(min 0 (v_p(H_N))) ℤ_(p)`! -/
lemma lem12_full_self {p N a j : ℕ} [hp : Fact p.Prime] (hpN : p ≤ N) (hap : a < p)
    (h_two : ∀ L, 1 ≤ L → padicValRat 2 (harmonic L) = -(Nat.log 2 L : ℤ))
    (h_eqJ : ∀ J, ValGe p 1 ((p : ℚ) * harmonic J - harmonic (J / p)))
    (h_neg_log : ∀ J, ValGe p (-(Nat.log p J : ℤ)) (harmonic J)) :
    ValGe p (1 + (padicValNat p N.factorial : ℤ) + min 0 (padicValRat p (harmonic N)))
      (BN N (a + p * j) * (harmonic (N * j + N * a / p) - harmonic (N * j))) := by
  have hN1 : 1 ≤ N := le_trans hp.1.pos hpN
  set Θ : ℤ := min 0 (padicValRat p (harmonic N))
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · simp [valGe_zero]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · -- Case `j = 0`: `BN N a * H_{N * a / p}`
    simp only [mul_zero, add_zero, zero_add, harmonic_zero, sub_zero]
    rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | ha2
    · -- `a = 1`: `N! * H_{N / p}`, use `H_{N / p} = p H_N - (p H_N - H_{N / p})`!
      rw [mul_one, BN_one]
      have hH_split : harmonic (N / p) = (p : ℚ) * harmonic N - ((p : ℚ) * harmonic N - harmonic (N / p)) := by ring
      rw [hH_split]
      have h1 : ValGe p (1 + Θ) ((p : ℚ) * harmonic N) := by
        have hHN : ValGe p Θ (harmonic N) := Or.inr (min_le_right _ _)
        simpa [add_comm] using (valGe_mul_prime_iff Θ _).mpr hHN
      have h2 : ValGe p (1 + Θ) ((p : ℚ) * harmonic N - harmonic (N / p)) :=
        valGe_of_le (by dsimp only [Θ]; omega) (h_eqJ N)
      have hNf : ValGe p (padicValNat p N.factorial) (N.factorial : ℚ) := by
        right; rw [padicValRat.of_nat]
      have hm := valGe_mul hNf (valGe_sub h1 h2)
      have hexp : (padicValNat p N.factorial : ℤ) + (1 + Θ) = 1 + (padicValNat p N.factorial : ℤ) + Θ := by ring
      rwa [hexp] at hm
    · -- `a ≥ 2` (hence `p ≥ 3`!): use `lem_B1` + `valGe_harmonic_ge_neg_log`!
      have hp3 : 3 ≤ p := by omega
      have hBN := lem_B1 (p := p) (N := N) ha2 hap
      have hH := h_neg_log (N * a / p)
      have hlog_le : Nat.log p (N * a / p) ≤ Nat.log p N := by
        apply Nat.log_mono_right
        have : N * a < N * p := Nat.mul_lt_mul_of_pos_left hap hN1
        exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp.1.pos).mpr this)
      have hH' : ValGe p (-(Nat.log p N : ℤ)) (harmonic (N * a / p)) :=
        valGe_of_le (by omega) hH
      have hBN' : ValGe p (((N / p : ℕ) : ℤ) + (padicValNat p N.factorial : ℤ)) (BN N a) := Or.inr hBN
      have hm := valGe_mul hBN' hH'
      refine valGe_of_le ?_ hm
      -- Show `1 + v_p(N!) + Θ ≤ N / p + v_p(N!) - Nat.log p N`:
      by_cases h2p : 2 * p ≤ N
      · have hk2 : 2 ≤ N / p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by linarith)
        have hlogN : Nat.log p N = Nat.log p (N / p) + 1 := nat_log_eq_succ_div hp.1.two_le hpN
        have hlb := log_bound_p3 hp3 hk2
        dsimp only [Θ]; omega
      · have hlt2p : N < 2 * p := by omega
        have hdiv1 : N / p = 1 := by
          have hlo : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by simpa using hpN)
          have hhi : N / p < 2 := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by linarith)
          omega
        have hlog1 : Nat.log p N = 1 := by
          rw [nat_log_eq_succ_div hp.1.two_le hpN, hdiv1, Nat.log_one_right]
        have hvH : padicValRat p (harmonic N) = -1 := padicValRat_harmonic_of_lt_2p hpN hlt2p
        dsimp only [Θ]; rw [hvH, hdiv1, hlog1]; omega
  · -- Case `j ≥ 1`: sum over `ε ∈ Icc 1 (N * a / p)` using `BN_j_pos_decomp`!
    rw [harmonic_diff_eq_sum, Finset.mul_sum]
    refine valGe_sum _ _ fun ε hε => ?_
    have hI := Finset.mem_Icc.mp hε
    set d := padicValNat p (N * j + ε)
    set T2 := Nat.log p (a + p * j)
    have hT2_eq : T2 = Nat.log p j + 1 := nat_log_add_mul_eq hp.1.two_le hap hj1
    have hdecomp := BN_j_pos_decomp (p := p) (L := N) hN1 (le_refl N) ha1 hap hj1 hI.1 hI.2
    have hden0 : ((N * j + ε : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv : ValGe p (-(d : ℤ)) (((N * j + ε : ℕ) : ℚ)⁻¹) :=
      valGe_inv_of_val hden0 (by rw [padicValRat.of_nat])
    have hm := valGe_mul (Or.inr hdecomp) hinv
    refine valGe_of_le ?_ hm
    -- Simplify the bound using `extra := N*(a+pj) / p^(T2+1) - N / p ≥ 0`:
    set extra : ℤ := (((N * (a + p * j)) / p ^ (T2 + 1) : ℕ) : ℤ) - ((N / p : ℕ) : ℤ)
    change 1 + (padicValNat p N.factorial : ℤ) + Θ ≤
      ((N * a / p : ℕ) : ℤ) + ((min (d + 1) T2 : ℕ) : ℤ) - 1 + (padicValNat p N.factorial : ℤ) +
      (((N * (a + p * j)) / p ^ (T2 + 1) : ℕ) : ℤ) - ((N / p : ℕ) : ℤ) + -(d : ℤ)
    have hrew_ex : ((N * a / p : ℕ) : ℤ) + ((min (d + 1) T2 : ℕ) : ℤ) - 1 + (padicValNat p N.factorial : ℤ) +
        (((N * (a + p * j)) / p ^ (T2 + 1) : ℕ) : ℤ) - ((N / p : ℕ) : ℤ) + -(d : ℤ) =
        ((N * a / p : ℕ) : ℤ) + ((min (d + 1) T2 : ℕ) : ℤ) - 1 + (padicValNat p N.factorial : ℤ) + extra + -(d : ℤ) := by
      dsimp only [extra]; ring
    rw [hrew_ex]
    have hextra_nonneg : 0 ≤ extra := by
      have hm_ge : p ^ T2 ≤ a + p * j := Nat.pow_log_le_self p (by omega)
      have hdiv_le : N / p ≤ (N * (a + p * j)) / p ^ (T2 + 1) := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        apply Nat.div_le_div_right
        exact (Nat.le_div_iff_mul_le (pow_pos hp.1.pos T2)).mpr (Nat.mul_le_mul_left N hm_ge)
      dsimp only [extra]; omega
    -- Upper bound on `d`: `d ≤ Nat.log p N + Nat.log p j + 1 = Nat.log p N + T2`:
    have hd_le_log : d ≤ Nat.log p N + T2 := by
      have hε_lt_N : ε < N := by
        have hlt : N * a < N * p := Nat.mul_lt_mul_of_pos_left hap hN1
        have : N * a / p < N := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr hlt
        omega
      have hj_lt : j < p ^ T2 := by
        rw [hT2_eq]; exact Nat.lt_pow_succ_log_self hp.1.one_lt j
      have hN_lt : N < p ^ (Nat.log p N + 1) := Nat.lt_pow_succ_log_self hp.1.one_lt N
      have hsum_lt : N * j + ε < p ^ (Nat.log p N + T2 + 1) := by
        have h1 : N * j + ε < N * (j + 1) := by nlinarith
        have h2 : N * (j + 1) ≤ N * p ^ T2 := Nat.mul_le_mul_left N hj_lt
        have h3 : N * p ^ T2 < p ^ (Nat.log p N + 1) * p ^ T2 :=
          Nat.mul_lt_mul_of_pos_right hN_lt (pow_pos hp.1.pos T2)
        have h4 : p ^ (Nat.log p N + 1) * p ^ T2 = p ^ (Nat.log p N + T2 + 1) := by
          rw [← pow_add]; congr 1; omega
        omega
      have hdvd : p ^ d ≤ N * j + ε := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have hlt_pow : p ^ d < p ^ (Nat.log p N + T2 + 1) := lt_of_le_of_lt hdvd hsum_lt
      have := (Nat.pow_lt_pow_iff_right hp.1.one_lt).mp hlt_pow
      omega
    -- Observe: `min (d + 1) T2 - 1 - d = min 0 (T2 - d - 1) ≥ -Nat.log p N - 1`:
    have hmin_ge : -((Nat.log p N : ℤ)) - 1 ≤ ((min (d + 1) T2 : ℕ) : ℤ) - 1 - (d : ℤ) := by omega
    -- Now split `p = 2` vs `p ≥ 3`:
    by_cases hp2 : p = 2
    · subst hp2
      have ha_eq1 : a = 1 := by omega
      subst ha_eq1
      have hΘ : Θ = -(Nat.log 2 N : ℤ) := by
        dsimp only [Θ]; rw [h_two N hN1]; omega
      by_cases hN4 : 4 ≤ N
      · have hdiv2 : 2 ≤ N / 2 := by omega
        have hmul1 : N * 1 / 2 = N / 2 := by simp
        rw [hΘ, hmul1]; omega
      · rcases (show N = 2 ∨ N = 3 by omega) with rfl | rfl
        · -- Case 1a: `p = 2, N = 2` (`2*j + 1` is odd, so `d = 0`!)
          have hε_eq : ε = 1 := by omega
          subst hε_eq
          have hd0 : d = 0 := by dsimp only [d]; exact padicValNat.eq_zero_of_not_dvd (by omega)
          have hT2_1 : 1 ≤ T2 := by rw [hT2_eq]; omega
          have hlog2 : Nat.log 2 2 = 1 := by decide
          rw [hΘ, hlog2, hd0]; omega
        · -- Case 1b: `p = 2, N = 3` (`3*j + 1 < 2^(T2 + 2)` ⇒ `d ≤ T2 + 1`, and if `d = T2 + 1` then `extra ≥ 1`!)
          have hε_eq : ε = 1 := by omega
          subst hε_eq
          have hlog3 : Nat.log 2 3 = 1 := by decide
          have hd_le : d ≤ T2 + 1 := by omega
          by_cases hd_top : d = T2 + 1
          · have h3j1 : 2 ^ (T2 + 1) ≤ 3 * j + 1 := by
              rw [← hd_top]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
            have h3m : 2 * 2 ^ (T2 + 1) ≤ 3 * (1 + 2 * j) := by linarith
            have hdiv2 : 2 ≤ (3 * (1 + 2 * j)) / 2 ^ (T2 + 1) :=
              (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) _)).mpr (by linarith)
            have hex1 : 1 ≤ extra := by dsimp only [extra]; omega
            rw [hΘ, hlog3]; omega
          · rw [hΘ, hlog3]; omega
    · -- `p ≥ 3`:
      have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
      by_cases ha2 : 2 ≤ a
      · -- `a ≥ 2`: `N * a / p ≥ 2 * (N / p)`!
        have hNa_ge : 2 * (N / p) ≤ N * a / p := by
          rw [Nat.le_div_iff_mul_le hp.1.pos]
          calc 2 * (N / p) * p = 2 * (N / p * p) := by ring
            _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N p)
            _ = N * 2 := by ring
            _ ≤ N * a := Nat.mul_le_mul_left N ha2
        by_cases h2p : 2 * p ≤ N
        · have hk2 : 2 ≤ N / p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by linarith)
          have hlogN : Nat.log p N = Nat.log p (N / p) + 1 := nat_log_eq_succ_div hp.1.two_le hpN
          have hlb := log_bound_p3 hp3 hk2
          have hΘ0 : Θ ≤ 0 := min_le_left _ _
          omega
        · have hdiv1 : N / p = 1 := by
            have hlo : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by simpa using hpN)
            have hhi : N / p < 2 := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by omega)
            omega
          have hlog1 : Nat.log p N = 1 := by
            rw [nat_log_eq_succ_div hp.1.two_le hpN, hdiv1, Nat.log_one_right]
          have hvH : padicValRat p (harmonic N) = -1 := padicValRat_harmonic_of_lt_2p hpN (by omega)
          have hΘ1 : Θ = -1 := by dsimp only [Θ]; rw [hvH]; omega
          rw [hΘ1]; omega
      · -- `a = 1`:
        have ha_eq1 : a = 1 := by omega
        subst ha_eq1
        rw [mul_one] at hI ⊢
        by_cases h3p : 3 * p ≤ N
        · have hk3 : 3 ≤ N / p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by linarith)
          have hlogN : Nat.log p N = Nat.log p (N / p) + 1 := nat_log_eq_succ_div hp.1.two_le hpN
          by_cases h39 : p = 3 ∧ N / p = 3
          · -- `p = 3`, `9 ≤ N ≤ 11`: `v_3(H_N) = -2`!
            obtain ⟨rfl, hk3'⟩ := h39
            have hN9 : 9 ≤ N := by omega
            have hN11 : N ≤ 11 := by omega
            have hvH : padicValRat 3 (harmonic N) = -2 := padicValRat_harmonic_three_9_11 hN9 hN11
            have hΘ2 : Θ = -2 := by dsimp only [Θ]; rw [hvH]; omega
            have hlog2 : Nat.log 3 N = 2 := by rw [hlogN, hk3']; decide
            rw [hΘ2, hk3']; omega
          · have hlb := log_bound_p3_ge4 hp3 hk3 h39
            have hΘ0 : Θ ≤ 0 := min_le_left _ _
            omega
        · by_cases h2p : 2 * p ≤ N
          · -- `2 * p ≤ N < 3 * p`:
            have hdiv2 : N / p = 2 := by
              have hlo : 2 ≤ N / p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by linarith)
              have hhi : N / p < 3 := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by omega)
              omega
            have hlog1 : Nat.log p N = 1 := by
              rw [nat_log_eq_succ_div hp.1.two_le hpN, hdiv2, Nat.log_eq_zero_iff.mpr (Or.inl (by omega))]
            by_cases hp5 : 5 ≤ p
            · have hvH : padicValRat p (harmonic N) = -1 := padicValRat_harmonic_of_lt_3p hp5 h2p (by omega)
              have hΘ1 : Θ = -1 := by dsimp only [Θ]; rw [hvH]; omega
              rw [hΘ1, hdiv2]; omega
            · -- Case 3: `p = 3` and `6 ≤ N ≤ 8`!
              have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp.1 (by decide)
              have hp_eq3 : p = 3 := by omega
              subst hp_eq3
              have hΘ0 : Θ ≤ 0 := min_le_left _ _
              have hd_le : d ≤ T2 + 1 := by rw [hlog1] at hd_le_log; omega
              by_cases hd_top : d = T2 + 1
              · have hNj : 3 ^ (T2 + 1) ≤ N * j + ε := by
                  rw [← hd_top]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
                have hε2' : ε ≤ 2 := by omega
                have hNm : 3 * 3 ^ (T2 + 1) ≤ N * (1 + 3 * j) := by
                  have : N * (1 + 3 * j) + 3 * ε = 3 * (N * j + ε) + N := by ring
                  nlinarith
                have hdiv3 : 3 ≤ (N * (1 + 3 * j)) / 3 ^ (T2 + 1) :=
                  (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 3) _)).mpr (by linarith)
                have hex1 : 1 ≤ extra := by dsimp only [extra]; rw [hdiv2]; omega
                rw [hdiv2]; omega
              · rw [hdiv2]; omega
          · -- Case 2: `p ≤ N < 2 * p`!
            have hdiv1 : N / p = 1 := by
              have hlo : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by simpa using hpN)
              have hhi : N / p < 2 := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by omega)
              omega
            have hlog1 : Nat.log p N = 1 := by
              rw [nat_log_eq_succ_div hp.1.two_le hpN, hdiv1, Nat.log_one_right]
            have hvH : padicValRat p (harmonic N) = -1 := padicValRat_harmonic_of_lt_2p hpN (by omega)
            have hΘ1 : Θ = -1 := by dsimp only [Θ]; rw [hvH]; omega
            have hε_eq : ε = 1 := by omega
            subst hε_eq
            have hd_le : d ≤ T2 + 1 := by rw [hlog1] at hd_le_log; omega
            by_cases hd_top : d = T2 + 1
            · have hNj : p ^ (T2 + 1) ≤ N * j + 1 := by
                rw [← hd_top]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
              have hNm : p * p ^ (T2 + 1) ≤ N * (1 + p * j) := by
                have : N * (1 + p * j) + p = p * (N * j + 1) + N := by ring
                nlinarith
              have hdiv_ge : p ≤ (N * (1 + p * j)) / p ^ (T2 + 1) :=
                (Nat.le_div_iff_mul_le (pow_pos hp.1.pos _)).mpr (by linarith)
              have hex2 : 2 ≤ extra := by dsimp only [extra]; rw [hdiv1]; omega
              rw [hΘ1, hdiv1]; omega
            · rw [hΘ1, hdiv1]; omega

/-- **Upgraded Lemma 12 in Regime C** (`p ≤ N`, `ValGe p 1 (H_N - 1)`, `a ≥ 2 ∨ j ≥ 1`):
`BN N (a + p * j) * (H_{N j + ⌊N a / p⌋} - H_{N j}) ∈ p^(1 + e + v_p(N!)) ℤ_(p)`! -/
lemma lem12_regimeC {p N a j : ℕ} [hp : Fact p.Prime]
    (hN2 : 2 ≤ N) (hpN : p ≤ N) (hap : a < p) (haj : 2 ≤ a ∨ 1 ≤ j)
    (hpos : ValGe p 1 (harmonic N - 1))
    (h_lem32 : ∀ L, 2 ≤ L → ValGe 3 1 (harmonic L - 1) → (L = 66 ∨ L = 68) ∧ padicValRat 3 (harmonic L - 1) = 1)
    (h_lem52 : ∀ L, 2 ≤ L → ValGe 5 1 (harmonic L - 1) → (L = 3 ∨ L = 21 ∨ L = 23) ∧ padicValRat 5 (harmonic L - 1) = 1)
    (h_plt : 3 ≤ p ∧ 4 * p ≤ N ∧ (p ≠ 5 → 6 * p ≤ N))
    (h_neg_log : ∀ J, ValGe p (-(Nat.log p J : ℤ)) (harmonic J)) :
    ValGe p (1 + (padicValNat p N.factorial : ℤ) + min (2 + omegaKR p N) (padicValRat p (harmonic N - 1)))
      (BN N (a + p * j) * (harmonic (N * j + N * a / p) - harmonic (N * j))) := by
  set e : ℤ := min (2 + omegaKR p N) (padicValRat p (harmonic N - 1))
  have he_le3 : e ≤ 3 := by
    have : omegaKR p N ≤ 1 := by unfold omegaKR; split_ifs <;> omega
    dsimp only [e]; omega
  -- Key arithmetic inequality in Regime C: `1 + e ≤ N / p - Nat.log p N - 1`!
  have hmargin : 1 + e ≤ ((N / p : ℕ) : ℤ) - (Nat.log p N : ℤ) - 1 := by
    by_cases hp3 : p = 3
    · subst hp3
      obtain ⟨h66, hv3⟩ := h_lem32 N hN2 hpos
      have he1 : e ≤ 1 := by dsimp only [e]; rw [hv3]; omega
      rcases h66 with rfl | rfl
      · have : Nat.log 3 66 = 3 := by decide
        omega
      · have : Nat.log 3 68 = 3 := by decide
        omega
    · by_cases hp5 : p = 5
      · subst hp5
        obtain ⟨h21, hv5⟩ := h_lem52 N hN2 hpos
        have he1 : e ≤ 1 := by dsimp only [e]; rw [hv5]; omega
        rcases h21 with rfl | rfl | rfl
        · omega
        · have : Nat.log 5 21 = 1 := by decide
          omega
        · have : Nat.log 5 23 = 1 := by decide
          omega
      · have hp7 : 7 ≤ p := by
          have hge := h_plt.1
          have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp.1 (by decide)
          have hne6 : p ≠ 6 := fun h => by subst h; exact absurd hp.1 (by decide)
          omega
        have h6p : 6 * p ≤ N := h_plt.2.2 hp5
        have hk6 : 6 ≤ N / p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by linarith)
        have hlogN : Nat.log p N = Nat.log p (N / p) + 1 := nat_log_eq_succ_div hp.1.two_le hpN
        have hlb := log_bound_p7 hp7 hk6
        omega
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · simp [valGe_zero]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · -- `j = 0`, so `a ≥ 2`: `lem_B1` + `valGe_harmonic_ge_neg_log`!
    have ha2 : 2 ≤ a := by omega
    simp only [mul_zero, add_zero, zero_add, harmonic_zero, sub_zero]
    have hBN := lem_B1 (p := p) (N := N) ha2 hap
    have hlog_le : Nat.log p (N * a / p) ≤ Nat.log p N := by
      apply Nat.log_mono_right
      exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp.1.pos).mpr (Nat.mul_lt_mul_of_pos_left hap (by omega)))
    have hH : ValGe p (-(Nat.log p N : ℤ)) (harmonic (N * a / p)) :=
      valGe_of_le (by omega) (h_neg_log (N * a / p))
    have hm := valGe_mul (Or.inr hBN) hH
    exact valGe_of_le (by omega) hm
  · -- `j ≥ 1`: `BN_j_pos_decomp`!
    rw [harmonic_diff_eq_sum, Finset.mul_sum]
    refine valGe_sum _ _ fun ε hε => ?_
    have hI := Finset.mem_Icc.mp hε
    set d := padicValNat p (N * j + ε)
    set T2 := Nat.log p (a + p * j)
    have hT2_eq : T2 = Nat.log p j + 1 := nat_log_add_mul_eq hp.1.two_le hap hj1
    have hdecomp := BN_j_pos_decomp (p := p) (L := N) (by omega) (le_refl N) ha1 hap hj1 hI.1 hI.2
    have hden0 : ((N * j + ε : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv : ValGe p (-(d : ℤ)) (((N * j + ε : ℕ) : ℚ)⁻¹) :=
      valGe_inv_of_val hden0 (by rw [padicValRat.of_nat])
    have hm := valGe_mul (Or.inr hdecomp) hinv
    refine valGe_of_le ?_ hm
    change 1 + (padicValNat p N.factorial : ℤ) + e ≤
      ((N * a / p : ℕ) : ℤ) + ((min (d + 1) T2 : ℕ) : ℤ) - 1 + (padicValNat p N.factorial : ℤ) +
      (((N * (a + p * j)) / p ^ (T2 + 1) : ℕ) : ℤ) - ((N / p : ℕ) : ℤ) + -(d : ℤ)
    have hNa_ge : N / p ≤ N * a / p := Nat.div_le_div_right (Nat.le_mul_of_pos_right N ha1)
    have hextra_ge : N / p ≤ (N * (a + p * j)) / p ^ (T2 + 1) := by
      have hm_ge : p ^ T2 ≤ a + p * j := Nat.pow_log_le_self p (by omega)
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      apply Nat.div_le_div_right
      exact (Nat.le_div_iff_mul_le (pow_pos hp.1.pos T2)).mpr (Nat.mul_le_mul_left N hm_ge)
    have hd_le_log : d ≤ Nat.log p N + T2 := by
      have hε_lt_N : ε < N := by
        have : N * a / p < N := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (Nat.mul_lt_mul_of_pos_left hap (by omega))
        omega
      have hj_lt : j < p ^ T2 := by rw [hT2_eq]; exact Nat.lt_pow_succ_log_self hp.1.one_lt j
      have hN_lt : N < p ^ (Nat.log p N + 1) := Nat.lt_pow_succ_log_self hp.1.one_lt N
      have hsum_lt : N * j + ε < p ^ (Nat.log p N + T2 + 1) := by
        have h1 : N * j + ε < N * (j + 1) := by nlinarith
        have h2 : N * (j + 1) ≤ N * p ^ T2 := Nat.mul_le_mul_left N hj_lt
        have h3 : N * p ^ T2 < p ^ (Nat.log p N + 1) * p ^ T2 :=
          Nat.mul_lt_mul_of_pos_right hN_lt (pow_pos hp.1.pos T2)
        have h4 : p ^ (Nat.log p N + 1) * p ^ T2 = p ^ (Nat.log p N + T2 + 1) := by
          rw [← pow_add]; congr 1; omega
        omega
      have hdvd : p ^ d ≤ N * j + ε := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have := (Nat.pow_lt_pow_iff_right hp.1.one_lt).mp (lt_of_le_of_lt hdvd hsum_lt)
      omega
    omega

/-! ### Section 2F: Dwork Telescoping (`eq:107`), Lemma 11 (`eq:110` & `eq:110U2`), and Three-Regime Main Congruence -/

/-- **Dwork's Combinatorial Telescoping Identity (`eq:107`)**:
for any `p ≥ 2`, `K < p ^ M`, `d : ℕ → ℚ`, and `f : ℕ → ℚ` with `f 0 = 0`,
`∑_{j ≤ K} d j * f j = ∑_{s < M} ∑_{m < p^(M-s), ¬ p ∣ m} (∑_{j ∈ [m p^s, (m+1) p^s), j ≤ K} d j) * (f (m p^s) - f ((m/p) p^(s+1)))`. -/
lemma dwork_telescoping {p K M : ℕ} (hp2 : 2 ≤ p) (hKM : K < p ^ M) (d f : ℕ → ℚ) (hf0 : f 0 = 0) :
    (∑ j ∈ Finset.range (K + 1), d j * f j) =
      ∑ s ∈ Finset.range M,
        ∑ m ∈ (Finset.range (p ^ (M - s))).filter (fun m => ¬ p ∣ m),
          (∑ j ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s), if j ≤ K then d j else 0) *
            (f (m * p ^ s) - f ((m / p) * p ^ (s + 1))) := by
  have hp : 0 < p := by omega
  -- Step 1: For each `j ≤ K`, telescope `f j = ∑_{s < M} (f ((j / p^s) * p^s) - f ((j / p^(s+1)) * p^(s+1)))`!
  have htel : ∀ j ∈ Finset.range (K + 1),
      f j = ∑ s ∈ Finset.range M, (f ((j / p ^ s) * p ^ s) - f ((j / p ^ (s + 1)) * p ^ (s + 1))) := by
    intro j hj
    have hj_lt : j < p ^ M := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hKM
    let g : ℕ → ℚ := fun s => f ((j / p ^ s) * p ^ s)
    have hsum : ∀ r : ℕ, (∑ s ∈ Finset.range r, (g s - g (s + 1))) = g 0 - g r := by
      intro r; induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsum M]
    simp only [g, pow_zero, Nat.div_one, mul_one, Nat.div_eq_of_lt hj_lt, zero_mul, hf0, sub_zero]
  have h1 : (∑ j ∈ Finset.range (K + 1), d j * f j) =
      ∑ s ∈ Finset.range M,
        ∑ j ∈ Finset.range (K + 1), d j * (f ((j / p ^ s) * p ^ s) - f ((j / p ^ (s + 1)) * p ^ (s + 1))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => by rw [htel j hj, Finset.mul_sum]
  rw [h1]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsM : s < M := Finset.mem_range.mp hs
  have hps : 0 < p ^ s := pow_pos hp s
  -- Step 2: Partition `j ∈ range (K + 1)` by `m = j / p^s ∈ range (p^(M - s))`!
  have hpart : (∑ j ∈ Finset.range (K + 1), d j * (f ((j / p ^ s) * p ^ s) - f ((j / p ^ (s + 1)) * p ^ (s + 1)))) =
      ∑ m ∈ Finset.range (p ^ (M - s)),
        (∑ j ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s), if j ≤ K then d j else 0) *
          (f (m * p ^ s) - f ((m / p) * p ^ (s + 1))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    -- Drop `¬ j ≤ K` terms from RHS:
    rw [← Finset.sum_filter_of_ne (p := fun x : (_ : ℕ) × ℕ => x.2 ≤ K)]
    · symm
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · rintro ⟨m, j⟩ hx
        exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hx).2)
      · rintro ⟨m1, j1⟩ h1 ⟨m2, j2⟩ h2 heq
        dsimp only at heq; subst heq
        have hI1 := Finset.mem_Ico.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2
        have hI2 := Finset.mem_Ico.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2
        dsimp only at hI1 hI2
        have hm1 : j1 / p ^ s = m1 := by
          have := (Nat.le_div_iff_mul_le hps).mpr hI1.1
          have := (Nat.div_lt_iff_lt_mul hps).mpr hI1.2; omega
        have hm2 : j1 / p ^ s = m2 := by
          have := (Nat.le_div_iff_mul_le hps).mpr hI2.1
          have := (Nat.div_lt_iff_lt_mul hps).mpr hI2.2; omega
        have hm : m1 = m2 := by omega
        subst hm; rfl
      · intro j hj
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj_lt : j < p ^ M := lt_of_le_of_lt hjK hKM
        have hq_lt : j / p ^ s < p ^ (M - s) := by
          rw [Nat.div_lt_iff_lt_mul hps, ← pow_add, Nat.sub_add_cancel (by omega)]; exact hj_lt
        refine ⟨⟨j / p ^ s, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr hq_lt, Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self j (p ^ s), ?_⟩⟩, hjK⟩, rfl⟩
        dsimp only
        have hlt := Nat.lt_div_mul_add (a := j) hps
        have hmul : (j / p ^ s + 1) * p ^ s = (j / p ^ s) * p ^ s + p ^ s := by ring
        omega
      · rintro ⟨m, j⟩ hx
        obtain ⟨hsig, hjK⟩ := Finset.mem_filter.mp hx
        have hI := Finset.mem_Ico.mp (Finset.mem_sigma.mp hsig).2
        dsimp only at hI hjK ⊢
        have hm : j / p ^ s = m := by
          have := (Nat.le_div_iff_mul_le hps).mpr hI.1
          have := (Nat.div_lt_iff_lt_mul hps).mpr hI.2; omega
        have hm' : j / p ^ (s + 1) = m / p := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul, hm]
        rw [if_pos hjK, hm, hm']
    · rintro ⟨m, j⟩ _ hne
      by_contra hnot; rw [if_neg hnot, zero_mul] at hne; exact hne rfl
  rw [hpart]
  -- Step 3: Filter to `¬ p ∣ m` (since `p ∣ m ⇒ m * p^s = (m / p) * p^(s + 1)` ⇒ factor = 0)!
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro m hm hnot
  have hdvd : p ∣ m := by
    by_contra hnd; exact hnot (Finset.mem_filter.mpr ⟨hm, hnd⟩)
  have heq : (m / p) * p ^ (s + 1) = m * p ^ s := by
    rw [pow_succ', ← mul_assoc, Nat.div_mul_cancel hdvd]
  rw [heq, sub_self, mul_zero]

/-- Section 6 harmonic difference split (`H_{L (b + j p) p^s} - H_{L j p^(s+1)}`):
equals `p^(-(s+1)) * (H_{L j + ⌊L b / p⌋} - H_{L j}) + R` with `ValGe p (-s) R`! -/
lemma harmonic_diff_split_pow {p L b j s : ℕ} [hp : Fact p.Prime] :
    ∃ R : ℚ, ValGe p (-(s : ℤ)) R ∧
      harmonic (L * (b + j * p) * p ^ s) - harmonic (L * j * p ^ (s + 1)) =
        (p : ℚ) ^ (-(s + 1 : ℤ)) * (harmonic (L * j + L * b / p) - harmonic (L * j)) + R := by
  have heq_arg : L * (b + j * p) * p ^ s = L * j * p ^ (s + 1) + L * b * p ^ s := by
    rw [pow_succ]; ring
  rw [heq_arg, harmonic_diff_eq_sum]
  set S := Finset.Icc 1 (L * b * p ^ s)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ε => p ^ (s + 1) ∣ ε)]
  refine ⟨∑ ε ∈ S.filter (fun ε => ¬ p ^ (s + 1) ∣ ε), ((L * j * p ^ (s + 1) + ε : ℕ) : ℚ)⁻¹, ?_, ?_⟩
  · refine valGe_sum _ _ fun ε hε => ?_
    obtain ⟨hI, hnd⟩ := Finset.mem_filter.mp hε; rw [Finset.mem_Icc] at hI
    have hv_le : padicValNat p (L * j * p ^ (s + 1) + ε) ≤ s := by
      by_contra hgt; push Not at hgt
      have hdvd : p ^ (s + 1) ∣ L * j * p ^ (s + 1) + ε :=
        dvd_trans (pow_dvd_pow p hgt) pow_padicValNat_dvd
      exact hnd ((Nat.dvd_add_right (dvd_mul_left _ _)).mp hdvd)
    have hden0 : ((L * j * p ^ (s + 1) + ε : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact valGe_inv_of_val hden0 (by rw [padicValRat.of_nat]; exact_mod_cast hv_le)
  · congr 1
    rw [harmonic_diff_eq_sum, Finset.mul_sum]
    symm
    have hps1 : 0 < p ^ (s + 1) := pow_pos hp.1.pos _
    refine Finset.sum_bij (fun t _ => t * p ^ (s + 1)) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_left _ _⟩
      have h1 : t * p ≤ L * b := (Nat.le_div_iff_mul_le hp.1.pos).mp ht.2
      calc t * p ^ (s + 1) = (t * p) * p ^ s := by rw [pow_succ']; ring
        _ ≤ (L * b) * p ^ s := Nat.mul_le_mul_right _ h1
    · intro t1 _ t2 _ h; exact mul_right_cancel₀ hps1.ne' h
    · intro ε hε
      obtain ⟨hI, ⟨t, rfl⟩⟩ := Finset.mem_filter.mp hε; rw [Finset.mem_Icc] at hI
      refine ⟨t, Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, by ring⟩
      rw [Nat.le_div_iff_mul_le hp.1.pos]
      have h1 : (t * p) * p ^ s ≤ (L * b) * p ^ s := by
        calc (t * p) * p ^ s = p ^ (s + 1) * t := by rw [pow_succ']; ring
          _ ≤ L * b * p ^ s := hI.2
      exact le_of_mul_le_mul_right h1 (pow_pos hp.1.pos s)
    · intro t _
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      have hrew : L * j * p ^ (s + 1) + t * p ^ (s + 1) = (L * j + t) * p ^ (s + 1) := by ring
      rw [hrew, Nat.cast_mul, mul_inv, Nat.cast_pow, ← zpow_natCast, ← zpow_neg]
      have : -((s + 1 : ℕ) : ℤ) = -(s + 1 : ℤ) := by push_cast; ring
      rw [this, mul_comm]

/-- **Regime C `m = 1` induction (`valGe_D_s_regimeC`)**:
for `p ≥ 3` prime, `2 ≤ N`, `ValGe p 1 (H_N - 1)`, and `e := min (2 + omegaKR p N) (v_p(H_N - 1))`:
`ValGe p (e - s) (H_{N * p^s} - H_{p^s})` for ALL `s : ℕ`! -/
lemma valGe_D_s_regimeC {p N : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hN2 : 2 ≤ N)
    (hpos : ValGe p 1 (harmonic N - 1))
    (h_lem32 : ∀ L, 2 ≤ L → ValGe 3 1 (harmonic L - 1) → (L = 66 ∨ L = 68) ∧ padicValRat 3 (harmonic L - 1) = 1)
    (h_W2_three : ∀ M, ValGe 3 2 ((3 : ℚ) * harmonic (M * 3) - harmonic M))
    (h_W_pow : ∀ (_hp5 : 5 ≤ p) (s : ℕ), 1 ≤ s → ∀ M,
      ValGe p (2 * s + 1 : ℕ) ((p : ℚ) * harmonic (M * p ^ s) - harmonic (M * p ^ (s - 1))))
    (h_congH2 : ∀ (_hp5 : 5 ≤ p),
      (3 ≤ padicValRat p (harmonic (p - 1)) ∨ N % p = 1 ∨ (N + 1) % p = 0) →
      ValGe p 4 ((p : ℚ) * (harmonic (N * p) - harmonic p) - (harmonic N - 1))) :
    ∀ s : ℕ, ValGe p (min (2 + omegaKR p N) (padicValRat p (harmonic N - 1)) - (s : ℤ))
      (harmonic (N * p ^ s) - harmonic (p ^ s)) := by
  set e : ℤ := min (2 + omegaKR p N) (padicValRat p (harmonic N - 1))
  have he_le3 : e ≤ 3 := by
    have : omegaKR p N ≤ 1 := by unfold omegaKR; split_ifs <;> omega
    dsimp only [e]; omega
  intro s
  induction s with
  | zero =>
    have hH1 : harmonic 1 = 1 := by simp [harmonic_eq_sum_Icc]
    simp only [pow_zero, mul_one, hH1, Nat.cast_zero, sub_zero]
    exact Or.inr (min_le_right _ _)
  | succ s ih =>
    -- Use `D(s+1) = p⁻¹ * D(s) + p⁻¹ * [ (p H_{N p^(s+1)} - H_{N p^s}) - (p H_{p^(s+1)} - H_{p^s}) ]`!
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
    have hsplit : harmonic (N * p ^ (s + 1)) - harmonic (p ^ (s + 1)) =
        (p : ℚ)⁻¹ * (harmonic (N * p ^ s) - harmonic (p ^ s)) +
        (p : ℚ)⁻¹ * (((p : ℚ) * harmonic (N * p ^ (s + 1)) - harmonic (N * p ^ s)) -
                     ((p : ℚ) * harmonic (p ^ (s + 1)) - harmonic (p ^ s))) := by
      field_simp [hp0]; ring
    rw [hsplit]
    have hpinv : ValGe p (-1) ((p : ℚ)⁻¹) := by
      simpa using valGe_inv_of_val hp0 (le_of_eq (padicValRat.self hp.1.one_lt))
    have hT1 : ValGe p (e - ((s + 1 : ℕ) : ℤ)) ((p : ℚ)⁻¹ * (harmonic (N * p ^ s) - harmonic (p ^ s))) := by
      have hm := valGe_mul hpinv ih
      have hexp : -1 + (e - (s : ℤ)) = e - ((s + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [hexp] at hm
    apply valGe_add hT1
    -- Show the bracket has `ValGe p (e - s)` so multiplying by `p⁻¹` gives `ValGe p (e - (s + 1))`!
    suffices hbr : ValGe p (e - (s : ℤ))
        (((p : ℚ) * harmonic (N * p ^ (s + 1)) - harmonic (N * p ^ s)) -
         ((p : ℚ) * harmonic (p ^ (s + 1)) - harmonic (p ^ s))) by
      have hm := valGe_mul hpinv hbr
      have hexp : -1 + (e - (s : ℤ)) = e - ((s + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [hexp] at hm
    by_cases hp_eq3 : p = 3
    · subst hp_eq3
      have he1 : e ≤ 1 := by
        have hv3 := (h_lem32 N hN2 hpos).2; dsimp only [e]; rw [hv3]; omega
      have h1 : ValGe 3 2 ((3 : ℚ) * harmonic (N * 3 ^ (s + 1)) - harmonic (N * 3 ^ s)) := by
        have := h_W2_three (N * 3 ^ s)
        simpa [pow_succ, mul_assoc] using this
      have h2 : ValGe 3 2 ((3 : ℚ) * harmonic (3 ^ (s + 1)) - harmonic (3 ^ s)) := by
        have := h_W2_three (3 ^ s)
        simpa [pow_succ] using this
      exact valGe_of_le (by omega) (valGe_sub h1 h2)
    · have hp5 : 5 ≤ p := by
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp.1 (by decide)
        omega
      rcases Nat.eq_zero_or_pos s with rfl | hs1
      · -- `s = 0`: need `ValGe p e (p * (H_{N * p} - H_p) - (H_N - 1))`!
        have hH1 : harmonic 1 = 1 := by simp [harmonic_eq_sum_Icc]
        simp only [zero_add, pow_zero, pow_one, mul_one, hH1, Nat.cast_zero, sub_zero]
        have hrew : ((p : ℚ) * harmonic (N * p) - harmonic N) - ((p : ℚ) * harmonic p - 1) =
            (p : ℚ) * (harmonic (N * p) - harmonic p) - (harmonic N - 1) := by ring
        rw [hrew]
        by_cases he3 : e ≤ 2
        · have h1 : ValGe p 3 ((p : ℚ) * harmonic (N * p) - harmonic N) := by
            simpa using h_W_pow hp5 1 (le_refl 1) N
          have h2 : ValGe p 3 ((p : ℚ) * harmonic p - 1) := by
            have := h_W_pow hp5 1 (le_refl 1) 1
            simpa [hH1] using this
          rw [← hrew]; exact valGe_of_le (by omega) (valGe_sub h1 h2)
        · have hom1 : omegaKR p N = 1 := by
            have hle := (show omegaKR p N ≤ 1 by unfold omegaKR; split_ifs <;> omega)
            dsimp only [e] at he3; omega
          have hcond : 3 ≤ padicValRat p (harmonic (p - 1)) ∨ N % p = 1 ∨ (N + 1) % p = 0 := by
            unfold omegaKR at hom1; split_ifs at hom1 with hc
            · exact hc
            · omega
          exact valGe_of_le (by omega) (h_congH2 hp5 hcond)
      · -- `s ≥ 1`: `p^2 ∣ N * p^(s + 1)` and `p^2 ∣ p^(s + 1)`, apply `lem_W3` (`s = 2`)!
        have h1 : ValGe p 5 ((p : ℚ) * harmonic (N * p ^ (s + 1)) - harmonic (N * p ^ s)) := by
          have := h_W_pow hp5 2 (by omega) (N * p ^ (s - 1))
          have ha1 : N * p ^ (s - 1) * p ^ 2 = N * p ^ (s + 1) := by
            rw [mul_assoc, ← pow_add]; congr 2; omega
          have ha2 : N * p ^ (s - 1) * p ^ (2 - 1) = N * p ^ s := by
            rw [mul_assoc, ← pow_add]; congr 2; omega
          rw [ha1, ha2] at this; simpa using this
        have h2 : ValGe p 5 ((p : ℚ) * harmonic (p ^ (s + 1)) - harmonic (p ^ s)) := by
          have := h_W_pow hp5 2 (by omega) (p ^ (s - 1))
          have ha1 : p ^ (s - 1) * p ^ 2 = p ^ (s + 1) := by rw [← pow_add]; congr 1; omega
          have ha2 : p ^ (s - 1) * p ^ (2 - 1) = p ^ s := by rw [← pow_add]; congr 1; omega
          rw [ha1, ha2] at this; simpa using this
        exact valGe_of_le (by omega) (valGe_sub h1 h2)

/-- Exact formula for `coeff (a + K * p) (A_N * substPowQ p B_N - C p * substPowQ p A_N * B_N)`! -/
lemma coeff_dwork_diff_eq {p N a K : ℕ} [hp : Fact p.Prime] (hap : a < p) :
    coeff (a + K * p)
      (PowerSeries.mk (BN N) *
          substPowQ p (PowerSeries.mk fun j => BN N j * (harmonic (N * j) - harmonic j)) -
       C (p : ℚ) * substPowQ p (PowerSeries.mk (BN N)) *
          PowerSeries.mk fun j => BN N j * (harmonic (N * j) - harmonic j)) =
      ∑ j ∈ Finset.range (K + 1),
        (BN N j * BN N (a + (K - j) * p) * (harmonic (N * j) - harmonic j) -
         (p : ℚ) * BN N (a + j * p) * BN N (K - j) * (harmonic (N * (a + j * p)) - harmonic (a + j * p))) := by
  rw [map_sub, PowerSeries.coeff_mul, mul_assoc, coeff_C_mul, PowerSeries.coeff_mul]
  -- Evaluate Term 1: `∑ (i, l) with i + l = a + K*p, p ∣ l` -> set `j = l / p`, `i = a + (K - j) * p`!
  have hT1 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (a + K * p),
      coeff q.1 (PowerSeries.mk (BN N)) *
        coeff q.2 (substPowQ p (PowerSeries.mk fun j => BN N j * (harmonic (N * j) - harmonic j)))) =
      ∑ j ∈ Finset.range (K + 1), BN N j * BN N (a + (K - j) * p) * (harmonic (N * j) - harmonic j) := by
    rw [← Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ => p ∣ q.2)]
    · refine Finset.sum_bij (fun q _ => q.2 / p) ?_ ?_ ?_ ?_
      · rintro ⟨i, l⟩ hq
        obtain ⟨ha, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hq
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp ha; dsimp only at hs ⊢
        rw [Nat.mul_div_cancel_left j hp.1.pos, Finset.mem_range]
        by_contra hge; nlinarith
      · rintro ⟨i1, l1⟩ h1 ⟨i2, l2⟩ h2 heq
        obtain ⟨ha1, ⟨j1, rfl⟩⟩ := Finset.mem_filter.mp h1
        obtain ⟨ha2, ⟨j2, rfl⟩⟩ := Finset.mem_filter.mp h2
        have hs1 := Finset.HasAntidiagonal.mem_antidiagonal.mp ha1
        have hs2 := Finset.HasAntidiagonal.mem_antidiagonal.mp ha2
        dsimp only at hs1 hs2 heq
        rw [Nat.mul_div_cancel_left j1 hp.1.pos, Nat.mul_div_cancel_left j2 hp.1.pos] at heq
        subst heq; ext <;> omega
      · intro j hj
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine ⟨(a + (K - j) * p, p * j), Finset.mem_filter.mpr
          ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ⟨j, rfl⟩⟩,
          by dsimp only; exact Nat.mul_div_cancel_left j hp.1.pos⟩
        dsimp only
        have : (K - j) * p + j * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hjK]
        linarith
      · rintro ⟨i, l⟩ hq
        obtain ⟨ha, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hq
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp ha; dsimp only at hs ⊢
        rw [coeff_mk, coeff_substPowQ, if_pos ⟨j, rfl⟩, Nat.mul_div_cancel_left j hp.1.pos, coeff_mk]
        have hjK : j ≤ K := by by_contra hgt; nlinarith
        have hi_eq : i = a + (K - j) * p := by
          have : (K - j) * p + j * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hjK]
          linarith
        rw [hi_eq]; ring
    · rintro ⟨i, l⟩ _ hne
      by_contra hnd; rw [coeff_substPowQ, if_neg hnd, mul_zero] at hne; exact hne rfl
  -- Evaluate Term 2: `∑ (i, l) with i + l = a + K*p, p ∣ i` -> set `j = K - i / p`, `l = a + j * p`!
  have hT2 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (a + K * p),
      coeff q.1 (substPowQ p (PowerSeries.mk (BN N))) *
        coeff q.2 (PowerSeries.mk fun j => BN N j * (harmonic (N * j) - harmonic j))) =
      ∑ j ∈ Finset.range (K + 1),
        BN N (a + j * p) * BN N (K - j) * (harmonic (N * (a + j * p)) - harmonic (a + j * p)) := by
    rw [← Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ => p ∣ q.1)]
    · refine Finset.sum_bij (fun q _ => K - q.1 / p) ?_ ?_ ?_ ?_
      · rintro ⟨i, l⟩ hq
        obtain ⟨ha, ⟨r, rfl⟩⟩ := Finset.mem_filter.mp hq
        dsimp only; rw [Nat.mul_div_cancel_left r hp.1.pos, Finset.mem_range]; omega
      · rintro ⟨i1, l1⟩ h1 ⟨i2, l2⟩ h2 heq
        obtain ⟨ha1, ⟨r1, rfl⟩⟩ := Finset.mem_filter.mp h1
        obtain ⟨ha2, ⟨r2, rfl⟩⟩ := Finset.mem_filter.mp h2
        have hs1 := Finset.HasAntidiagonal.mem_antidiagonal.mp ha1
        have hs2 := Finset.HasAntidiagonal.mem_antidiagonal.mp ha2
        dsimp only at hs1 hs2 heq
        rw [Nat.mul_div_cancel_left r1 hp.1.pos, Nat.mul_div_cancel_left r2 hp.1.pos] at heq
        have hr1 : r1 ≤ K := by by_contra hgt; nlinarith
        have hr2 : r2 ≤ K := by by_contra hgt; nlinarith
        have : r1 = r2 := by omega
        subst this; ext <;> omega
      · intro j hj
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine ⟨(p * (K - j), a + j * p), Finset.mem_filter.mpr
          ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ⟨K - j, rfl⟩⟩, ?_⟩
        · dsimp only
          have : (K - j) * p + j * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hjK]
          linarith
        · dsimp only; rw [Nat.mul_div_cancel_left _ hp.1.pos]; omega
      · rintro ⟨i, l⟩ hq
        obtain ⟨ha, ⟨r, rfl⟩⟩ := Finset.mem_filter.mp hq
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp ha; dsimp only at hs ⊢
        rw [coeff_substPowQ, if_pos ⟨r, rfl⟩, Nat.mul_div_cancel_left r hp.1.pos, coeff_mk, coeff_mk]
        have hrK : r ≤ K := by by_contra hgt; nlinarith
        have hl_eq : l = a + (K - r) * p := by
          have : (K - r) * p + r * p = K * p := by rw [← add_mul, Nat.sub_add_cancel hrK]
          linarith
        rw [hl_eq, show K - (K - r) = r by omega]; ring
    · rintro ⟨i, l⟩ _ hne
      by_contra hnd; rw [coeff_substPowQ, if_neg hnd, zero_mul] at hne; exact hne rfl
  rw [hT1, hT2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Three-Regime Master Congruence (`C_tilde_valGe`)**:
given `dwork_S_val` (Part 1) and the harmonic/Wolstenholme lemmas (Part 2A),
for ALL `N ≥ 2`, ALL primes `p`, and ALL `m ≥ 1`:
`coeff m (A_N * substPowQ p B_N - C p * substPowQ p A_N * B_N) ∈ p^(1 + τ_p) ℤ_(p)`! -/
theorem C_tilde_valGe {p N m : ℕ} [hp : Fact p.Prime] (hN2 : 2 ≤ N) (hm1 : 1 ≤ m)
    -- Hypotheses from Part 1:
    (hBN_zero : ∀ k, ValGe p 0 (BN N k))
    (hBN_fac : ∀ k, 1 ≤ k → ValGe p (padicValNat p N.factorial) (BN N k))
    (hBN_mul_pow : ∀ k s, padicValRat p (BN N (k * p ^ s)) = padicValRat p (BN N k))
    (hS_val : ∀ a K s r, a < p → ValGe p ((s + 1 : ℕ) + padicValRat p (BN N r)) (S_dwork N a K s p r))
    -- Hypotheses from Part 2A:
    (h_eqJ : ∀ J, ValGe p 1 ((p : ℚ) * harmonic J - harmonic (J / p)))
    (h_neg_log : ∀ J, ValGe p (-(Nat.log p J : ℤ)) (harmonic J))
    (h_div_sub1 : ∀ J, ValGe p 1 (harmonic J - 1) → ValGe p 1 (harmonic (J / p)))
    (h_two : ∀ L, 1 ≤ L → padicValRat 2 (harmonic L) = -(Nat.log 2 L : ℤ))
    (h_lem32 : ∀ L, 2 ≤ L → ValGe 3 1 (harmonic L - 1) → (L = 66 ∨ L = 68) ∧ padicValRat 3 (harmonic L - 1) = 1)
    (h_lem52 : ∀ L, 2 ≤ L → ValGe 5 1 (harmonic L - 1) → (L = 3 ∨ L = 21 ∨ L = 23) ∧ padicValRat 5 (harmonic L - 1) = 1)
    (h_plt : p ≤ N → ValGe p 1 (harmonic N - 1) → 3 ≤ p ∧ 4 * p ≤ N ∧ (p ≠ 5 → 6 * p ≤ N))
    (h_W2_three : ∀ M, ValGe 3 2 ((3 : ℚ) * harmonic (M * 3) - harmonic M))
    (h_W_pow : ∀ (_hp5 : 5 ≤ p) (s : ℕ), 1 ≤ s → ∀ M,
      ValGe p (2 * s + 1 : ℕ) ((p : ℚ) * harmonic (M * p ^ s) - harmonic (M * p ^ (s - 1))))
    (h_congH2 : ∀ (_hp5 : 5 ≤ p),
      (3 ≤ padicValRat p (harmonic (p - 1)) ∨ N % p = 1 ∨ (N + 1) % p = 0) →
      ValGe p 4 ((p : ℚ) * (harmonic (N * p) - harmonic p) - (harmonic N - 1))) :
    ValGe p (1 + if p ≤ N then
        (padicValNat p N.factorial : ℤ) + min (2 + omegaKR p N) (padicValRat p (harmonic N - 1))
      else 0)
      (coeff m
        (PowerSeries.mk (BN N) *
            substPowQ p (PowerSeries.mk fun j => BN N j * (harmonic (N * j) - harmonic j)) -
         C (p : ℚ) * substPowQ p (PowerSeries.mk (BN N)) *
            PowerSeries.mk fun j => BN N j * (harmonic (N * j) - harmonic j))) := by
  set a := m % p
  set K := m / p
  have hap : a < p := Nat.mod_lt m hp.1.pos
  have hm_eq : m = a + K * p := by have := Nat.div_add_mod m p; dsimp only [a, K]; linarith
  rw [hm_eq, coeff_dwork_diff_eq hap]
  -- Helper: Theorem 2 / Regime A+B decomposition for a single `L ∈ {1, N}`:
  -- `C_L(a + K p) := ∑_{j=0}^K (BN j * BN (a + (K-j) p) * H_{L j} - p * BN (a + j p) * BN (K-j) * H_{L (a + j p)})`
  let CL : ℕ → ℚ := fun L =>
    ∑ j ∈ Finset.range (K + 1),
      (BN N j * BN N (a + (K - j) * p) * harmonic (L * j) -
       (p : ℚ) * BN N (a + j * p) * BN N (K - j) * harmonic (L * (a + j * p)))
  have hC_sub : (∑ j ∈ Finset.range (K + 1),
      (BN N j * BN N (a + (K - j) * p) * (harmonic (N * j) - harmonic j) -
       (p : ℚ) * BN N (a + j * p) * BN N (K - j) * (harmonic (N * (a + j * p)) - harmonic (a + j * p)))) =
      CL N - CL 1 := by
    dsimp only [CL]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [one_mul]; ring
  -- Generic `CL` 3-term split (valid for any `L ≥ 1`):
  have hCL_split : ∀ L : ℕ, CL L =
      -(∑ j ∈ Finset.range (K + 1),
          BN N (a + j * p) * BN N (K - j) * ((p : ℚ) * harmonic (L * (a + j * p)) - harmonic (L * j + L * a / p))) -
      (∑ j ∈ Finset.range (K + 1),
          BN N (a + j * p) * BN N (K - j) * (harmonic (L * j + L * a / p) - harmonic (L * j))) -
      (∑ j ∈ Finset.range (K + 1),
          (BN N (a + j * p) * BN N (K - j) - BN N j * BN N (a + (K - j) * p)) * harmonic (L * j)) := by
    intro L; dsimp only [CL]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Generic `L * (a + j * p) / p = L * j + L * a / p`:
  have hdiv_L : ∀ L j : ℕ, L * (a + j * p) / p = L * j + L * a / p := by
    intro L j
    rw [mul_add, show L * (j * p) = (L * j) * p by ring,
      Nat.add_div_of_dvd_left (dvd_mul_left p (L * j)), Nat.mul_div_cancel _ hp.1.pos, add_comm]
  -- Split into Regime A (`N < p`), Regime B (`p ≤ N` and `¬ ValGe p 1 (H_N - 1)`), Regime C (`p ≤ N` and `ValGe p 1 (H_N - 1)`):
  by_cases hpN : p ≤ N
  · rw [if_pos hpN]
    by_cases hC : ValGe p 1 (harmonic N - 1)
    · -- ==================== REGIME C (`p ≤ N`, `v_p(H_N - 1) ≥ 1`) ====================
      set e : ℤ := min (2 + omegaKR p N) (padicValRat p (harmonic N - 1))
      have he_le3 : e ≤ 3 := by
        have : omegaKR p N ≤ 1 := by unfold omegaKR; split_ifs <;> omega
        dsimp only [e]; omega
      have hplt := h_plt hpN hC
      have hp3 : 3 ≤ p := hplt.1
      have h4p : 4 * p ≤ N := hplt.2.1
      have hNdiv4 : 4 ≤ N / p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by linarith)
      have hvNf4 : 4 ≤ padicValNat p N.factorial := by
        have h1 : N / p ≤ padicValNat p N.factorial := by
          have hb : Nat.log p N < Nat.log p N + 2 := by omega
          rw [padicValNat_factorial hb]
          have hmem : 1 ∈ Finset.Ico 1 (Nat.log p N + 2) := Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
          have hle := Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) hmem
          simpa [pow_one] using hle
        omega
      -- Special case `a + K * p = 1` (i.e. `K = 0, a = 1`):
      rcases (show a + K * p = 1 ∨ 2 ≤ a + K * p by omega) with hm1' | hm2
      · have hK0 : K = 0 := by
          by_contra hne
          have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hne
          have hp2 := hp.1.two_le
          nlinarith
        have ha1 : a = 1 := by rw [hK0] at hm1'; omega
        have hH1 : harmonic 1 = 1 := by simp [harmonic_eq_sum_Icc]
        rw [hK0, ha1]
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, zero_mul, add_zero,
          mul_zero, mul_one, harmonic_zero, sub_self, zero_sub, BN_zero, BN_one, hH1]
        have h1 : ValGe p 1 (p : ℚ) := by right; rw [padicValRat.self hp.1.one_lt]
        have h2 : ValGe p (padicValNat p N.factorial) (N.factorial : ℚ) := by right; rw [padicValRat.of_nat]
        have h3 : ValGe p e (harmonic N - 1) := Or.inr (min_le_right _ _)
        have hprod := valGe_neg (valGe_mul (valGe_mul h1 h2) h3)
        have hexp : 1 + (padicValNat p N.factorial : ℤ) + e =
            1 + ((padicValNat p N.factorial : ℤ) + min (2 + omegaKR p N) (padicValRat p (harmonic N - 1))) := by
          dsimp only [e]; ring
        rwa [hexp] at hprod
      · -- General Regime C case `a + K * p ≥ 2`!
        -- Rewrite `C̃ = -TermI - TermII - TermIII` directly!
        have hsplitC : (∑ j ∈ Finset.range (K + 1),
            (BN N j * BN N (a + (K - j) * p) * (harmonic (N * j) - harmonic j) -
             (p : ℚ) * BN N (a + j * p) * BN N (K - j) * (harmonic (N * (a + j * p)) - harmonic (a + j * p)))) =
          -(∑ j ∈ Finset.range (K + 1),
              BN N (a + j * p) * BN N (K - j) *
                ((p : ℚ) * (harmonic (N * (a + j * p)) - harmonic (a + j * p)) -
                 (harmonic (N * j + N * a / p) - harmonic j))) -
          (∑ j ∈ Finset.range (K + 1),
              BN N (a + j * p) * BN N (K - j) * (harmonic (N * j + N * a / p) - harmonic (N * j))) -
          (∑ j ∈ Finset.range (K + 1),
              (BN N (a + j * p) * BN N (K - j) - BN N j * BN N (a + (K - j) * p)) *
                (harmonic (N * j) - harmonic j)) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplitC]
        set tgt : ℤ := 1 + ((padicValNat p N.factorial : ℤ) + e)
        apply valGe_sub; apply valGe_sub; apply valGe_neg
        · -- **Term I**: each summand `j ∈ 0..K` has `ValGe p tgt`!
          refine valGe_sum _ _ fun j hj => ?_
          have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hbr_ge1 : ValGe p 1
              ((p : ℚ) * (harmonic (N * (a + j * p)) - harmonic (a + j * p)) -
               (harmonic (N * j + N * a / p) - harmonic j)) := by
            have heq : (p : ℚ) * (harmonic (N * (a + j * p)) - harmonic (a + j * p)) -
                (harmonic (N * j + N * a / p) - harmonic j) =
                ((p : ℚ) * harmonic (N * (a + j * p)) - harmonic (N * (a + j * p) / p)) -
                ((p : ℚ) * harmonic (a + j * p) - harmonic ((a + j * p) / p)) := by
              rw [hdiv_L N j, show (a + j * p) / p = j by
                rw [Nat.add_div_of_dvd_left (dvd_mul_left p j), Nat.div_eq_of_lt hap,
                  Nat.mul_div_cancel _ hp.1.pos, zero_add]]
              ring
            rw [heq]; exact valGe_sub (h_eqJ _) (h_eqJ _)
          rcases Nat.eq_zero_or_pos a with ha0 | ha1
          · -- `a = 0`:
            rw [ha0]
            rcases Nat.eq_zero_or_pos j with rfl | hj1
            · simp [harmonic_zero, valGe_zero]
            · by_cases hj_lt : j < K
              · -- `1 ≤ j < K`: BOTH `BN(jp)` and `BN(K-j)` contribute `v_p(N!) ≥ 4`!
                have h1 : ValGe p (padicValNat p N.factorial) (BN N (0 + j * p)) :=
                  hBN_fac (0 + j * p) (by nlinarith [hp.1.pos])
                have h2 : ValGe p (padicValNat p N.factorial) (BN N (K - j)) := hBN_fac (K - j) (by omega)
                have h3 : ValGe p 1 ((p : ℚ) * (harmonic (N * (0 + j * p)) - harmonic (0 + j * p)) -
                    (harmonic (N * j + N * 0 / p) - harmonic j)) := by simpa [ha0] using hbr_ge1
                have hm_val := valGe_mul (valGe_mul h1 h2) h3
                refine valGe_of_le ?_ hm_val
                dsimp only [tgt]; omega
              · -- `j = K ≥ 1`: write `K = p^r * h` with `¬ p ∣ h`!
                have hj_eq : K = j := by omega
                rw [hj_eq]
                simp only [zero_add, Nat.sub_self, BN_zero, mul_one, mul_zero, Nat.zero_div, add_zero]
                set r := padicValNat p j
                set h := j / p ^ r
                have hj_decomp : j = h * p ^ r := by rw [mul_comm]; exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
                have hj_ne0 : j ≠ 0 := by omega
                have hnd_h : ¬ p ∣ h := by
                  dsimp only [h, r]
                  simpa [Nat.factorization_def j hp.1] using Nat.not_dvd_ordCompl hp.1 hj_ne0
                have hh1 : 1 ≤ h := by
                  rcases Nat.eq_zero_or_pos h with hh0 | hhpos
                  · rw [hh0, zero_mul] at hj_decomp; omega
                  · exact hhpos
                by_cases hh2 : 2 ≤ h
                · -- `h ≥ 2`: `cor_C1` gives `v_p(BN(j * p)) = v_p(BN h) ≥ ⌊N/p⌋ + v_p(N!) ≥ 4 + v_p(N!)`!
                  have hv_BN : ((N / p : ℕ) : ℤ) + (padicValNat p N.factorial : ℤ) ≤ padicValRat p (BN N (j * p)) := by
                    have h1 : padicValRat p (BN N (j * p)) = padicValRat p (BN N h) := by
                      rw [hj_decomp, mul_assoc, ← pow_succ]; exact hBN_mul_pow h (r + 1)
                    rw [h1]; exact cor_C1 (by omega) hh2 hnd_h
                  have h3 : ValGe p 1 ((p : ℚ) * (harmonic (N * (j * p)) - harmonic (j * p)) - (harmonic (N * j) - harmonic j)) := by
                    simpa [ha0] using hbr_ge1
                  exact valGe_of_le (by dsimp only [tgt]; omega) (valGe_mul (Or.inr hv_BN) h3)
                · -- `h = 1`, so `j = p ^ r`:
                  have hh_eq1 : h = 1 := by omega
                  rw [hh_eq1, one_mul] at hj_decomp
                  have hBN_j : ValGe p (padicValNat p N.factorial) (BN N (j * p)) :=
                    hBN_fac (j * p) (by nlinarith [hp.1.pos])
                  -- Show bracket has `ValGe p (1 + e)`!
                  suffices hbr : ValGe p (1 + e)
                      ((p : ℚ) * (harmonic (N * (j * p)) - harmonic (j * p)) - (harmonic (N * j) - harmonic j)) by
                    exact valGe_of_le (by dsimp only [tgt]; omega) (valGe_mul hBN_j hbr)
                  have hrew_br : (p : ℚ) * (harmonic (N * (j * p)) - harmonic (j * p)) - (harmonic (N * j) - harmonic j) =
                      ((p : ℚ) * harmonic (N * j * p) - harmonic (N * j)) - ((p : ℚ) * harmonic (j * p) - harmonic j) := by
                    rw [mul_assoc]; ring
                  by_cases hp_eq3 : p = 3
                  · subst hp_eq3
                    have he1 : e ≤ 1 := by have hv3 := (h_lem32 N hN2 hC).2; dsimp only [e]; rw [hv3]; omega
                    rw [hrew_br]
                    exact valGe_of_le (by omega) (valGe_sub (h_W2_three (N * j)) (h_W2_three j))
                  · have hp5 : 5 ≤ p := by
                      have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp.1 (by decide)
                      omega
                    rcases Nat.eq_zero_or_pos r with hr0 | hr1
                    · -- `r = 0`, so `j = 1`: `p * (H_{N * p} - H_p) - (H_N - 1)`!
                      rw [hr0, pow_zero] at hj_decomp; rw [hj_decomp, one_mul, mul_one]
                      have hH1 : harmonic 1 = 1 := by simp [harmonic_eq_sum_Icc]
                      rw [hH1]
                      by_cases he2 : e ≤ 2
                      · have h1 : ValGe p 3 ((p : ℚ) * harmonic (N * p) - harmonic N) := by
                          simpa using h_W_pow hp5 1 (le_refl 1) N
                        have h2 : ValGe p 3 ((p : ℚ) * harmonic p - 1) := by
                          have := h_W_pow hp5 1 (le_refl 1) 1; simpa [hH1] using this
                        have hsub := valGe_sub h1 h2
                        have hre : ((p : ℚ) * harmonic (N * p) - harmonic N) - ((p : ℚ) * harmonic p - 1) =
                            (p : ℚ) * (harmonic (N * p) - harmonic p) - (harmonic N - 1) := by ring
                        rw [hre] at hsub; exact valGe_of_le (by omega) hsub
                      · have hom1 : omegaKR p N = 1 := by
                          have hle : omegaKR p N ≤ 1 := by unfold omegaKR; split_ifs <;> omega
                          dsimp only [e] at he2; omega
                        have hcond : 3 ≤ padicValRat p (harmonic (p - 1)) ∨ N % p = 1 ∨ (N + 1) % p = 0 := by
                          unfold omegaKR at hom1; split_ifs at hom1 with hc
                          · exact hc
                          · omega
                        exact valGe_of_le (by omega) (h_congH2 hp5 hcond)
                    · -- `r ≥ 1`: `p^2 ∣ N * j * p` and `p^2 ∣ j * p` -> `lem_W3` (`s = 2`)!
                      rw [hrew_br]
                      have h1 : ValGe p 5 ((p : ℚ) * harmonic (N * j * p) - harmonic (N * j)) := by
                        have := h_W_pow hp5 2 (by omega) (N * p ^ (r - 1))
                        have ha1 : N * p ^ (r - 1) * p ^ 2 = N * j * p := by
                          rw [hj_decomp, mul_assoc N (p ^ (r - 1)), ← pow_add, mul_assoc N (p ^ r), ← pow_succ]
                          congr 2; omega
                        have ha2 : N * p ^ (r - 1) * p ^ (2 - 1) = N * j := by
                          rw [hj_decomp, mul_assoc, ← pow_add]; congr 2; omega
                        rw [ha1, ha2] at this; simpa using this
                      have h2 : ValGe p 5 ((p : ℚ) * harmonic (j * p) - harmonic j) := by
                        have := h_W_pow hp5 2 (by omega) (p ^ (r - 1))
                        have ha1 : p ^ (r - 1) * p ^ 2 = j * p := by
                          rw [hj_decomp, ← pow_add, ← pow_succ]; congr 1; omega
                        have ha2 : p ^ (r - 1) * p ^ (2 - 1) = j := by
                          rw [hj_decomp, ← pow_add]; congr 1; omega
                        rw [ha1, ha2] at this; simpa using this
                      exact valGe_of_le (by omega) (valGe_sub h1 h2)
          · -- `a ≥ 1`:
            by_cases hm_ge2 : 2 ≤ a + j * p
            · -- `a + j * p ≥ 2` and `¬ p ∣ (a + j * p)`: `cor_C1` gives `≥ 4 + v_p(N!)`!
              have hnd : ¬ p ∣ a + j * p := fun hd => by
                have hda : p ∣ a := (Nat.dvd_add_left (dvd_mul_left p j)).mp hd
                have := Nat.le_of_dvd ha1 hda; omega
              have hv_BN := cor_C1 (p := p) (N := N) (by omega) hm_ge2 hnd
              exact valGe_of_le (by dsimp only [tgt]; omega)
                (valGe_mul (valGe_mul (Or.inr hv_BN) (hBN_zero (K - j))) hbr_ge1)
            · -- `a = 1, j = 0`: since `a + K * p ≥ 2`, `K ≥ 1`, so `BN N 1 * BN N K` has `v_p ≥ 2 * v_p(N!) ≥ 4 + v_p(N!)`!
              have ha_eq1 : a = 1 := by omega
              have hj0 : j = 0 := by
                by_contra hne
                have hj1 : 1 ≤ j := by omega
                have hp2 := hp.1.two_le; nlinarith
              have hK1 : 1 ≤ K := by
                by_contra h0
                have hK0 : K = 0 := by omega
                rw [hK0] at hm2; omega
              have h1 : ValGe p (padicValNat p N.factorial) (BN N (a + j * p)) := hBN_fac _ (by omega)
              have h2 : ValGe p (padicValNat p N.factorial) (BN N (K - j)) := hBN_fac _ (by omega)
              exact valGe_of_le (by dsimp only [tgt]; omega) (valGe_mul (valGe_mul h1 h2) hbr_ge1)
        · -- **Term II**: each summand `BN(a+jp) * BN(K-j) * (H_{Nj + ⌊Na/p⌋} - H_{Nj})` has `ValGe p tgt`!
          refine valGe_sum _ _ fun j hj => ?_
          have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          by_cases haj : 2 ≤ a ∨ 1 ≤ j
          · have h12 := lem12_regimeC hN2 hpN hap haj hC h_lem32 h_lem52 hplt h_neg_log
            have hrew : BN N (a + j * p) * BN N (K - j) * (harmonic (N * j + N * a / p) - harmonic (N * j)) =
                BN N (K - j) * (BN N (a + p * j) * (harmonic (N * j + N * a / p) - harmonic (N * j))) := by
              rw [mul_comm j p]; ring
            rw [hrew]
            exact valGe_of_le (by dsimp only [tgt, e]; omega) (valGe_mul (hBN_zero (K - j)) h12)
          · -- `a ≤ 1` and `j = 0`:
            have hj0 : j = 0 := by omega
            subst hj0
            rcases (show a = 0 ∨ a = 1 by omega) with ha0 | ha1
            · simp [ha0, valGe_zero]
            · -- `a = 1, j = 0`: since `a + K * p ≥ 2`, `K ≥ 1`!
              -- `BN N 1 * BN N K * H_{N / p}`: `v_p(N!) + v_p(N!) + 1 ≥ 5 + v_p(N!) ≥ tgt`!
              have hK1 : 1 ≤ K := by
                by_contra h0
                have hK0 : K = 0 := by omega
                rw [hK0] at hm2; omega
              simp only [ha1, zero_mul, add_zero, zero_add, Nat.sub_zero, mul_zero, mul_one, harmonic_zero, sub_zero]
              have h1 : ValGe p (padicValNat p N.factorial) (BN N 1) := hBN_fac 1 (le_refl 1)
              have h2 : ValGe p (padicValNat p N.factorial) (BN N K) := hBN_fac K hK1
              have h3 : ValGe p 1 (harmonic (N / p)) := h_div_sub1 N hC
              have hm_val := valGe_mul (valGe_mul h1 h2) h3
              refine valGe_of_le ?_ hm_val
              dsimp only [tgt]; omega
        · -- **Term III**: Dwork telescoping + `dwork_S_val` + Upgraded Lemma 11 (`m = 1` & `m ≥ 2`)!
          set M := Nat.log p K + 1
          have hKM : K < p ^ M := Nat.lt_pow_succ_log_self hp.1.one_lt K
          rw [dwork_telescoping hp.1.two_le hKM _ (fun j => harmonic (N * j) - harmonic j) (by simp)]
          refine valGe_sum _ _ fun s _ => valGe_sum _ _ fun r hr => ?_
          have hnd_r := (Finset.mem_filter.mp hr).2
          have hr1 : 1 ≤ r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0; exact hnd_r (dvd_zero p)
          have hS : ValGe p ((s + 1 : ℕ) + padicValRat p (BN N r)) (S_dwork N a K s p r) := hS_val a K s r hap
          change ValGe p tgt (S_dwork N a K s p r *
            ((harmonic (N * (r * p ^ s)) - harmonic (r * p ^ s)) -
             (harmonic (N * (r / p * p ^ (s + 1))) - harmonic (r / p * p ^ (s + 1)))))
          -- Prove `BN N r * bracket ∈ p^(e + v_p(N!) - s) ℤ_(p)` (hence `v_p(bracket) ≥ e + v_p(N!) - s - v_p(BN N r)`)!
          suffices hlem11 : ValGe p (e + (padicValNat p N.factorial : ℤ) - (s : ℤ))
              (BN N r * ((harmonic (N * (r * p ^ s)) - harmonic (r * p ^ s)) -
                         (harmonic (N * (r / p * p ^ (s + 1))) - harmonic (r / p * p ^ (s + 1))))) by
            have hbr : ValGe p (e + (padicValNat p N.factorial : ℤ) - (s : ℤ) - padicValRat p (BN N r))
                ((harmonic (N * (r * p ^ s)) - harmonic (r * p ^ s)) -
                 (harmonic (N * (r / p * p ^ (s + 1))) - harmonic (r / p * p ^ (s + 1)))) := by
              have hdiv := valGe_div_of_val hlem11 (BN_ne_zero N r) (le_refl _)
              rwa [mul_div_cancel_left₀ _ (BN_ne_zero N r)] at hdiv
            have hm := valGe_mul hS hbr
            exact valGe_of_le (by dsimp only [tgt]; push_cast; omega) hm
          by_cases hr_eq1 : r = 1
          · -- `r = 1`: `1 / p = 0`, apply `valGe_D_s_regimeC`!
            subst hr_eq1
            have hdiv0 : 1 / p = 0 := Nat.div_eq_of_lt hp.1.one_lt
            simp only [one_mul, hdiv0, zero_mul, mul_zero, harmonic_zero, sub_self, sub_zero, BN_one]
            have hD : ValGe p (e - (s : ℤ)) (harmonic (N * p ^ s) - harmonic (p ^ s)) :=
              valGe_D_s_regimeC hp3 hN2 hC h_lem32 h_W2_three h_W_pow h_congH2 s
            have hNf : ValGe p (padicValNat p N.factorial) (N.factorial : ℚ) := by right; rw [padicValRat.of_nat]
            exact valGe_of_le (by omega) (valGe_mul hNf hD)
          · -- `r ≥ 2`, `¬ p ∣ r`: write `r = b + q * p`, split using `harmonic_diff_split_pow` + `lem12_regimeC` + `cor_C1`!
            have hr2 : 2 ≤ r := by omega
            set b := r % p
            set q := r / p
            have hb1 : 1 ≤ b := by by_contra h0; exact hnd_r (Nat.dvd_of_mod_eq_zero (by omega))
            have hbp : b < p := Nat.mod_lt r hp.1.pos
            have hr_eq : r = b + q * p := by have := Nat.div_add_mod r p; dsimp only [b, q]; linarith
            have hbq : 2 ≤ b ∨ 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with hq0 | hqpos
              · left; rw [hq0, zero_mul, add_zero] at hr_eq; omega
              · right; exact hqpos
            have hC1 := cor_C1 (p := p) (N := N) (by omega) hr2 hnd_r
            -- Split `N` part and `1` part via `harmonic_diff_split_pow`:
            obtain ⟨RN, hRN_val, hRN_eq⟩ := harmonic_diff_split_pow (p := p) (L := N) (b := b) (j := q) (s := s)
            obtain ⟨R1, hR1_val, hR1_eq⟩ := harmonic_diff_split_pow (p := p) (L := 1) (b := b) (j := q) (s := s)
            have h1_zero : 1 * b / p = 0 := by rw [one_mul]; exact Nat.div_eq_of_lt hbp
            rw [h1_zero, add_zero, sub_self, mul_zero, zero_add] at hR1_eq
            have hbr_eq : (harmonic (N * (r * p ^ s)) - harmonic (r * p ^ s)) -
                (harmonic (N * (q * p ^ (s + 1))) - harmonic (q * p ^ (s + 1))) =
                (p : ℚ) ^ (-(s + 1 : ℤ)) * (harmonic (N * q + N * b / p) - harmonic (N * q)) + (RN - R1) := by
              have h1 : N * (r * p ^ s) = N * (b + q * p) * p ^ s := by rw [hr_eq]; ring
              have h2 : r * p ^ s = 1 * (b + q * p) * p ^ s := by rw [hr_eq]; ring
              have h3 : N * (q * p ^ (s + 1)) = N * q * p ^ (s + 1) := by ring
              have h4 : q * p ^ (s + 1) = 1 * q * p ^ (s + 1) := by ring
              rw [h1, h2, h3, h4]; linarith
            rw [hbr_eq, mul_add]
            apply valGe_add
            · have h12 := lem12_regimeC hN2 hpN hbp hbq hC h_lem32 h_lem52 hplt h_neg_log
              rw [show b + p * q = r by rw [hr_eq]; ring] at h12
              have hrew : BN N r * ((p : ℚ) ^ (-(s + 1 : ℤ)) * (harmonic (N * q + N * b / p) - harmonic (N * q))) =
                  (p : ℚ) ^ (-(s + 1 : ℤ)) * (BN N r * (harmonic (N * q + N * b / p) - harmonic (N * q))) := by ring
              rw [hrew]
              have hm := valGe_mul (valGe_zpow_prime (p := p) (-(s + 1 : ℤ))) h12
              exact valGe_of_le (by dsimp only [e]; omega) hm
            · have hm := valGe_mul (Or.inr hC1) (valGe_sub hRN_val hR1_val)
              exact valGe_of_le (by omega) hm
    · -- ==================== REGIME B (`p ≤ N`, `v_p(H_N - 1) ≤ 0`) ====================
      have hHN1_ne : harmonic N - 1 ≠ 0 := by
        have hpos : 0 < harmonic N - 1 := by
          rw [harmonic_eq_sum_Icc]
          have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
          have h2 : (2 : ℕ) ∈ (Finset.Icc 1 N).erase 1 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_Icc.mpr ⟨by decide, hN2⟩⟩
          rw [← Finset.add_sum_erase _ _ h1]
          simp only [Nat.cast_one, inv_one, add_sub_cancel_left]
          exact Finset.sum_pos (fun k hk => by have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1; positivity) ⟨2, h2⟩
        exact hpos.ne'
      have hle0 : padicValRat p (harmonic N - 1) ≤ 0 := by
        by_contra hgt; push Not at hgt; exact hC (Or.inr hgt)
      -- Prove `min (2 + omegaKR p N) (v_p(H_N - 1)) = min 0 (v_p(H_N))`!
      have hmin_eq : min (2 + omegaKR p N) (padicValRat p (harmonic N - 1)) = min 0 (padicValRat p (harmonic N)) := by
        have hom_nonneg : 0 ≤ omegaKR p N := by unfold omegaKR; split_ifs <;> omega
        rw [min_eq_right (by omega : padicValRat p (harmonic N - 1) ≤ 2 + omegaKR p N)]
        by_cases hneg : padicValRat p (harmonic N) < 0
        · rw [min_eq_right hneg.le]
          have hHN_ne : harmonic N ≠ 0 := by
            intro h0; rw [h0, padicValRat.zero] at hneg; omega
          have hy : ValGe p (padicValRat p (harmonic N) + 1) (-1 : ℚ) := by right; simp; omega
          rw [sub_eq_add_neg, (padicValRat_add_eq_left_of_valGe hHN_ne hy).2]
        · push Not at hneg
          rw [min_eq_left hneg]
          have hsub0 : ValGe p 0 (harmonic N - 1) := valGe_sub (Or.inr hneg) valGe_one
          have hge0 : 0 ≤ padicValRat p (harmonic N - 1) := (valGe_iff_of_ne_zero hHN1_ne).mp hsub0
          omega
      rw [hmin_eq, hC_sub]
      set Θ : ℤ := min 0 (padicValRat p (harmonic N))
      set tgt : ℤ := 1 + ((padicValNat p N.factorial : ℤ) + Θ)
      have hΘ_le0 : Θ ≤ 0 := min_le_left _ _
      -- Apply Theorem 2 (`CL N ∈ p^(1 + v_p(N!) + Θ)` and `CL 1 ∈ p^(1 + v_p(N!)) ⊆ p^tgt`)!
      apply valGe_sub
      · -- `CL N`:
        rw [hCL_split N]
        apply valGe_sub; apply valGe_sub; apply valGe_neg
        · -- Term I_N: `BN(a+jp) * BN(K-j) * (p H_{N(a+jp)} - H_{Nj + ⌊Na/p⌋})`, note `a + j*p ≥ 1 ∨ K - j ≥ 1` since `a + K*p ≥ 1`!
          refine valGe_sum _ _ fun j hj => ?_
          have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hbr : ValGe p 1 ((p : ℚ) * harmonic (N * (a + j * p)) - harmonic (N * j + N * a / p)) := by
            rw [← hdiv_L N j]; exact h_eqJ _
          have hprod_BN : ValGe p (padicValNat p N.factorial) (BN N (a + j * p) * BN N (K - j)) := by
            by_cases h1 : 1 ≤ a + j * p
            · simpa using valGe_mul (hBN_fac _ h1) (hBN_zero _)
            · have h2 : 1 ≤ K - j := by
                have ha0 : a = 0 := by omega
                have hj0 : j = 0 := by
                  by_contra hne
                  have hj1 : 1 ≤ j := by omega
                  have hp0 := hp.1.pos; nlinarith
                have hK1 : 1 ≤ K := by
                  by_contra h0
                  have hK0 : K = 0 := by omega
                  rw [ha0, hK0] at hm_eq; omega
                omega
              simpa using valGe_mul (hBN_zero _) (hBN_fac _ h2)
          exact valGe_of_le (by dsimp only [tgt]; omega) (valGe_mul hprod_BN hbr)
        · -- Term II_N: `lem12_full_self`!
          refine valGe_sum _ _ fun j _ => ?_
          have h12 := lem12_full_self hpN hap h_two h_eqJ h_neg_log (j := j)
          have hrew : BN N (a + j * p) * BN N (K - j) * (harmonic (N * j + N * a / p) - harmonic (N * j)) =
              BN N (K - j) * (BN N (a + p * j) * (harmonic (N * j + N * a / p) - harmonic (N * j))) := by
            rw [mul_comm j p]; ring
          rw [hrew]
          exact valGe_of_le (by dsimp only [tgt, Θ]; omega) (valGe_mul (hBN_zero _) h12)
        · -- Term III_N: Dwork telescoping + `dwork_S_val` + Lemma 11 (`L = N`)!
          set M := Nat.log p K + 1
          have hKM : K < p ^ M := Nat.lt_pow_succ_log_self hp.1.one_lt K
          rw [dwork_telescoping hp.1.two_le hKM _ (fun j => harmonic (N * j)) (by simp)]
          refine valGe_sum _ _ fun s _ => valGe_sum _ _ fun r hr => ?_
          have hnd_r := (Finset.mem_filter.mp hr).2
          have hr1 : 1 ≤ r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0; exact hnd_r (dvd_zero p)
          have hS := hS_val a K s r hap
          change ValGe p tgt (S_dwork N a K s p r * (harmonic (N * (r * p ^ s)) - harmonic (N * (r / p * p ^ (s + 1)))))
          suffices hlem11 : ValGe p ((padicValNat p N.factorial : ℤ) + Θ - (s : ℤ))
              (BN N r * (harmonic (N * (r * p ^ s)) - harmonic (N * (r / p * p ^ (s + 1))))) by
            have hbr := valGe_div_of_val hlem11 (BN_ne_zero N r) (le_refl _)
            rw [mul_div_cancel_left₀ _ (BN_ne_zero N r)] at hbr
            exact valGe_of_le (by dsimp only [tgt]; push_cast; omega) (valGe_mul hS hbr)
          set b := r % p
          set q := r / p
          have hbp : b < p := Nat.mod_lt r hp.1.pos
          have hr_eq : r = b + q * p := by have := Nat.div_add_mod r p; dsimp only [b, q]; linarith
          obtain ⟨RN, hRN_val, hRN_eq⟩ := harmonic_diff_split_pow (p := p) (L := N) (b := b) (j := q) (s := s)
          have h1 : N * (r * p ^ s) = N * (b + q * p) * p ^ s := by rw [hr_eq]; ring
          have h2 : N * (q * p ^ (s + 1)) = N * q * p ^ (s + 1) := by ring
          rw [h1, h2, hRN_eq, mul_add]
          apply valGe_add
          · have h12 := lem12_full_self hpN hbp h_two h_eqJ h_neg_log (j := q)
            rw [show b + p * q = r by rw [hr_eq]; ring] at h12
            have hrew : BN N r * ((p : ℚ) ^ (-(s + 1 : ℤ)) * (harmonic (N * q + N * b / p) - harmonic (N * q))) =
                (p : ℚ) ^ (-(s + 1 : ℤ)) * (BN N r * (harmonic (N * q + N * b / p) - harmonic (N * q))) := by ring
            rw [hrew]
            exact valGe_of_le (by dsimp only [Θ]; omega) (valGe_mul (valGe_zpow_prime (p := p) (-(s + 1 : ℤ))) h12)
          · exact valGe_of_le (by omega) (valGe_mul (hBN_fac r hr1) hRN_val)
      · -- `CL 1` (`L = 1`, where `1 * a / p = 0`, so Term II_1 = 0 and Lemma 11 has only `R1`!):
        rw [hCL_split 1]
        apply valGe_sub; apply valGe_sub; apply valGe_neg
        · refine valGe_sum _ _ fun j hj => ?_
          have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hbr : ValGe p 1 ((p : ℚ) * harmonic (1 * (a + j * p)) - harmonic (1 * j + 1 * a / p)) := by
            rw [← hdiv_L 1 j]; exact h_eqJ _
          have hprod_BN : ValGe p (padicValNat p N.factorial) (BN N (a + j * p) * BN N (K - j)) := by
            by_cases h1 : 1 ≤ a + j * p
            · simpa using valGe_mul (hBN_fac _ h1) (hBN_zero _)
            · have h2 : 1 ≤ K - j := by
                have ha0 : a = 0 := by omega
                have hj0 : j = 0 := by
                  by_contra hne
                  have hj1 : 1 ≤ j := by omega
                  have hp0 := hp.1.pos; nlinarith
                have hK1 : 1 ≤ K := by
                  by_contra h0
                  have hK0 : K = 0 := by omega
                  rw [ha0, hK0] at hm_eq; omega
                omega
              simpa using valGe_mul (hBN_zero _) (hBN_fac _ h2)
          exact valGe_of_le (by dsimp only [tgt]; omega) (valGe_mul hprod_BN hbr)
        · refine valGe_sum _ _ fun j _ => ?_
          have h0 : 1 * a / p = 0 := by rw [one_mul]; exact Nat.div_eq_of_lt hap
          rw [h0, add_zero, sub_self, mul_zero]; exact valGe_zero _ _
        · set M := Nat.log p K + 1
          have hKM : K < p ^ M := Nat.lt_pow_succ_log_self hp.1.one_lt K
          rw [dwork_telescoping hp.1.two_le hKM _ (fun j => harmonic (1 * j)) (by simp)]
          refine valGe_sum _ _ fun s _ => valGe_sum _ _ fun r hr => ?_
          have hnd_r := (Finset.mem_filter.mp hr).2
          have hr1 : 1 ≤ r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0; exact hnd_r (dvd_zero p)
          have hS := hS_val a K s r hap
          change ValGe p tgt (S_dwork N a K s p r * (harmonic (1 * (r * p ^ s)) - harmonic (1 * (r / p * p ^ (s + 1)))))
          set b := r % p
          set q := r / p
          have hbp : b < p := Nat.mod_lt r hp.1.pos
          have hr_eq : r = b + q * p := by have := Nat.div_add_mod r p; dsimp only [b, q]; linarith
          obtain ⟨R1, hR1_val, hR1_eq⟩ := harmonic_diff_split_pow (p := p) (L := 1) (b := b) (j := q) (s := s)
          have h10 : 1 * b / p = 0 := by rw [one_mul]; exact Nat.div_eq_of_lt hbp
          rw [h10, add_zero, sub_self, mul_zero, zero_add] at hR1_eq
          have heq1 : harmonic (1 * (r * p ^ s)) - harmonic (1 * (q * p ^ (s + 1))) = R1 := by
            rw [show 1 * (r * p ^ s) = 1 * (b + q * p) * p ^ s by rw [hr_eq]; ring,
                show 1 * (q * p ^ (s + 1)) = 1 * q * p ^ (s + 1) by ring]; exact hR1_eq
          rw [heq1]
          have hvBN : (padicValNat p N.factorial : ℤ) ≤ padicValRat p (BN N r) :=
            (valGe_iff_of_ne_zero (BN_ne_zero N r)).mp (hBN_fac r hr1)
          exact valGe_of_le (by dsimp only [tgt]; rw [Nat.cast_add, Nat.cast_one]; omega) (valGe_mul hS hR1_val)
  · -- ==================== REGIME A (`N < p`, target `ValGe p 1`) ====================
    rw [if_neg hpN, add_zero, hC_sub]
    have hCL_A : ∀ L : ℕ, 1 ≤ L → L ≤ N → ValGe p 1 (CL L) := by
      intro L hL1 hLN
      rw [hCL_split L]
      apply valGe_sub; apply valGe_sub; apply valGe_neg
      · refine valGe_sum _ _ fun j _ => ?_
        have hbr : ValGe p 1 ((p : ℚ) * harmonic (L * (a + j * p)) - harmonic (L * j + L * a / p)) := by
          rw [← hdiv_L L j]; exact h_eqJ _
        simpa using valGe_mul (valGe_mul (hBN_zero _) (hBN_zero _)) hbr
      · refine valGe_sum _ _ fun j _ => ?_
        have h12 := lem12_weak (p := p) hL1 hLN hap (j := j)
        have hrew : BN N (a + j * p) * BN N (K - j) * (harmonic (L * j + L * a / p) - harmonic (L * j)) =
            BN N (K - j) * (BN N (a + p * j) * (harmonic (L * j + L * a / p) - harmonic (L * j))) := by
          rw [mul_comm j p]; ring
        rw [hrew]; simpa using valGe_mul (hBN_zero _) h12
      · set M := Nat.log p K + 1
        have hKM : K < p ^ M := Nat.lt_pow_succ_log_self hp.1.one_lt K
        rw [dwork_telescoping hp.1.two_le hKM _ (fun j => harmonic (L * j)) (by simp)]
        refine valGe_sum _ _ fun s _ => valGe_sum _ _ fun r hr => ?_
        have hnd_r := (Finset.mem_filter.mp hr).2
        have hS := hS_val a K s r hap
        change ValGe p 1 (S_dwork N a K s p r * (harmonic (L * (r * p ^ s)) - harmonic (L * (r / p * p ^ (s + 1)))))
        suffices hlem11 : ValGe p (-(s : ℤ))
            (BN N r * (harmonic (L * (r * p ^ s)) - harmonic (L * (r / p * p ^ (s + 1))))) by
          have hbr := valGe_div_of_val hlem11 (BN_ne_zero N r) (le_refl _)
          rw [mul_div_cancel_left₀ _ (BN_ne_zero N r)] at hbr
          exact valGe_of_le (by push_cast; omega) (valGe_mul hS hbr)
        set b := r % p
        set q := r / p
        have hbp : b < p := Nat.mod_lt r hp.1.pos
        have hr_eq : r = b + q * p := by have := Nat.div_add_mod r p; dsimp only [b, q]; linarith
        obtain ⟨RL, hRL_val, hRL_eq⟩ := harmonic_diff_split_pow (p := p) (L := L) (b := b) (j := q) (s := s)
        rw [show L * (r * p ^ s) = L * (b + q * p) * p ^ s by rw [hr_eq]; ring,
            show L * (q * p ^ (s + 1)) = L * q * p ^ (s + 1) by ring, hRL_eq, mul_add]
        apply valGe_add
        · have h12 := lem12_weak (p := p) hL1 hLN hbp (j := q)
          rw [show b + p * q = r by rw [hr_eq]; ring] at h12
          have hrew : BN N r * ((p : ℚ) ^ (-(s + 1 : ℤ)) * (harmonic (L * q + L * b / p) - harmonic (L * q))) =
              (p : ℚ) ^ (-(s + 1 : ℤ)) * (BN N r * (harmonic (L * q + L * b / p) - harmonic (L * q))) := by ring
          rw [hrew]
          exact valGe_of_le (by omega) (valGe_mul (valGe_zpow_prime (p := p) (-(s + 1 : ℤ))) h12)
        · simpa using valGe_mul (hBN_zero r) hRL_val
    exact valGe_sub (hCL_A N (by omega) (le_refl N)) (hCL_A 1 (le_refl 1) (by omega))

end Part2B

section MainTheorem
open Finset PowerSeries

/-! ### Section 3: Krattenthaler–Rivoal Theorem 3(a) / Theorem 4 (`oeis-a131658`) -/

theorem krattenthaler_rivoal_thm3a (n : ℕ) (hn : 2 ≤ n) :
    ∃ u : ℕ, 0 < u ∧
      (u : ℚ) = (n.factorial : ℚ) * OMA.S_oeis_a131658.omegaFactor n ∧
      OMA.S_oeis_a131658.integralCoefficients n u := by
  obtain ⟨u, hu_pos, hu_eq, hu_gt, hu_le⟩ := exists_u_omegaFactor hn
  have homega : OMA.S_oeis_a131658.omegaFactor n = omegaFactorKR n := rfl
  refine ⟨u, hu_pos, by rw [homega, hu_eq], ?_⟩
  intro m
  apply exists_int_of_forall_valGe
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hA_eq : OMA.S_oeis_a131658.A n = PowerSeries.mk (BN n) := rfl
  have hB_eq : OMA.S_oeis_a131658.B n =
      PowerSeries.mk fun j => BN n j * (harmonic (n * j) - harmonic j) := rfl
  have hexp : OMA.S_oeis_a131658.expCoeff n u m =
      coeff m (expS (C (u : ℚ)⁻¹ * (OMA.S_oeis_a131658.B n * (OMA.S_oeis_a131658.A n).invOfUnit 1))) := by
    rw [coeff_expS]; rfl
  rw [hexp, hA_eq, hB_eq]
  refine dwork_exp_quotient_int (p := p) hu_pos
    (A := PowerSeries.mk (BN n))
    (B := PowerSeries.mk fun j => BN n j * (harmonic (n * j) - harmonic j))
    (by simp [BN_zero])
    (fun k => by simpa using valGe_BN_zero (p := p) n k)
    (by simp [harmonic_zero])
    ?_ m
  intro k hk
  have hv_u : (padicValNat p u : ℤ) =
      if p ≤ n then
        (padicValNat p n.factorial : ℤ) + min (2 + omegaKR p n) (padicValRat p (harmonic n - 1))
      else 0 := by
    split_ifs with hle
    · exact hu_le p hp hle
    · rw [hu_gt p hp (by omega)]; rfl
  rw [hv_u]
  exact C_tilde_valGe (p := p) (N := n) (m := k) hn hk
    (valGe_BN_zero n)
    (fun j hj => valGe_BN_factorial (by omega) hj)
    (fun j s => padicValRat_BN_mul_prime_pow n j s)
    (fun a K s r ha => dwork_S_val ha)
    p_mul_harmonic_congr
    valGe_harmonic_ge_neg_log
    (fun J hJ => valGe_harmonic_div_of_valGe_sub_one hJ)
    (fun L hL => padicValRat_harmonic_two hL)
    (fun L hL h => lem_32 hL h)
    (fun L hL h => lem_52 hL h)
    (fun hle hC => lem_p_lt_L2 hn hle hC)
    cor_W2_three
    (fun hp5 s hs M => wolstenholme_harmonic_mul_pow hp5 s hs M)
    (fun hp5 hcond => lem_congH2 hp5 hcond)

end MainTheorem

end

end OeisA131658Proof

theorem OMA.solution : OMA.R_oeis_a131658_R1_H1_R1.H2 :=
  fun n hgt => OeisA131658Proof.krattenthaler_rivoal_thm3a n (by omega)
