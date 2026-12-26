import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Bounded parameter ranges and cofactor constraints split by the size of the cyclotomic quotient.

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1

private def p (m : ℕ) : ℕ := (2 * m) ^ 4 + 1
private noncomputable def phi (k : ℕ) : ℤ := Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ)
private def expo (k : ℕ) : ℕ := if k % 4 = 1 then k + 1 else k - 1
private def offset (m k : ℕ) : ℕ :=
  if k % 4 = 1 then m * (p m + 4) else m ^ 3 * (3 * p m + 4)
private def signedOffset (m k : ℕ) : ℤ :=
  if (m / 2 + k / 4) % 2 = 0 then offset m k else -(offset m k : ℤ)
private def liftDifference (m k : ℕ) : ℤ := 2 ^ expo k - signedOffset m k
private def divisor (m : ℕ) : ℤ := (p m : ℤ) ^ 2

private lemma lift_of_remainders (m k : ℕ)
    (h : if k % 4 = 1 then
      3 * p m ^ 2 < 2 ^ k ∧
      (if (m / 2 + k / 4) % 2 = 0 then
        2 ^ (k + 1) % p m ^ 2 = m * (p m + 4)
      else
        (2 ^ (k + 1) + m * (p m + 4)) % p m ^ 2 = 0)
    else
      p m ^ 2 < 2 ^ k ∧
      (if (m / 2 + k / 4) % 2 = 0 then
        2 ^ (k - 1) % p m ^ 2 = m ^ 3 * (3 * p m + 4)
      else
        (2 ^ (k - 1) + m ^ 3 * (3 * p m + 4)) % p m ^ 2 = 0)) :
    p m ^ 2 < 2 ^ k ∧ divisor m ∣ liftDifference m k := by
  have hpos (a b d : ℕ) (hab : a % d = b) : (d : ℤ) ∣ (a : ℤ) - b := by
    have hc : b ≡ a [MOD d] := by
      change b % d = a % d
      rw [← hab, Nat.mod_mod]
    exact Nat.modEq_iff_dvd.mp hc
  have hneg (a b d : ℕ) (hab : (a + b) % d = 0) : (d : ℤ) ∣ (a : ℤ) + b := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero hab
  by_cases hc : k % 4 = 1
  · rw [if_pos hc] at h
    refine ⟨by omega, ?_⟩
    by_cases hs : (m / 2 + k / 4) % 2 = 0
    · have hh := hpos (2 ^ (k + 1)) (m * (p m + 4)) (p m ^ 2)
        (by simpa [hs] using h.2)
      push_cast at hh
      simpa [expo, offset, signedOffset, liftDifference, divisor, hc, hs] using hh
    · have hh := hneg (2 ^ (k + 1)) (m * (p m + 4)) (p m ^ 2)
        (by simpa [hs] using h.2)
      push_cast at hh
      simpa [expo, offset, signedOffset, liftDifference, divisor, hc, hs] using hh
  · rw [if_neg hc] at h
    refine ⟨h.1, ?_⟩
    by_cases hs : (m / 2 + k / 4) % 2 = 0
    · have hh := hpos (2 ^ (k - 1)) (m ^ 3 * (3 * p m + 4)) (p m ^ 2)
        (by simpa [hs] using h.2)
      push_cast at hh
      simpa [expo, offset, signedOffset, liftDifference, divisor, hc, hs] using hh
    · have hh := hneg (2 ^ (k - 1)) (m ^ 3 * (3 * p m + 4)) (p m ^ 2)
        (by simpa [hs] using h.2)
      push_cast at hh
      simpa [expo, offset, signedOffset, liftDifference, divisor, hc, hs] using hh

private lemma phi_expand (k : ℕ) :
    phi k = Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) := by
  have h1 : Polynomial.expand ℤ 2 (Polynomial.cyclotomic (4 * k) ℤ) =
      Polynomial.cyclotomic (8 * k) ℤ := by
    have := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two
      (⟨2 * k, by ring⟩ : 2 ∣ 4 * k) ℤ
    simpa [show 4 * k * 2 = 8 * k by ring] using this
  have h2 : Polynomial.expand ℤ 2 (Polynomial.cyclotomic (2 * k) ℤ) =
      Polynomial.cyclotomic (4 * k) ℤ := by
    have := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two
      (⟨k, by ring⟩ : 2 ∣ 2 * k) ℤ
    simpa [show 2 * k * 2 = 4 * k by ring] using this
  unfold phi
  rw [← h1, Polynomial.expand_eval, ← h2, Polynomial.expand_eval]
  norm_num

private lemma phi_lower (k : ℕ) (hk : Odd k) (hkbig : 1 < k) :
    (15 : ℤ) ^ k.totient < phi k := by
  have htot : (2 * k).totient = k.totient := by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two (by
      obtain ⟨j, hj⟩ := hk
      omega)]
    simp
  have h := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (n := 2 * k) (q := 16) (by omega) (by decide)
  rw [htot] at h
  have hnonneg : 0 ≤ Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) :=
    Polynomial.cyclotomic_nonneg _ (by norm_num)
  rw [phi_expand]
  have hc : ((15 : ℕ) ^ k.totient : ℤ) <
      ((Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ)).natAbs : ℤ) := by
    exact_mod_cast h
  rw [Int.natAbs_of_nonneg hnonneg] at hc
  simpa using hc

private lemma bounded_div_of_phi (m k : ℕ) (hk : 0 < k) (hkm : k ∣ m ^ 4)
    (hodd : Odd m) (hp : (p m).Prime)
    (hord : orderOf (2 : ZMod (p m)) = 8 * k)
    (hdvd : divisor m ∣ phi k) :
    p m ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1 := by
  let p' := p m
  have hfactor := Polynomial.cyclotomic.dvd_X_pow_sub_one (8 * k) ℤ
  have hpow : divisor m ∣ (2 : ℤ) ^ (8 * k) - 1 := by
    have hh := Polynomial.eval_dvd (x := (2 : ℤ)) hfactor
    simp [phi] at hdvd
    exact dvd_trans hdvd (by simpa using hh)
  have hsplit : (2 : ℤ) ^ (8 * k) - 1 = (2 ^ (4 * k) - 1) * (2 ^ (4 * k) + 1) := by
    rw [show 8 * k = (4 * k) * 2 by omega, pow_mul]
    ring
  have hnot : ¬ p' ∣ (2 : ℕ) ^ (4 * k) - 1 := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ p').mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 1 ≤ (2 : ℕ))), Nat.cast_pow,
      Nat.cast_one, sub_eq_zero] at hz
    norm_num at hz
    have hh := orderOf_dvd_of_pow_eq_one hz
    rw [hord] at hh
    exact (by omega : ¬ 8 * k ≤ 4 * k) (Nat.le_of_dvd (by omega) hh)
  have hc : Nat.Coprime (p' ^ 2) ((2 : ℕ) ^ (4 * k) - 1) :=
    (hp.coprime_iff_not_dvd.mpr hnot).pow_left 2
  rw [hsplit] at hpow
  have hnat : p' ^ 2 ∣ ((2 : ℕ) ^ (4 * k) - 1) * (2 ^ (4 * k) + 1) := by
    have hcast : ((p' ^ 2 : ℕ) : ℤ) ∣
        ((((2 : ℕ) ^ (4 * k) - 1) * (2 ^ (4 * k) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.one_le_pow _ _ (by decide : 1 ≤ (2 : ℕ))]
      exact hpow
    exact_mod_cast hcast
  have hd := hc.dvd_of_dvd_mul_left hnat
  obtain ⟨t, ht⟩ := hkm
  have hodd_t : Odd t := by
    have hm4 : Odd (m ^ 4) := hodd.pow
    rw [ht, Nat.odd_mul] at hm4
    exact hm4.2
  have hplus := hodd_t.add_dvd_pow_add_pow ((2 : ℤ) ^ (4 * k)) 1
  rw [one_pow, ← pow_mul, show (4 * k) * t = 4 * (k * t) by ring, ← ht] at hplus
  have hN : (2 : ℕ) ^ (4 * k) + 1 ∣ 2 ^ (4 * m ^ 4) + 1 := by exact_mod_cast hplus
  exact dvd_trans hd hN

private lemma p_residue (m : ℕ) (hm : Odd m) : (p m : ZMod 256) = 17 := by
  have hh : m ^ 4 % 16 = 1 := by
    have hlt : m % 16 < 16 := Nat.mod_lt _ (by decide)
    have hodd : m % 16 % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]
      exact Nat.odd_iff.mp hm
    rw [Nat.pow_mod]
    interval_cases h : m % 16 <;> norm_num at *
  obtain ⟨q, hq⟩ : ∃ q, m ^ 4 = 16 * q + 1 := ⟨m ^ 4 / 16, by omega⟩
  have hp : p m = 256 * q + 17 := calc
    p m = 16 * m ^ 4 + 1 := by unfold p; ring
    _ = _ := by omega
  rw [hp]
  push_cast
  have hz : (256 : ZMod 256) = 0 := by decide +kernel
  rw [hz, zero_mul, zero_add]

private lemma residue_of_quotient (m k : ℕ) (hm : Odd m) (hk : 143 ≤ k) {q : ℤ}
    (hq : liftDifference m k = divisor m * q) :
    q % 256 = (-225 * signedOffset m k) % 256 := by
  have he : 8 ≤ expo k := by unfold expo; split <;> omega
  have he0 : (2 : ZMod 256) ^ expo k = 0 := by
    rw [show expo k = 8 + (expo k - 8) by omega, pow_add]
    have hx : (2 : ZMod 256) ^ 8 = 0 := by decide +kernel
    rw [hx, zero_mul]
  have hz := congrArg (fun a : ℤ => (a : ZMod 256)) hq
  simp only [liftDifference, divisor, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast, he0, zero_sub, p_residue m hm] at hz
  change Int.ModEq 256 q (-225 * signedOffset m k)
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  have hc : (225 : ZMod 256) * 17 ^ 2 = 1 := by decide +kernel
  calc
    (q : ZMod 256) = 225 * (17 ^ 2 * (q : ZMod 256)) := by rw [← mul_assoc, hc, one_mul]
    _ = ((-225 * signedOffset m k : ℤ) : ZMod 256) := by rw [← hz]; push_cast; ring

private lemma difference_pos (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hord : p m ^ 2 < 2 ^ k) : 0 < liftDifference m k := by
  have hm3 : m ^ 3 ≤ m ^ 4 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hm31 : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
  have hp_eq : p m = 16 * m ^ 4 + 1 := by unfold p; ring
  have hp4 : 4 ≤ p m := by
    have hm4 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm
    omega
  have hp8 : 8 * m ^ 3 < p m := by omega
  have hroff : 2 * offset m k < p m ^ 2 := by
    unfold offset
    split
    · have h₁ := Nat.mul_le_mul_left m (show 2 * (p m + 4) ≤ 8 * p m by omega)
      have h₂ := Nat.mul_lt_mul_of_pos_right (show 8 * m < p m by omega) (show 0 < p m by omega)
      nlinarith only [h₁, h₂]
    · have h₁ := Nat.mul_le_mul_left (m ^ 3) (show 2 * (3 * p m + 4) ≤ 8 * p m by omega)
      have h₂ := Nat.mul_lt_mul_of_pos_right hp8 (show 0 < p m by omega)
      nlinarith only [h₁, h₂]
  have hexp : 2 ^ k ≤ 2 * 2 ^ expo k := by
    unfold expo
    split
    · rw [pow_succ]
      omega
    · rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hlt : offset m k < (2 : ℕ) ^ expo k := by omega
  have hc : (offset m k : ℤ) < (2 : ℤ) ^ expo k := by exact_mod_cast hlt
  have hn : (0 : ℤ) ≤ offset m k := by positivity
  unfold liftDifference signedOffset
  split <;> linarith

private lemma primitive_root_of_factor (k r : ℕ) (hk : 0 < k) (hr : r.Prime)
    (hdvd : (r : ℤ) ∣ phi k) :
    IsPrimitiveRoot (2 : ZMod r) (ordCompl[r] (8 * k)) := by
  let : Fact r.Prime := ⟨hr⟩
  let d := ordCompl[r] (8 * k)
  let a := (8 * k).factorization r
  have he : r ^ a * d = 8 * k := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hdnd : ¬r ∣ d := Nat.not_dvd_ordCompl hr (by omega)
  let : NeZero (d : ZMod r) := ⟨fun hz => hdnd ((ZMod.natCast_eq_zero_iff _ _).mp hz)⟩
  have hzPhi : (phi k : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have hzRoot : (Polynomial.cyclotomic (8 * k) (ZMod r)).IsRoot 2 := by
    rw [Polynomial.IsRoot.def]
    simpa [phi] using
      (Polynomial.cyclotomic.eval_apply (2 : ℤ) (8 * k) (Int.castRingHom (ZMod r))).trans hzPhi
  rw [← he] at hzRoot
  exact Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hzRoot

private lemma exceptional_simple (k r : ℕ) (hk : 0 < k) (hr : r.Prime)
    (hrOdd : Odd r) (hrk : r ∣ 8 * k) (hdvd : (r : ℤ) ∣ phi k) :
    ¬ (r : ℤ) ^ 2 ∣ phi k := by
  let d := ordCompl[r] (8 * k)
  let a := (8 * k).factorization r
  have he : r ^ a * d = 8 * k := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hdp : 0 < d := Nat.ordCompl_pos r (by omega)
  have hdnd : ¬r ∣ d := Nat.not_dvd_ordCompl hr (by omega)
  have hprim : IsPrimitiveRoot (2 : ZMod r) d := primitive_root_of_factor k r hk hr hdvd
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, pow_zero, one_mul] at he
    exact hdnd (he ▸ hrk)
  let e := r ^ (a - 1) * d
  have hep : 0 < e := Nat.mul_pos (pow_pos hr.pos _) hdp
  have heq : e * r = 8 * k := by
    calc
      e * r = r ^ (a - 1 + 1) * d := by rw [pow_succ]; unfold e; ring
      _ = _ := by rwa [show a - 1 + 1 = a by omega]
  let x : ℤ := 2 ^ e
  have hxd : (r : ℤ) ∣ x - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp
    have hxZ : (2 : ZMod r) ^ e = 1 := by
      rw [show e = d * r ^ (a - 1) by unfold e; ring, pow_mul, hprim.pow_eq_one, one_pow]
    simp [x, hxZ]
  have hxnd : ¬(r : ℤ) ∣ x := by
    intro hx
    have hr1 : (r : ℤ) ∣ 1 := by simpa using dvd_sub hx hxd
    have hu := isUnit_of_dvd_one hr1
    exact (Nat.prime_iff_prime_int.mp hr).not_isUnit hu
  have hvp : emultiplicity r r = 1 :=
    (Nat.finiteMultiplicity_iff.mpr ⟨hr.ne_one, hr.pos⟩).emultiplicity_self
  have hlte := Int.emultiplicity_pow_sub_pow hr hrOdd hxd hxnd r
  rw [one_pow, hvp] at hlte
  have hfactor : ((2 : ℤ) ^ e - 1) * phi k ∣ x ^ r - 1 := by
    have hdS : e ∈ (8 * k).properDivisors := by
      rw [Nat.mem_properDivisors, ← heq]
      exact ⟨dvd_mul_right _ _, by nlinarith [hr.two_le]⟩
    have hdP := Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hdS
    have hdE := Polynomial.eval_dvd (x := (2 : ℤ)) hdP
    simpa [phi, x, ← pow_mul, heq] using hdE
  have hg := emultiplicity_le_emultiplicity_of_dvd_right (a := (r : ℤ)) hfactor
  change emultiplicity (r : ℤ) ((x - 1) * phi k) ≤ _ at hg
  rw [emultiplicity_mul (Nat.prime_iff_prime_int.mp hr), hlte] at hg
  have hnonzero : x - 1 ≠ 0 := by
    have hx : 1 < x := one_lt_pow₀ (by decide : (1 : ℤ) < 2) hep.ne'
    omega
  have hfin : FiniteMultiplicity (r : ℤ) (x - 1) := by
    apply Int.finiteMultiplicity_iff.mpr
    exact ⟨by simpa using hr.ne_one, hnonzero⟩
  have hle := (ENat.add_le_add_iff_left
    (finiteMultiplicity_iff_emultiplicity_ne_top.mp hfin)).mp hg
  exact not_pow_dvd_of_emultiplicity_lt (hle.trans_lt (by decide : (1 : ℕ∞) < 2))

private lemma cofactor_factor (m k : ℕ) (hk : 0 < k) (c : ℤ)
    (hc : phi k = divisor m * c) (r : ℕ) (hr : r.Prime) (hd : (r : ℤ) ∣ c) :
    Odd r ∧ (8 * k ∣ r - 1 ∨
      (r ∣ k ∧ (∀ s : ℕ, s.Prime → s ∣ k → s ≤ r) ∧ ¬ (r : ℤ) ^ 2 ∣ c)) := by
  let : Fact r.Prime := ⟨hr⟩
  let d := ordCompl[r] (8 * k)
  let a := (8 * k).factorization r
  have he : r ^ a * d = 8 * k := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hdp : 0 < d := Nat.ordCompl_pos r (by omega)
  have hdiv : (r : ℤ) ∣ phi k := hc ▸ dvd_mul_of_dvd_right hd _
  have hprim : IsPrimitiveRoot (2 : ZMod r) d := primitive_root_of_factor k r hk hr hdiv
  have hn : (2 : ZMod r) ≠ 0 := by
    intro hz
    have hh := hprim.pow_eq_one
    rw [hz, zero_pow hdp.ne'] at hh
    exact zero_ne_one hh
  have hz2 : (2 : ZMod 2) = 0 := by decide +kernel
  have hr2 : r ≠ 2 := by
    intro heq
    subst r
    exact hn hz2
  have ho := hr.odd_of_ne_two hr2
  refine ⟨ho, ?_⟩
  have hd_dvd : d ∣ r - 1 :=
    hprim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one hn
  by_cases ha : a = 0
  · left
    rw [ha, pow_zero, one_mul] at he
    rwa [← he]
  · right
    have hr8k : r ∣ 8 * k := he ▸ dvd_mul_of_dvd_left (dvd_pow_self r ha) d
    have hrk : r ∣ k := by
      refine (hr.dvd_mul.mp hr8k).resolve_left fun hr8 => hr2 ?_
      have hpow : r ∣ (2 : ℕ) ^ 3 := by simpa using hr8
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow)
    refine ⟨hrk, ?_, fun hs => exceptional_simple k r hk hr ho hr8k hdiv
      (hc ▸ dvd_mul_of_dvd_right hs _)⟩
    intro s hs hsk
    by_cases hsr : s = r
    · omega
    · have hs8 : s ∣ 8 * k := dvd_mul_of_dvd_right hsk 8
      rw [← he] at hs8
      have hsd : s ∣ d := (hs.dvd_mul.mp hs8).resolve_left fun h =>
        hsr ((Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow h))
      have hs_le := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) (dvd_trans hsd hd_dvd)
      omega

private lemma cofactor_gap (k : ℕ) (c : ℤ) (hc : 1 < c)
    (hshape : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ c →
      Odd r ∧ (8 * k ∣ r - 1 ∨
        (r ∣ k ∧ (∀ s : ℕ, s.Prime → s ∣ k → s ≤ r) ∧ ¬ (r : ℤ) ^ 2 ∣ c))) :
    (8 * (k : ℤ) + 1) ≤ c ∨ ∃ r : ℕ, r.Prime ∧ c = r ∧ r ∣ k := by
  by_cases hge : (8 * (k : ℤ) + 1) ≤ c
  · exact Or.inl hge
  right
  let n := c.toNat
  have hcast : (n : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hn : 1 < n := by omega
  have hex (r : ℕ) (hr : r.Prime) (hd : r ∣ n) :
      r ∣ k ∧ (∀ s : ℕ, s.Prime → s ∣ k → s ≤ r) ∧ ¬ (r : ℤ) ^ 2 ∣ c := by
    have hdc : (r : ℤ) ∣ c := by rw [← hcast]; exact_mod_cast hd
    refine (hshape r hr hdc).2.resolve_left fun h => ?_
    have hl := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) h
    have hrn := Nat.le_of_dvd (by omega : 0 < n) hd
    omega
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ n := Nat.minFac_dvd n
  obtain ⟨t, ht⟩ := hrd
  have hrex := hex r hr ⟨t, ht⟩
  have ht1 : t = 1 := by
    by_contra htne
    set s := t.minFac
    have hs : s.Prime := Nat.minFac_prime htne
    have hsd : s ∣ t := Nat.minFac_dvd t
    have hsn : s ∣ n := by rw [ht]; exact dvd_mul_of_dvd_right hsd _
    have hsex := hex s hs hsn
    have hrs : r = s := le_antisymm (hsex.2.1 r hr hrex.1) (hrex.2.1 s hs hsex.1)
    have hrsq : r ^ 2 ∣ n := by
      rw [← hrs] at hsd
      rw [ht, sq]
      exact Nat.mul_dvd_mul_left r hsd
    apply hrex.2.2
    rw [← hcast]
    exact_mod_cast hrsq
  refine ⟨r, hr, ?_, hrex.1⟩
  rw [ht1, mul_one] at ht
  rw [← hcast, ht]

private lemma exponential_margin (n : ℕ) (hn : 80 ≤ n) :
    (4 * n) ^ 4 * (2 ^ 15) ^ n ≤ (15 ^ 4) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have hratio := Nat.pow_le_pow_left (show 9 * (n + 1) ≤ 10 * n by omega) 4
    rw [mul_pow, mul_pow] at hratio
    have hstep : (4 * (n + 1)) ^ 4 * 2 ^ 15 ≤ 15 ^ 4 * (4 * n) ^ 4 := by
      rw [mul_pow, mul_pow]
      norm_num at hratio ⊢
      omega
    calc
      (4 * (n + 1)) ^ 4 * (2 ^ 15) ^ (n + 1) =
          ((4 * (n + 1)) ^ 4 * 2 ^ 15) * (2 ^ 15) ^ n := by rw [pow_succ]; ring
      _ ≤ (15 ^ 4 * (4 * n) ^ 4) * (2 ^ 15) ^ n := Nat.mul_le_mul_right _ hstep
      _ = 15 ^ 4 * ((4 * n) ^ 4 * (2 ^ 15) ^ n) := by ring
      _ ≤ 15 ^ 4 * (15 ^ 4) ^ n := Nat.mul_le_mul_left _ ih
      _ = (15 ^ 4) ^ (n + 1) := (pow_succ' (15 ^ 4) n).symm

private lemma totient_small_of_small_cofactor (k : ℕ) (c : ℤ)
    (hcn : 0 ≤ c) (hc : c ≤ k) (ht : 80 ≤ k.totient)
    (hbound : (15 : ℤ) ^ k.totient < c * (2 : ℤ) ^ k) :
    15 * k.totient < 4 * k := by
  by_contra! hk
  have hbPow := pow_lt_pow_left₀ hbound (by positivity : 0 ≤ (15 : ℤ) ^ k.totient)
    (by decide : 4 ≠ 0)
  have h2 : ((2 : ℤ) ^ k) ^ 4 ≤ ((2 : ℤ) ^ 15) ^ k.totient := by
    rw [← pow_mul, ← pow_mul, mul_comm k 4]
    exact pow_le_pow_right₀ (by decide) hk
  have hck : c ≤ 4 * (k.totient : ℤ) := hc.trans (by exact_mod_cast (show k ≤ 4 * k.totient by omega))
  have hcp : c ^ 4 ≤ (4 * (k.totient : ℤ)) ^ 4 := pow_le_pow_left₀ hcn hck 4
  have hm := exponential_margin k.totient ht
  have hmZ : (4 * (k.totient : ℤ)) ^ 4 * ((2 : ℤ) ^ 15) ^ k.totient ≤
      ((15 : ℤ) ^ 4) ^ k.totient := by exact_mod_cast hm
  have ha : (c * (2 : ℤ) ^ k) ^ 4 ≤ ((15 : ℤ) ^ k.totient) ^ 4 := by
    rw [mul_pow, show ((15 : ℤ) ^ k.totient) ^ 4 = (15 ^ 4) ^ k.totient by
      rw [← pow_mul, mul_comm k.totient 4, pow_mul]]
    exact (mul_le_mul hcp h2 (by positivity) (by positivity)).trans hmZ
  exact (not_lt_of_ge ha) hbPow

private lemma quotient_mod (m : ℕ) {a q : ℤ} (hEq : a = divisor m * q) :
    q ≡ (3 - 2 * (p m : ℤ)) * a [ZMOD ((p m : ℤ) - 1) ^ 2] := by
  have h : (3 - 2 * (p m : ℤ)) * divisor m ≡ 1 [ZMOD ((p m : ℤ) - 1) ^ 2] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2 * (p m : ℤ) + 1, ?_⟩
    unfold divisor
    ring
  have h' := h.mul_right q
  simpa only [one_mul, mul_assoc, ← hEq] using h'.symm


-- The bounded m case uses the base-two congruence modulo the square.
def H1 : Prop :=
  ∀ m : ℕ, 100000 < m → m ≤ 120000 → Odd m →
    ¬ (p m ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1)

-- For bounded k, the order bound also bounds m, and each prime factor of k divides m.
def H2 : Prop :=
  ∀ m k : ℕ, 120000 < m → Odd m → Odd k → 143 ≤ k → k ≤ 181 →
    k ∣ m ^ 4 → p m ^ 2 < 2 ^ k → ¬ (divisor m ∣ liftDifference m k)

private def Dual (m k : ℕ) : Prop :=
  if m % 4 = 1 then
    orderOf (m : ZMod (p m)) = k ∧ (4 * m ^ k + k * p m) % p m ^ 2 = 4
  else
    orderOf (m : ZMod (p m)) = 2 * k ∧ (4 * m ^ k + 4) % p m ^ 2 = k * p m

private structure Residual (m k : ℕ) (c q : ℤ) : Prop where
  m_large : 120000 < m
  m_odd : Odd m
  prime : (p m).Prime
  k_odd : Odd k
  k_large : 181 < k
  totient_large : 80 ≤ k.totient
  k_dvd : k ∣ m ^ 4
  order_two : orderOf (2 : ZMod (p m)) = 8 * k
  dual_congruence : Dual m k
  order_bound : (if k % 4 = 1 then 3 * p m ^ 2 else p m ^ 2) < 2 ^ k
  cyclotomic_quotient : phi k = divisor m * c
  c_large : 1000000 ≤ c
  c_bound : (15 : ℤ) ^ k.totient < c * (2 : ℤ) ^ k
  prime_factors : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ c →
    Odd r ∧ (8 * k ∣ r - 1 ∨
      (r ∣ k ∧ (∀ s : ℕ, s.Prime → s ∣ k → s ≤ r) ∧ ¬ (r : ℤ) ^ 2 ∣ c))
  power_quotient : liftDifference m k = divisor m * q
  q_pos : 0 < q
  q_mod_256 : q % 256 = (-225 * signedOffset m k) % 256
  q_mod_p_minus_one_sq :
    q ≡ (3 - 2 * (p m : ℤ)) * liftDifference m k [ZMOD ((p m : ℤ) - 1) ^ 2]

-- A small cofactor is a single prime factor of k and requires a low totient ratio.
def H3 : Prop :=
  ∀ (m k r : ℕ) (q : ℤ), r.Prime → r ∣ k → 15 * k.totient < 4 * k →
    Residual m k r q → False

-- Large cofactors retain the prime-factor restrictions and the two power quotient congruences.
def H4 : Prop :=
  ∀ (m k : ℕ) (c q : ℤ), 8 * (k : ℤ) + 1 ≤ c → Residual m k c q → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m k hm hmOdd hp hkOdd htot hk hkm horder hphi hdual hbase hdiv
  change (p m).Prime at hp
  change orderOf (2 : ZMod (p m)) = 8 * k at horder
  change 1000000 * divisor m ≤ phi k at hphi
  change Dual m k at hdual
  change divisor m ∣ phi k at hdiv
  by_cases hmLow : m ≤ 120000
  · exact h1 m hm hmLow hmOdd
      (bounded_div_of_phi m k (by omega) hkm hmOdd hp horder hdiv)
  obtain ⟨hbound, hdiff⟩ := lift_of_remainders m k hbase
  by_cases hkLow : k ≤ 181
  · exact h2 m k (by omega) hmOdd hkOdd hk hkLow hkm hbound hdiff
  obtain ⟨c, hc⟩ := hdiv
  obtain ⟨q, hq⟩ := hdiff
  have hp2 : 0 < divisor m := by unfold divisor p; positivity
  have hcLow : 1000000 ≤ c := by
    by_contra! hc'
    have hh := mul_lt_mul_of_pos_left hc' hp2
    rw [← hc, mul_comm (divisor m) 1000000] at hh
    exact (not_lt_of_ge hphi) hh
  have hboundZ : divisor m ≤ (2 : ℤ) ^ k := by
    unfold divisor
    exact_mod_cast hbound.le
  have hLower : (15 : ℤ) ^ k.totient < c * (2 : ℤ) ^ k := by
    calc
      (15 : ℤ) ^ k.totient < phi k := phi_lower k hkOdd (by omega)
      _ = c * divisor m := by rw [hc, mul_comm]
      _ ≤ c * (2 : ℤ) ^ k := mul_le_mul_of_nonneg_left hboundZ (by omega)
  have hqPos : 0 < q := by
    have hx := difference_pos m k (by omega) (by omega) hbound
    rw [hq] at hx
    exact pos_of_mul_pos_right hx hp2.le
  have hfull : (if k % 4 = 1 then 3 * p m ^ 2 else p m ^ 2) < 2 ^ k := by
    by_cases hs : k % 4 = 1
    · rw [if_pos hs]
      rw [if_pos hs] at hbase
      exact hbase.1
    · simpa only [if_neg hs] using hbound
  have hres : Residual m k c q :=
    ⟨by omega, hmOdd, hp, hkOdd, by omega, htot, hkm, horder, hdual, hfull,
      hc, hcLow, hLower, cofactor_factor m k (by omega) c hc,
      hq, hqPos, residue_of_quotient m k hmOdd hk hq, quotient_mod m hq⟩
  rcases cofactor_gap k c (by omega) hres.prime_factors with hlarge | ⟨r, hr, hrc, hrk⟩
  · exact h4 m k c q hlarge hres
  · have hcle : c ≤ k := by
      rw [hrc]
      exact_mod_cast Nat.le_of_dvd (by omega : 0 < k) hrk
    have htSmall := totient_small_of_small_cofactor k c (by omega) hcle htot hLower
    exact h3 m k r q hr hrk htSmall (hrc ▸ hres)

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
