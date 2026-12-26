import FormalConjectures.Wikipedia.WolstenholmePrime
import Mathlib

-- Reduction WolstenholmePrime.wolstenholme_prime_infinite.R2 of Wolstenholme Prime — wolstenholme prime infinite
-- Credit: @AdamOl135
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Wolstenholme Primes: Exact Mod-`p^4` Equivalences and Glaisher-McIntosh Bernoulli Reduction

This reduction proves from scratch (without using any upstream `sorry` theorem):
1. Power-sum vanishing modulo `p` (`sum_zmod_pow_eq_zero`, `sum_zmod_inv_pow_eq_zero`) for
   exponents `m` not divisible by `p - 1`.
2. Exact pairing identity in `ZMod (p ^ 4)` (`four_s1_add_two_p_s2`, `two_s1_add_p_s2_eq_zero`):
   for every prime `p > 5`, `2 * s1 + p * s2 = 0` in `ZMod (p ^ 4)`, where `s1 = sum_{k=1}^{p-1} k⁻¹`
   and `s2 = sum_{k=1}^{p-1} k⁻²`.
3. Product expansion via Newton identities (`six_prod_one_add_mul`) in any commutative ring with
   `π ^ 4 = 0`, yielding:
   * Wolstenholme's Theorem (1862): `binom(2p - 1, p - 1) ≡ 1 [MOD p ^ 3]` for all primes `p > 3`.
   * Exact mod-`p^4` congruence: `binom(2p - 1, p - 1) = 1 - p^2 * s2 = 1 + 2 * p * s1` in
     `ZMod (p ^ 4)` for all primes `p > 5`.
4. Four complete characterizations of `IsWolstenholmePrime p` for every prime `p > 7`:
   * Inverse-square harmonic sum: `sum_{k=1}^{p-1} (k : ZMod (p^2))⁻¹ ^ 2 = 0`.
   * Harmonic number numerator: `(p ^ 3 : ℤ) ∣ (harmonic (p - 1)).num`.
   * Central binomial coefficient: `binom(2p, p) ≡ 2 [MOD p ^ 4]`.
   * Fermat power-sum difference: `(p ^ 2 : ℤ) ∣ (2 * sum k^(p-3) - sum k^(2p-4))`.

The remaining conjecture splits cleanly into two independent number-theory steps:
* `H1`: Glaisher-McIntosh Bernoulli congruence (`p ∣ (bernoulli' (p - 3)).num → p^2 ∣ (2 * sum k^(p-3) - sum k^(2p-4))`).
* `H2`: Infinitude of primes `p > 7` dividing the numerator of `bernoulli' (p - 3)`.
-/

namespace OMA.WolstenholmeR2

open Finset

/- ## Part 1: Units and power-sum vanishing modulo `p` -/

private lemma coprime_of_mem_Ico {p k : ℕ} (hp : p.Prime) (hk : k ∈ Finset.Ico 1 p) :
    Nat.Coprime k p := by
  rw [Finset.mem_Ico] at hk
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm

private lemma isUnit_natCast_zmod_pow {p k e : ℕ} (hcop : Nat.Coprime k p) :
    IsUnit (k : ZMod (p ^ e)) :=
  (ZMod.isUnit_iff_coprime k (p ^ e)).mpr (hcop.pow_right e)

private lemma natCast_mul_inv_zmod {p k e : ℕ} (hcop : Nat.Coprime k p) :
    (k : ZMod (p ^ e)) * (k : ZMod (p ^ e))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit (k : ZMod (p ^ e)) (isUnit_natCast_zmod_pow hcop)

private lemma cancel_unit_zmod {n : ℕ} {u x y : ZMod n} (hu : IsUnit u) (h : u * x = u * y) :
    x = y := by
  obtain ⟨v, rfl⟩ := hu
  have h1 := congrArg (fun t => ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * t) h
  simpa [← mul_assoc] using h1

private lemma zmod_pow_mul_eq_zero_of_cast_eq_zero {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b)
    (x : ZMod (p ^ b))
    (hx : ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x = 0) :
    (p : ZMod (p ^ b)) ^ (b - a) * x = 0 := by
  have : NeZero (p ^ b) := ⟨(pow_pos hp.pos b).ne'⟩
  have hval : (x.val : ZMod (p ^ a)) = 0 := by
    have h1 : ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) (x.val : ZMod (p ^ b)) =
        (x.val : ZMod (p ^ a)) := by simp
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.symm.trans hx
  have hdvd : p ^ a ∣ x.val := (ZMod.natCast_eq_zero_iff x.val (p ^ a)).mp hval
  have hmul_dvd : p ^ b ∣ p ^ (b - a) * x.val := by
    have h1 : p ^ (b - a) * p ^ a ∣ p ^ (b - a) * x.val := Nat.mul_dvd_mul_left _ hdvd
    rwa [← pow_add, Nat.sub_add_cancel hab] at h1
  have h0 : ((p ^ (b - a) * x.val : ℕ) : ZMod (p ^ b)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hmul_dvd
  simpa [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using h0

private lemma zmod_pow_mul_eq_zero_of_mod_p {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (x : ZMod (p ^ b))
    (hx : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x = 0) :
    (p : ZMod (p ^ b)) ^ (b - 1) * x = 0 := by
  have : NeZero (p ^ b) := ⟨(pow_pos hp.pos b).ne'⟩
  have hval : (x.val : ZMod p) = 0 := by
    have h1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (x.val : ZMod (p ^ b)) =
        (x.val : ZMod p) := by simp
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.symm.trans hx
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  have hmul_dvd : p ^ b ∣ p ^ (b - 1) * x.val := by
    have h1 : p ^ (b - 1) * p ∣ p ^ (b - 1) * x.val := Nat.mul_dvd_mul_left _ hdvd
    rwa [← pow_succ, Nat.sub_add_cancel hb] at h1
  have h0 : ((p ^ (b - 1) * x.val : ℕ) : ZMod (p ^ b)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hmul_dvd
  simpa [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using h0

private lemma zmod_pow_mul_eq_zero_iff {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b)
    (x : ZMod (p ^ b)) :
    (p : ZMod (p ^ b)) ^ (b - a) * x = 0 ↔
      ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x = 0 := by
  have : NeZero (p ^ b) := ⟨(pow_pos hp.pos b).ne'⟩
  constructor
  · intro h
    have h0 : ((p ^ (b - a) * x.val : ℕ) : ZMod (p ^ b)) = 0 := by
      simpa [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using h
    have hdvd : p ^ b ∣ p ^ (b - a) * x.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hdvd' : p ^ (b - a) * p ^ a ∣ p ^ (b - a) * x.val := by
      rwa [← pow_add, Nat.sub_add_cancel hab]
    have hda : p ^ a ∣ x.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (b - a))).mp hdvd'
    have hv : (x.val : ZMod (p ^ a)) = 0 := (ZMod.natCast_eq_zero_iff x.val (p ^ a)).mpr hda
    have h1 : ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) (x.val : ZMod (p ^ b)) =
        (x.val : ZMod (p ^ a)) := by simp
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.trans hv
  · exact zmod_pow_mul_eq_zero_of_cast_eq_zero hp hab x

private lemma sum_zmod_pow_eq_zero {p m : ℕ} (hp : p.Prime) (hndvd : ¬ (p - 1) ∣ m) :
    ∑ k ∈ Finset.Ico 1 p, (k : ZMod p) ^ m = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hbij : ∑ k ∈ Finset.Ico 1 p, (k : ZMod p) ^ m =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m := by
    refine Finset.sum_bij
      (fun k hk => Units.mk0 (k : ZMod p) (by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h0
        rw [Finset.mem_Ico] at hk
        exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 hdvd))
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq => ?_)
      (fun u _ => ?_)
      (fun _ _ => rfl)
    · have hval : (k₁ : ZMod p) = (k₂ : ZMod p) := congrArg Units.val heq
      rw [Finset.mem_Ico] at hk₁ hk₂
      have hv1 : (k₁ : ZMod p).val = k₁ := ZMod.val_natCast_of_lt hk₁.2
      have hv2 : (k₂ : ZMod p).val = k₂ := ZMod.val_natCast_of_lt hk₂.2
      rw [← hv1, ← hv2, hval]
    · have hu_pos : 1 ≤ (u : ZMod p).val := by
        have hne : (u : ZMod p).val ≠ 0 := by
          intro h0
          apply u.ne_zero
          rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero]
        omega
      refine ⟨(u : ZMod p).val, Finset.mem_Ico.mpr ⟨hu_pos, ZMod.val_lt _⟩, ?_⟩
      ext
      simp
  rw [hbij]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgm : g ^ m ≠ 1 := by
    intro h1
    exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  have hgm_ne : (g : ZMod p) ^ m - 1 ≠ 0 := by
    intro h0
    apply hgm
    ext
    simpa [sub_eq_zero] using h0
  have hshift : (g : ZMod p) ^ m * (∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m) =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => g * u) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel h)
      (fun u _ => ⟨g⁻¹ * u, Finset.mem_univ _, by group⟩)
      (fun u _ => by rw [Units.val_mul, mul_pow])
  have hzero : ((g : ZMod p) ^ m - 1) * (∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hgm_ne

private lemma sum_zmod_inv_pow_eq_zero {p m : ℕ} (hp : p.Prime) (hndvd : ¬ (p - 1) ∣ m) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ m = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hinv_eq : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ m =
      ∑ k ∈ Finset.Ico 1 p, (k : ZMod p) ^ m := by
    have hbij1 : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ m =
        ∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ m := by
      refine Finset.sum_bij
        (fun k hk => Units.mk0 (k : ZMod p) (by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h0
          rw [Finset.mem_Ico] at hk
          exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 hdvd))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have hval : (k₁ : ZMod p) = (k₂ : ZMod p) := congrArg Units.val heq
          rw [Finset.mem_Ico] at hk₁ hk₂
          rw [← ZMod.val_natCast_of_lt hk₁.2, ← ZMod.val_natCast_of_lt hk₂.2, hval])
        (fun u _ => by
          have hu_pos : 1 ≤ (u : ZMod p).val := by
            have hne : (u : ZMod p).val ≠ 0 := fun h0 =>
              u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero])
            omega
          exact ⟨(u : ZMod p).val, Finset.mem_Ico.mpr ⟨hu_pos, ZMod.val_lt _⟩,
            Units.ext (by simp)⟩)
        (fun k hk => by simp)
    have hbij2 : ∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ m =
        ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m := by
      refine Finset.sum_bij (fun u _ => u⁻¹) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => inv_injective h)
        (fun u _ => ⟨u⁻¹, Finset.mem_univ _, inv_inv u⟩) (fun _ _ => rfl)
    have hbij3 : ∑ k ∈ Finset.Ico 1 p, (k : ZMod p) ^ m =
        ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m := by
      refine Finset.sum_bij
        (fun k hk => Units.mk0 (k : ZMod p) (by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h0
          rw [Finset.mem_Ico] at hk
          exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 hdvd))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have hval : (k₁ : ZMod p) = (k₂ : ZMod p) := congrArg Units.val heq
          rw [Finset.mem_Ico] at hk₁ hk₂
          rw [← ZMod.val_natCast_of_lt hk₁.2, ← ZMod.val_natCast_of_lt hk₂.2, hval])
        (fun u _ => by
          have hu_pos : 1 ≤ (u : ZMod p).val := by
            have hne : (u : ZMod p).val ≠ 0 := fun h0 =>
              u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero])
            omega
          exact ⟨(u : ZMod p).val, Finset.mem_Ico.mpr ⟨hu_pos, ZMod.val_lt _⟩,
            Units.ext (by simp)⟩)
        (fun _ _ => rfl)
    rw [hbij1, hbij2, ← hbij3]
  rw [hinv_eq]
  exact sum_zmod_pow_eq_zero hp hndvd

private lemma castHom_inv_zmod {p k a b : ℕ} (hp : p.Prime) (hab : a ≤ b)
    (hk : k ∈ Finset.Ico 1 p) :
    ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) ((k : ZMod (p ^ b))⁻¹) =
      (k : ZMod (p ^ a))⁻¹ := by
  have hcop := coprime_of_mem_Ico hp hk
  have hu : IsUnit (k : ZMod (p ^ a)) := isUnit_natCast_zmod_pow hcop
  apply cancel_unit_zmod hu
  have h1 := congrArg (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)))
    (natCast_mul_inv_zmod (e := b) hcop)
  simp only [map_mul, map_natCast, map_one] at h1
  rw [h1, natCast_mul_inv_zmod hcop]

private lemma castHom_inv_zmod_p {p k b : ℕ} (hp : p.Prime) (hb : b ≠ 0)
    (hk : k ∈ Finset.Ico 1 p) :
    ZMod.castHom (dvd_pow_self p hb) (ZMod p) ((k : ZMod (p ^ b))⁻¹) =
      (k : ZMod p)⁻¹ := by
  have hcop := coprime_of_mem_Ico hp hk
  have hu : IsUnit (k : ZMod p) := (ZMod.isUnit_iff_coprime k p).mpr hcop
  apply cancel_unit_zmod hu
  have h1 := congrArg (ZMod.castHom (dvd_pow_self p hb) (ZMod p))
    (natCast_mul_inv_zmod (e := b) hcop)
  simp only [map_mul, map_natCast, map_one] at h1
  rw [h1, ZMod.mul_inv_of_unit _ hu]

/- ## Part 2: Exact pairing identity in `ZMod (p ^ 4)` -/

private lemma sum_Ico_reflect {R : Type*} [AddCommMonoid R] (p : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.Ico 1 p, f (p - k) = ∑ k ∈ Finset.Ico 1 p, f k := by
  refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨p - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma pairing_identity_zmod {p e : ℕ} (hp : p.Prime) :
    4 * (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ e))⁻¹) +
      2 * (p : ZMod (p ^ e)) * (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ e))⁻¹) ^ 2) =
    (p : ZMod (p ^ e)) ^ 3 *
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ e))⁻¹) ^ 2 * (((p - k : ℕ) : ZMod (p ^ e))⁻¹) ^ 2 := by
  let u : ℕ → ZMod (p ^ e) := fun k => (k : ZMod (p ^ e))⁻¹
  let v : ℕ → ZMod (p ^ e) := fun k => ((p - k : ℕ) : ZMod (p ^ e))⁻¹
  have hcop_v (k : ℕ) (hk : k ∈ Finset.Ico 1 p) : Nat.Coprime (p - k) p := by
    rw [Finset.mem_Ico] at hk
    exact coprime_of_mem_Ico hp (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have huv_add (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
      u k + v k = (p : ZMod (p ^ e)) * u k * v k := by
    have hk_le : k ≤ p := (Finset.mem_Ico.mp hk).2.le
    have hcop_k := coprime_of_mem_Ico hp hk
    have hcop_pk := hcop_v k hk
    apply cancel_unit_zmod (isUnit_natCast_zmod_pow hcop_k)
    apply cancel_unit_zmod (isUnit_natCast_zmod_pow hcop_pk)
    have h1 : (k : ZMod (p ^ e)) * u k = 1 := natCast_mul_inv_zmod hcop_k
    have h2 : ((p - k : ℕ) : ZMod (p ^ e)) * v k = 1 := natCast_mul_inv_zmod hcop_pk
    have hadd : ((p - k : ℕ) : ZMod (p ^ e)) + (k : ZMod (p ^ e)) = (p : ZMod (p ^ e)) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hk_le]
    calc ((p - k : ℕ) : ZMod (p ^ e)) * ((k : ZMod (p ^ e)) * (u k + v k))
        = ((p - k : ℕ) : ZMod (p ^ e)) * ((k : ZMod (p ^ e)) * u k) +
          (k : ZMod (p ^ e)) * (((p - k : ℕ) : ZMod (p ^ e)) * v k) := by ring
      _ = ((p - k : ℕ) : ZMod (p ^ e)) + (k : ZMod (p ^ e)) := by rw [h1, h2, mul_one, mul_one]
      _ = (p : ZMod (p ^ e)) := hadd
      _ = (p : ZMod (p ^ e)) * ((k : ZMod (p ^ e)) * u k) *
          (((p - k : ℕ) : ZMod (p ^ e)) * v k) := by rw [h1, h2, mul_one, mul_one]
      _ = ((p - k : ℕ) : ZMod (p ^ e)) * ((k : ZMod (p ^ e)) * ((p : ZMod (p ^ e)) * u k * v k)) := by
          ring
  have huv_eq (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
      u k * v k = -(u k) ^ 2 + (p : ZMod (p ^ e)) * (u k) ^ 2 * v k := by
    have h := congrArg (fun t => u k * t) (huv_add k hk)
    linear_combination h
  have h2s1 : 2 * (∑ k ∈ Finset.Ico 1 p, u k) =
      (p : ZMod (p ^ e)) * ∑ k ∈ Finset.Ico 1 p, u k * v k := by
    calc 2 * (∑ k ∈ Finset.Ico 1 p, u k)
        = (∑ k ∈ Finset.Ico 1 p, u k) + (∑ k ∈ Finset.Ico 1 p, v k) := by
          rw [two_mul, sum_Ico_reflect p u]
      _ = ∑ k ∈ Finset.Ico 1 p, (u k + v k) := (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.Ico 1 p, (p : ZMod (p ^ e)) * (u k * v k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [huv_add k hk, mul_assoc]
      _ = (p : ZMod (p ^ e)) * ∑ k ∈ Finset.Ico 1 p, u k * v k := (Finset.mul_sum ..).symm
  have hsum_uv : ∑ k ∈ Finset.Ico 1 p, u k * v k =
      -(∑ k ∈ Finset.Ico 1 p, (u k) ^ 2) +
        (p : ZMod (p ^ e)) * ∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * v k := by
    calc ∑ k ∈ Finset.Ico 1 p, u k * v k
        = ∑ k ∈ Finset.Ico 1 p, (-(u k) ^ 2 + (p : ZMod (p ^ e)) * ((u k) ^ 2 * v k)) := by
          refine Finset.sum_congr rfl fun k hk => by rw [huv_eq k hk, mul_assoc]
      _ = -(∑ k ∈ Finset.Ico 1 p, (u k) ^ 2) +
          (p : ZMod (p ^ e)) * ∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * v k := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h2u2v : 2 * (∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * v k) =
      (p : ZMod (p ^ e)) * ∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * (v k) ^ 2 := by
    have href : ∑ k ∈ Finset.Ico 1 p, (v k) ^ 2 * u k =
        ∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * v k := by
      have h1 := sum_Ico_reflect p (fun k => (u k) ^ 2 * v k)
      rw [← h1]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      simp only [u, v, Nat.sub_sub_self hk.2.le]
    calc 2 * (∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * v k)
        = (∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * v k) + (∑ k ∈ Finset.Ico 1 p, (v k) ^ 2 * u k) := by
          rw [two_mul, href]
      _ = ∑ k ∈ Finset.Ico 1 p, ((u k) ^ 2 * v k + (v k) ^ 2 * u k) := (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.Ico 1 p, (p : ZMod (p ^ e)) * ((u k) ^ 2 * (v k) ^ 2) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hadd := huv_add k hk
          calc (u k) ^ 2 * v k + (v k) ^ 2 * u k
              = u k * v k * (u k + v k) := by ring
            _ = u k * v k * ((p : ZMod (p ^ e)) * u k * v k) := by rw [hadd]
            _ = (p : ZMod (p ^ e)) * ((u k) ^ 2 * (v k) ^ 2) := by ring
      _ = (p : ZMod (p ^ e)) * ∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * (v k) ^ 2 :=
          (Finset.mul_sum ..).symm
  calc 4 * (∑ k ∈ Finset.Ico 1 p, u k) +
        2 * (p : ZMod (p ^ e)) * (∑ k ∈ Finset.Ico 1 p, (u k) ^ 2)
      = 2 * (2 * (∑ k ∈ Finset.Ico 1 p, u k)) +
        2 * (p : ZMod (p ^ e)) * (∑ k ∈ Finset.Ico 1 p, (u k) ^ 2) := by ring
    _ = 2 * ((p : ZMod (p ^ e)) * (-(∑ k ∈ Finset.Ico 1 p, (u k) ^ 2) +
          (p : ZMod (p ^ e)) * ∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * v k)) +
        2 * (p : ZMod (p ^ e)) * (∑ k ∈ Finset.Ico 1 p, (u k) ^ 2) := by
          rw [h2s1, hsum_uv]
    _ = (p : ZMod (p ^ e)) ^ 2 * (2 * ∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * v k) := by ring
    _ = (p : ZMod (p ^ e)) ^ 3 * ∑ k ∈ Finset.Ico 1 p, (u k) ^ 2 * (v k) ^ 2 := by
          rw [h2u2v]; ring

private lemma s1_mod_p2_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : p > 3) :
    ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹ = 0 := by
  have hp5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
    omega
  have hpair := pairing_identity_zmod (e := 2) hp
  have hp3_zero : (p : ZMod (p ^ 2)) ^ 3 = 0 := by
    have h2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    calc (p : ZMod (p ^ 2)) ^ 3 = (p : ZMod (p ^ 2)) ^ 2 * (p : ZMod (p ^ 2)) := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hs2_mod_p : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hcast : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
          (((k : ZMod (p ^ 2))⁻¹) ^ 2) = ((k : ZMod p)⁻¹) ^ 2 := fun k hk => by
      rw [map_pow, castHom_inv_zmod_p hp (by decide : 2 ≠ 0) hk]
    rw [Finset.sum_congr rfl hcast]
    have hndvd : ¬ (p - 1) ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact sum_zmod_inv_pow_eq_zero hp hndvd
  have hps2 : (p : ZMod (p ^ 2)) * (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 2) = 0 := by
    simpa using zmod_pow_mul_eq_zero_of_mod_p hp (b := 2) (by decide) _ hs2_mod_p
  rw [hp3_zero, zero_mul, mul_assoc, hps2, mul_zero, add_zero] at hpair
  have hcop4 : Nat.Coprime 4 p := (hp.coprime_iff_not_dvd.mpr fun hdvd => by
    have := Nat.le_of_dvd (by decide) hdvd; omega).symm
  have hu4 : IsUnit (4 : ZMod (p ^ 2)) := by
    simpa using isUnit_natCast_zmod_pow (e := 2) hcop4
  exact cancel_unit_zmod hu4 (by simpa using hpair)

private lemma two_s1_add_p_s2_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : p > 5) :
    2 * (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 4))⁻¹) +
      (p : ZMod (p ^ 4)) * (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 2) = 0 := by
  have hpair := pairing_identity_zmod (e := 4) hp
  have hrhs_mod_p : ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p)
      (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 2 *
        (((p - k : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p)
          (((k : ZMod (p ^ 4))⁻¹) ^ 2 * (((p - k : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2) =
        ((k : ZMod p)⁻¹) ^ 4 := by
      intro k hk
      have hk_le : k ≤ p := (Finset.mem_Ico.mp hk).2.le
      have hpk_mem : p - k ∈ Finset.Ico 1 p := by
        rw [Finset.mem_Ico] at hk ⊢; omega
      rw [map_mul, map_pow, map_pow,
          castHom_inv_zmod_p hp (by decide : 4 ≠ 0) hk,
          castHom_inv_zmod_p hp (by decide : 4 ≠ 0) hpk_mem]
      have hneg : (((p - k : ℕ) : ZMod p)⁻¹) = -((k : ZMod p)⁻¹) := by
        have hcop_k := coprime_of_mem_Ico hp hk
        have hcop_pk := coprime_of_mem_Ico hp hpk_mem
        have huk : IsUnit (k : ZMod p) := (ZMod.isUnit_iff_coprime k p).mpr hcop_k
        have hupk : IsUnit ((p - k : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime (p - k) p).mpr hcop_pk
        apply cancel_unit_zmod hupk
        rw [ZMod.mul_inv_of_unit _ hupk]
        have hpk_cast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
          have hadd : ((p - k : ℕ) : ZMod p) + (k : ZMod p) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel hk_le, ZMod.natCast_self]
          exact eq_neg_of_add_eq_zero_left hadd
        rw [hpk_cast, neg_mul_neg, ZMod.mul_inv_of_unit _ huk]
      rw [hneg, neg_sq]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hndvd : ¬ (p - 1) ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact sum_zmod_inv_pow_eq_zero hp hndvd
  have hrhs_zero : (p : ZMod (p ^ 4)) ^ 3 *
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 2 *
        (((p - k : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2 = 0 := by
    simpa using zmod_pow_mul_eq_zero_of_mod_p hp (b := 4) (by decide) _ hrhs_mod_p
  rw [hrhs_zero] at hpair
  have hcop2 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr fun hdvd => by
    have := Nat.le_of_dvd (by decide) hdvd; omega).symm
  have hu2 : IsUnit (2 : ZMod (p ^ 4)) := by
    simpa using isUnit_natCast_zmod_pow (e := 4) hcop2
  apply cancel_unit_zmod hu2
  rw [mul_zero]
  linear_combination hpair

/- ## Part 3: Product expansion mod `p ^ 4` and Wolstenholme's theorem -/

private lemma six_prod_one_add_mul {ι R : Type*} [DecidableEq ι] [CommRing R]
    {π : R} (hπ : π ^ 4 = 0) (a : ι → R) (s : Finset ι) :
    6 * (∏ i ∈ s, (1 + π * a i)) =
      6 + 6 * π * (∑ i ∈ s, a i) +
      3 * π ^ 2 * ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) +
      π ^ 3 * ((∑ i ∈ s, a i) ^ 3 - 3 * (∑ i ∈ s, a i) * (∑ i ∈ s, a i ^ 2) +
        2 * ∑ i ∈ s, a i ^ 3) := by
  -- Track `(e1, e2, e3)` inductively alongside the Newton power-sum identities.
  suffices h : ∃ e2 e3 : R,
      ∏ i ∈ s, (1 + π * a i) = 1 + π * (∑ i ∈ s, a i) + π ^ 2 * e2 + π ^ 3 * e3 ∧
      2 * e2 = (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 ∧
      6 * e3 = (∑ i ∈ s, a i) ^ 3 - 3 * (∑ i ∈ s, a i) * (∑ i ∈ s, a i ^ 2) +
        2 * ∑ i ∈ s, a i ^ 3 by
    obtain ⟨e2, e3, hprod, he2, he3⟩ := h
    calc 6 * ∏ i ∈ s, (1 + π * a i)
        = 6 + 6 * π * (∑ i ∈ s, a i) + 3 * π ^ 2 * (2 * e2) + π ^ 3 * (6 * e3) := by
          rw [hprod]; ring
      _ = _ := by rw [he2, he3]
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, by simp, by simp, by simp⟩
  | insert x t hx ih =>
    obtain ⟨e2, e3, hprod, he2, he3⟩ := ih
    let s1 := ∑ i ∈ t, a i
    let s2 := ∑ i ∈ t, a i ^ 2
    let s3 := ∑ i ∈ t, a i ^ 3
    refine ⟨e2 + a x * s1, e3 + a x * e2, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert hx, hprod, Finset.sum_insert hx]
      calc (1 + π * a x) * (1 + π * s1 + π ^ 2 * e2 + π ^ 3 * e3)
          = 1 + π * (a x + s1) + π ^ 2 * (e2 + a x * s1) + π ^ 3 * (e3 + a x * e2) +
            π ^ 4 * (a x * e3) := by ring
        _ = 1 + π * (a x + s1) + π ^ 2 * (e2 + a x * s1) + π ^ 3 * (e3 + a x * e2) := by
          rw [hπ, zero_mul, add_zero]
    · rw [Finset.sum_insert hx, Finset.sum_insert hx]
      linear_combination he2
    · rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
      linear_combination he3 + 3 * a x * he2

private lemma choose_eq_prod_one_add_mul {p e : ℕ} (hp : p.Prime) :
    ((2 * p - 1).choose (p - 1) : ZMod (p ^ e)) =
      ∏ k ∈ Finset.Ico 1 p, (1 + (p : ZMod (p ^ e)) * (k : ZMod (p ^ e))⁻¹) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hfact_eq : (p - 1).factorial = ∏ k ∈ Finset.Ico 1 p, k := by
    have h1 : ∏ k ∈ Finset.Ico 1 p, k = ∏ i ∈ Finset.range (p - 1), (i + 1) := by
      refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk; omega
    rw [h1, Finset.prod_range_add_one_eq_factorial]
  have hdesc_eq : (2 * p - 1).descFactorial (p - 1) = ∏ k ∈ Finset.Ico 1 p, (p + k) := by
    rw [Nat.descFactorial_eq_prod_range]
    refine Finset.prod_bij (fun i _ => p - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨p - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi; omega
  have hnat : (p - 1).factorial * (2 * p - 1).choose (p - 1) =
      (2 * p - 1).descFactorial (p - 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [hfact_eq, hdesc_eq] at hnat
  have hcast : (∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ e))) *
      ((2 * p - 1).choose (p - 1) : ZMod (p ^ e)) =
      ∏ k ∈ Finset.Ico 1 p, ((p : ZMod (p ^ e)) + (k : ZMod (p ^ e))) := by
    have h := congrArg (fun n : ℕ => (n : ZMod (p ^ e))) hnat
    simpa [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] using h
  have hprod_inv : (∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ e))⁻¹) *
      (∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ e))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k hk => ?_
    rw [mul_comm]
    exact natCast_mul_inv_zmod (coprime_of_mem_Ico hp hk)
  calc ((2 * p - 1).choose (p - 1) : ZMod (p ^ e))
      = 1 * ((2 * p - 1).choose (p - 1) : ZMod (p ^ e)) := (one_mul _).symm
    _ = (∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ e))⁻¹) *
        ((∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ e))) *
          ((2 * p - 1).choose (p - 1) : ZMod (p ^ e))) := by
          rw [← mul_assoc, hprod_inv]
    _ = (∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ e))⁻¹) *
        (∏ k ∈ Finset.Ico 1 p, ((p : ZMod (p ^ e)) + (k : ZMod (p ^ e)))) := by
          rw [hcast]
    _ = ∏ k ∈ Finset.Ico 1 p, (1 + (p : ZMod (p ^ e)) * (k : ZMod (p ^ e))⁻¹) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hinv := natCast_mul_inv_zmod (e := e) (coprime_of_mem_Ico hp hk)
          calc (k : ZMod (p ^ e))⁻¹ * ((p : ZMod (p ^ e)) + (k : ZMod (p ^ e)))
              = (k : ZMod (p ^ e)) * (k : ZMod (p ^ e))⁻¹ +
                (p : ZMod (p ^ e)) * (k : ZMod (p ^ e))⁻¹ := by ring
            _ = 1 + (p : ZMod (p ^ e)) * (k : ZMod (p ^ e))⁻¹ := by rw [hinv]

private lemma six_choose_zmod_p4 {p : ℕ} (hp : p.Prime) (hp3 : p > 3) :
    6 * ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) =
      6 + 6 * (p : ZMod (p ^ 4)) * (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 4))⁻¹) -
        3 * (p : ZMod (p ^ 4)) ^ 2 * (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 2) := by
  have hp4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [choose_eq_prod_one_add_mul hp, six_prod_one_add_mul hp4]
  set s1 : ZMod (p ^ 4) := ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 4))⁻¹
  set s2 : ZMod (p ^ 4) := ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 2
  set s3 : ZMod (p ^ 4) := ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 3
  -- `s1` vanishes mod `p ^ 2`, so `p ^ 2 * s1 = 0` in `ZMod (p ^ 4)` and `p * s1 = 0` mod `p ^ 3`:
  have hs1_p2 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2)) s1 = 0 := by
    rw [map_sum]
    have hcast : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2)) ((k : ZMod (p ^ 4))⁻¹) =
        (k : ZMod (p ^ 2))⁻¹ := fun k hk => castHom_inv_zmod hp (by decide : 2 ≤ 4) hk
    rw [Finset.sum_congr rfl hcast]
    exact s1_mod_p2_eq_zero hp hp3
  have hp5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
    omega
  have hp2_s1 : (p : ZMod (p ^ 4)) ^ 2 * s1 = 0 := by
    simpa using zmod_pow_mul_eq_zero_of_cast_eq_zero hp (a := 2) (b := 4) (by decide) s1 hs1_p2
  -- `s3` vanishes mod `p`, so `p ^ 3 * s3 = 0` in `ZMod (p ^ 4)`:
  have hs3_p : ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p) s3 = 0 := by
    rw [map_sum]
    have hcast : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p)
          (((k : ZMod (p ^ 4))⁻¹) ^ 3) = ((k : ZMod p)⁻¹) ^ 3 := fun k hk => by
      rw [map_pow, castHom_inv_zmod_p hp (by decide : 4 ≠ 0) hk]
    rw [Finset.sum_congr rfl hcast]
    have hndvd : ¬ (p - 1) ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact sum_zmod_inv_pow_eq_zero hp hndvd
  have hp3_s3 : (p : ZMod (p ^ 4)) ^ 3 * s3 = 0 := by
    simpa using zmod_pow_mul_eq_zero_of_mod_p hp (b := 4) (by decide) s3 hs3_p
  have hp2_s1_sq : (p : ZMod (p ^ 4)) ^ 2 * s1 ^ 2 = 0 := by
    calc (p : ZMod (p ^ 4)) ^ 2 * s1 ^ 2 = ((p : ZMod (p ^ 4)) ^ 2 * s1) * s1 := by ring
      _ = 0 := by rw [hp2_s1, zero_mul]
  have hp3_s1_cb : (p : ZMod (p ^ 4)) ^ 3 * s1 ^ 3 = 0 := by
    calc (p : ZMod (p ^ 4)) ^ 3 * s1 ^ 3 = (p : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) ^ 2 * s1) * s1 ^ 2 := by ring
      _ = 0 := by rw [hp2_s1, mul_zero, zero_mul]
  have hp3_s1_s2 : (p : ZMod (p ^ 4)) ^ 3 * (s1 * s2) = 0 := by
    calc (p : ZMod (p ^ 4)) ^ 3 * (s1 * s2) = (p : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) ^ 2 * s1) * s2 := by ring
      _ = 0 := by rw [hp2_s1, mul_zero, zero_mul]
  linear_combination 3 * hp2_s1_sq + hp3_s1_cb - 3 * hp3_s1_s2 + 2 * hp3_s3

/-- Wolstenholme's Theorem (1862): for every prime `p > 3`, `binom(2p - 1, p - 1) ≡ 1 [MOD p ^ 3]`. -/
theorem wolstenholme_theorem_proved {p : ℕ} (hp : p.Prime) (hp3 : p > 3) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h6 := congrArg (ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3)))
    (six_choose_zmod_p4 hp hp3)
  simp only [map_mul, map_add, map_sub, map_pow, map_natCast, map_sum, map_ofNat] at h6
  have hs1_p2 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
      (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))⁻¹) = 0 := by
    rw [map_sum]
    have hcast : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) ((k : ZMod (p ^ 3))⁻¹) =
        (k : ZMod (p ^ 2))⁻¹ := fun k hk => castHom_inv_zmod hp (by decide : 2 ≤ 3) hk
    rw [Finset.sum_congr rfl hcast]
    exact s1_mod_p2_eq_zero hp hp3
  have hp_s1 : (p : ZMod (p ^ 3)) * (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))⁻¹) = 0 := by
    simpa using zmod_pow_mul_eq_zero_of_cast_eq_zero hp (a := 2) (b := 3) (by decide) _ hs1_p2
  have hs2_p : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
      (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 3))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hcast : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
          (((k : ZMod (p ^ 3))⁻¹) ^ 2) = ((k : ZMod p)⁻¹) ^ 2 := fun k hk => by
      rw [map_pow, castHom_inv_zmod_p hp (by decide : 3 ≠ 0) hk]
    rw [Finset.sum_congr rfl hcast]
    have hp5 : 5 ≤ p := by
      have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    have hndvd : ¬ (p - 1) ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact sum_zmod_inv_pow_eq_zero hp hndvd
  have hp2_s2 : (p : ZMod (p ^ 3)) ^ 2 * (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 3))⁻¹) ^ 2) = 0 := by
    simpa using zmod_pow_mul_eq_zero_of_mod_p hp (b := 3) (by decide) _ hs2_p
  have hcast1 : ∑ k ∈ Finset.Ico 1 p,
      ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3)) ((k : ZMod (p ^ 4))⁻¹) =
      ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))⁻¹ :=
    Finset.sum_congr rfl fun k hk => castHom_inv_zmod hp (by decide : 3 ≤ 4) hk
  have hcast2 : ∑ k ∈ Finset.Ico 1 p,
      (ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3)) ((k : ZMod (p ^ 4))⁻¹)) ^ 2 =
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 3))⁻¹) ^ 2 :=
    Finset.sum_congr rfl fun k hk => by rw [castHom_inv_zmod hp (by decide : 3 ≤ 4) hk]
  rw [hcast1, hcast2] at h6
  have h6eq : 6 * ((2 * p - 1).choose (p - 1) : ZMod (p ^ 3)) = 6 * (1 : ZMod (p ^ 3)) := by
    linear_combination h6 + 6 * hp_s1 - 3 * hp2_s2
  have hcop6 : Nat.Coprime 6 p := (hp.coprime_iff_not_dvd.mpr fun hdvd => by
    rcases (hp.dvd_mul.mp (show p ∣ 2 * 3 from hdvd)) with h2 | h3
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h3; omega).symm
  have hu6 : IsUnit (6 : ZMod (p ^ 3)) := by
    simpa using isUnit_natCast_zmod_pow (e := 3) hcop6
  simpa using cancel_unit_zmod hu6 h6eq

/-- Exact mod-`p^4` binomial-harmonic identities for every prime `p > 5`:
`binom(2p - 1, p - 1) = 1 - p ^ 2 * s2` and `binom(2p - 1, p - 1) = 1 + 2 * p * s1` in `ZMod (p ^ 4)`. -/
theorem choose_mod_p4_eq_s2 {p : ℕ} (hp : p.Prime) (hp5 : p > 5) :
    ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) =
      1 - (p : ZMod (p ^ 4)) ^ 2 * (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 2) := by
  have h6 := six_choose_zmod_p4 hp (by omega)
  have hrel := two_s1_add_p_s2_eq_zero hp hp5
  have h6eq : 6 * ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) =
      6 * (1 - (p : ZMod (p ^ 4)) ^ 2 * (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 2)) := by
    linear_combination h6 + 3 * (p : ZMod (p ^ 4)) * hrel
  have hcop6 : Nat.Coprime 6 p := (hp.coprime_iff_not_dvd.mpr fun hdvd => by
    rcases (hp.dvd_mul.mp (show p ∣ 2 * 3 from hdvd)) with h2 | h3
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h3; omega).symm
  have hu6 : IsUnit (6 : ZMod (p ^ 4)) := by
    simpa using isUnit_natCast_zmod_pow (e := 4) hcop6
  exact cancel_unit_zmod hu6 h6eq

theorem choose_mod_p4_eq_s1 {p : ℕ} (hp : p.Prime) (hp5 : p > 5) :
    ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) =
      1 + 2 * (p : ZMod (p ^ 4)) * (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 4))⁻¹) := by
  have h1 := choose_mod_p4_eq_s2 hp hp5
  have hrel := two_s1_add_p_s2_eq_zero hp hp5
  linear_combination h1 - (p : ZMod (p ^ 4)) * hrel

/- ## Part 4: Four characterizations of Wolstenholme primes -/

/-- Inverse-square harmonic sum characterization: a prime `p > 7` is Wolstenholme iff
`∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2))⁻¹ ^ 2 = 0`. -/
theorem wolstenholme_iff_s2_mod_p2 (p : ℕ) :
    WolstenholmePrime.IsWolstenholmePrime p ↔
      p > 7 ∧ p.Prime ∧ ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 2 = 0 := by
  unfold WolstenholmePrime.IsWolstenholmePrime
  refine ⟨fun ⟨hp7, hp, hmod⟩ => ⟨hp7, hp, ?_⟩, fun ⟨hp7, hp, hs2⟩ => ⟨hp7, hp, ?_⟩⟩
  · rw [← ZMod.natCast_eq_natCast_iff] at hmod
    have hch := choose_mod_p4_eq_s2 hp (by omega)
    have h0 : (p : ZMod (p ^ 4)) ^ 2 *
        (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 2) = 0 := by
      rw [Nat.cast_one] at hmod
      linear_combination hch - hmod
    have hcast := (zmod_pow_mul_eq_zero_iff hp (a := 2) (b := 4) (by decide) _).mp h0
    rw [map_sum] at hcast
    have heq : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2))
          (((k : ZMod (p ^ 4))⁻¹) ^ 2) = ((k : ZMod (p ^ 2))⁻¹) ^ 2 := fun k hk => by
      rw [map_pow, castHom_inv_zmod hp (by decide : 2 ≤ 4) hk]
    rwa [Finset.sum_congr rfl heq] at hcast
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, choose_mod_p4_eq_s2 hp (by omega)]
    have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2))
        (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 4))⁻¹) ^ 2) = 0 := by
      rw [map_sum]
      have heq : ∀ k ∈ Finset.Ico 1 p,
          ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2))
            (((k : ZMod (p ^ 4))⁻¹) ^ 2) = ((k : ZMod (p ^ 2))⁻¹) ^ 2 := fun k hk => by
        rw [map_pow, castHom_inv_zmod hp (by decide : 2 ≤ 4) hk]
      rw [Finset.sum_congr rfl heq]
      exact hs2
    have h0 := (zmod_pow_mul_eq_zero_iff hp (a := 2) (b := 4) (by decide) _).mpr hcast
    rw [show (4 - 2 : ℕ) = 2 by rfl] at h0
    rw [h0, sub_zero]

/-- Harmonic number numerator characterization (proving the upstream textbook equivalence):
`IsWolstenholmePrime p ↔ p > 7 ∧ p.Prime ∧ (p ^ 3 : ℤ) ∣ (harmonic (p - 1)).num`. -/
theorem wolstenholme_iff_harmonic (p : ℕ) :
    WolstenholmePrime.IsWolstenholmePrime p ↔
      p > 7 ∧ p.Prime ∧ ((p ^ 3 : ℕ) : ℤ) ∣ (harmonic (p - 1)).num := by
  unfold WolstenholmePrime.IsWolstenholmePrime
  have hbridge : ∀ (hp7 : p > 7) (hp : p.Prime),
      ((2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 4] ↔
        ((p ^ 3 : ℕ) : ℤ) ∣ (harmonic (p - 1)).num) := by
    intro hp7 hp
    have hcop2 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr fun hdvd => by
      have := Nat.le_of_dvd (by decide) hdvd; omega).symm
    have hs1_iff : ((2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 4]) ↔
        ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))⁻¹ = 0 := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, choose_mod_p4_eq_s1 hp (by omega)]
      constructor
      · intro h
        have h0 : (2 : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) *
            ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 4))⁻¹) = 0 := by linear_combination h
        have hp_s1 : (p : ZMod (p ^ 4)) * ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 4))⁻¹ = 0 :=
          cancel_unit_zmod (by simpa using isUnit_natCast_zmod_pow (e := 4) hcop2) (by simpa using h0)
        have hcast := (zmod_pow_mul_eq_zero_iff hp (a := 3) (b := 4) (by decide) _).mp
          (by simpa using hp_s1)
        rw [map_sum] at hcast
        have heq : ∑ k ∈ Finset.Ico 1 p,
            ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3)) ((k : ZMod (p ^ 4))⁻¹) =
            ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))⁻¹ :=
          Finset.sum_congr rfl fun k hk => castHom_inv_zmod hp (by decide : 3 ≤ 4) hk
        rwa [heq] at hcast
      · intro hs1
        have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3))
            (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 4))⁻¹) = 0 := by
          rw [map_sum]
          have heq : ∑ k ∈ Finset.Ico 1 p,
              ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3)) ((k : ZMod (p ^ 4))⁻¹) =
              ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))⁻¹ :=
            Finset.sum_congr rfl fun k hk => castHom_inv_zmod hp (by decide : 3 ≤ 4) hk
          rw [heq]
          exact hs1
        have hp_s1 := (zmod_pow_mul_eq_zero_iff hp (a := 3) (b := 4) (by decide) _).mpr hcast
        rw [show (4 - 3 : ℕ) = 1 by rfl, pow_one] at hp_s1
        rw [mul_assoc, hp_s1, mul_zero, add_zero]
    rw [hs1_iff]
    -- Clear denominators using `D = (p - 1)!`:
    set D : ℕ := (p - 1).factorial
    have hcopD : Nat.Coprime D p := by
      have hndvd : ¬ p ∣ D := by
        intro hdvd
        have := hp.dvd_factorial.mp hdvd
        omega
      exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hharm_eq : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hD_mul : (D : ℚ) * harmonic (p - 1) =
        ((∑ k ∈ Finset.Ico 1 p, D / k : ℕ) : ℚ) := by
      rw [hharm_eq, Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hk_dvd : k ∣ D := Nat.dvd_factorial hk.1 (by omega)
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_div hk_dvd hk_ne, div_eq_mul_inv]
    have hrat_eq : (((D : ℤ) * (harmonic (p - 1)).num : ℤ) : ℚ) =
        ((((harmonic (p - 1)).den : ℤ) * ((∑ k ∈ Finset.Ico 1 p, D / k : ℕ) : ℤ) : ℤ) : ℚ) := by
      have h1 : ((harmonic (p - 1)).num : ℚ) = harmonic (p - 1) * (harmonic (p - 1)).den := by
        rw [Rat.mul_den_eq_num]
      calc (((D : ℤ) * (harmonic (p - 1)).num : ℤ) : ℚ)
          = ((D : ℚ) * harmonic (p - 1)) * (harmonic (p - 1)).den := by
            push_cast; rw [h1]; ring
        _ = ((∑ k ∈ Finset.Ico 1 p, D / k : ℕ) : ℚ) * (harmonic (p - 1)).den := by rw [hD_mul]
        _ = _ := by rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_comm]
    have hint_eq : (D : ℤ) * (harmonic (p - 1)).num =
        ((harmonic (p - 1)).den : ℤ) * ((∑ k ∈ Finset.Ico 1 p, D / k : ℕ) : ℤ) :=
      Rat.intCast_inj.mp hrat_eq
    have hden_dvd_D : (harmonic (p - 1)).den ∣ D := by
      have hdvd_z : ((harmonic (p - 1)).den : ℤ) ∣ (D : ℤ) * (harmonic (p - 1)).num :=
        ⟨_, hint_eq⟩
      have hdvd_n : (harmonic (p - 1)).den ∣ D * (harmonic (p - 1)).num.natAbs := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_z
        simpa [Int.natAbs_mul] using h1
      exact (harmonic (p - 1)).reduced.symm.dvd_of_dvd_mul_right hdvd_n
    have hcop_den : Nat.Coprime (harmonic (p - 1)).den p := hcopD.coprime_dvd_left hden_dvd_D
    have hD_s1 : (D : ZMod (p ^ 3)) * (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))⁻¹) =
        ((∑ k ∈ Finset.Ico 1 p, D / k : ℕ) : ZMod (p ^ 3)) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hcop_k := coprime_of_mem_Ico hp hk
      rw [Finset.mem_Ico] at hk
      have hk_dvd : k ∣ D := Nat.dvd_factorial hk.1 (by omega)
      apply cancel_unit_zmod (isUnit_natCast_zmod_pow hcop_k)
      have hmul : k * (D / k) = D := Nat.mul_div_cancel' hk_dvd
      calc (k : ZMod (p ^ 3)) * ((D : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹)
          = (D : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹) := by ring
        _ = (D : ZMod (p ^ 3)) := by rw [natCast_mul_inv_zmod hcop_k, mul_one]
        _ = ((k * (D / k) : ℕ) : ZMod (p ^ 3)) := by rw [hmul]
        _ = (k : ZMod (p ^ 3)) * ((D / k : ℕ) : ZMod (p ^ 3)) := by rw [Nat.cast_mul]
    have hcast_eq : (D : ZMod (p ^ 3)) * ((harmonic (p - 1)).num : ZMod (p ^ 3)) =
        ((harmonic (p - 1)).den : ZMod (p ^ 3)) *
          ((D : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))⁻¹) := by
      rw [hD_s1]
      have h := congrArg (fun z : ℤ => (z : ZMod (p ^ 3))) hint_eq
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h
      exact h
    have hnum_eq : ((harmonic (p - 1)).num : ZMod (p ^ 3)) =
        ((harmonic (p - 1)).den : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))⁻¹ := by
      apply cancel_unit_zmod (isUnit_natCast_zmod_pow (e := 3) hcopD)
      linear_combination hcast_eq
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hnum_eq]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h
      exact cancel_unit_zmod (isUnit_natCast_zmod_pow (e := 3) hcop_den) (by simpa using h)
  exact ⟨fun ⟨hp7, hp, h⟩ => ⟨hp7, hp, (hbridge hp7 hp).mp h⟩,
         fun ⟨hp7, hp, h⟩ => ⟨hp7, hp, (hbridge hp7 hp).mpr h⟩⟩

/-- Central binomial characterization: `IsWolstenholmePrime p ↔ p > 7 ∧ p.Prime ∧ binom(2p, p) ≡ 2 [MOD p ^ 4]`. -/
theorem wolstenholme_iff_central_binom (p : ℕ) :
    WolstenholmePrime.IsWolstenholmePrime p ↔
      p > 7 ∧ p.Prime ∧ (2 * p).choose p ≡ 2 [MOD p ^ 4] := by
  unfold WolstenholmePrime.IsWolstenholmePrime
  have hrel (hp : p.Prime) : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
    have hp1 : 1 ≤ p := hp.one_le
    have h1 := Nat.choose_mul_factorial_mul_factorial (show p ≤ 2 * p by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ 2 * p - 1 by omega)
    have hsub1 : 2 * p - p = p := by omega
    have hsub2 : 2 * p - 1 - (p - 1) = p := by omega
    rw [hsub1] at h1
    rw [hsub2] at h2
    have hf2p : (2 * p).factorial = 2 * p * (2 * p - 1).factorial := by
      conv_lhs => rw [show 2 * p = (2 * p - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)]
    have hfp : p.factorial = p * (p - 1).factorial := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hp1]
    have hmul : (2 * p).choose p * (p * (p - 1).factorial * p.factorial) =
        (2 * (2 * p - 1).choose (p - 1)) * (p * (p - 1).factorial * p.factorial) := by
      calc (2 * p).choose p * (p * (p - 1).factorial * p.factorial)
          = (2 * p).choose p * p.factorial * p.factorial := by rw [← hfp]; ring
        _ = (2 * p).factorial := h1
        _ = 2 * p * (2 * p - 1).factorial := hf2p
        _ = 2 * p * ((2 * p - 1).choose (p - 1) * (p - 1).factorial * p.factorial) := by rw [← h2]
        _ = (2 * (2 * p - 1).choose (p - 1)) * (p * (p - 1).factorial * p.factorial) := by ring
    have hpos : 0 < p * (p - 1).factorial * p.factorial :=
      Nat.mul_pos (Nat.mul_pos hp.pos (Nat.factorial_pos _)) (Nat.factorial_pos _)
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  refine ⟨fun ⟨hp7, hp, hmod⟩ => ⟨hp7, hp, ?_⟩, fun ⟨hp7, hp, hmod⟩ => ⟨hp7, hp, ?_⟩⟩
  · rw [hrel hp]
    simpa using hmod.mul_left 2
  · rw [hrel hp] at hmod
    have hcop2 : Nat.Coprime (p ^ 4) 2 :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd => by
        have := Nat.le_of_dvd (by decide) hdvd; omega).pow_left 4
    exact Nat.ModEq.cancel_left_of_coprime hcop2 (by simpa using hmod)

/-- Fermat power-sum characterization: for every prime `p > 7`,
`IsWolstenholmePrime p ↔ (p ^ 2 : ℤ) ∣ (2 * ∑ k ∈ Ico 1 p, k ^ (p - 3) - ∑ k ∈ Ico 1 p, k ^ (2 * p - 4))`. -/
theorem wolstenholme_iff_fermat_power_sum (p : ℕ) :
    WolstenholmePrime.IsWolstenholmePrime p ↔
      p > 7 ∧ p.Prime ∧
        ((p ^ 2 : ℕ) : ℤ) ∣
          (2 * ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (p - 3) -
            ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (2 * p - 4)) := by
  rw [wolstenholme_iff_s2_mod_p2]
  refine ⟨fun ⟨hp7, hp, hs2⟩ => ⟨hp7, hp, ?_⟩, fun ⟨hp7, hp, hdiv⟩ => ⟨hp7, hp, ?_⟩⟩
  · have hterm : ∀ k ∈ Finset.Ico 1 p,
        ((k : ZMod (p ^ 2))⁻¹) ^ 2 =
          2 * (k : ZMod (p ^ 2)) ^ (p - 3) - (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by
      intro k hk
      have hcop := coprime_of_mem_Ico hp hk
      have hflt : (k : ZMod p) ^ (p - 1) = 1 := by
        have : Fact p.Prime := ⟨hp⟩
        have hne : (k : ZMod p) ≠ 0 := by
          intro h0
          rw [Finset.mem_Ico] at hk
          exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 ((ZMod.natCast_eq_zero_iff k p).mp h0)
        exact ZMod.pow_card_sub_one_eq_one hne
      have hdvd_p : p ∣ k ^ (p - 1) - 1 := by
        have h1 : 1 ≤ k ^ (p - 1) := Nat.one_le_pow _ _ (Finset.mem_Ico.mp hk).1
        have hmod : k ^ (p - 1) ≡ 1 [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simpa [Nat.cast_pow] using hflt
        exact (Nat.modEq_iff_dvd' h1).mp hmod.symm
      have hsq_zero : ((k : ZMod (p ^ 2)) ^ (p - 1) - 1) ^ 2 = 0 := by
        have hdvd2 : p ^ 2 ∣ (k ^ (p - 1) - 1) ^ 2 := pow_dvd_pow_of_dvd hdvd_p 2
        have h0 : (((k ^ (p - 1) - 1) ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
        have h1 : 1 ≤ k ^ (p - 1) := Nat.one_le_pow _ _ (Finset.mem_Ico.mp hk).1
        simpa [Nat.cast_pow, Nat.cast_sub h1] using h0
      have hinv := natCast_mul_inv_zmod (e := 2) hcop
      have hmul := congrArg (fun t => ((k : ZMod (p ^ 2))⁻¹) ^ 2 * t) hsq_zero
      have hpow1 : ((k : ZMod (p ^ 2))⁻¹) ^ 2 * (k : ZMod (p ^ 2)) ^ (p - 1) =
          (k : ZMod (p ^ 2)) ^ (p - 3) := by
        have he : p - 1 = 2 + (p - 3) := by omega
        rw [he, pow_add]
        calc ((k : ZMod (p ^ 2))⁻¹) ^ 2 * ((k : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2)) ^ (p - 3))
            = ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) ^ 2 * (k : ZMod (p ^ 2)) ^ (p - 3) := by ring
          _ = (k : ZMod (p ^ 2)) ^ (p - 3) := by rw [hinv, one_pow, one_mul]
      have hpow2 : ((k : ZMod (p ^ 2))⁻¹) ^ 2 * ((k : ZMod (p ^ 2)) ^ (p - 1)) ^ 2 =
          (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by
        rw [← pow_mul]
        have he : (p - 1) * 2 = 2 + (2 * p - 4) := by omega
        rw [he, pow_add]
        calc ((k : ZMod (p ^ 2))⁻¹) ^ 2 * ((k : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2)) ^ (2 * p - 4))
            = ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) ^ 2 * (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by ring
          _ = (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by rw [hinv, one_pow, one_mul]
      rw [mul_zero] at hmul
      linear_combination hmul - hpow2 + 2 * hpow1
    have hsum_eq : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 2 =
        2 * (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2)) ^ (p - 3)) -
          ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hsum_eq]
    exact hs2
  · have hterm : ∀ k ∈ Finset.Ico 1 p,
        ((k : ZMod (p ^ 2))⁻¹) ^ 2 =
          2 * (k : ZMod (p ^ 2)) ^ (p - 3) - (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by
      intro k hk
      have hcop := coprime_of_mem_Ico hp hk
      have hflt : (k : ZMod p) ^ (p - 1) = 1 := by
        have : Fact p.Prime := ⟨hp⟩
        have hne : (k : ZMod p) ≠ 0 := by
          intro h0
          rw [Finset.mem_Ico] at hk
          exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 ((ZMod.natCast_eq_zero_iff k p).mp h0)
        exact ZMod.pow_card_sub_one_eq_one hne
      have hdvd_p : p ∣ k ^ (p - 1) - 1 := by
        have h1 : 1 ≤ k ^ (p - 1) := Nat.one_le_pow _ _ (Finset.mem_Ico.mp hk).1
        have hmod : k ^ (p - 1) ≡ 1 [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simpa [Nat.cast_pow] using hflt
        exact (Nat.modEq_iff_dvd' h1).mp hmod.symm
      have hsq_zero : ((k : ZMod (p ^ 2)) ^ (p - 1) - 1) ^ 2 = 0 := by
        have hdvd2 : p ^ 2 ∣ (k ^ (p - 1) - 1) ^ 2 := pow_dvd_pow_of_dvd hdvd_p 2
        have h0 : (((k ^ (p - 1) - 1) ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
        have h1 : 1 ≤ k ^ (p - 1) := Nat.one_le_pow _ _ (Finset.mem_Ico.mp hk).1
        simpa [Nat.cast_pow, Nat.cast_sub h1] using h0
      have hinv := natCast_mul_inv_zmod (e := 2) hcop
      have hmul := congrArg (fun t => ((k : ZMod (p ^ 2))⁻¹) ^ 2 * t) hsq_zero
      have hpow1 : ((k : ZMod (p ^ 2))⁻¹) ^ 2 * (k : ZMod (p ^ 2)) ^ (p - 1) =
          (k : ZMod (p ^ 2)) ^ (p - 3) := by
        have he : p - 1 = 2 + (p - 3) := by omega
        rw [he, pow_add]
        calc ((k : ZMod (p ^ 2))⁻¹) ^ 2 * ((k : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2)) ^ (p - 3))
            = ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) ^ 2 * (k : ZMod (p ^ 2)) ^ (p - 3) := by ring
          _ = (k : ZMod (p ^ 2)) ^ (p - 3) := by rw [hinv, one_pow, one_mul]
      have hpow2 : ((k : ZMod (p ^ 2))⁻¹) ^ 2 * ((k : ZMod (p ^ 2)) ^ (p - 1)) ^ 2 =
          (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by
        rw [← pow_mul]
        have he : (p - 1) * 2 = 2 + (2 * p - 4) := by omega
        rw [he, pow_add]
        calc ((k : ZMod (p ^ 2))⁻¹) ^ 2 * ((k : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2)) ^ (2 * p - 4))
            = ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) ^ 2 * (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by ring
          _ = (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by rw [hinv, one_pow, one_mul]
      rw [mul_zero] at hmul
      linear_combination hmul - hpow2 + 2 * hpow1
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_natCast] using h0

end OMA.WolstenholmeR2

namespace OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R2

open Finset

/-- Glaisher-McIntosh Bernoulli-to-power-sum congruence: for every prime `p > 7`, if `p` divides
the numerator of `bernoulli' (p - 3)`, then `p ^ 2` divides `2 * ∑ k^(p - 3) - ∑ k^(2p - 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p > 7 → p.Prime → (p : ℤ) ∣ (bernoulli' (p - 3)).num →
    ((p ^ 2 : ℕ) : ℤ) ∣
      (2 * ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (p - 3) -
        ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (2 * p - 4))

/-- Bernoulli formulation of the open Wolstenholme prime conjecture: infinitely many primes `p > 7`
divide the numerator of `bernoulli' (p - 3)`. -/
def H2 : Prop :=
  {p : ℕ | p > 7 ∧ p.Prime ∧ (p : ℤ) ∣ (bernoulli' (p - 3)).num}.Infinite

theorem main : H1 → H2 → type_of% @WolstenholmePrime.wolstenholme_prime_infinite := by
  intro hBern hInf
  refine hInf.mono fun p hp => ?_
  rcases hp with ⟨hp7, hp_prime, hdiv⟩
  exact (OMA.WolstenholmeR2.wolstenholme_iff_fermat_power_sum p).mpr
    ⟨hp7, hp_prime, hBern p hp7 hp_prime hdiv⟩

end OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R2
