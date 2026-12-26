import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Cylonyx

/-!
Coprime factors of the square v² refine the two fifth-power cofactors.
The square cofactor in the unramified case contradicts its residue modulo 16.
The ramified case gives a norm of the form u² + 5D². The absence of the
prime 3 from the output forces exactly one of u and the new linear base
to be divisible by 3.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

private theorem square_factor {a b v : ℕ} (hc : a.Coprime b) (he : a * b = v ^ 2) :
    ∃ s, a = s ^ 2 := by
  refine exists_eq_pow_of_mul_eq_pow ?_ he
  rw [Nat.isUnit_iff, gcd_eq_nat_gcd]
  exact hc

private theorem cofactor_mod16 {u w Q : ℕ} (hu : u % 2 = 1) (hw : u ^ 2 < w)
    (hd : 16 ∣ w - u ^ 2) (he : (w - u ^ 2) * Q = w ^ 5 - (u ^ 2) ^ 5) :
    (Q : ZMod 16) = 5 := by
  let d := w - u ^ 2
  let R := 10 * (u ^ 2) ^ 3 + 10 * (u ^ 2) ^ 2 * d + 5 * u ^ 2 * d ^ 2 + d ^ 3
  have hwu : w = u ^ 2 + d := by dsimp [d]; omega
  have hpoly : w ^ 5 = (u ^ 2) ^ 5 + d * (5 * (u ^ 2) ^ 4 + d * R) := by
    rw [hwu]
    dsimp only [R]
    ring
  have hQ : Q = 5 * (u ^ 2) ^ 4 + d * R := by
    apply Nat.eq_of_mul_eq_mul_left (by dsimp [d]; omega : 0 < d)
    change d * Q = d * _
    change d * Q = w ^ 5 - (u ^ 2) ^ 5 at he
    omega
  have hd0 : (d : ZMod 16) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have htab : ∀ z : ZMod 16, z.val % 2 = 1 → 5 * (z ^ 2) ^ 4 = 5 := by decide
  have hu' : (u : ZMod 16).val % 2 = 1 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] using hu
  rw [hQ]
  push_cast
  rw [hd0, zero_mul, add_zero]
  exact htab _ hu'

private theorem mod16_square_exclusion : ∀ z : ZMod 16, (z ^ 2) ^ 5 ≠ 5 := by decide
private theorem mod16_ramified : ∀ z : ZMod 16, 5 * (z ^ 2) ^ 5 = 5 → (z ^ 2).val = 1 := by
  decide

private theorem norm_three {u w s k : ℕ}
    (hw : ¬ 3 ∣ w) (he : w = u ^ 2 + 5 * (2 ^ (5 * k - 3) * 5 ^ 4 * s ^ 5) ^ 2) :
    3 ∣ u ∨ 3 ∣ s := by
  by_contra! h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have htab : ∀ z : ZMod 3, z ≠ 0 → z ^ 2 = 1 := by decide
  have hu : (u : ZMod 3) ≠ 0 := fun e => h.1 ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have hs : (s : ZMod 3) ≠ 0 := fun e => h.2 ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have hD : (2 : ZMod 3) ^ (5 * k - 3) * 5 ^ 4 * (s : ZMod 3) ^ 5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
      (pow_ne_zero _ hs)
  have hcast : (w : ZMod 3) =
      (u : ZMod 3) ^ 2 + 5 * ((2 : ZMod 3) ^ (5 * k - 3) * 5 ^ 4 * (s : ZMod 3) ^ 5) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod 3)) he
  rw [htab _ hu, htab _ hD] at hcast
  exact hw ((ZMod.natCast_eq_zero_iff _ _).mp (hcast.trans (by decide)))

/-- The ramified norm when three divides the original odd summand base. -/
def H1 : Prop :=
  ∀ u w k s t : ℕ, 1 ≤ k → 0 < u → 0 < s → 1 < t → 17 ≤ w →
    u % 2 = 1 → (5 * s * t) % 2 = 1 → w % 2 = 1 →
    u.Coprime (5 * s * t) → u.Coprime w → (5 * s * t).Coprime w →
    w % 8 = 1 → w % 16 = u ^ 2 % 16 → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) → t ^ 2 % 16 = 1 → ¬ 5 ∣ t →
    3 ∣ u → ¬ 3 ∣ s →
    w = u ^ 2 + 5 * (2 ^ (5 * k - 3) * 5 ^ 4 * s ^ 5) ^ 2 →
    (u ^ 2) ^ 5 + 2 ^ (10 * k - 6) * ((5 * s * t) ^ 2) ^ 5 ≠ w ^ 5

/-- The ramified norm when three divides the extracted linear base. -/
def H2 : Prop :=
  ∀ u w k s t : ℕ, 1 ≤ k → 0 < u → 0 < s → 1 < t → 17 ≤ w →
    u % 2 = 1 → (5 * s * t) % 2 = 1 → w % 2 = 1 →
    u.Coprime (5 * s * t) → u.Coprime w → (5 * s * t).Coprime w →
    w % 8 = 1 → w % 16 = u ^ 2 % 16 → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) → t ^ 2 % 16 = 1 → ¬ 5 ∣ t →
    ¬ 3 ∣ u → 3 ∣ s →
    w = u ^ 2 + 5 * (2 ^ (5 * k - 3) * 5 ^ 4 * s ^ 5) ^ 2 →
    (u ^ 2) ^ 5 + 2 ^ (10 * k - 6) * ((5 * s * t) ^ 2) ^ 5 ≠ w ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 u v w k hk hu hv hw huo hvo hwo huv huw hvw h8 hws hgt h17 hd16 h16 h he
  rcases h with ⟨_,a,b,ha,hb,hab,hd,hpow,hv2,_⟩ | ⟨_,a,b,ha,hb,hab,h5b,hd,hpow,hv2,hbs⟩
  · obtain ⟨t, ht⟩ := square_factor hab.symm (by rw [mul_comm, ← hv2])
    have hprod : (w - u ^ 2) * b ^ 5 = w ^ 5 - (u ^ 2) ^ 5 := by rw [hd,hpow]
    have hmod := cofactor_mod16 huo hgt hd16 hprod
    rw [ht] at hmod
    push_cast at hmod
    exact mod16_square_exclusion (t : ZMod 16) hmod
  · have h5b' : Nat.Coprime 5 b := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5b
    have hcop := h5b'.mul_left hab
    have hv2' : (5 * a) * b = v ^ 2 := hv2.symm
    obtain ⟨x, hx⟩ := square_factor hcop hv2'
    obtain ⟨t, ht⟩ := square_factor hcop.symm (by rwa [mul_comm])
    have h5x : 5 ∣ x := (by decide : Nat.Prime 5).dvd_of_dvd_pow ⟨a, hx.symm⟩
    obtain ⟨s, hs⟩ := h5x
    have ha' : a = 5 * s ^ 2 := by rw [hs, mul_pow] at hx; omega
    have hv' : v = 5 * s * t := by
      apply Nat.pow_left_injective (by decide : 2 ≠ 0)
      change v ^ 2 = (5 * s * t) ^ 2
      rw [hv2, ha', ht]
      ring
    have hprod : (w - u ^ 2) * (5 * b ^ 5) = w ^ 5 - (u ^ 2) ^ 5 := by
      rw [hd, hpow]
      ring
    have hmod := cofactor_mod16 huo hgt hd16 hprod
    rw [ht] at hmod
    push_cast at hmod
    have htmod : t ^ 2 % 16 = 1 := by
      have ht' : (((t ^ 2 : ℕ) : ZMod 16)).val = 1 := by
        simpa only [Nat.cast_pow] using mod16_ramified (t : ZMod 16) hmod
      simpa only [ZMod.val_natCast] using ht'
    have hgap : w - u ^ 2 = 5 * (2 ^ (5 * k - 3) * 5 ^ 4 * s ^ 5) ^ 2 := by
      have hexp : 10 * k - 6 = (5 * k - 3) * 2 := by omega
      rw [hd, ha', hexp, pow_mul]
      ring
    have hnorm : w = u ^ 2 + 5 * (2 ^ (5 * k - 3) * 5 ^ 4 * s ^ 5) ^ 2 := by omega
    have hw3 : ¬ 3 ∣ w := by
      intro h
      have h' := hws 3 (by decide) h
      omega
    have hts : ∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1 := by
      intro q hq hqt
      apply hbs q hq
      rw [ht]
      exact dvd_pow hqt (by decide : 2 ≠ 0)
    have h5t : ¬ 5 ∣ t := by
      intro h
      apply h5b
      rw [ht]
      exact dvd_pow h (by decide : 2 ≠ 0)
    have hs0 : 0 < s := by by_contra! h; simp [show s = 0 by omega] at ha'; omega
    have ht1 : 1 < t := by
      rw [ht] at hb
      exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by simpa using hb)
    have hno (hu3 : 3 ∣ u) (hs3 : 3 ∣ s) : False := by
      have hv3 : 3 ∣ v := by rw [hv']; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs3 _) _
      exact (by decide : ¬ Nat.Coprime 3 3) ((huv.coprime_dvd_left hu3).coprime_dvd_right hv3)
    rcases norm_three hw3 hnorm with h3u | h3s
    · have h3s : ¬ 3 ∣ s := hno h3u
      subst v
      exact h1 u w k s t hk hu hs0 ht1 h17 huo hvo hwo huv huw hvw h8 h16 hws hts htmod h5t
        h3u h3s hnorm he
    · have h3u : ¬ 3 ∣ u := fun h => hno h h3s
      subst v
      exact h2 u w k s t hk hu hs0 ht1 h17 huo hvo hwo huv huw hvw h8 h16 hws hts htmod h5t
        h3u h3s hnorm he

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
