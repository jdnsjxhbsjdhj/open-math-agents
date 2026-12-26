import OMAStatements.S_oeis_a294359
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

-- Credit: @Volkopat
-- Credit: @matteson
-- Credit: @semyonfox
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A294359

open PowerSeries
namespace OMA.Fibbinary

section
variable {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p]

private lemma power_coeff (hp : 1 < p) (F : PowerSeries R) (n : ℕ) :
    coeff n (F ^ p) = frobenius R p (if p ∣ n then coeff (n / p) F else 0) := by
  have h : map (frobenius R p) (expand p (by omega) F) = F ^ p :=
    MvPowerSeries.map_frobenius_expand p (by omega) (σ := Unit) (f := F)
  rw [← h, coeff_map, coeff_expand]

/-- The diagonal of H^(p*n) vanishes in every positive degree. -/
private lemma diagonal (hp : 1 < p) (H : PowerSeries R) (n : ℕ) (hn : 0 < n) :
    coeff n (H ^ (p * n)) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [pow_mul', power_coeff hp]
    split
    · rename_i hd
      have lo := Nat.div_lt_self hn hp
      have pos := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega : 0 < p)
      have h := ih (n / p) lo pos
      rw [Nat.mul_div_cancel' hd] at h
      rw [h, map_zero]
    · exact map_zero _

private lemma shifted (hp : 1 < p) (F H : PowerSeries R) (n : ℕ)
    (hn : 0 < n) (hd : p ∣ n) :
    coeff n ((1 + X * F ^ p) * H ^ (p * n)) = 0 := by
  rw [add_mul, one_mul, map_add, diagonal hp H n hn, zero_add, mul_assoc,
    pow_mul' H, ← mul_pow]
  cases n with
  | zero => omega
  | succ n =>
    have h : ¬p ∣ n := fun h => (not_le.mpr hp)
      (Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right h).mp hd))
    rw [coeff_succ_X_mul, power_coeff hp, if_neg h, map_zero]

end

/-- No special functional equation for F is needed once the shape of G is known. -/
private lemma parity {R : Type*} [CommRing R] [ExpChar R 2]
    (G F : PowerSeries R) (e : G = 1 + X * F ^ 2) (n : ℕ) (hn : 0 < n) :
    coeff n (G ^ ((n + 1) ^ 2)) = 0 := by
  rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · rw [show (m+m+1)^2 = 1 + (m+1) * (2 * (m+m)) by ring, pow_add, pow_one, pow_mul]
    conv_lhs => rhs; lhs; rw [e]
    exact shifted (by decide) F (G ^ (m+1)) _ hn (by omega)
  · rw [show (2*m+1+1)^2 = (2*(m+1)^2)*2 by ring, pow_mul,
      power_coeff (by decide : 1 < 2), if_neg (by omega), map_zero]

private lemma square (F : PowerSeries (ZMod 2)) : expand 2 (by decide) F = F ^ 2 := by
  simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply, expand] using
    (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := F))

end OMA.Fibbinary

open OMA.Fibbinary in
theorem OMA.solution : type_of% @OMA.S_oeis_a294359.main := by
  intro F h0 h n hn
  let i := Int.castRingHom (ZMod 2)
  let f := map i F
  let g := map i (Ring.inverse F)
  have hu : IsUnit F := isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one)
  have hfg : f * g = 1 := by
    unfold f g
    rw [← map_mul, Ring.mul_inverse_cancel F hu, map_one]
  have ef : f = f ^ 2 + X * (f ^ 2) ^ 2 := by
    rw [← expand_apply 2 (by decide), ← expand_apply (2*2) (by decide),
      expand_mul 2 (by decide) 2 (by decide)] at h
    simpa only [f, map_add, map_mul, map_X, map_expand, square] using congrArg (map i) h
  have eg : g = 1 + X * f ^ 2 := by
    calc
      g = f * g ^ 2 := by rw [sq, ← mul_assoc, hfg, one_mul]
      _ = (f ^ 2 + X * (f ^ 2) ^ 2) * g ^ 2 := by rw [← ef]
      _ = (f * g) ^ 2 + X * f ^ 2 * (f * g) ^ 2 := by ring
      _ = _ := by rw [hfg, one_pow, mul_one]
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  change i (coeff _ _) = 0
  rw [← coeff_map, map_pow]
  exact parity g f eg n hn
