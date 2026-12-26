import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2_H2_R1

/-- A coprime factor of a multiple of d³ dividing d⁵ inherits every prime cube. -/
def H1 : Prop :=
  ∀ a b d : ℕ, Nat.Coprime a b → d ^ 3 ∣ a * b → a * b ∣ d ^ 5 → Nat.Full 3 a

/-- For each base d the search only runs over divisors of d².
The quotient allows the two residual exponents after extracting cubes. -/
def H2 : Prop :=
  ∃ d r : ℕ, 0 < d ∧ 0 < r ∧ r ∣ d ^ 2 ∧ IsSquare (4 * d ^ 3 * r + 1)

theorem cube_transfer : H1 := by
  intro a b d hab hlo hhi p hp
  obtain ⟨hprime, hpa, _⟩ := Nat.mem_primeFactors.mp hp
  have hpd : p ∣ d := hprime.dvd_of_dvd_pow
    (dvd_trans (dvd_mul_of_dvd_left hpa b) hhi)
  have hpb : Nat.Coprime p b := hab.coprime_dvd_left hpa
  exact (hpb.pow_left 3).dvd_of_dvd_mul_right (dvd_trans (pow_dvd_pow_of_dvd hpd 3) hlo)

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2.H2 := by
  rintro transfer ⟨d, r, hd, hr, hdiv, w, hw⟩
  have hodd : w % 2 = 1 := by
    have hm := congrArg (fun x : ℕ => x % 2) hw
    change (4 * d ^ 3 * r + 1) % 2 = w * w % 2 at hm
    rw [Nat.mul_mod w w, Nat.add_mod, Nat.mul_mod (4 * d ^ 3) r, Nat.mul_mod 4] at hm
    by_contra h
    rw [show w % 2 = 0 by omega] at hm
    norm_num at hm
  let n := w / 2
  have he : w = 2 * n + 1 := by unfold n; omega
  rw [he] at hw
  have hprod : n * (n + 1) = d ^ 3 * r := by nlinarith
  have hn : 0 < n := by
    have hpos : 0 < n * (n + 1) := hprod.symm ▸ (show 0 < d ^ 3 * r by positivity)
    exact Nat.pos_of_mul_pos_right hpos
  have hlo : d ^ 3 ∣ n * (n + 1) := ⟨r, hprod⟩
  have hhi : n * (n + 1) ∣ d ^ 5 := by
    rw [hprod, show d ^ 5 = d ^ 3 * d ^ 2 by ring]
    exact mul_dvd_mul_left _ hdiv
  have hc : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  apply OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2.pell_fundamental_of_h2
  apply OMA.R_Erdos366_erdos_366_variants_weaker_R4.pell_of_weaker
  refine ⟨n, hn, transfer n (n + 1) d hc hlo hhi, ?_⟩
  rw [Nat.mul_comm n] at hlo hhi
  exact transfer (n + 1) n d hc.symm hlo hhi

end OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2_H2_R1
