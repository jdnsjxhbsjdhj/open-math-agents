import OMAReductions.R_mo_337954_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H1

private lemma dvd_of_squarefree_dvd_sq {d w : ℕ} (hsq : Squarefree d) (hd0 : 0 < d)
    (hdvd : d ∣ w ^ 2) : d ∣ w := by
  set g := Nat.gcd d w
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w hd0
  rcases Nat.gcd_dvd_left d w with ⟨d', hd'⟩
  rcases Nat.gcd_dvd_right d w with ⟨w', hw'⟩
  change d = g * d' at hd'
  change w = g * w' at hw'
  have hcop : Nat.Coprime d' w' := by
    have hmul : g * Nat.gcd d' w' = g := by
      rw [← Nat.gcd_mul_left, ← hd', ← hw']
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa [mul_one] using hmul)
  have hd'_dvd : d' ∣ g * w' ^ 2 := by
    rcases hdvd with ⟨k, hk⟩
    have h1 : g * (g * w' ^ 2) = g * (d' * k) := by
      have : w ^ 2 = g * (g * w' ^ 2) := by rw [hw']; ring
      have : d * k = g * (d' * k) := by rw [hd']; ring
      linarith
    exact ⟨k, (Nat.eq_of_mul_eq_mul_left hg_pos h1)⟩
  have hd'_dvd_g : d' ∣ g := (hcop.pow_right 2).dvd_of_dvd_mul_right hd'_dvd
  rcases hd'_dvd_g with ⟨m, hm⟩
  have hsq_dvd : d' * d' ∣ d := ⟨m, by rw [hd', hm]; ring⟩
  have hunit : IsUnit d' := hsq d' hsq_dvd
  have hd'1 : d' = 1 := Nat.isUnit_iff.mp hunit
  have hdg : d = g := by rw [hd', hd'1, mul_one]
  rw [hdg]
  exact Nat.gcd_dvd_right d w

private lemma sq_dvd_of_squarefree_cube_dvd_sq {d v : ℕ} (hsq : Squarefree d) (hd0 : 0 < d)
    (hdvd : d ^ 3 ∣ v ^ 2) : d ^ 2 ∣ v := by
  have hd2_dvd : d ^ 2 ∣ v ^ 2 := dvd_trans ⟨d, by ring⟩ hdvd
  have hd_dvd : d ∣ v := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd2_dvd
  rcases hd_dvd with ⟨w, rfl⟩
  have hd_dvd_w2 : d ∣ w ^ 2 := by
    rcases hdvd with ⟨k, hk⟩
    have h1 : d ^ 2 * w ^ 2 = d ^ 2 * (d * k) := by
      have : (d * w) ^ 2 = d ^ 2 * w ^ 2 := by ring
      have : d ^ 3 * k = d ^ 2 * (d * k) := by ring
      linarith
    exact ⟨k, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d ^ 2) h1⟩
  rcases dvd_of_squarefree_dvd_sq hsq hd0 hd_dvd_w2 with ⟨s, rfl⟩
  exact ⟨s, by ring⟩

end OMA.P_mo_337954_R1_H1

open OMA.P_mo_337954_R1_H1

theorem OMA.solution : OMA.R_mo_337954_R1.H1 := by
  intro d X Y hsq hd1 hodd_d hnd3 h6d hXgt hcurve
  -- Step 1: 3-adic descent (3 ∣ X → 9 ∣ Y)
  have h3X : 3 ∣ X := dvd_trans ⟨2 * d, by ring⟩ h6d
  rcases h3X with ⟨u, rfl⟩
  have h27Y2 : 27 ∣ Y ^ 2 := by
    have h1 : 27 ∣ Y ^ 2 + 27 * (16 * d ^ 3 * (d ^ 3 + 12)) := by
      refine ⟨u ^ 3, ?_⟩
      have h3u : (3 * u) ^ 3 = 27 * u ^ 3 := by ring
      linarith
    exact (Nat.dvd_add_left (dvd_mul_right 27 _)).mp h1
  have h3Y : 3 ∣ Y :=
    (by decide : Nat.Prime 3).dvd_of_dvd_pow (dvd_trans ⟨9, by norm_num⟩ h27Y2)
  rcases h3Y with ⟨Y1, rfl⟩
  have h3Y1_2 : 3 ∣ Y1 ^ 2 := by
    rcases h27Y2 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have h3Y1 : 3 ∣ Y1 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3Y1_2
  rcases h3Y1 with ⟨v, rfl⟩
  have hcur1 : 3 * v ^ 2 + 16 * d ^ 3 * (d ^ 3 + 12) = u ^ 3 := by
    have h1 : (3 * (3 * v)) ^ 2 = 81 * v ^ 2 := by ring
    have h2 : (3 * u) ^ 3 = 27 * u ^ 3 := by ring
    linarith
  -- Step 2: 2-adic descent (6 ∣ X → 12 ∣ X ∧ 36 ∣ Y)
  have h2u : 2 ∣ u := by
    have h6X : 6 ∣ 3 * u := dvd_trans ⟨d, by ring⟩ h6d
    rcases h6X with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  rcases h2u with ⟨u1, rfl⟩
  have h8_3v2 : 8 ∣ 3 * v ^ 2 := by
    have h1 : 8 ∣ 3 * v ^ 2 + 8 * (2 * d ^ 3 * (d ^ 3 + 12)) := by
      refine ⟨u1 ^ 3, ?_⟩
      have : (2 * u1) ^ 3 = 8 * u1 ^ 3 := by ring
      linarith
    exact (Nat.dvd_add_left (dvd_mul_right 8 _)).mp h1
  have h8v2 : 8 ∣ v ^ 2 := (by decide : Nat.Coprime 8 3).dvd_of_dvd_mul_left h8_3v2
  have h2v : 2 ∣ v := Nat.prime_two.dvd_of_dvd_pow (dvd_trans ⟨4, by norm_num⟩ h8v2)
  rcases h2v with ⟨v0, rfl⟩
  have h2v0_2 : 2 ∣ v0 ^ 2 := by
    rcases h8v2 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have h2v0 : 2 ∣ v0 := Nat.prime_two.dvd_of_dvd_pow h2v0_2
  rcases h2v0 with ⟨v1, rfl⟩
  have hcur2 : 6 * v1 ^ 2 + 2 * d ^ 3 * (d ^ 3 + 12) = u1 ^ 3 := by
    have h1 : (2 * (2 * v1)) ^ 2 = 16 * v1 ^ 2 := by ring
    have h2 : (2 * u1) ^ 3 = 8 * u1 ^ 3 := by ring
    linarith
  have h2u1_3 : 2 ∣ u1 ^ 3 := ⟨3 * v1 ^ 2 + d ^ 3 * (d ^ 3 + 12), by linarith⟩
  have h2u1 : 2 ∣ u1 := Nat.prime_two.dvd_of_dvd_pow h2u1_3
  rcases h2u1 with ⟨u2, rfl⟩
  have hcur3 : 3 * v1 ^ 2 + d ^ 3 * (d ^ 3 + 12) = 4 * u2 ^ 3 := by
    have : (2 * u2) ^ 3 = 8 * u2 ^ 3 := by ring
    linarith
  -- Step 3: squarefree d-adic descent (d ∣ X → 12 * d ∣ X ∧ 36 * d ^ 2 ∣ Y)
  have hd_2u2 : d ∣ 2 * u2 := by
    rcases h6d with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have hcop_d2 : Nat.Coprime d 2 := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    rcases hodd_d with ⟨kd, hkd⟩
    omega
  have hd_u2 : d ∣ u2 := hcop_d2.dvd_of_dvd_mul_left hd_2u2
  rcases hd_u2 with ⟨x, rfl⟩
  have hd3_3v12 : d ^ 3 ∣ 3 * v1 ^ 2 := by
    have h1 : d ^ 3 ∣ 3 * v1 ^ 2 + d ^ 3 * (d ^ 3 + 12) := by
      refine ⟨4 * x ^ 3, ?_⟩
      have : 4 * (d * x) ^ 3 = d ^ 3 * (4 * x ^ 3) := by ring
      linarith
    exact (Nat.dvd_add_left (dvd_mul_right (d ^ 3) _)).mp h1
  have hcop_d3 : Nat.Coprime d 3 :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hnd3).symm
  have hd3_v12 : d ^ 3 ∣ v1 ^ 2 := (hcop_d3.pow_left 3).dvd_of_dvd_mul_left hd3_3v12
  rcases sq_dvd_of_squarefree_cube_dvd_sq hsq (by omega) hd3_v12 with ⟨s, rfl⟩
  have heq : 3 * d * s ^ 2 + d ^ 3 + 12 = 4 * x ^ 3 := by
    have hmul : d ^ 3 * (3 * d * s ^ 2 + d ^ 3 + 12) = d ^ 3 * (4 * x ^ 3) := by
      have h1 : 3 * (d ^ 2 * s) ^ 2 + d ^ 3 * (d ^ 3 + 12) =
          d ^ 3 * (3 * d * s ^ 2 + d ^ 3 + 12) := by ring
      have h2 : 4 * (d * x) ^ 3 = d ^ 3 * (4 * x ^ 3) := by ring
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d ^ 3) hmul
  -- Step 4: strict bounds d < x and d < s, and parity Odd s
  have hdx : d < x := by
    have hX : 12 * d * d < 12 * d * x := by
      have h1 : 12 * d ^ 2 = 12 * d * d := by ring
      have h2 : 3 * (2 * (2 * (d * x))) = 12 * d * x := by ring
      linarith
    nlinarith
  have hds : d < s := by
    have hcube : (d + 1) ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hexp : 4 * (d + 1) ^ 3 = 4 * d ^ 3 + 12 * d ^ 2 + 12 * d + 4 := by ring
    have h3ds2 : 3 * d * d ^ 2 < 3 * d * s ^ 2 := by nlinarith
    have hs2 : d ^ 2 < s ^ 2 := by nlinarith
    nlinarith
  have hodd_s : Odd s := by
    rcases Nat.even_or_odd s with ⟨ks, rfl⟩ | hs
    · exfalso
      rcases hodd_d with ⟨kd, hkd⟩
      have hlhs : 3 * d * (ks + ks) ^ 2 + d ^ 3 + 12 =
          2 * (6 * d * ks ^ 2 + 4 * kd ^ 3 + 6 * kd ^ 2 + 3 * kd + 6) + 1 := by
        rw [hkd]; ring
      omega
    · exact hs
  exact ⟨x, s, hdx, hds, hodd_s, heq⟩
