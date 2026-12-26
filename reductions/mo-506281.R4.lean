import OMAStatements.S_mo_506281
import Mathlib

-- Credit: @bigdegenenergy
open Finset

namespace OMA.R_mo_506281_R4

def H1 : Prop :=
  ∀ m q r D a b g : ℕ,
    0 < D → q.Prime → r.Prime → q ≠ r → ¬ q ∣ m → ¬ r ∣ m →
    let S := ∑ d ∈ m.divisors, d
    S + D = 2 * m → D * q = S + a → D * r = S + b →
    a * b + D * g = 2 * m * S →
    (∑ d ∈ (m * q * r).divisors, d) = 2 * (m * q * r) + g

def H2 : Prop :=
  ∀ m q r g : ℕ,
    0 < m → q.Prime → r.Prime → 0 < g → g < q → g < r →
    (∑ d ∈ (m * q * r).divisors, d) = 2 * (m * q * r) + g →
    (∀ s ⊆ m.divisors.filter (· ≤ g), ∑ d ∈ s, d ≠ g) →
    (m * q * r).Weird ∧ ∀ d ∈ (m * q * r).properDivisors, ¬ d.Weird

def H3 : Prop :=
  ∃ p m g a : ℕ,
    p.Prime ∧ Odd p ∧ 0 < m ∧ p ^ 3 ∣ m ∧ 0 < g ∧
    let S := ∑ d ∈ m.divisors, d
    let D := 2 * m - S
    let C := 2 * m * S - D * g
    let b := C / a
    let q := (S + a) / D
    let r := (S + b) / D
    S < 2 * m ∧ D * g < 2 * m * S ∧
    0 < a ∧ a ∣ C ∧ D ∣ S + a ∧ D ∣ S + b ∧
    q.Prime ∧ r.Prime ∧ q ≠ r ∧ ¬ q ∣ m ∧ ¬ r ∣ m ∧ g < q ∧ g < r ∧
    ∀ s ⊆ m.divisors.filter (· ≤ g), ∑ d ∈ s, d ≠ g

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_506281.main := by
  intro h1 h2 h3
  obtain ⟨p, m, g, a, hp, hop, hm, hcube, hg, hcore⟩ := h3
  dsimp only at hcore
  let S := ∑ d ∈ m.divisors, d
  let D := 2 * m - S
  let C := 2 * m * S - D * g
  let b := C / a
  let q := (S + a) / D
  let r := (S + b) / D
  change S < 2 * m ∧ D * g < 2 * m * S ∧
    0 < a ∧ a ∣ C ∧ D ∣ S + a ∧ D ∣ S + b ∧
    q.Prime ∧ r.Prime ∧ q ≠ r ∧ ¬ q ∣ m ∧ ¬ r ∣ m ∧ g < q ∧ g < r ∧
    (∀ s ⊆ m.divisors.filter (· ≤ g), ∑ d ∈ s, d ≠ g) at hcore
  obtain ⟨hSD, hC, _, ha, hqeq, hreq, hq, hr, hqr, hqm, hrm, hgq, hgr, hgap⟩ := hcore
  have hD : 0 < D := Nat.sub_pos_of_lt hSD
  have hSD' : S + D = 2 * m := by dsimp [D]; omega
  have hprod : a * b + D * g = 2 * m * S := by
    change a * (C / a) + D * g = _
    rw [Nat.mul_div_cancel' ha]
    dsimp [C]
    omega
  have hq' : D * q = S + a := Nat.mul_div_cancel' hqeq
  have hr' : D * r = S + b := Nat.mul_div_cancel' hreq
  have hsum := h1 m q r D a b g hD hq hr hqr hqm hrm hSD' hq' hr' hprod
  exact ⟨p, m * q * r, hp, hop, Nat.mul_pos (Nat.mul_pos hm hq.pos) hr.pos,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hcube q) r,
    h2 m q r g hm hq hr hg hgq hgr hsum hgap⟩

end OMA.R_mo_506281_R4
