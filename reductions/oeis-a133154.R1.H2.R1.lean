import OMAReductions.R_oeis_a133154_R1
import Mathlib

-- Builds on the Fermat-period reduction by @gblacher2.
namespace OMA.R_oeis_a133154_R1_H2_R1

/-- A cubic root in residue class two furnishes a three-step orbit certificate. -/
def H1 : Prop := ∀ p m : ℕ, 2000 < p → p.Prime → p % 3 = 1 →
    2 ≤ m → m < p → m % 3 = 2 → p ∣ m^2 + m + 1 →
    m^3 ≡ 1 [MOD p] ∧ ∀ r : ℕ, 0 < r → r < 3 →
      let x := m^r % p
      r ≠ (p-x) % 3 ∧ r ≠ (p+1-x) % 3

/-- Outside the cubic family, find a multiplicative orbit avoiding the two
possible forbidden positions for each nonidentity exponent residue. -/
def H2 : Prop := ∀ p : ℕ, 2000 < p → p.Prime →
    ¬ (p % 3 = 1 ∧ ∃ m : ℕ, 2 ≤ m ∧ m < p ∧ m % 3 = 2 ∧ p ∣ m^2 + m + 1) →
    ∃ m d : ℕ, 2 ≤ m ∧ m < p ∧ 0 < d ∧ m^d ≡ 1 [MOD p] ∧
      ∀ r : ℕ, 0 < r → r < d →
        let x := m^r % p
        r ≠ (p-x) % d ∧ r ≠ (p+1-x) % d

theorem from_orbit {p m d : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hlt : m < p)
    (hd : 0 < d) (hc : m^d ≡ 1 [MOD p])
    (safe : ∀ r : ℕ, 0 < r → r < d →
      let x := m^r % p
      r ≠ (p-x) % d ∧ r ≠ (p+1-x) % d)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i < p-1) :
    (¬ p ∣ m^i+i) ∧ (¬ p ∣ m^i+(i-1)) := by
  let r := i % d
  let x := m^r % p
  have hr : r < d := Nat.mod_lt _ hd
  have hx : x < p := Nat.mod_lt _ hp.pos
  have hxpos : 0 < x := by
    by_contra! h
    have hz : m^r % p = 0 := Nat.eq_zero_of_le_zero h
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hlt) (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hz))
  have hperiod : m^i ≡ x [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div i d, pow_add, pow_mul]
    exact ((Nat.ModEq.refl _).mul (hc.pow (i/d))).trans (by simpa [x,r] using (Nat.mod_modEq (m^r) p).symm)
  have reject (a : ℕ) (ha : a ≤ i) (h : p ∣ m^i+a) : x+a = p :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega)
      (Nat.modEq_zero_iff_dvd.mp ((hperiod.add (Nat.ModEq.refl a)).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
      (by omega)
  by_cases h0 : r = 0
  · have hx1 : x = 1 := by simp [x,h0,Nat.mod_eq_of_lt hp.one_lt]
    constructor <;> intro h
    · have := reject i (by omega) h
      omega
    · have := reject (i-1) (by omega) h
      omega
  · obtain ⟨h1,h2⟩ := safe r (by omega) hr
    change r ≠ (p-x)%d at h1
    change r ≠ (p+1-x)%d at h2
    constructor <;> intro h
    · have := reject i (by omega) h
      exact h1 (congrArg (fun v => v % d) (show i = p-x by omega))
    · have := reject (i-1) (by omega) h
      exact h2 (congrArg (fun v => v % d) (show i = p+1-x by omega))

theorem main : H1 → H2 → OMA.R_oeis_a133154_R1.H2 := by
  intro cubic rest p hlarge hp
  by_cases h : p % 3 = 1 ∧ ∃ m : ℕ, 2 ≤ m ∧ m < p ∧ m % 3 = 2 ∧ p ∣ m^2+m+1
  · obtain ⟨h3,m,hm,hl,hres,hroot⟩ := h
    obtain ⟨hc,hs⟩ := cubic p m hlarge hp h3 hm hl hres hroot
    exact ⟨m,hm,by omega,from_orbit hp hm hl (by decide : 0 < 3) hc hs⟩
  · obtain ⟨m,d,hm,hl,hd,hc,hs⟩ := rest p hlarge hp h
    exact ⟨m,hm,by omega,from_orbit hp hm hl hd hc hs⟩

end OMA.R_oeis_a133154_R1_H2_R1
