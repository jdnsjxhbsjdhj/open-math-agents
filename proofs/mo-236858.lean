import OMAStatements.S_mo_236858
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236858.main := by
  intro K _ r a k ζ hζ ha hk hkr x y z hx hy hz
  have h1 : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk.ne' hkr
  have h2 : ζ ^ (a * k) ≠ 1 := by
    intro h
    have hd : r ∣ a * k := (hζ.pow_eq_one_iff_dvd _).1 h
    have hd' : r ∣ k := (Nat.Coprime.symm ha).dvd_of_dvd_mul_left hd
    exact absurd (Nat.le_of_dvd hk hd') (by omega)
  have key : ∀ c w : K, c ≠ 1 → c * w = w → w = 0 := by
    intro c w hc h
    by_contra hw
    exact hc (mul_right_cancel₀ hw (by rw [h, one_mul]))
  exact ⟨key _ x h1 hx, key _ y (fun h => h1 (inv_eq_one.1 h)) hy, key _ z h2 hz⟩
