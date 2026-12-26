import OMAStatements.S_mo_265221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265221.main := by
  intro N hN
  constructor
  · rintro ⟨d, ⟨e, rfl⟩, h1, h2⟩
    have hd : 0 < d := Nat.pos_of_mul_pos_right hN
    have h3 : e ∣ d := Nat.dvd_of_mul_dvd_mul_left hd (h1 d d dvd_rfl dvd_rfl)
    have h4 : d ∣ e := h2 e (fun y hy => by
      rw [mul_comm d e]
      exact Nat.mul_dvd_mul_left e hy)
    have h5 : d = e := Nat.dvd_antisymm h4 h3
    exact ⟨d, by rw [← h5]⟩
  · rintro ⟨r, rfl⟩
    have hr : 0 < r := Nat.pos_of_mul_pos_right hN
    exact ⟨r, Dvd.intro r rfl, fun x y hx hy => Nat.mul_dvd_mul hx hy,
      fun x h => Nat.dvd_of_mul_dvd_mul_right hr (h r dvd_rfl)⟩
