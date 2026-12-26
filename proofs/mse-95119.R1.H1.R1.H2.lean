import OMAReductions.R_mse_95119_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mse_95119_R1_H1_R1.H2 := by
  intro b hb2 hb5 hp
  let p : ℕ := b ^ 2 + 1
  let t : ℕ := 2 * b + 1
  let : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 1 := by
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hb2
    change (b ^ 2 + 1) % 4 = 1
    rw [hu, mul_pow]
    omega
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hto : Odd t := ⟨b, rfl⟩
  have hmod : (4 * (p : ℤ)) % (t : ℤ) = 5 % (t : ℤ) := by
    have h : 4 * (p : ℤ) = (t : ℤ) * (t - 2 : ℤ) + 5 := by
      simp only [p, t, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [h]
    simp [Int.add_emod]
  have ht5 : (t : ℤ) % 5 = 3 := by
    have ht : t % 5 = 3 := by dsimp [t]; omega
    exact_mod_cast ht
  have hJ : jacobiSym (-(t : ℤ)) p = -1 := by
    calc
      _ = jacobiSym t p := by
        rw [jacobiSym.neg _ hpo, ZMod.χ₄_nat_one_mod_four hp4, one_mul]
      _ = jacobiSym p t := jacobiSym.quadratic_reciprocity_one_mod_four' hto hp4
      _ = jacobiSym (4 * (p : ℤ)) t := by
        rw [jacobiSym.mul_left, jacobiSym.at_four hto, one_mul]
      _ = jacobiSym 5 t := jacobiSym.mod_left' hmod
      _ = jacobiSym t 5 := jacobiSym.quadratic_reciprocity_one_mod_four (by decide) hto
      _ = jacobiSym 3 5 := jacobiSym.mod_left' (by simpa using ht5)
      _ = -1 := by norm_num
  have hL : legendreSym p (-(t : ℤ)) = -1 :=
    (jacobiSym.legendreSym.to_jacobiSym p _).trans hJ
  have h := legendreSym.eq_pow (p := p) (-(t : ℤ))
  rw [hL] at h
  change (-1 - 2 * (b : ZMod p)) ^ (p / 2) = -1
  simpa [t, sub_eq_add_neg, add_comm, neg_add_rev] using h.symm
