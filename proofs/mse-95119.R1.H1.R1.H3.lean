import OMAReductions.R_mse_95119_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mse_95119_R1_H1_R1.H3 := by
  intro p hp hp4 hp5 i hi hβ
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* K := algebraMap _ _
  let j : K := f i
  let β : K := -1 - 2 * j
  have hj : j ^ 2 = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg f hi
  have hβ' : β ^ (p / 2) = -1 := by
    simpa only [map_pow, map_sub, map_neg, map_one, map_mul, map_ofNat] using congrArg f hβ
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < 5) hd
    omega
  let : NeZero (5 : ZMod p) := ⟨h5⟩
  have h5K : (5 : K) ≠ 0 := by
    intro h
    apply h5
    apply f.injective
    simpa only [map_ofNat, map_zero] using h
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 5
  have hz5 : z ^ 5 = 1 := hz.pow_eq_one
  have hsum : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using hz.geom_sum_eq_zero (by decide)
  let u := z + j * z ^ 2 - j * z ^ 3 - z ^ 4
  let s := z - z ^ 2 - z ^ 3 + z ^ 4
  -- Square the two explicit sums at the primitive fifth root.
  have hu2 : u ^ 2 = β * s := by
    dsimp [u, β, s]
    linear_combination
      (z ^ 3 + 2 * j * z ^ 2 + (j ^ 2 - 2 * j) * z - 2 - 2 * j ^ 2) * hz5 +
      (z ^ 4 + z - 2) * hj
  have hs2 : s ^ 2 = 5 := by
    dsimp [s]
    linear_combination (z ^ 3 - 2 * z ^ 2 - z + 4) * hz5 - hsum
  have hu4 : u ^ 4 = 5 * β ^ 2 := by
    calc
      _ = (u ^ 2) ^ 2 := by rw [← pow_mul]
      _ = _ := by rw [hu2, mul_pow, hs2, mul_comm]
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h, zero_pow (by have := hp.two_le; omega)] at hβ'
    exact neg_ne_zero.mpr one_ne_zero hβ'.symm
  have hu0 : u ≠ 0 := by
    intro h
    simp [h, h5K, hβ0] at hu4
  have hjp : j ^ p = j := by
    simpa only [map_pow] using congrArg f (ZMod.pow_card i)
  have hzp : z ^ p = z ^ 2 := by
    trans z ^ (p % 5 + 5 * (p / 5))
    · exact congrArg (z ^ ·) (Nat.mod_add_div p 5).symm
    rw [pow_add, pow_mul, hz5, one_pow, mul_one, hp5]
  -- Frobenius sends z to z squared and fixes the coefficients.
  have hup : u ^ p = -j * u := by
    calc
      _ = z ^ p + j ^ p * (z ^ p) ^ 2 - j ^ p * (z ^ p) ^ 3 - (z ^ p) ^ 4 := by
        dsimp [u]
        simp only [← frobenius_def, map_add, map_sub, map_mul, map_pow]
      _ = -j * u := by
        rw [hzp, hjp]
        dsimp [u]
        linear_combination (-j * z - z ^ 3) * hz5 + (z ^ 2 - z ^ 3) * hj
  have hpow : u ^ (p - 1) = -j := by
    apply mul_right_cancel₀ hu0
    rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, hup]
  have he4 : 4 * (p / 4) = p - 1 := by omega
  have he2 : 2 * (p / 4) = p / 2 := by omega
  have htest : (5 : K) ^ (p / 4) * (-1) = -j := by
    calc
      _ = (5 * β ^ 2) ^ (p / 4) := by rw [mul_pow, ← pow_mul, he2, hβ']
      _ = u ^ (p - 1) := by rw [← hu4, ← pow_mul, he4]
      _ = -j := hpow
  apply f.injective
  rw [map_pow, map_ofNat]
  linear_combination -htest
