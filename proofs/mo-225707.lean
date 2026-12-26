import OMAStatements.S_mo_225707
import Mathlib

open OMA.S_mo_225707 in
theorem OMA.solution : type_of% @OMA.S_mo_225707.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N _ _ q hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v w
      simp only [mukaiPair]
      rw [hq v.2.1 w.2.1]
      ring
    · intro u v w
      simp only [mukaiPair, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring
    · intro a v w
      simp only [mukaiPair, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      ring
    · intro v
      simp only [mukaiPair]
      ring
    · refine ⟨?_, ?_, ?_⟩ <;> simp [mukaiPair]
    · rintro hn ⟨r, c, s⟩ h
      have h1 := h (0, 0, 1)
      have h2 := h (1, 0, 0)
      have h3 : c = 0 := hn c (fun y => by simpa [mukaiPair] using h (0, y, 0))
      simp [mukaiPair] at h1 h2
      simp [h1, h2, h3]
    · rintro l ⟨r, c, s⟩
      refine ⟨by simp [twistL], fun l' => ?_⟩
      simp only [twistL, Prod.mk.injEq, true_and]
      constructor
      · rw [smul_add]; abel
      · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hq l' l]
        ring
    · rintro l ⟨r, c, s⟩ ⟨r', c', s'⟩
      simp only [mukaiPair, twistL, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      rw [hq l c']
      ring
    · rintro ⟨r, c, s⟩
      simp [fmOp]
    · rintro ⟨r, c, s⟩ ⟨r', c', s'⟩
      simp only [mukaiPair, fmOp, map_neg, LinearMap.neg_apply]
      ring
  · rintro d ⟨r, c, s⟩
    simp only [intMukaiPair]
    constructor
    · rintro ⟨⟨r', c', s'⟩, h⟩
      have h1 := Int.gcd_dvd_left r (Int.gcd (2 * d * c) s)
      have h2 := Int.gcd_dvd_right r (Int.gcd (2 * d * c) s)
      have h3 := h2.trans (Int.gcd_dvd_left (2 * d * c) s)
      have h4 := h2.trans (Int.gcd_dvd_right (2 * d * c) s)
      have h5 := dvd_sub (dvd_sub (h3.mul_right c') (h1.mul_right s')) (h4.mul_left r')
      simp only at h
      rw [h] at h5
      exact Nat.dvd_one.mp (by exact_mod_cast h5)
    · intro h
      have h1 := Int.gcd_eq_gcd_ab r (Int.gcd (2 * d * c) s)
      have h2 := Int.gcd_eq_gcd_ab (2 * d * c) s
      rw [h] at h1
      generalize Int.gcdB r (Int.gcd (2 * d * c) s) = b at h1
      generalize Int.gcdA r (Int.gcd (2 * d * c) s) = a at h1
      rw [h2] at h1
      refine ⟨(-(Int.gcdB (2 * d * c) s * b), Int.gcdA (2 * d * c) s * b, -a), ?_⟩
      push_cast at h1
      linear_combination -h1
  · rintro ⟨⟨r, c, s⟩, h⟩
    simp only [intMukaiPair] at h
    omega
