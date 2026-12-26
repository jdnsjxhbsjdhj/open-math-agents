import OMAStatements.S_mo_414216

-- Source: https://mathoverflow.net/questions/414216 (Tomita's answer to Bogdan Grechuk)
-- Statement formalized by yhay81. Shorter proof by MonMothma1ABY.

open Zsqrtd

-- If w has real part 1, take real parts of A * conj(w).
private lemma factor_norm {w u : GaussianInt} (hw : w.re = 1)
    (hu : u ∣ w) {A : ℤ} (h : u ∣ (A : GaussianInt)) : norm u ∣ A := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := hu
  have he : (A : GaussianInt) * star w = (norm u : GaussianInt) * (b * star c) := by
    rw [hb, hc, star_mul, norm_eq_mul_conj]
    ring
  refine ⟨(b * star c).re, ?_⟩
  have hs : (star w).re = 1 := hw
  simpa [re_mul, hs] using congrArg Zsqrtd.re he

private lemma sharp {a b c d : ℤ} (ha : a ≤ c) (hb : b ≤ d)
    (hn : 0 ≤ a) (hd : 0 < d) (eq : a * b = c * d) : a = c := by
  exact le_antisymm ha ((mul_le_mul_iff_left₀ hd).mp (eq ▸ mul_le_mul_of_nonneg_left hb hn))

private lemma form (w : GaussianInt) : norm w = w.re ^ 2 + w.im ^ 2 := by
  rw [norm_def]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_414216.main := by
  intro x y z t hy hz ht
  constructor
  · intro h
    let W : GaussianInt := ⟨1, x⟩
    have N : norm W = y * z * t := by rw [form]; change 1 ^ 2 + x ^ 2 = _; linarith
    have dv : W ∣ (y : GaussianInt) * z * t := by
      use star W
      rw [← norm_eq_mul_conj, N, Int.cast_mul, Int.cast_mul]
    obtain ⟨uv, r, huv, hr, he⟩ := exists_dvd_and_dvd_of_dvd_mul dv
    obtain ⟨u, v, hu, hv, h'⟩ := exists_dvd_and_dvd_of_dvd_mul huv
    rw [h'] at he
    have hW : W.re = 1 := rfl
    have dy := factor_norm hW (show u ∣ W by rw [he, mul_assoc]; exact dvd_mul_right _ _) hu
    have dz := factor_norm hW (show v ∣ W by rw [he, mul_comm u, mul_assoc]; exact dvd_mul_right _ _) hv
    have dt := factor_norm hW (show r ∣ W by rw [he]; exact dvd_mul_left _ _) hr
    rw [he, norm_mul, norm_mul] at N
    have yy := sharp (Int.le_of_dvd hy dy) (Int.le_of_dvd (mul_pos hz ht) (mul_dvd_mul dz dt))
      (GaussianInt.norm_nonneg u) (mul_pos hz ht) (by simpa only [mul_assoc] using N)
    rw [yy, mul_assoc, mul_assoc] at N
    have N' := mul_left_cancel₀ hy.ne' N
    have zz := sharp (Int.le_of_dvd hz dz) (Int.le_of_dvd ht dt)
      (GaussianInt.norm_nonneg v) ht N'
    rw [zz] at N'
    have tt := mul_left_cancel₀ hz.ne' N'
    refine ⟨u.re,u.im,v.re,v.im,r.re,r.im, ?_, ?_,yy.symm.trans (form u),
      zz.symm.trans (form v),tt.symm.trans (form r)⟩
    · change _ = W.re
      rw [he, re_mul, re_mul, im_mul]
      ring
    · change W.im = _
      rw [he, im_mul, re_mul, im_mul]
      ring
  · rintro ⟨a,b,c,d,e,f,H,rfl,rfl,rfl,rfl⟩
    linear_combination -(a*c*e - f*a*d - f*b*c - b*d*e + 1) * H
