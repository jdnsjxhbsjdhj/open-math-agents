import OMAStatements.S_mo_154463

open scoped BigOperators

private theorem negative (m : ℕ) (u v h w : Fin (3 + m) → ℝ)
    (B : (Fin (3 + m) → ℝ) → (Fin (3 + m) → ℝ) → ℝ)
    (defB : ∀ x y, B x y = (∑ i : Fin 3, x (Fin.castAdd m i) * y (Fin.castAdd m i)) -
      (∑ i : Fin m, x (Fin.natAdd 3 i) * y (Fin.natAdd 3 i)))
    (hv : B u u = B v v) (huv : B u v = 0) (hu : 0 < B u u)
    (huh : B u h = 0) (hvh : B v h = 0) (hh : 0 < B h h)
    (huw : B u w = 0) (hvw : B v w = 0) (hhw : B h w = 0) (hw : w ≠ 0) :
    B w w < 0 := by
  classical
  by_contra! hn
  let e : Fin 4 → Fin (3 + m) → ℝ := ![u,v,h,w]
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun a i => ∑ j, a j * e j (Fin.castAdd m i)
      map_add' := by
        intro a b
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        ext i
        simp [mul_assoc, Finset.mul_sum] }
  have sym (x y) : B x y = B y x := by simp [defB, mul_comm]
  have mix (x y z t : Fin (3 + m) → ℝ) (a b c d : ℝ) (s : Fin (3 + m) → ℝ)
      (hs : ∀ i, s i = a*x i + b*y i + c*z i + d*t i) (p) :
      B p s = a * B p x + b * B p y + c * B p z + d * B p t := by
    simp only [defB, hs, mul_add, Finset.sum_add_distrib, ← mul_left_comm,
      ← Finset.mul_sum]
    ring
  have kill (a : Fin 4 → ℝ) (ha : L a = 0) : a = 0 := by
    let s : Fin (3 + m) → ℝ := fun i => ∑ j, a j * e j i
    have hs (i) : s i = a 0*u i + a 1*v i + a 2*h i + a 3*w i := by
      simp [s, e, Fin.sum_univ_succ]
      ring
    have hp (i : Fin 3) : s (Fin.castAdd m i) = 0 := congrFun ha i
    have neg : B s s ≤ 0 := by
      rw [defB]
      simp only [hp, mul_zero, Finset.sum_const_zero, zero_sub, neg_nonpos]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have eu : B u s = a 0 * B u u := by rw [mix _ _ _ _ _ _ _ _ _ hs, huv, huh, huw]; ring
    have ev : B v s = a 1 * B v v := by
      rw [mix _ _ _ _ _ _ _ _ _ hs, sym v u, huv, hvh, hvw]
      ring
    have eh : B h s = a 2 * B h h := by
      rw [mix _ _ _ _ _ _ _ _ _ hs, sym h u, sym h v, huh, hvh, hhw]
      ring
    have ew : B w s = a 3 * B w w := by
      rw [mix _ _ _ _ _ _ _ _ _ hs, sym w u, sym w v, sym w h, huw, hvw, hhw]
      ring
    have eq := mix _ _ _ _ _ _ _ _ _ hs s
    rw [sym s u, sym s v, sym s h, sym s w, eu, ev, eh, ew] at eq
    have non (r q : ℝ) (hq : 0 ≤ q) : 0 ≤ r * (r * q) := by
      rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) hq
    have zero (r q : ℝ) (hq : 0 < q) (hr : r * (r * q) ≤ 0) : r = 0 := by
      by_contra hr'
      have : 0 < r * (r * q) := by
        rw [← mul_assoc]
        exact mul_pos (mul_self_pos.mpr hr') hq
      linarith
    have hvp : 0 < B v v := hv ▸ hu
    have a0 := zero (a 0) _ hu (by linarith [non (a 1) _ hvp.le, non (a 2) _ hh.le, non (a 3) _ hn])
    have a1 := zero (a 1) _ hvp (by linarith [non (a 0) _ hu.le, non (a 2) _ hh.le, non (a 3) _ hn])
    have a2 := zero (a 2) _ hh (by linarith [non (a 0) _ hu.le, non (a 1) _ hvp.le, non (a 3) _ hn])
    have sumzero : (∑ i : Fin m, s (Fin.natAdd 3 i) * s (Fin.natAdd 3 i)) = 0 := by
      rw [defB] at eq
      simp only [hp, mul_zero, Finset.sum_const_zero, zero_sub] at eq
      linarith [non (a 0) _ hu.le, non (a 1) _ hvp.le, non (a 2) _ hh.le, non (a 3) _ hn,
        Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin m) _ => mul_self_nonneg (s (Fin.natAdd 3 i)))]
    have hq (i : Fin m) : s (Fin.natAdd 3 i) = 0 := by
      have le := Finset.single_le_sum (f := fun j : Fin m => s (Fin.natAdd 3 j) * s (Fin.natAdd 3 j))
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      rw [sumzero] at le
      nlinarith
    have sz (i : Fin (3 + m)) : s i = 0 := Fin.addCases hp hq i
    have a3 : a 3 = 0 := by
      by_contra h3
      apply hw
      funext i
      have hi := hs i
      simp [sz, a0, a1, a2] at hi
      exact hi.resolve_left h3
    funext i
    fin_cases i <;> assumption
  have inj : Function.Injective L := by
    intro a b hab
    apply sub_eq_zero.mp
    apply kill
    rw [map_sub, hab, sub_self]
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simpa using dim

theorem OMA.solution : type_of% @OMA.S_mo_154463.main := by
  intro m
  dsimp only
  let B := fun (x y : Fin (3 + m) → ℝ) => (∑ i : Fin 3, x (Fin.castAdd m i) * y (Fin.castAdd m i)) -
      (∑ i : Fin m, x (Fin.natAdd 3 i) * y (Fin.natAdd 3 i))
  refine ⟨?_, ?_, (fun u v h w => negative m u v h w B (fun _ _ => rfl)), ?_⟩
  · intro u v h
    rw [Complex.ext_iff]
    simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]
  · intro u v
    have cross (k) : v k * u k = u k * v k := mul_comm _ _
    rw [Complex.ext_iff]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.re_sum, Complex.im_sum, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, one_mul, mul_one, sub_zero, zero_add, add_zero,
      mul_neg, zero_sub, sub_neg_eq_add, cross, ← two_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    constructor
    · rintro ⟨⟨H₁, H₂⟩, H₃⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨H₁, H₂, H₃⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · intro c σ η hc
    simp only [mul_assoc, ← Finset.mul_sum, ← mul_sub, mul_eq_zero, hc, false_or]
