import OMAStatements.S_mo_258460

section
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_258460.main := by
  intro n _ A lam hs hz hc hmin
  let B (x y : Fin n → ℝ) := ∑ i, ∑ j, x i * A i j * y j
  have sym (x y : Fin n → ℝ) : B x y = B y x := by
    unfold B
    rw [Finset.sum_comm]
    simp only [hs, mul_comm, mul_left_comm]
  have row (x y : Fin n → ℝ) : B x y = ∑ i, x i * (A *ᵥ y) i := by
    simp [B, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have eig (x y : Fin n → ℝ) (l : ℝ) (h : A *ᵥ y = l • y) : B x y = l * ∑ i, x i * y i := by
    simp [row, h, Finset.mul_sum, mul_left_comm]
  have kato (u : Fin n → ℝ) : B (fun i => |u i|) (fun i => |u i|) ≤ B u u :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rcases eq_or_ne i j with rfl | h
      · rw [mul_right_comm, abs_mul_abs_self, mul_right_comm]
      · nlinarith [hz i j h, abs_mul (u i) (u j) ▸ le_abs_self (u i * u j)]
  have pos (v : Fin n → ℝ) (hv : 0 ≤ v) (hv0 : v ≠ 0) (he : A *ᵥ v = lam • v) :
      ∀ i, 0 < v i := by
    intro i
    refine (hv i).lt_of_ne fun hi => hv0 (funext fun j => ?_)
    induction hc i j with
    | refl => exact hi.symm
    | @tail b c _ hbc ih =>
      have hh := congrFun he b
      simp [ih, mulVec, dotProduct] at hh
      refine (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun k _ => ?_).1 hh c
        (Finset.mem_univ _))).resolve_left hbc.ne
      rcases eq_or_ne b k with rfl | hk
      · simp [ih]
      exact mul_nonpos_of_nonpos_of_nonneg (hz b k hk) (hv k)
  have q (x : Fin n → ℝ) : star x ⬝ᵥ (A - lam • 1) *ᵥ x = B x x - lam * ∑ i, x i * x i := by
    simp [sub_mulVec, smul_mulVec, row]
    rfl
  have psd : (A - lam • 1).PosSemidef := .of_dotProduct_mulVec_nonneg
    (.sub (.ext fun i j => hs j i) (.smul isHermitian_one (.all lam)))
    fun x => by rw [q]; simpa [B, pow_two] using hmin x
  have sign (u : Fin n → ℝ) (hu : u ≠ 0) (he : A *ᵥ u = lam • u) :
      (∀ i, 0 < u i) ∨ (∀ i, u i < 0) := by
    have h : B |u| |u| ≤ lam * ∑ i, |u| i * |u| i := (kato u).trans (by simp [eig u u lam he])
    have hw : A *ᵥ |u| = lam • |u| := by
      simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using
        (psd.dotProduct_mulVec_zero_iff |u|).1 (by linarith [q |u|, psd.dotProduct_mulVec_nonneg |u|])
    by_cases hp : |u| = u
    · exact .inl (pos u (hp ▸ abs_nonneg u) hu he)
    exact .inr fun i => not_le.1 fun h => by
      simpa [abs_of_nonneg h] using pos (|u| - u) (sub_nonneg.2 (le_abs_self u)) (sub_ne_zero.2 hp)
        (by rw [mulVec_sub, hw, he, smul_sub]) i
  refine ⟨kato, pos, fun v w hv hw l hev hew => ?_, sign, fun u v hu hv hu0 => ?_⟩
  · have h := (sym w v ▸ eig w v lam hev).symm.trans (eig v w l hew)
    simp only [mul_comm (w _)] at h
    exact mul_right_cancel₀ (Finset.sum_pos (fun i _ => mul_pos (hv i) (hw i)) Finset.univ_nonempty).ne' h
  · have hi := (sign u hu0 hu).elim (fun h => (h 0).ne') fun h => (h 0).ne
    refine ⟨v 0 / u 0, sub_eq_zero.1 ?_⟩
    by_contra hh
    rcases sign _ hh (by rw [mulVec_sub, mulVec_smul, hv, hu, smul_sub, smul_comm])
      with h | h <;> simpa [hi] using h 0

end
