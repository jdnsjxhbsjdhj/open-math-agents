import OMAStatements.S_mo_235759

open OMA.S_mo_235759

namespace OMA.P_mo_235759

lemma burau_det (w : BraidWord3) : (burauMat w).det = 1 := by
  induction w with
  | nil => simp [burauMat]
  | cons g w ih =>
    change (genBurau g * burauMat w).det = 1
    rw [Matrix.det_mul, ih, mul_one]
    cases g <;> decide +kernel

lemma braid_symmetries (w : BraidWord3) :
    mirror (mirror w) = w ∧ rot180 (rot180 w) = w ∧
      writhe (mirror w) = -writhe w ∧ writhe (rot180 w) = writhe w := by
  have hm : genMirror ∘ genMirror = id := funext fun g => by cases g <;> rfl
  have hr : genSwap ∘ genSwap = id := funext fun g => by cases g <;> rfl
  have hw : genWrithe ∘ genSwap = genWrithe := funext fun g => by cases g <;> rfl
  refine ⟨by simp [mirror, List.map_map, hm],
    by simp [rot180, List.map_reverse, List.map_map, hr], ?_,
    by simp [rot180, writhe, List.map_reverse, List.map_map, hw]⟩
  induction w with
  | nil => simp [writhe, mirror]
  | cons g w ih =>
    change genWrithe (genMirror g) + writhe (mirror w) = -(genWrithe g + writhe w)
    cases g <;> simp only [genMirror, genWrithe, ih] <;> omega

lemma writhe_parity (w : BraidWord3) : ((w.length : ℤ) - writhe w) % 2 = 0 := by
  induction w with
  | nil => decide
  | cons g w ih =>
    change (((w.length + 1 : ℕ) : ℤ) - (genWrithe g + writhe w)) % 2 = 0
    push_cast
    cases g <;> simp only [genWrithe] <;> omega

lemma alt_snoc (k : ℕ) : altBraid (k + 1) = altBraid k ++ [.s1, .s2Inv] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change [Gen3.s1, Gen3.s2Inv] ++ altBraid (k + 1) =
      ([Gen3.s1, Gen3.s2Inv] ++ altBraid k) ++ [Gen3.s1, Gen3.s2Inv]
    rw [ih, List.append_assoc]

lemma alt_properties (k : ℕ) :
    (altBraid k).length = 2 * k ∧ writhe (altBraid k) = 0 ∧
      mirror (altBraid k) = rot180 (altBraid k) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    refine ⟨by simp [altBraid, ih.1]; omega, ?_, ?_⟩
    · change 1 + (-1 + writhe (altBraid k)) = 0
      rw [ih.2.1]
      norm_num
    · conv_rhs => rw [alt_snoc k]
      change [Gen3.s1Inv, Gen3.s2] ++ mirror (altBraid k) =
        rot180 (altBraid k ++ [Gen3.s1, Gen3.s2Inv])
      rw [ih.2.2]
      simp [rot180, List.reverse_append, genSwap]

lemma alt_matrix (k : ℕ) (hk : 1 ≤ k) :
    burauMat (altBraid k) =
      !![(Nat.fib (2*k+1) : ℤ), (Nat.fib (2*k) : ℤ);
         (Nat.fib (2*k) : ℤ), (Nat.fib (2*k-1) : ℤ)] := by
  have step (j : ℕ) : burauMat (altBraid (j+1)) =
      (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) * burauMat (altBraid j) := by
    change genBurau .s1 * (genBurau .s2Inv * burauMat (altBraid j)) = _
    rw [← mul_assoc, show genBurau .s1 * genBurau .s2Inv = !![2, 1; 1, 1] by decide +kernel]
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      decide +kernel
    rw [step, ih (by omega)]
    have h₁ : Nat.fib (2*k+1) = Nat.fib (2*k-1) + Nat.fib (2*k) := Nat.fib_add_one (by omega)
    have h₂ : Nat.fib (2*k+2) = Nat.fib (2*k) + Nat.fib (2*k+1) := Nat.fib_add_two
    have h₃ : Nat.fib (2*k+3) = Nat.fib (2*k+1) + Nat.fib (2*k+2) := Nat.fib_add_two
    rw [show 2*(k+1)+1 = 2*k+3 by omega, show 2*(k+1) = 2*k+2 by omega,
      show 2*k+2-1 = 2*k+1 by omega, h₃, h₂]
    rw [h₁]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_add] <;> ring

lemma alt_det (k : ℕ) (hk : 1 ≤ k) :
    closureDet (altBraid k) =
      ((Nat.fib (2*k+1) : ℤ) + (Nat.fib (2*k-1) : ℤ) - 2).natAbs := by
  have hd := burau_det (altBraid k)
  unfold closureDet
  rw [alt_matrix k hk] at hd ⊢
  rw [← Int.natAbs_neg ((Nat.fib (2*k+1) : ℤ) + (Nat.fib (2*k-1) : ℤ) - 2)]
  congr 1
  simp [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply] at hd ⊢
  linear_combination hd

lemma endpoints (v : Fin 3 → ℝ) (hv : v ∈ axisEndSet) :
    actR3 mirrorZ v ∈ axisEndSet ∧ actR3 rotXY v ∈ axisEndSet ∧
      actR3 rotoreflS4 v ∈ axisEndSet := by
  obtain ⟨i, s, rfl⟩ := hv
  refine ⟨⟨i, if i = 2 then !s else s, ?_⟩,
    ⟨Equiv.swap 0 1 i, if i = 2 then !s else s, ?_⟩,
    ⟨Equiv.swap 0 1 i, if i = 0 then s else !s, ?_⟩⟩ <;>
    funext j <;> fin_cases i <;> fin_cases j <;> cases s <;>
    norm_num [actR3, mirrorZ, rotXY, rotoreflS4, axisEnd, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Equiv.swap_apply_def] <;> decide

lemma action_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℝ) :
    actR3 A (actR3 B v) = actR3 (A * B) v := by
  change (A.map (Int.castRingHom ℝ)).mulVec ((B.map (Int.castRingHom ℝ)).mulVec v) =
    ((A * B).map (Int.castRingHom ℝ)).mulVec v
  rw [Matrix.mulVec_mulVec, Matrix.map_mul]

lemma action_one (v : Fin 3 → ℝ) : actR3 1 v = v := by
  simp [actR3, Matrix.map_one]

end OMA.P_mo_235759

open OMA.P_mo_235759

theorem OMA.solution : type_of% @OMA.S_mo_235759.main := by
  refine ⟨⟨by decide +kernel, fun w => ⟨burau_det w, braid_symmetries w⟩, ?_⟩,
    ⟨alt_properties, fun k hk => ⟨alt_matrix k hk, alt_det k hk⟩, by decide +kernel, ?_⟩,
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, endpoints⟩, ?_, ?_⟩⟩
  · intro w h
    obtain ⟨_, _, hm, hr⟩ := braid_symmetries w
    have hw : writhe w = 0 := by omega
    have hp := writhe_parity w
    exact ⟨hw, ⟨w.length / 2, by omega⟩⟩
  · intro k hk
    rw [alt_det k (by omega)]
    have h₁ := Nat.fib_mono (show 5 ≤ 2*k+1 by omega)
    have h₂ := Nat.fib_mono (show 3 ≤ 2*k-1 by omega)
    change 5 ≤ Nat.fib (2*k+1) at h₁
    change 2 ≤ Nat.fib (2*k-1) at h₂
    omega
  · intro R Q hR dR hQ dQ
    have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
    refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      ← mul_assoc, mul_assoc R.transpose Q Q.transpose, hQ', mul_one, hR],
      by simp [Matrix.det_mul, dQ, dR], ?_⟩
    intro T
    constructor
    · intro h
      have hh := congrArg (fun S => actR3 Q.transpose '' S) h
      simpa only [Set.image_image, action_mul, hQ, action_one, Set.image_id'] using hh.symm
    · intro h
      have hh := congrArg (fun S => actR3 Q '' S) h
      simpa only [Set.image_image, action_mul, ← mul_assoc, hQ', one_mul] using hh.symm
  · intro t
    refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
      norm_num [actR3, rotoreflS4, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
