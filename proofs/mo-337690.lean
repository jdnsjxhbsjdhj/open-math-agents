import OMAStatements.S_mo_337690

open OMA.S_mo_337690

private theorem dihedral {G : Type*} [Group G] (n : ℕ) (x t : G)
    (hx : x ^ n = 1) (ht : t ^ 2 = 1) (hc : t * x * t⁻¹ = x⁻¹) :
    ∃ f : DihedralGroup n →* G, f (DihedralGroup.r 1) = x ∧
      f (DihedralGroup.sr 0) = t := by
  let z : ℤ →+ Additive G :=
    { toFun := fun i => Additive.ofMul (x ^ i)
      map_zero' := zpow_zero x
      map_add' := fun i j => zpow_add x i j }
  have hz : z n = 0 := by
    change x ^ (n : ℤ) = 1
    simpa only [zpow_natCast] using hx
  let a := ZMod.lift n ⟨z, hz⟩
  let r (i : ZMod n) := Additive.toMul (a i)
  have rz (i : ℤ) : r (i : ZMod n) = x ^ i := by
    change Additive.toMul (ZMod.lift n ⟨z, hz⟩ (i : ZMod n)) = _
    rw [ZMod.lift_coe]
    rfl
  have r0 : r 0 = 1 := a.map_zero
  have ra (i j : ZMod n) : r (i + j) = r i * r j := a.map_add i j
  have rn (i : ZMod n) : r (-i) = (r i)⁻¹ := a.map_neg i
  have rs (i j : ZMod n) : r (j - i) = (r i)⁻¹ * r j := by
    rw [sub_eq_neg_add, ra, rn]
  let c := MulAut.conj t
  have hc' : c x = x⁻¹ := hc
  have cr (i : ZMod n) : c (r i) = (r i)⁻¹ := by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
    rw [rz, map_zpow, hc', inv_zpow]
  have commute (i : ZMod n) : r i * t = t * (r i)⁻¹ := by
    have h := cr (-i)
    rw [rn, inv_inv] at h
    change t * (r i)⁻¹ * t⁻¹ = r i at h
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      congrArg (fun z : G => z * t) h.symm
  have tt : t * t = 1 := by simpa only [pow_two] using ht
  let f : DihedralGroup n →* G :=
    { toFun := fun g => match g with
        | .r i => r i
        | .sr i => t * r i
      map_one' := r0
      map_mul' := by
        intro g h
        cases g <;> cases h <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, ra, rs]
        · rw [← mul_assoc _ t, commute, mul_assoc]
        · rw [mul_assoc]
        · rw [← mul_assoc, mul_assoc t, commute, ← mul_assoc, tt, one_mul] }
  refine ⟨f, ?_, ?_⟩
  · change r 1 = x
    simpa only [Int.cast_one, zpow_one] using rz 1
  · change t * r 0 = t
    rw [r0, mul_one]

private theorem curv (k l m : ℕ) (hk : 2 ≤ k) (hl : k ≤ l) (hm : l ≤ m) :
    (((1 : ℚ) / k + 1 / l + 1 / m > 1 ↔ k = 2 ∧ l = 2 ∨
      (k = 2 ∧ l = 3 ∧ (m = 3 ∨ m = 4 ∨ m = 5))) ∧
      ((1 : ℚ) / k + 1 / l + 1 / m = 1 ↔ (k = 2 ∧ l = 3 ∧ m = 6) ∨
        (k = 2 ∧ l = 4 ∧ m = 4) ∨ (k = 3 ∧ l = 3 ∧ m = 3))) := by
  have bound (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
      (1 : ℚ) / b ≤ 1 / a := by
    apply one_div_le_one_div_of_le <;> exact_mod_cast ‹_›
  have bk (a : ℕ) (ha : 0 < a) (h : a ≤ k) := bound a k ha h
  have bl (a : ℕ) (ha : 0 < a) (h : a ≤ l) := bound a l ha h
  have bm (a : ℕ) (ha : 0 < a) (h : a ≤ m) := bound a m ha h
  have hmpos : 0 < m := by omega
  have pm : (0 : ℚ) < 1 / m := by positivity
  by_cases hk4 : 4 ≤ k
  · have h := bk 4 (by decide) hk4
    have h' := bl 4 (by decide) (by omega)
    have h'' := bm 4 (by decide) (by omega)
    norm_num at h h' h''
    constructor <;> constructor <;> intro q <;> first | (norm_num at q ⊢; linarith) | omega
  interval_cases k
  · by_cases hl5 : 5 ≤ l
    · have h := bl 5 (by decide) hl5
      have h' := bm 5 (by decide) (by omega)
      norm_num at h h'
      constructor <;> constructor <;> intro q <;> first | (norm_num at q ⊢; linarith) | omega
    interval_cases l
    · norm_num
      constructor <;> linarith
    · by_cases hm7 : 7 ≤ m
      · have h := bm 7 (by decide) hm7
        norm_num at h
        constructor <;> constructor <;> intro q <;> first | (norm_num at q ⊢; linarith) | omega
      interval_cases m <;> norm_num
    · by_cases hm5 : 5 ≤ m
      · have h := bm 5 (by decide) hm5
        norm_num at h
        constructor <;> constructor <;> intro q <;> first | (norm_num at q ⊢; linarith) | omega
      interval_cases m <;> norm_num
  · by_cases hm4 : 4 ≤ m
    · have h := bl 3 (by decide) hl
      have h' := bm 4 (by decide) hm4
      norm_num at h h'
      constructor <;> constructor <;> intro q <;> first | (norm_num at q ⊢; linarith) | omega
    have hl3 : l = 3 := by omega
    subst l
    interval_cases m <;> norm_num

set_option maxRecDepth 4096 in
private theorem finite_example :
    ∃ X Y T : Equiv.Perm (Fin 4), IsVMK 2 3 3 X Y T ∧ orderOf X = 2 ∧
      orderOf Y = 3 ∧ orderOf T = 2 ∧
      orderOf ((Y⁻¹ * X * Y) * (X⁻¹ * Y * X)) = 3 := by
  let t : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let x : Equiv.Perm (Fin 4) := t * Equiv.swap 2 3
  let y : Equiv.Perm (Fin 4) := t * Equiv.swap 1 2
  refine ⟨x, y, t, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsVMK
    repeat' apply And.intro
    all_goals apply Equiv.ext; decide
  all_goals
    apply orderOf_eq_prime
    · apply Equiv.ext
      decide
    · intro h
      exact (by decide : _ ≠ _) (congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h)

theorem OMA.solution : type_of% @OMA.S_mo_337690.main := by
  refine ⟨?_, curv, finite_example⟩
  intro G _ k l m X Y T h
  rcases h with ⟨hx, hy, hxy, ht, htx, hty⟩
  let f := MulAut.conj T
  have fx : f X = X⁻¹ := htx
  have fy : f Y = Y⁻¹ := hty
  refine ⟨dihedral k X T hx ht htx, dihedral l Y T hy ht hty, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [MulAut.conj_apply, inv_inv] using
        (show (MulAut.conj X⁻¹ Y) ^ l = 1 by rw [← map_pow, hy, map_one])
    · rw [inv_pow]
      simpa only [MulAut.conj_apply, inv_inv] using
        (show ((MulAut.conj Y⁻¹ X) ^ k)⁻¹ = 1 by rw [← map_pow, hx, map_one, inv_one])
    · rw [inv_inv]
      let a := X⁻¹ * Y * X
      let b := Y⁻¹ * X * Y
      have eq : a * b = MulAut.conj a (b * a) := by
        change a * b = a * (b * a) * a⁻¹
        group
      change (a * b) ^ m = 1
      rw [eq, ← map_pow, hxy, map_one]
  · change f (Y⁻¹ * X * Y) = _
    simp [map_mul, fx, fy]
  · change f (X⁻¹ * Y * X) = _
    simp [map_mul, fx, fy]
  · have h : (X * Y * T) ^ 2 = X * Y * f (X * Y) * T ^ 2 := by
      change _ = X * Y * (T * (X * Y) * T⁻¹) * T ^ 2
      rw [pow_two, pow_two]
      group
    rw [h, map_mul, fx, fy, ht, mul_one, ← mul_assoc (X * Y)]
