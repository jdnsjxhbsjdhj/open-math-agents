import OMAStatements.S_mo_474108
import Mathlib

open OMA.S_mo_474108 Module Polynomial

private theorem tameRestriction : restriction := by
  intro K U _ _ _ _ _ T e he
  let G := LinearMap.ker (aeval T (geom K e))
  have heK : (e : K) ≠ 0 := by exact_mod_cast he.ne'
  have cop : IsCoprime (X - 1 : K[X]) (geom K e) := by
    rw [← C_1 (R := K)]
    apply (irreducible_X_sub_C (1 : K)).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot, IsRoot]
    simpa [geom, eval_finsetSum] using heK
  have hd : Disjoint (fixed T) G := by
    simpa [fixed, G] using disjoint_ker_aeval_of_isCoprime T cop
  have hs : fixed (T ^ e) = fixed T ⊔ G := by
    have h := sup_ker_aeval_eq_ker_aeval_mul_of_coprime T cop
    rw [show (X - 1 : K[X]) * geom K e = X ^ e - 1 from mul_geom_sum X e] at h
    simpa [fixed, G] using h.symm
  refine ⟨hd, hs, ?_⟩
  intro ι _ b m d
  have rank := Submodule.finrank_sup_add_finrank_inf_eq (fixed T) G
  rw [hd.eq_bot] at rank
  have hdim : (finrank K (fixed (T ^ e)) : ℚ) =
      (finrank K (fixed T) : ℚ) + finrank K G := by
    rw [hs]
    simp only [finrank_bot, add_zero] at rank
    exact_mod_cast rank
  have scale : swan (fun i => (e : ℚ) * b i) m = (e : ℚ) * swan b m := by
    simp [swan, Finset.mul_sum, mul_assoc]
  change artin d (T ^ e) _ = artin d T _ + _ - (finrank K G : ℚ)
  rw [artin, artin, scale, hdim]
  ring

private theorem fixed_iff {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    (T : Module.End K U) (x : U) : x ∈ fixed T ↔ T x = x := by
  simp [fixed, LinearMap.mem_ker, sub_eq_zero]

private theorem inertiaExamples : examples := by
  have c3 : cubic ^ 3 = 1 := by
    apply LinearMap.ext
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    ext <;> simp [cubic, turn, pow_succ, Module.End.mul_apply] <;> ring
  have q3 : quadratic ^ 3 = quadratic := by
    apply LinearMap.ext
    intro x
    change -(-(-x)) = -x
    simp
  have cfix : fixed cubic = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hx
    rw [fixed_iff] at hx
    simp [cubic, turn, Prod.ext_iff] at hx
    rcases hx with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    simp [Submodule.mem_bot, Prod.ext_iff] <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have qfix : fixed quadratic = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hx
    rw [fixed_iff] at hx
    simp [quadratic, Prod.ext_iff] at hx
    rcases hx with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    simp [Submodule.mem_bot, Prod.ext_iff] <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine ⟨c3, q3, ?_, ?_, ?_, ?_⟩
  · simp [artin, cfix]
  · simp [artin, qfix]
  · rw [c3]
    have hf : fixed (1 : Module.End ℚ Four) = ⊤ := by
      change LinearMap.ker (1 - 1 : Module.End ℚ Four) = ⊤
      rw [sub_self, LinearMap.ker_zero]
    unfold artin
    rw [hf, finrank_top]
    norm_num [Four, finrank_prod]
  · simp [artin, q3, qfix]

private theorem curveModels : models := by
  refine ⟨?_, ?_, by omega⟩
  · intro F _ _ π X Y hπ
    have h : π ^ 3 = 7 * (π - 1) ^ 2 := by linear_combination hπ
    have h6 : π ^ 6 = 49 * (π - 1) ^ 4 := by
      calc π ^ 6 = (π ^ 3) ^ 2 := by ring
           _ = _ := by rw [h]; ring
    have hu : (49 : F) ≠ 0 := by norm_num
    refine ⟨h, ?_, ?_⟩
    · rw [mul_pow 7 Y, mul_pow π X, h6]
      constructor <;> intro hxy
      · apply (mul_right_inj' hu).mp
        linear_combination hxy
      · linear_combination 49 * hxy
    · rw [mul_pow 7 Y, mul_pow (π ^ 2) X, show (π ^ 2) ^ 3 = π ^ 6 by ring, h6]
      constructor <;> intro hxy
      · apply (mul_right_inj' hu).mp
        linear_combination hxy
      · linear_combination 49 * hxy
  · intro F _ x h6 hx hzero
    have hx0 : x = 0 := pow_eq_zero_iff (by decide : 5 ≠ 0) |>.mp ((mul_eq_zero.mp hzero).resolve_left h6)
    simp [hx0] at hx

private theorem shearRestriction : unipotent := by
  have power (e : ℕ) : shear 1 ^ e = shear (e : ℚ) := by
    induction e with
    | zero => ext x <;> simp [shear]
    | succ e ih =>
      rw [pow_succ, ih]
      ext x <;> simp [shear, Module.End.mul_apply] <;> ring
  intro e he
  refine ⟨power e, ?_⟩
  rw [power]
  ext x
  rw [fixed_iff, fixed_iff]
  have hn : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  simp [shear, Prod.ext_iff, hn]

private theorem fixedPart : fixedSummand := by
  intro T
  constructor
  · apply LinearMap.ext
    intro x
    rfl
  · let E : fixed (liftInertia T) ≃ₗ[ℚ] ((ℚ × ℚ) × fixed T) :=
      { toFun := fun x => (x.val.1, ⟨x.val.2, (fixed_iff T _).2
          (congrArg Prod.snd ((fixed_iff _ _).1 x.property))⟩)
        invFun := fun x => ⟨(x.1, x.2.val), (fixed_iff _ _).2
          (Prod.ext rfl ((fixed_iff _ _).1 x.2.property))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    unfold artin
    rw [E.finrank_eq, finrank_prod, finrank_prod]
    simp only [Module.finrank_self, Nat.cast_add, Nat.cast_one]
    ring

private theorem genusThreeModels : genusThree := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ π X Y hp
    have h12 : π ^ 12 = 7 ^ 4 * (π - 1) ^ 8 := by
      calc π ^ 12 = (π ^ 3) ^ 4 := by ring
           _ = _ := by rw [hp]; ring
    linear_combination π ^ 2 * X * h12
  · intro F _ t x ht
    rw [mul_pow, show t ^ 8 = (t ^ 2) ^ 4 by ring, ht]
  · intro F _ x y
    constructor <;> intro h
    · linear_combination x ^ 2 * h
    · linear_combination h
  · intro F _ _ x
    have h7 : (7 : F) = 0 := CharP.cast_eq_zero F 7
    have h8 : (8 : F) = 1 := by linear_combination h7
    refine ⟨by simp [h7], ?_⟩
    intro hx hz
    rw [h8, one_mul] at hz
    have hx0 := (pow_eq_zero_iff (by decide : 7 ≠ 0)).mp hz
    simp [hx0] at hx

theorem OMA.solution : type_of% @OMA.S_mo_474108.main :=
  ⟨tameRestriction, inertiaExamples, curveModels, shearRestriction, fixedPart, genusThreeModels⟩
