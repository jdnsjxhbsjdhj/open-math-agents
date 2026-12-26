import OMAStatements.S_mo_179150

open OMA.S_mo_179150
theorem OMA.add_q {A B : Type} [AddCommGroup A] [AddCommGroup B] (P : SymmData A B) (x y : A) :
    P.β (x + y) (x + y) = -(P.β x x) - P.β y y := by
  have h1 := P.hexagon (x + y) x y
  have h2 := P.hexagon x x y
  have h3 := P.hexagon y x y
  have s1 := P.symm (x + y) x
  have s2 := P.symm (x + y) y
  have s3 := P.symm x y
  have p := P.pentagon x y x y
  rw [add_comm y x] at p
  rw [← sub_eq_zero] at h1 h2 h3 ⊢
  linear_combination (norm := abel) h1 - h2 - h3 + s1 + s2 - s3 + p

theorem OMA.two_q {A B : Type} [AddCommGroup A] [AddCommGroup B] (P : SymmData A B) (x : A) :
    2 • P.β x x = 0 := by
  rw [two_nsmul]; exact P.symm x x

theorem OMA.hom {A B : Type} [AddCommGroup A] [AddCommGroup B] (P : SymmData A B) (x y : A) :
    P.β (x + y) (x + y) = P.β x x + P.β y y := by
  rw [OMA.add_q, neg_eq_of_add_eq_zero_right (P.symm x x), sub_eq_add_neg,
    neg_eq_of_add_eq_zero_right (P.symm y y)]

noncomputable def OMA.sgn (a b : ZMod 2) : Additive ℂˣ := Additive.ofMul ((-1 : ℂˣ) ^ (a.val * b.val))

theorem OMA.par (m n : ℕ) (h : m % 2 = n % 2) : (-1 : ℂˣ) ^ m = (-1) ^ n := by
  exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff, h])

noncomputable def OMA.superLines : SymmData (ZMod 2) (Additive ℂˣ) where
  ω := fun _ _ _ => 0
  β := OMA.sgn
  pentagon := by intros; simp
  hexagon := by
    intro x y z
    simp only [zero_add, add_zero, OMA.sgn, ← ofMul_mul, ← pow_add]
    congr 1
    apply OMA.par
    revert x y z
    decide
  symm := by
    intro x y
    simp only [OMA.sgn, ← ofMul_mul, ← pow_add]
    rw [← ofMul_one]
    congr 1
    rw [← pow_zero (-1 : ℂˣ)]
    apply OMA.par
    revert x y
    decide

theorem OMA.solution : type_of% @OMA.S_mo_179150.main := by
  refine ⟨fun A B _ _ P => ⟨OMA.hom P, OMA.two_q P, fun y => ?_⟩, fun A _ P x => ?_, ⟨OMA.superLines, ?_⟩⟩
  · rw [two_nsmul, OMA.hom, ← two_nsmul, OMA.two_q]
  · have h := congrArg (fun b => ((Additive.toMul b : ℂˣ) : ℂ)) (OMA.two_q P x)
    simp only [toMul_nsmul, toMul_zero, Units.val_pow_eq_pow_val, Units.val_one] at h
    exact sq_eq_one_iff.mp h
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [OMA.superLines, OMA.sgn, h1]
