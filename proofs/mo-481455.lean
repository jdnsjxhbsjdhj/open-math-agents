import OMAStatements.S_mo_481455

theorem OMA.solution : type_of% @OMA.S_mo_481455.main := by
  intro G _ _ _ n k f
  let cls : GenLoop (Fin (n + 1)) G 1 → HomotopyGroup (Fin (n + 1)) G 1 := OMA.S_mo_481455.cls
  let pm : GenLoop (Fin (n + 1)) G 1 → GenLoop (Fin (n + 1)) G 1 → GenLoop (Fin (n + 1)) G 1 :=
    fun p q => ⟨⟨fun y => p y * q y, (map_continuous p.1).mul (map_continuous q.1)⟩,
      fun y hy => by
        change p y * q y = 1
        rw [show p y = 1 from p.2 y hy, show q y = 1 from q.2 y hy, one_mul]⟩
  have mulc : ∀ p q, cls (pm p q) = cls p * cls q := by
    intro p q
    let i : Fin (n + 1) := 0
    have hp : cls p = cls (GenLoop.transAt i GenLoop.const p) := by
      have : cls p * 1 = cls (GenLoop.transAt i GenLoop.const p) := by
        rw [HomotopyGroup.one_def]
        exact HomotopyGroup.mul_spec (i := i)
      rwa [mul_one] at this
    have hq : cls q = cls (GenLoop.transAt i q GenLoop.const) := by
      have : 1 * cls q = cls (GenLoop.transAt i q GenLoop.const) := by
        rw [HomotopyGroup.one_def]
        exact HomotopyGroup.mul_spec (i := i)
      rwa [one_mul] at this
    have h1 : GenLoop.Homotopic p (GenLoop.transAt i GenLoop.const p) := Quotient.exact hp
    have h2 : GenLoop.Homotopic q (GenLoop.transAt i q GenLoop.const) := Quotient.exact hq
    have h3 : GenLoop.Homotopic (pm p q)
        (pm (GenLoop.transAt i GenLoop.const p) (GenLoop.transAt i q GenLoop.const)) := by
      obtain ⟨F⟩ := h1
      obtain ⟨K⟩ := h2
      refine ⟨{ toFun := fun z => F z * K z
                continuous_toFun := (map_continuous F).mul (map_continuous K)
                map_zero_left := ?_
                map_one_left := ?_
                prop' := ?_ }⟩
      · intro y
        change F (0, y) * K (0, y) = p y * q y
        rw [F.apply_zero, K.apply_zero]
        rfl
      · intro y
        change F (1, y) * K (1, y) = _
        rw [F.apply_one, K.apply_one]
        rfl
      · intro s y hy
        change F (s, y) * K (s, y) = p y * q y
        rw [F.eq_fst s hy, K.eq_fst s hy]
        rfl
    have h4 : pm (GenLoop.transAt i GenLoop.const p) (GenLoop.transAt i q GenLoop.const) =
        GenLoop.transAt i q p := by
      apply GenLoop.ext
      intro y
      change (GenLoop.transAt i GenLoop.const p) y * (GenLoop.transAt i q GenLoop.const) y =
        (GenLoop.transAt i q p) y
      simp only [GenLoop.transAt, GenLoop.coe_copy]
      split_ifs
      · change (1 : G) * _ = _
        rw [one_mul]
      · change _ * (1 : G) = _
        rw [mul_one]
    rw [h4] at h3
    have h5 : cls (pm p q) = cls (GenLoop.transAt i q p) := Quotient.sound h3
    rw [h5]
    exact (HomotopyGroup.mul_spec (i := i)).symm
  have nat : ∀ m : ℕ, cls (OMA.S_mo_481455.powLoop (m : ℤ) f) = cls f ^ m := by
    intro m
    induction m with
    | zero =>
      have e : OMA.S_mo_481455.powLoop ((0 : ℕ) : ℤ) f = GenLoop.const := by
        apply GenLoop.ext
        intro y
        change f y ^ ((0 : ℕ) : ℤ) = 1
        simp
      rw [e, pow_zero, HomotopyGroup.one_def]
      rfl
    | succ m ih =>
      have e : OMA.S_mo_481455.powLoop ((m + 1 : ℕ) : ℤ) f =
          pm (OMA.S_mo_481455.powLoop (m : ℤ) f) f := by
        apply GenLoop.ext
        intro y
        change f y ^ ((m + 1 : ℕ) : ℤ) = f y ^ (m : ℤ) * f y
        rw [zpow_natCast, zpow_natCast, pow_succ]
      rw [e, mulc, ih, pow_succ]
  change cls (OMA.S_mo_481455.powLoop k f) = cls f ^ k
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast]
    exact nat m
  · have e : pm (OMA.S_mo_481455.powLoop (-(m : ℤ)) f) (OMA.S_mo_481455.powLoop (m : ℤ) f) =
        GenLoop.const := by
      apply GenLoop.ext
      intro y
      change f y ^ (-(m : ℤ)) * f y ^ (m : ℤ) = 1
      rw [zpow_neg, inv_mul_cancel]
    have h := mulc (OMA.S_mo_481455.powLoop (-(m : ℤ)) f) (OMA.S_mo_481455.powLoop (m : ℤ) f)
    rw [e, nat m] at h
    have h1 : cls (GenLoop.const : GenLoop (Fin (n + 1)) G 1) = 1 :=
      (HomotopyGroup.one_def).symm
    rw [h1] at h
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left h.symm
