import OMAStatements.S_mo_475145

open OMA.S_mo_475145

theorem OMA.solution : type_of% @OMA.S_mo_475145.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E Q RR _ _ _ i s hs
    have h (q : Q) : i (s q) = q := DFunLike.congr_fun hs q
    let e : E ≃+ i.ker × Q :=
      { toFun := fun x => (⟨x - s (i x), by simp [h]⟩, i x)
        invFun := fun p => p.1.1 + s p.2
        left_inv := fun x => sub_add_cancel _ _
        right_inv := by
          rintro ⟨x, q⟩
          have hx : i x = 0 := x.property
          apply Prod.ext
          · apply Subtype.ext
            simp [hx, h]
          · simp [hx, h]
        map_add' := by
          intro a b
          apply Prod.ext
          · apply Subtype.ext
            change a + b - s (i (a + b)) = (a - s (i a)) + (b - s (i b))
            simp only [map_add]
            abel
          · exact map_add i a b }
    refine ⟨fun q => ⟨s q, h q⟩, ⟨e⟩, ?_⟩
    rintro ⟨a⟩ ⟨b⟩
    exact ⟨e.trans (a.prodCongr b)⟩
  · intro G V _ _ _ _ _ J hc hj hg
    let W := realSubmod J hc
    let f : W × W →ₗ[ℝ] V :=
      { toFun := fun p => p.1.1 + Complex.I • p.2.1
        map_add' := by
          intro p q
          change p.1.1 + q.1.1 + Complex.I • (p.2.1 + q.2.1) = _
          rw [smul_add]
          change _ = (p.1.1 + Complex.I • p.2.1) + (q.1.1 + Complex.I • q.2.1)
          abel
        map_smul' := by
          intro r p
          change r • p.1.1 + Complex.I • (r • p.2.1) = r • (p.1.1 + Complex.I • p.2.1)
          rw [smul_add, smul_comm Complex.I r] }
    have hf (p : W × W) : J (f p) = p.1.1 - Complex.I • p.2.1 := by
      change J (p.1.1 + Complex.I • p.2.1) = _
      have hx : J p.1.1 = p.1.1 := p.1.property
      have hy : J p.2.1 = p.2.1 := p.2.property
      rw [map_add, hc, hx, hy, Complex.conj_I, neg_smul, sub_eq_add_neg]
    have hi : Function.Injective f := by
      intro p q hp
      have hjp := congrArg J hp
      rw [hf, hf] at hjp
      change p.1.1 + Complex.I • p.2.1 = q.1.1 + Complex.I • q.2.1 at hp
      have hx : (2 : ℂ) • p.1.1 = (2 : ℂ) • q.1.1 := by
        rw [two_smul, two_smul]
        calc
          _ = (p.1.1 + Complex.I • p.2.1) + (p.1.1 - Complex.I • p.2.1) := by abel
          _ = (q.1.1 + Complex.I • q.2.1) + (q.1.1 - Complex.I • q.2.1) :=
            congrArg₂ (· + ·) hp hjp
          _ = _ := by abel
      have hx' : p.1.1 = q.1.1 := (smul_right_injective V (by norm_num : (2 : ℂ) ≠ 0)) hx
      rw [hx'] at hp
      exact Prod.ext (Subtype.ext hx') (Subtype.ext
        ((smul_right_injective V Complex.I_ne_zero) (add_left_cancel hp)))
    have hs : Function.Surjective f := by
      intro v
      let a : ℂ := 1 / 2
      let b : ℂ := -(Complex.I / 2)
      have htwo : (starRingEnd ℂ) 2 = 2 := by
        simpa only [Complex.ofReal_ofNat] using (Complex.conj_ofReal (2 : ℝ))
      have ha : (starRingEnd ℂ) a = a := by simp [a, htwo]
      have hb : (starRingEnd ℂ) b = -b := by simp [b, htwo, neg_div]
      have hx : J (a • (v + J v)) = a • (v + J v) := by
        rw [hc, ha, map_add, hj, add_comm (J v)]
      have hy : J (b • (v - J v)) = b • (v - J v) := by
        rw [hc, hb, map_sub, hj, neg_smul, ← smul_neg, neg_sub]
      refine ⟨(⟨_, hx⟩, ⟨_, hy⟩), ?_⟩
      change a • (v + J v) + Complex.I • (b • (v - J v)) = v
      have hIb : Complex.I * b = a := by
        dsimp [a, b]
        rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I, neg_div, neg_neg]
      rw [smul_smul, hIb, ← smul_add]
      have hv : (v + J v) + (v - J v) = (2 : ℂ) • v := by rw [two_smul]; abel
      rw [hv, smul_smul]
      norm_num [a]
    let e := LinearEquiv.ofBijective f ⟨hi, hs⟩
    refine ⟨e.symm, fun _ _ => rfl, ?_⟩
    intro g v
    let p := e.symm v
    let q : W × W :=
      (⟨g • p.1.1, hg g _ |>.trans (congrArg (g • ·) p.1.property)⟩,
       ⟨g • p.2.1, hg g _ |>.trans (congrArg (g • ·) p.2.property)⟩)
    have hp : f p = v := e.apply_symm_apply v
    have hq : f q = g • v := by
      rw [← hp]
      change g • p.1.1 + Complex.I • (g • p.2.1) = g • (p.1.1 + Complex.I • p.2.1)
      rw [smul_add, smul_comm g Complex.I]
    have he : e.symm (g • v) = q := hi ((e.apply_symm_apply _).trans hq.symm)
    change (e.symm (g • v)).1.1 = g • p.1.1 ∧ (e.symm (g • v)).2.1 = g • p.2.1
    rw [he]
    exact ⟨rfl, rfl⟩
  · intro n hn
    have hp : 0 < n := hn
    have hn' : redHomS0 n = PUnit := by cases n <;> simp_all [redHomS0]
    simp only [redHomSphere, if_pos hp, lt_irrefl, if_false, Nat.sub_self, hn']
    change ¬ Nonempty (PUnit ≃ ℤ) ∧ ¬ Nonempty (ℤ ≃ PUnit)
    constructor
    · rintro ⟨e⟩
      exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ)) (Finite.of_injective e.symm e.symm.injective)
    · rintro ⟨e⟩
      exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ)) (Finite.of_injective e e.injective)
  · intro n h0 h4
    fin_cases n <;> first
      | contradiction
      | (rintro ⟨e⟩
         first | change ℤ ≃ ZMod 2 at e | change ℤ ≃ PUnit at e
         exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ))
           (Finite.of_injective e e.injective))
  · exact ⟨Equiv.refl ℤ⟩
