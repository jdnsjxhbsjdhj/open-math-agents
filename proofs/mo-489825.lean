import OMAStatements.S_mo_489825

open OMA.S_mo_489825 NumberField Filter

namespace OMA.P_mo_489825

def nonzeroIdeals : Set (Ideal (𝓞 ℚ)) := {I | I ≠ ⊥}

def rationalIdeal (n : ℕ) : Ideal (𝓞 ℚ) := Ideal.span {(n : 𝓞 ℚ)}

lemma norm_rationalIdeal (n : ℕ) : (rationalIdeal n).absNorm = n := by
  rw [rationalIdeal, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    Module.finrank_self, pow_one]

lemma rationalIdeal_norm (I : Ideal (𝓞 ℚ)) : rationalIdeal I.absNorm = I := by
  let e := Rat.ringOfIntegersEquiv
  let J := I.map (e : 𝓞 ℚ →+* ℤ)
  have h : rationalIdeal J.absNorm = I := by
    apply e.idealComapOrderIso.symm.injective
    change (rationalIdeal J.absNorm).map (e : 𝓞 ℚ →+* ℤ) = J
    simpa [rationalIdeal, Ideal.map_span] using Int.ideal_span_absNorm_eq_self J
  rw [← h, norm_rationalIdeal]

lemma count_nonzeroIdeals (x : ℝ) (hx : 0 ≤ x) :
    count nonzeroIdeals x = (⌊x⌋₊ : ℝ) := by
  let e : {I : Ideal (𝓞 ℚ) // I ∈ nonzeroIdeals ∧ (I.absNorm : ℝ) ≤ x} ≃
      Fin ⌊x⌋₊ :=
    { toFun := fun I => ⟨I.val.absNorm - 1, by
        have hp : 0 < I.val.absNorm :=
          Nat.pos_of_ne_zero fun h => I.property.1 (Ideal.absNorm_eq_zero_iff.mp h)
        have hl := Nat.le_floor I.property.2
        omega⟩
      invFun := fun i => ⟨rationalIdeal (i.val + 1), by
        constructor
        · intro h
          have hn := norm_rationalIdeal (i.val + 1)
          rw [h, Ideal.absNorm_bot] at hn
          omega
        · rw [norm_rationalIdeal]
          exact (Nat.le_floor_iff hx).mp (by omega)⟩
      left_inv := by
        intro I
        apply Subtype.ext
        have hp : 0 < I.val.absNorm :=
          Nat.pos_of_ne_zero fun h => I.property.1 (Ideal.absNorm_eq_zero_iff.mp h)
        change rationalIdeal (I.val.absNorm - 1 + 1) = I.val
        rw [show I.val.absNorm - 1 + 1 = I.val.absNorm by omega, rationalIdeal_norm]
      right_inv := by
        intro i
        apply Fin.ext
        change (rationalIdeal (i.val + 1)).absNorm - 1 = i.val
        rw [norm_rationalIdeal]
        omega }
  unfold count
  rw [Nat.card_congr e, Nat.card_fin]

lemma upper_exponent : errorExponent (fun x => count nonzeroIdeals x - 1 * x) ≤
    ((-1 : ℝ) : EReal) := by
  unfold errorExponent
  apply sInf_le
  refine ⟨-1, ⟨1, zero_lt_one, ?_⟩, rfl⟩
  intro x hx
  change count nonzeroIdeals x - 1 * x ≤ 1 * x ^ (-1 : ℝ)
  simp only [count_nonzeroIdeals x hx.le, one_mul]
  exact (sub_nonpos.mpr (Nat.floor_le hx.le)).trans (Real.rpow_nonneg hx.le _)

lemma lower_exponent : ((0 : ℝ) : EReal) ≤
    errorExponent (fun x => 1 * x - count nonzeroIdeals x) := by
  unfold errorExponent
  apply le_sInf
  rintro _ ⟨r, ⟨C, hC, hbound⟩, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra! hr
  have hlim : Tendsto (fun x : ℝ => C * x ^ r) atTop (nhds 0) := by
    have hp : Tendsto (fun x : ℝ => x ^ r) atTop (nhds 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hr)
    simpa only [mul_zero] using tendsto_const_nhds.mul hp (a := C)
  have he : ∀ᶠ x : ℝ in atTop, C * x ^ r < 1 / 2 :=
    hlim.eventually_lt tendsto_const_nhds (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.mp he
  obtain ⟨n, hn⟩ := exists_nat_gt a
  let x : ℝ := (n : ℝ) + 1 / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hax : a ≤ x := by dsimp [x]; linarith
  have hf : ⌊x⌋₊ = n := (Nat.floor_eq_iff hx.le).mpr (by dsimp [x]; constructor <;> linarith)
  have hb := hbound x hx
  change 1 * x - count nonzeroIdeals x ≤ C * x ^ r at hb
  rw [one_mul, count_nonzeroIdeals x hx.le, hf] at hb
  have hc := ha x hax
  dsimp [x] at hb hc
  linarith

end OMA.P_mo_489825

open OMA.P_mo_489825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489825.main) := by
  intro h
  obtain ⟨_, heq⟩ :=
    h ℚ (m := ⊤) (realPart := ∅) nonzeroIdeals 1 top_ne_bot
      ⟨⊤, top_ne_bot⟩
      (fun I hI => ⟨hI, sup_top_eq I⟩)
      (fun I J hI hJ _ => iff_of_true hI.1 hJ.1)
      (by
        refine ⟨1, zero_lt_one, ?_⟩
        intro x hx
        have hx0 : 0 ≤ x := zero_le_one.trans hx
        rw [count_nonzeroIdeals x hx0, Module.finrank_self]
        simp only [one_mul, Nat.cast_one, div_one, sub_self, Real.rpow_zero]
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx0))]
        linarith [Nat.lt_floor_add_one x])
  have hb := lower_exponent.trans (heq.symm.le.trans upper_exponent)
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (EReal.coe_le_coe_iff.mp hb)
