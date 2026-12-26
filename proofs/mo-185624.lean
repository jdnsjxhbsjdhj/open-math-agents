import OMAStatements.S_mo_185624

open OMA.S_mo_185624

theorem OMA.solution : type_of% @OMA.S_mo_185624.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ V _ _ _ w F hF htop hbot
    let d (p : Fin (w + 1)) :=
      Module.finrank k (F p.castSucc ⧸ (F p.succ).comap (F p.castSucc).subtype)
    let r (p : Fin (w + 2)) := Module.finrank k (F p)
    have step (p : Fin (w + 1)) : d p + r p.succ = r p.castSucc := by
      have hp : F p.succ ≤ F p.castSucc := hF (by exact Nat.le_succ _)
      let e : (F p.succ).comap (F p.castSucc).subtype ≃ₗ[k] F p.succ :=
        { toFun := fun x => ⟨x.val.val, x.property⟩
          invFun := fun x => ⟨⟨x.val, hp x.property⟩, x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have he := e.finrank_eq
      have hr := Submodule.finrank_quotient_add_finrank
        ((F p.succ).comap (F p.castSucc).subtype)
      dsimp [d, r]
      omega
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => step p)
    rw [Finset.sum_add_distrib] at hs
    have ha := Fin.sum_univ_succ r
    have hb := Fin.sum_univ_castSucc r
    have h0 : r 0 = Module.finrank k V := by
      change Module.finrank k (F 0) = Module.finrank k V
      rw [htop, finrank_top]
    have hl : r (Fin.last (w + 1)) = 0 := by simp [r, hbot]
    change Module.finrank k V = ∑ p : Fin (w + 1), d p
    omega
  · intro w h hh
    classical
    let lo (p : Fin (w + 1)) := if p.val < (Fin.rev p).val then h p else 0
    let hi (p : Fin (w + 1)) := if (Fin.rev p).val < p.val then h p else 0
    let mid (p : Fin (w + 1)) := if p = Fin.rev p then h p else 0
    have swap (p : Fin (w + 1)) : hi (Fin.rev p) = lo p := by
      simp only [hi, lo, Fin.rev_rev, ← hh p]
    have hs : ∑ p, hi p = ∑ p, lo p := by
      calc
        _ = ∑ p, hi (Fin.rev p) := (Equiv.sum_comp Fin.revPerm hi).symm
        _ = _ := Finset.sum_congr rfl (fun p _ => swap p)
    have split (p : Fin (w + 1)) : h p = (lo p + hi p) + mid p := by
      rcases lt_trichotomy p.val (Fin.rev p).val with hp | hp | hp
      · have hn : p ≠ Fin.rev p := fun he => (ne_of_lt hp) (congrArg Fin.val he)
        simp only [lo, hi, mid, if_pos hp, if_neg (not_lt_of_gt hp), if_neg hn, add_zero]
      · have he : p = Fin.rev p := Fin.ext hp
        have hn₁ : ¬ p.val < (Fin.rev p).val := by omega
        have hn₂ : ¬ (Fin.rev p).val < p.val := by omega
        simp only [lo, hi, mid, if_neg hn₁, if_neg hn₂, if_pos he, zero_add]
      · have hn : p ≠ Fin.rev p := fun he => (ne_of_gt hp) (congrArg Fin.val he)
        simp only [lo, hi, mid, if_neg (not_lt_of_gt hp), if_pos hp, if_neg hn, zero_add, add_zero]
    have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => split p)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs] at total
    have fixed (p : Fin (w + 1)) : p = Fin.rev p ↔ 2 * p.val = w := by
      rw [Fin.ext_iff, Fin.val_rev]
      have := p.isLt
      omega
    constructor
    · rintro ⟨m, hm⟩
      have hz (p : Fin (w + 1)) : mid p = 0 := by
        apply if_neg
        intro hp
        have := (fixed p).mp hp
        omega
      simp only [hz, Finset.sum_const_zero, add_zero] at total
      exact ⟨∑ p, lo p, total⟩
    · intro m hw
      let c : Fin (w + 1) := ⟨m, by omega⟩
      have hc (p : Fin (w + 1)) : p = Fin.rev p ↔ p = c := by
        rw [fixed, Fin.ext_iff]
        change 2 * p.val = w ↔ p.val = m
        omega
      have hm : ∑ p, mid p = h c := by
        simp [mid, hc]
      have ht : (∑ p, h p) = ((∑ p, lo p) + (∑ p, lo p)) + h c :=
        total.trans (congrArg (fun n => ((∑ p, lo p) + (∑ p, lo p)) + n) hm)
      change (∑ p, h p) % 2 = h c % 2
      rw [ht]
      omega
  · intro q hq w1 w2 lam1 lam2
    have hq0 : 0 < q := by linarith
    have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
    have hs1 : 1 < Real.sqrt q := by
      nlinarith [Real.sq_sqrt hq0.le]
    have hc : (q : ℂ) = (Real.sqrt q : ℂ) ^ (2 : ℤ) := by
      rw [zpow_ofNat]
      exact_mod_cast (Real.sq_sqrt hq0.le).symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h1 h2
      unfold IsPure at *
      rw [norm_mul, h1, h2, zpow_add₀ hs0.ne']
    · intro h1
      unfold IsPure at *
      rw [norm_inv, h1, zpow_neg]
    · intro h1
      unfold IsPure at *
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le, h1,
        zpow_sub₀ hs0.ne', zpow_ofNat, Real.sq_sqrt hq0.le, div_eq_mul_inv, mul_comm]
    · intro h1 h2
      exact (zpow_right_strictMono₀ hs1).injective (h1.symm.trans h2)
    · intro h1
      have hn : lam1 ≠ 0 := by
        intro hz
        have hp := zpow_pos hs0 w1
        simp [IsPure, hz] at h1
        exact hp.ne' h1.symm
      apply (div_eq_iff hn).2
      rw [mul_comm]
      change (q : ℂ) ^ w1 = lam1 * (starRingEnd ℂ) lam1
      rw [Complex.mul_conj]
      unfold IsPure at h1
      rw [Complex.normSq_eq_norm_sq, h1, hc, ← zpow_mul, mul_comm (2 : ℤ), zpow_mul]
      push_cast
      simp
