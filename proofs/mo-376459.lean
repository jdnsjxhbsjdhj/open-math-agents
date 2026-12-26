import OMAStatements.S_mo_376459
import Mathlib

open OMA.S_mo_376459

private lemma logDeriv_coeff {k : Type*} [Field k] (m : ℤ) (p : Polynomial k) (d : ℕ) :
    (logDeriv k m p).coeff d = ((d : ℤ) + m : k) * p.coeff d := by
  change (Polynomial.X * Polynomial.derivative p + (m : k) • p).coeff d = _
  rw [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
  cases d with
  | zero => simp
  | succ d =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_376459.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ m d
    ext n
    rw [logDeriv_coeff, Polynomial.coeff_smul, smul_eq_mul]
    by_cases hnd : n = d
    · subst hnd; simp
    · simp [Polynomial.coeff_X_pow, hnd]
  · intro k _ _ m hm
    dsimp only
    set r := (-m).toNat
    have hr : (r : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hcomm : ∀ p : Polynomial k,
        logDeriv k m (Polynomial.X ^ r * p) = Polynomial.X ^ r * logDeriv k 0 p := by
      intro p; ext d
      rw [logDeriv_coeff, Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · rw [Polynomial.coeff_X_pow_mul', if_pos hle, logDeriv_coeff]
        have hd : ((d : ℤ) + m : k) = ((d - r : ℕ) : k) := by
          have hdz : (d : ℤ) + m = ((d - r : ℕ) : ℤ) := by omega
          exact_mod_cast hdz
        simp only [Int.cast_natCast, Int.cast_zero, add_zero]
        rw [show (d : k) + (m : k) = ((d - r : ℕ) : k) by simpa only [Int.cast_natCast] using hd]
      · rw [Polynomial.coeff_X_pow_mul', if_neg hle, mul_zero]
    have hker_iff : ∀ p : Polynomial k,
        p ∈ LinearMap.ker (logDeriv k m) ↔ ∃ c : k, p = c • Polynomial.X ^ r := by
      intro p
      constructor
      · intro hp
        rw [LinearMap.mem_ker] at hp
        refine ⟨p.coeff r, ?_⟩
        ext d
        rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow]
        by_cases hdr : d = r
        · subst hdr; simp
        · simp only [hdr, ↓reduceIte, mul_zero]
          have hc := congrArg (fun q : Polynomial k => q.coeff d) hp
          rw [logDeriv_coeff, Polynomial.coeff_zero] at hc
          have hne : ((d : ℤ) + m : k) ≠ 0 := by
            intro h0
            have h0z : (d : ℤ) + m = 0 := by exact_mod_cast h0
            omega
          exact (mul_eq_zero.mp hc).resolve_left hne
      · rintro ⟨c, rfl⟩
        rw [LinearMap.mem_ker]; ext d
        rw [logDeriv_coeff, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow]
        by_cases hdr : d = r
        · subst hdr
          have hrm : (r : k) + (m : k) = 0 := by
            have : (r : ℤ) + m = 0 := by omega
            exact_mod_cast this
          simp [hrm]
        · simp [hdr]
    have hdim : Module.finrank k (LinearMap.ker (logDeriv k m)) = 1 := by
      let e : LinearMap.ker (logDeriv k m) ≃ₗ[k] k :=
        { toFun := fun x => x.1.coeff r
          invFun := fun c => ⟨c • Polynomial.X ^ r, (hker_iff _).mpr ⟨c, rfl⟩⟩
          map_add' := fun x y => by change (x.1 + y.1).coeff r = _; simp
          map_smul' := fun c x => by change (c • x.1).coeff r = _; simp
          left_inv := fun x => by
            apply Subtype.ext
            obtain ⟨c, hc⟩ := (hker_iff x.1).mp x.2
            have hcr : x.1.coeff r = c := by rw [hc]; simp
            change x.1.coeff r • Polynomial.X ^ r = x.1
            rw [hcr]; exact hc.symm
          right_inv := fun c => by simp }
      exact e.finrank_eq.trans (Module.finrank_self k)
    let evR : Polynomial k →ₗ[k] k :=
      { toFun := fun p => p.coeff r
        map_add' := fun _ _ => Polynomial.coeff_add _ _ _
        map_smul' := fun c p => by simp }
    have hrange_iff : ∀ p : Polynomial k, p ∈ LinearMap.range (logDeriv k m) ↔ p.coeff r = 0 := by
      intro p
      constructor
      · rintro ⟨q, rfl⟩
        rw [logDeriv_coeff]
        have hrm : (r : k) + (m : k) = 0 := by
          have : (r : ℤ) + m = 0 := by omega
          exact_mod_cast this
        simp [hrm]
      · intro hpr
        let q : Polynomial k := ∑ d ∈ p.support,
          Polynomial.C (p.coeff d / ((d : ℤ) + m : k)) * Polynomial.X ^ d
        refine ⟨q, ?_⟩
        ext d
        rw [logDeriv_coeff]
        change ((d : ℤ) + m : k) * (∑ e ∈ p.support,
          Polynomial.C (p.coeff e / ((e : ℤ) + m : k)) * Polynomial.X ^ e).coeff d = p.coeff d
        rw [Polynomial.finsetSum_coeff]
        by_cases hmem : d ∈ p.support
        · rw [Finset.sum_eq_single d]
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
            have hdr : d ≠ r := fun heq =>
              Polynomial.mem_support_iff.mp hmem (by rw [heq]; exact hpr)
            have hne : ((d : ℤ) + m : k) ≠ 0 := by
              intro h0; have : (d : ℤ) + m = 0 := by exact_mod_cast h0
              exact hdr (by omega)
            exact mul_div_cancel₀ (p.coeff d) hne
          · intro e _ hed; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hed.symm]
          · intro hnot; exact absurd hmem hnot
        · rw [Finset.sum_eq_zero]
          · rw [mul_zero]; exact (Polynomial.notMem_support_iff.mp hmem).symm
          · intro e he
            have hed : e ≠ d := fun h => hmem (h ▸ he)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hed.symm]
    let φ : (Polynomial k ⧸ LinearMap.range (logDeriv k m)) →ₗ[k] k :=
      Submodule.liftQ _ evR (fun p hp => (hrange_iff p).mp hp)
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply (Submodule.Quotient.eq _).mpr
        apply (hrange_iff (a - b)).mpr
        have : a.coeff r = b.coeff r := hxy
        simp [this]
      · intro c
        exact ⟨Submodule.Quotient.mk (Polynomial.C c * Polynomial.X ^ r), by
          change (Polynomial.C c * Polynomial.X ^ r).coeff r = c; simp⟩
    exact ⟨hcomm, hdim, ⟨LinearEquiv.ofBijective φ hbij⟩⟩
  · intro k _ _ m hm
    refine ⟨?_, ?_⟩
    · intro p q hpq
      ext d
      have h := congrArg (fun r : Polynomial k => r.coeff d) hpq
      rw [logDeriv_coeff, logDeriv_coeff] at h
      have hne : ((d : ℤ) + m : k) ≠ 0 := by
        intro h0
        simp only [Int.cast_natCast] at h0
        have h0z : (d : ℤ) + m = 0 := by exact_mod_cast h0
        omega
      exact mul_left_cancel₀ hne h
    · intro p
      let q : Polynomial k := ∑ d ∈ p.support,
        Polynomial.C (p.coeff d / ((d : ℤ) + m : k)) * Polynomial.X ^ d
      refine ⟨q, ?_⟩
      ext d
      rw [logDeriv_coeff]
      change ((d : ℤ) + m : k) * (∑ e ∈ p.support,
        Polynomial.C (p.coeff e / ((e : ℤ) + m : k)) * Polynomial.X ^ e).coeff d = p.coeff d
      rw [Polynomial.finsetSum_coeff]
      by_cases hmem : d ∈ p.support
      · rw [Finset.sum_eq_single d]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
          have hne : ((d : ℤ) + m : k) ≠ 0 := by
            intro h0
            simp only [Int.cast_natCast] at h0
            have h0z : (d : ℤ) + m = 0 := by exact_mod_cast h0
            omega
          exact mul_div_cancel₀ (p.coeff d) hne
        · intro e _ hed; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hed.symm]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · rw [mul_zero]; exact (Polynomial.notMem_support_iff.mp hmem).symm
        · intro e he
          have hed : e ≠ d := fun h => hmem (h ▸ he)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hed.symm]
  · intro k _ C0 C1 C2 _ _ _ _ _ _ d0 d1 hcomp
    dsimp only
    set d0' : C0 →ₗ[k] LinearMap.ker d1 :=
      d0.codRestrict (LinearMap.ker d1) (fun x => LinearMap.congr_fun hcomp x)
    have hker : LinearMap.ker d0' = LinearMap.ker d0 := by
      ext x
      simp only [d0', LinearMap.mem_ker]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have heq : LinearMap.range d0' = (LinearMap.range d0).comap (LinearMap.ker d1).subtype := by
      ext y
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, congrArg Subtype.val hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, Subtype.ext hx⟩
    exact ⟨hker, ⟨Submodule.quotEquivOfEq _ _ heq⟩⟩
