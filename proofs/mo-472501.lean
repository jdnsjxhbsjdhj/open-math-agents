import OMAStatements.S_mo_472501

open OMA.S_mo_472501 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_472501.main := by
  intro p hp R _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Artin-Schreier map is additive in char p
    intro x y
    have hf : (x + y) ^ p = x ^ p + y ^ p := add_pow_char x y p
    rw [hf]
    ring
  · -- Part 2: over a domain of char p, x^p - x = 0 iff x is in the image of ZMod p
    intro hdom x
    classical
    constructor
    · intro hx
      have hroot : Polynomial.IsRoot (Polynomial.X ^ p - Polynomial.X : R[X]) x := by
        simpa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] using hx
      have hne : (Polynomial.X ^ p - Polynomial.X : R[X]) ≠ 0 := by
        intro h0
        have := congrArg (fun q : R[X] => q.coeff p) h0
        have hp1 : p ≠ 1 := hp.out.ne_one
        simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, hp1.symm] at this
      let s : Finset R := (Finset.univ : Finset (ZMod p)).image (fun a => (a.val : R))
      have hs_card : s.card = p := by
        rw [Finset.card_image_of_injective]
        · simp [ZMod.card]
        · intro a b hab
          have hsub : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : R) = 0 := by
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
            exact hab
          have hdvd : (p : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) := by
            have := (CharP.intCast_eq_zero_iff R p ((a.val : ℤ) - (b.val : ℤ))).mp hsub
            exact this
          have hmod : (a.val : ZMod p) = (b.val : ZMod p) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
            simpa [sub_eq_zero] using hdvd
          simpa [ZMod.natCast_zmod_val] using hmod
      have hs_sub : s ⊆ (Polynomial.X ^ p - Polynomial.X : R[X]).roots.toFinset := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        have hf : ((a.val : R) ^ p) = (a.val : R) := by
          have : (a : ZMod p) ^ p = a := ZMod.pow_card a
          have hcast : ((a.val : ZMod p) : ZMod p) ^ p = (a.val : ZMod p) := by
            simpa [ZMod.natCast_zmod_val] using this
          let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
          have hφ := congrArg φ hcast
          rw [map_pow, map_natCast] at hφ
          exact hφ
        rw [hf, sub_self]
      have hdeg : (Polynomial.X ^ p - Polynomial.X : R[X]).roots.toFinset.card ≤ p := by
        calc
          (Polynomial.X ^ p - Polynomial.X : R[X]).roots.toFinset.card
              ≤ (Polynomial.X ^ p - Polynomial.X : R[X]).roots.card := Multiset.toFinset_card_le _
          _ ≤ (Polynomial.X ^ p - Polynomial.X : R[X]).natDegree := Polynomial.card_roots' _
          _ ≤ max (Polynomial.X ^ p : R[X]).natDegree (Polynomial.X : R[X]).natDegree :=
                Polynomial.natDegree_sub_le _ _
          _ = p := by
                rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
                exact max_eq_left hp.out.one_lt.le
      have hseq : s = (Polynomial.X ^ p - Polynomial.X : R[X]).roots.toFinset :=
        Finset.eq_of_subset_of_card_le hs_sub (by linarith)
      have hxmem : x ∈ s := by
        rw [hseq, Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hroot
      dsimp only [s] at hxmem
      rcases Finset.mem_image.mp hxmem with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      have : (a : ZMod p) ^ p = a := ZMod.pow_card a
      have hcast : ((a.val : ZMod p) : ZMod p) ^ p = (a.val : ZMod p) := by
        simpa [ZMod.natCast_zmod_val] using this
      let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
      have := congrArg φ hcast
      have hf : ((a.val : R) ^ p) = (a.val : R) := by
        have : (a : ZMod p) ^ p = a := ZMod.pow_card a
        have hcast : ((a.val : ZMod p) : ZMod p) ^ p = (a.val : ZMod p) := by
          simpa [ZMod.natCast_zmod_val] using this
        let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
        have hφ := congrArg φ hcast
        rw [map_pow, map_natCast] at hφ
        exact hφ
      rw [hf, sub_self]
  · -- Part 3: Frobenius-fixed points of an F-semilinear module form a ZMod p-submodule
    intro M _ _ phi hphi m₁ m₂ a hm₁ hm₂
    constructor
    · rw [map_add, hm₁, hm₂]
    · rw [hphi, hm₁]
      have hf : ((a.val : R) ^ p) = (a.val : R) := by
        have : (a : ZMod p) ^ p = a := ZMod.pow_card a
        have hcast : ((a.val : ZMod p) : ZMod p) ^ p = (a.val : ZMod p) := by
          simpa [ZMod.natCast_zmod_val] using this
        let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
        have hφ := congrArg φ hcast
        rw [map_pow, map_natCast] at hφ
        exact hφ
      rw [hf]
  · -- Part 4: l != p obstruction on G_a(R)
    intro l hl hne
    constructor
    · have hcop : Nat.Coprime l p := (hl.out.coprime_iff_not_dvd).mpr (fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hl.out hp.out).mp hd))
      have hbez : (l : ℤ) * Nat.gcdA l p + (p : ℤ) * Nat.gcdB l p = 1 := by
        have h := Nat.gcd_eq_gcd_ab l p
        rw [hcop.gcd_eq_one] at h
        exact h.symm
      let invL : R := (Nat.gcdA l p : R)
      have hmul : (l : R) * invL = 1 := by
        have := congrArg (fun z : ℤ => (z : R)) hbez
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
          CharP.cast_eq_zero R p, zero_mul, add_zero] at this
        exact this
      have hmul' : invL * (l : R) = 1 := by rwa [mul_comm]
      exact ⟨fun x y hxy => by
        have := congrArg (invL * ·) hxy
        simpa [← mul_assoc, hmul'] using this,
        fun y => ⟨invL * y, by simp [← mul_assoc, hmul]⟩⟩
    · intro x
      rw [CharP.cast_eq_zero R p, zero_mul]
