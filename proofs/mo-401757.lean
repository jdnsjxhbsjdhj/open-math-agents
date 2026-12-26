import OMAStatements.S_mo_401757

open OMA.S_mo_401757 TensorProduct

private lemma zmod_intCast_surj (n : ℕ) (x : ZMod n) : ∃ z : ℤ, (z : ZMod n) = x :=
  ZMod.intCast_surjective x

private lemma zmod_tensor_equiv (a b : ℕ) :
    Nonempty (ZMod a ⊗[ℤ] ZMod b ≃+ ZMod (Nat.gcd a b)) := by
  let g := Nat.gcd a b
  let ca : ZMod a →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_left a b) (ZMod g)
  let cb : ZMod b →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_right a b) (ZMod g)
  let toFun_lin : ZMod a →ₗ[ℤ] ZMod b →ₗ[ℤ] ZMod g :=
    { toFun := fun x =>
        { toFun := fun y => ca x * cb y
          map_add' := fun y₁ y₂ => by
            rw [map_add, mul_add]
          map_smul' := fun r y => by
            change ca x * cb (r • y) = r • (ca x * cb y)
            rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
            ring }
      map_add' := fun x₁ x₂ => by
        ext y
        change ca (x₁ + x₂) * cb y = ca x₁ * cb y + ca x₂ * cb y
        rw [map_add, add_mul]
      map_smul' := fun r x => by
        ext y
        change ca (r • x) * cb y = r • (ca x * cb y)
        rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
        ring }
  let fwd : ZMod a ⊗[ℤ] ZMod b →+ ZMod g :=
    (TensorProduct.lift toFun_lin).toAddMonoidHom
  let bwd_hom : { f : ℤ →+ ZMod a ⊗[ℤ] ZMod b // f g = 0 } :=
    ⟨{ toFun := fun z : ℤ => z • ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b))
       map_zero' := zero_zsmul _
       map_add' := fun z₁ z₂ => add_zsmul _ z₁ z₂ },
     by
       have h1 : (a : ℤ) • ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b)) = 0 := by
         have hs : (a : ℤ) • ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b)) =
             ((a : ℤ) • (1 : ZMod a)) ⊗ₜ[ℤ] (1 : ZMod b) := rfl
         rw [hs]
         have : (a : ℤ) • (1 : ZMod a) = 0 := by simp [zsmul_eq_mul]
         rw [this, TensorProduct.zero_tmul]
       have h2 : (b : ℤ) • ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b)) = 0 := by
         have hs : (b : ℤ) • ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b)) =
             (1 : ZMod a) ⊗ₜ[ℤ] ((b : ℤ) • (1 : ZMod b)) := (TensorProduct.tmul_smul _ _ _).symm
         rw [hs]
         have : (b : ℤ) • (1 : ZMod b) = 0 := by simp [zsmul_eq_mul]
         rw [this, TensorProduct.tmul_zero]
       change (g : ℤ) • ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b)) = 0
       rw [show (g : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b from Nat.gcd_eq_gcd_ab a b]
       rw [add_zsmul, mul_comm (a : ℤ), mul_zsmul, h1, zsmul_zero,
           mul_comm (b : ℤ), mul_zsmul, h2, zsmul_zero, add_zero] ⟩
  let bwd : ZMod g →+ ZMod a ⊗[ℤ] ZMod b :=
    ZMod.lift g bwd_hom
  have hfb : fwd.comp bwd = AddMonoidHom.id (ZMod g) := by
    apply AddMonoidHom.ext
    intro w
    obtain ⟨z, rfl⟩ := zmod_intCast_surj g w
    change fwd (bwd (z : ZMod g)) = (z : ZMod g)
    have hbwd : bwd (z : ZMod g) = z • ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b)) := by
      change ZMod.lift g bwd_hom (z : ZMod g) = bwd_hom.1 z
      exact ZMod.lift_coe g bwd_hom z
    rw [hbwd, map_zsmul]
    have h1 : fwd ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b)) = (1 : ZMod g) := by
      change ca 1 * cb 1 = 1
      simp [map_one]
    rw [h1, zsmul_eq_mul, mul_one]
  have hbf : bwd.comp fwd = AddMonoidHom.id (ZMod a ⊗[ℤ] ZMod b) := by
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro x y
    change bwd (fwd (x ⊗ₜ[ℤ] y)) = x ⊗ₜ[ℤ] y
    obtain ⟨zx, rfl⟩ := zmod_intCast_surj a x
    obtain ⟨zy, rfl⟩ := zmod_intCast_surj b y
    have hf : fwd ((zx : ZMod a) ⊗ₜ[ℤ] (zy : ZMod b)) = ((zx * zy : ℤ) : ZMod g) := by
      change ca (zx : ZMod a) * cb (zy : ZMod b) = ((zx * zy : ℤ) : ZMod g)
      rw [map_intCast, map_intCast, Int.cast_mul]
    rw [hf]
    have hbwd : bwd ((zx * zy : ℤ) : ZMod g) =
        (zx * zy) • ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b)) := by
      change ZMod.lift g bwd_hom ((zx * zy : ℤ) : ZMod g) = bwd_hom.1 (zx * zy)
      exact ZMod.lift_coe g bwd_hom (zx * zy)
    rw [hbwd, mul_zsmul]
    have hsm : zx • (zy • ((1 : ZMod a) ⊗ₜ[ℤ] (1 : ZMod b))) =
        (zx • (1 : ZMod a)) ⊗ₜ[ℤ] (zy • (1 : ZMod b)) := by
      rw [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    rw [hsm]
    simp [zsmul_eq_mul]
  refine ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun t => congrFun (congrArg DFunLike.coe hbf) t
    right_inv := fun z => congrFun (congrArg DFunLike.coe hfb) z
    map_add' := fwd.map_add }⟩

private lemma card_mulByEnd_ker (a b : ℕ) (hb : 0 < b) :
    Nat.card (mulByEnd a b).ker = Nat.gcd a b := by
  haveI : NeZero b := ⟨Nat.ne_of_gt hb⟩
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
  haveI : NeZero g := ⟨Nat.ne_of_gt hg_pos⟩
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right a b
  let q := b / g
  have hbq : b = q * g := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hg_dvd_b).symm
  have ha_div : g ∣ a := Nat.gcd_dvd_left a b
  let a' := a / g
  have ha' : a = g * a' := (Nat.mul_div_cancel' ha_div).symm
  have hcop : Nat.Coprime a' q := by
    have h1 := Nat.gcd_div ha_div hg_dvd_b
    rw [Nat.div_self hg_pos] at h1
    exact h1
  let e : ZMod g ≃+ (mulByEnd a b).ker :=
    { toFun := fun z =>
        ⟨((q * z.val : ℕ) : ZMod b), by
          change (a : ZMod b) * ((q * z.val : ℕ) : ZMod b) = 0
          rw [Nat.cast_mul, ← mul_assoc]
          have hba : a * q = b * a' := by
            calc a * q = (g * a') * q := by rw [ha']
            _ = (q * g) * a' := by ring
            _ = b * a' := by rw [hbq]
          have hzero : (a : ZMod b) * (q : ZMod b) = 0 := by
            rw [← Nat.cast_mul]
            exact (ZMod.natCast_eq_zero_iff (a * q) b).mpr ⟨a', hba⟩
          rw [hzero, zero_mul]⟩
      invFun := fun x =>
        (((x.1.val / q : ℕ) : ZMod g))
      left_inv := fun z => by
        have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hb hg_dvd_b) hg_pos
        have hlt : q * z.val < b := by
          rw [hbq]
          exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) hq_pos
        have hval : ((q * z.val : ℕ) : ZMod b).val = q * z.val :=
          ZMod.val_natCast_of_lt hlt
        change (((((q * z.val : ℕ) : ZMod b).val / q : ℕ) : ZMod g)) = z
        rw [hval, Nat.mul_div_cancel_left z.val hq_pos]
        simp
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have h0 : (a : ZMod b) * x = 0 := hx
        have hax : b ∣ a * x.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa using h0
        have hqx : q ∣ x.val := by
          have h1 : q * g ∣ g * (a' * x.val) := by
            rwa [← hbq, ← mul_assoc, ← ha']
          have h2 : q ∣ a' * x.val := (Nat.mul_dvd_mul_iff_left hg_pos).mp (by rwa [mul_comm q g] at h1)
          exact hcop.symm.dvd_of_dvd_mul_left h2
        have heq : q * (x.val / q) = x.val := Nat.mul_div_cancel' hqx
        change ((q * ((x.val / q : ℕ) : ZMod g).val : ℕ) : ZMod b) = x
        have hmod : (x.val / q : ℕ) % g = x.val / q := by
          have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hb hg_dvd_b) hg_pos
          have hlt_g : x.val / q < g := by
            apply Nat.div_lt_of_lt_mul
            rw [← hbq]
            exact ZMod.val_lt x
          exact Nat.mod_eq_of_lt hlt_g
        rw [ZMod.val_natCast, hmod, heq]
        simp
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext
        have : ((q * (z₁ + z₂).val : ℕ) : ZMod b) =
               ((q * z₁.val : ℕ) : ZMod b) + ((q * z₂.val : ℕ) : ZMod b) := by
          rw [← Nat.cast_add, ← mul_add]
          have hmod : (z₁ + z₂).val ≡ z₁.val + z₂.val [MOD g] := by
            have : ((z₁ + z₂).val : ZMod g) = ((z₁.val + z₂.val : ℕ) : ZMod g) := by simp
            exact (ZMod.natCast_eq_natCast_iff _ _ g).mp this
          have hmul_mod : q * (z₁ + z₂).val ≡ q * (z₁.val + z₂.val) [MOD b] := by
            rw [hbq]
            exact hmod.mul_left' q
          exact (ZMod.natCast_eq_natCast_iff _ _ b).mpr hmul_mod
        exact this }
  calc Nat.card (mulByEnd a b).ker
      = Nat.card (ZMod g) := Nat.card_congr e.symm.toEquiv
    _ = g := Nat.card_zmod g

theorem OMA.solution : type_of% @OMA.S_mo_401757.main := by
  refine ⟨zmod_tensor_equiv, card_mulByEnd_ker, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e⟩ := zmod_tensor_equiv 2 2
    rw [Nat.card_congr e.toEquiv]; norm_num
  · obtain ⟨e⟩ := zmod_tensor_equiv 2 24
    rw [Nat.card_congr e.toEquiv]; norm_num
  · obtain ⟨e⟩ := zmod_tensor_equiv 24 24
    rw [Nat.card_congr e.toEquiv]; norm_num
  · rw [card_mulByEnd_ker 2 2 (by norm_num)]; norm_num
  · rw [card_mulByEnd_ker 2 24 (by norm_num)]; norm_num
  · obtain ⟨e⟩ := zmod_tensor_equiv 2 2
    rw [Nat.card_congr e.toEquiv]; norm_num
