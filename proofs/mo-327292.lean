import OMAStatements.S_mo_327292
import Mathlib

open OMA.S_mo_327292

theorem OMA.solution : type_of% @OMA.S_mo_327292.main := by
  refine ⟨?_, ?_⟩
  · intro k _ A₁ A₀ B₁ B₀ _ _ _ _ _ _ _ _ dA dB
    dsimp only
    set dT := (LinearMap.rTensor B₀ dA).coprod (LinearMap.lTensor A₀ dB)
    set dT2 := (LinearMap.lTensor A₁ dB).prod (-(LinearMap.rTensor B₁ dA))
    have hcomp : dT.comp dT2 = 0 := by
      apply TensorProduct.ext'
      intro a₁ b₁
      change dA a₁ ⊗ₜ[k] dB b₁ + (-(dA a₁ ⊗ₜ[k] dB b₁)) = 0
      exact add_neg_cancel _
    -- H^0 Künneth: (A₀ / im dA) ⊗ (B₀ / im dB) ≃ (A₀ ⊗ B₀) / im dT
    have hH0 : Nonempty (TensorProduct k (A₀ ⧸ LinearMap.range dA) (B₀ ⧸ LinearMap.range dB) ≃ₗ[k]
        (TensorProduct k A₀ B₀ ⧸ LinearMap.range dT)) := by
      let qT := Submodule.mkQ (LinearMap.range dT)
      let bil : A₀ →ₗ[k] B₀ →ₗ[k] (TensorProduct k A₀ B₀ ⧸ LinearMap.range dT) :=
        { toFun := fun a =>
            { toFun := fun b => qT (a ⊗ₜ[k] b)
              map_add' := fun b1 b2 => by rw [TensorProduct.tmul_add, map_add]
              map_smul' := fun c b => by rw [TensorProduct.tmul_smul, map_smul]; rfl }
          map_add' := fun a1 a2 => LinearMap.ext fun b => by
            dsimp; rw [TensorProduct.add_tmul, map_add]
          map_smul' := fun c a => LinearMap.ext fun b => by
            dsimp; rw [← TensorProduct.smul_tmul', map_smul] }
      have hbilA : ∀ a ∈ LinearMap.range dA, ∀ b : B₀, bil a b = 0 := by
        rintro _ ⟨a₁, rfl⟩ b
        change qT (dA a₁ ⊗ₜ[k] b) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨(a₁ ⊗ₜ[k] b, 0), by simp [dT]⟩
      have hbilB : ∀ a : A₀, ∀ b ∈ LinearMap.range dB, bil a b = 0 := by
        rintro a _ ⟨b₁, rfl⟩
        change qT (a ⊗ₜ[k] dB b₁) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨(0, a ⊗ₜ[k] b₁), by simp [dT]⟩
      let bilQ : (A₀ ⧸ LinearMap.range dA) →ₗ[k] (B₀ ⧸ LinearMap.range dB) →ₗ[k]
          (TensorProduct k A₀ B₀ ⧸ LinearMap.range dT) :=
        Submodule.liftQ (LinearMap.range dA)
          { toFun := fun a => Submodule.liftQ (LinearMap.range dB) (bil a) (hbilB a)
            map_add' := fun a1 a2 => LinearMap.ext fun qb => by
              obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ qb
              exact LinearMap.congr_fun (bil.map_add a1 a2) b
            map_smul' := fun c a => LinearMap.ext fun qb => by
              obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ qb
              exact LinearMap.congr_fun (bil.map_smul c a) b }
          (fun a ha => LinearMap.ext fun qb => by
            obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ qb
            exact hbilA a ha b)
      let fwd : TensorProduct k (A₀ ⧸ LinearMap.range dA) (B₀ ⧸ LinearMap.range dB) →ₗ[k]
          (TensorProduct k A₀ B₀ ⧸ LinearMap.range dT) := TensorProduct.lift bilQ
      let inv0 : TensorProduct k A₀ B₀ →ₗ[k]
          TensorProduct k (A₀ ⧸ LinearMap.range dA) (B₀ ⧸ LinearMap.range dB) :=
        TensorProduct.map (Submodule.mkQ (LinearMap.range dA)) (Submodule.mkQ (LinearMap.range dB))
      have hker : LinearMap.range dT ≤ LinearMap.ker inv0 := by
        rintro _ ⟨⟨x, y⟩, rfl⟩
        rw [LinearMap.mem_ker]
        have hx : inv0 (LinearMap.rTensor B₀ dA x) = 0 := by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul a₁ b₀ =>
            change Submodule.mkQ (LinearMap.range dA) (dA a₁) ⊗ₜ[k]
              Submodule.mkQ (LinearMap.range dB) b₀ = 0
            rw [Submodule.mkQ_apply,
              (Submodule.Quotient.mk_eq_zero (LinearMap.range dA)).mpr ⟨a₁, rfl⟩,
              TensorProduct.zero_tmul]
          | add u v hu hv => simp [map_add, hu, hv]
        have hy : inv0 (LinearMap.lTensor A₀ dB y) = 0 := by
          induction y using TensorProduct.induction_on with
          | zero => simp
          | tmul a₀ b₁ =>
            change Submodule.mkQ (LinearMap.range dA) a₀ ⊗ₜ[k]
              Submodule.mkQ (LinearMap.range dB) (dB b₁) = 0
            rw [show Submodule.mkQ (LinearMap.range dB) (dB b₁) = 0 from
                (Submodule.Quotient.mk_eq_zero (LinearMap.range dB)).mpr ⟨b₁, rfl⟩,
              TensorProduct.tmul_zero]
          | add u v hu hv => simp [map_add, hu, hv]
        change inv0 (LinearMap.rTensor B₀ dA x + LinearMap.lTensor A₀ dB y) = 0
        rw [map_add, hx, hy, add_zero]
      let bwd : (TensorProduct k A₀ B₀ ⧸ LinearMap.range dT) →ₗ[k]
          TensorProduct k (A₀ ⧸ LinearMap.range dA) (B₀ ⧸ LinearMap.range dB) :=
        Submodule.liftQ (LinearMap.range dT) inv0 hker
      refine ⟨LinearEquiv.ofLinearMap fwd bwd ?_ ?_⟩
      · apply LinearMap.ext; intro q
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change fwd (inv0 z) = qT z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => rfl
        | add u v hu hv => simp [map_add, hu, hv]
      · apply TensorProduct.ext'
        intro qa qb
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ qa
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ qb
        rfl
    -- H^1 Künneth: ker dA ⊗ ker dB ≃ ker dT2 (using vector-space splitting over field k!)
    have hH1 : Nonempty (TensorProduct k (LinearMap.ker dA) (LinearMap.ker dB) ≃ₗ[k]
        LinearMap.ker dT2) := by
      obtain ⟨rA, hrA⟩ := (LinearMap.ker dA).exists_isCompl
      obtain ⟨rB, hrB⟩ := (LinearMap.ker dB).exists_isCompl
      have hdA_inj : Function.Injective (dA.comp rA.subtype) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply] at hx
        have hmem : x.1 ∈ LinearMap.ker dA ⊓ rA := ⟨hx, x.2⟩
        rw [hrA.inf_eq_bot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      have hdB_inj : Function.Injective (dB.comp rB.subtype) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro y hy
        rw [LinearMap.mem_ker, LinearMap.comp_apply] at hy
        have hmem : y.1 ∈ LinearMap.ker dB ⊓ rB := ⟨hy, y.2⟩
        rw [hrB.inf_eq_bot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      -- Linear retractions pA : A₁ → ker dA and pB : B₁ → ker dB, and left inverses sA, sB on range
      let eA : A₁ ≃ₗ[k] (LinearMap.ker dA × rA) :=
        Submodule.prodEquivOfIsCompl (LinearMap.ker dA) rA hrA |>.symm
      let eB : B₁ ≃ₗ[k] (LinearMap.ker dB × rB) :=
        Submodule.prodEquivOfIsCompl (LinearMap.ker dB) rB hrB |>.symm
      let pA : A₁ →ₗ[k] LinearMap.ker dA := (LinearMap.fst k _ _).comp eA.toLinearMap
      let pB : B₁ →ₗ[k] LinearMap.ker dB := (LinearMap.fst k _ _).comp eB.toLinearMap
      let qA : A₁ →ₗ[k] rA := (LinearMap.snd k _ _).comp eA.toLinearMap
      let qB : B₁ →ₗ[k] rB := (LinearMap.snd k _ _).comp eB.toLinearMap
      have hdecompA : ∀ a : A₁, a = (pA a).1 + (qA a).1 := by
        intro a; simpa [pA, qA, eA] using (eA.symm_apply_apply a).symm
      have hdecompB : ∀ b : B₁, b = (pB b).1 + (qB b).1 := by
        intro b; simpa [pB, qB, eB] using (eB.symm_apply_apply b).symm
      -- Retractions sA : A₀ →ₗ[k] rA with sA ∘ (dA ∘ rA.subtype) = id (and sB similarly)
      obtain ⟨sA, hsA⟩ := (dA.comp rA.subtype).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr hdA_inj)
      obtain ⟨sB, hsB⟩ := (dB.comp rB.subtype).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr hdB_inj)
      have hsA_dA : ∀ a : A₁, sA (dA a) = qA a := by
        intro a
        conv_lhs => rw [hdecompA a]
        rw [map_add, (pA a).2, zero_add]
        exact LinearMap.congr_fun hsA (qA a)
      have hsB_dB : ∀ b : B₁, sB (dB b) = qB b := by
        intro b
        conv_lhs => rw [hdecompB b]
        rw [map_add, (pB b).2, zero_add]
        exact LinearMap.congr_fun hsB (qB b)
      let fwd0 : TensorProduct k (LinearMap.ker dA) (LinearMap.ker dB) →ₗ[k]
          TensorProduct k A₁ B₁ :=
        TensorProduct.map (LinearMap.ker dA).subtype (LinearMap.ker dB).subtype
      have hmem : ∀ z, fwd0 z ∈ LinearMap.ker dT2 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          rw [LinearMap.mem_ker]
          change (a.1 ⊗ₜ[k] dB b.1, -(dA a.1 ⊗ₜ[k] b.1)) = 0
          rw [a.2, b.2]; simp
        | add u v hu hv =>
          rw [LinearMap.mem_ker] at hu hv ⊢; simp [map_add, hu, hv]
      let fwd : TensorProduct k (LinearMap.ker dA) (LinearMap.ker dB) →ₗ[k] LinearMap.ker dT2 :=
        fwd0.codRestrict (LinearMap.ker dT2) hmem
      let bwd0 : TensorProduct k A₁ B₁ →ₗ[k] TensorProduct k (LinearMap.ker dA) (LinearMap.ker dB) :=
        TensorProduct.map pA pB
      let bwd : LinearMap.ker dT2 →ₗ[k] TensorProduct k (LinearMap.ker dA) (LinearMap.ker dB) :=
        bwd0.comp (LinearMap.ker dT2).subtype
      refine ⟨LinearEquiv.ofLinearMap fwd bwd ?_ ?_⟩
      · apply LinearMap.ext; rintro ⟨z, hz⟩
        apply Subtype.ext
        -- Show z = fwd0 (bwd0 z) when (lTensor A₁ dB) z = 0 and (rTensor B₁ dA) z = 0!
        rw [LinearMap.mem_ker] at hz
        have hB0 : LinearMap.lTensor A₁ dB z = 0 := congrArg Prod.fst hz
        have hA0 : LinearMap.rTensor B₁ dA z = 0 := neg_eq_zero.mp (congrArg Prod.snd hz)
        have hqA0 : TensorProduct.map qA LinearMap.id z = 0 := by
          have := congrArg (TensorProduct.map sA LinearMap.id) hA0
          rw [map_zero] at this
          have hcomp_eq : (TensorProduct.map sA LinearMap.id).comp (LinearMap.rTensor B₁ dA) =
              TensorProduct.map qA LinearMap.id := by
            apply TensorProduct.ext'; intro a b
            change sA (dA a) ⊗ₜ[k] b = qA a ⊗ₜ[k] b
            rw [hsA_dA]
          simpa [← LinearMap.comp_apply, hcomp_eq] using this
        have hqB0 : TensorProduct.map LinearMap.id qB z = 0 := by
          have := congrArg (TensorProduct.map LinearMap.id sB) hB0
          rw [map_zero] at this
          have hcomp_eq : (TensorProduct.map LinearMap.id sB).comp (LinearMap.lTensor A₁ dB) =
              TensorProduct.map LinearMap.id qB := by
            apply TensorProduct.ext'; intro a b
            change a ⊗ₜ[k] sB (dB b) = a ⊗ₜ[k] qB b
            rw [hsB_dB]
          simpa [← LinearMap.comp_apply, hcomp_eq] using this
        -- Now z = (pA ⊗ id) z + (qA ⊗ id) z = (pA ⊗ id) z = (pA ⊗ pB) z + (pA ⊗ qB) z = (pA ⊗ pB) z!
        have hstep1 : z = TensorProduct.map ((LinearMap.ker dA).subtype.comp pA) LinearMap.id z := by
          have hid : LinearMap.id (R := k) (M := TensorProduct k A₁ B₁) =
              TensorProduct.map ((LinearMap.ker dA).subtype.comp pA) LinearMap.id +
                (TensorProduct.map rA.subtype LinearMap.id).comp (TensorProduct.map qA LinearMap.id) := by
            apply TensorProduct.ext'; intro a b
            change a ⊗ₜ[k] b = (pA a).1 ⊗ₜ[k] b + (qA a).1 ⊗ₜ[k] b
            rw [← TensorProduct.add_tmul, ← hdecompA]
          have := LinearMap.congr_fun hid z
          simpa [hqA0] using this
        have hstep2 : TensorProduct.map ((LinearMap.ker dA).subtype.comp pA) LinearMap.id z =
            fwd0 (bwd0 z) := by
          have hid : TensorProduct.map ((LinearMap.ker dA).subtype.comp pA) LinearMap.id =
              fwd0.comp bwd0 +
                (TensorProduct.map ((LinearMap.ker dA).subtype.comp pA) rB.subtype).comp
                  (TensorProduct.map LinearMap.id qB) := by
            apply TensorProduct.ext'; intro a b
            change (pA a).1 ⊗ₜ[k] b = (pA a).1 ⊗ₜ[k] (pB b).1 + (pA a).1 ⊗ₜ[k] (qB b).1
            rw [← TensorProduct.tmul_add, ← hdecompB]
          have := LinearMap.congr_fun hid z
          simpa [hqB0] using this
        exact (hstep1.trans hstep2).symm
      · apply TensorProduct.ext'; intro a b
        have hpA_fix : pA a.1 = a := by
          have h1 : eA a.1 = (a, 0) := by
            apply eA.symm.injective
            rw [eA.symm_apply_apply]
            change a.1 = a.1 + 0; simp
          exact congrArg Prod.fst h1
        have hpB_fix : pB b.1 = b := by
          have h1 : eB b.1 = (b, 0) := by
            apply eB.symm.injective
            rw [eB.symm_apply_apply]
            change b.1 = b.1 + 0; simp
          exact congrArg Prod.fst h1
        change pA a.1 ⊗ₜ[k] pB b.1 = a ⊗ₜ[k] b
        rw [hpA_fix, hpB_fix]
    exact ⟨hcomp, hH0, hH1⟩
  · have hcomp : kD1.comp kD2 = 0 := by
      apply LinearMap.ext; intro n
      change 2 * (2 * n) + 2 * (-2 * n) = 0; ring
    have hle : LinearMap.range kD2 ≤ LinearMap.ker kD1 := by
      rintro _ ⟨n, rfl⟩
      rw [LinearMap.mem_ker]; change 2 * (2 * n) + 2 * (-2 * n) = 0; ring
    let d2R : ℤ →ₗ[ℤ] LinearMap.ker kD1 :=
      kD2.codRestrict (LinearMap.ker kD1) (fun n => by
        rw [LinearMap.mem_ker]; change 2 * (2 * n) + 2 * (-2 * n) = 0; ring)
    let toZ2 : LinearMap.ker kD1 →ₗ[ℤ] ZMod 2 :=
      { toFun := fun p => (p.1.1 : ZMod 2)
        map_add' := fun p q => by
          change ((p.1.1 + q.1.1 : ℤ) : ZMod 2) = (p.1.1 : ZMod 2) + (q.1.1 : ZMod 2)
          push_cast; rfl
        map_smul' := fun c p => by simp }
    have hker_eq : ∀ p : LinearMap.ker kD1, p ∈ LinearMap.range d2R ↔ toZ2 p = 0 := by
      intro p
      have hp_eq : p.1.1 + p.1.2 = 0 := by
        have h : 2 * p.1.1 + 2 * p.1.2 = 0 := p.2; omega
      constructor
      · rintro ⟨n, hn⟩
        have h1 : p.1.1 = 2 * n := (congrArg (fun x => x.1.1) hn).symm
        change (p.1.1 : ZMod 2) = 0
        rw [h1]; push_cast
        have h20 : (2 : ZMod 2) = 0 := by decide
        simp [h20]
      · intro h0
        change (p.1.1 : ZMod 2) = 0 at h0
        have hdvd : (2 : ℤ) ∣ p.1.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd p.1.1 2).mp h0
        obtain ⟨n, hn⟩ := hdvd
        refine ⟨n, Subtype.ext (Prod.ext hn.symm ?_)⟩
        change -2 * n = p.1.2; omega
    let φ : (LinearMap.ker kD1 ⧸ LinearMap.range d2R) →ₗ[ℤ] ZMod 2 :=
      Submodule.liftQ (LinearMap.range d2R) toZ2 (fun p hp => (hker_eq p).mp hp)
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply (Submodule.Quotient.eq _).mpr
        apply (hker_eq (a - b)).mpr
        have : toZ2 a = toZ2 b := hxy
        rw [map_sub, this, sub_self]
      · intro c
        let g : LinearMap.ker kD1 := ⟨((c.val : ℤ), -(c.val : ℤ)), by
          rw [LinearMap.mem_ker]; change 2 * (c.val : ℤ) + 2 * -(c.val : ℤ) = 0; ring⟩
        refine ⟨Submodule.Quotient.mk g, ?_⟩
        change ((c.val : ℤ) : ZMod 2) = c
        simp
    let e : (LinearMap.ker kD1 ⧸ LinearMap.range d2R) ≃ₗ[ℤ] ZMod 2 :=
      LinearEquiv.ofBijective φ hbij
    have hnot_sub : ¬ Subsingleton (LinearMap.ker kD1 ⧸ LinearMap.range d2R) := by
      intro hs
      have : (0 : ZMod 2) = 1 := by
        rw [← e.apply_symm_apply 0, ← e.apply_symm_apply 1, Subsingleton.elim (e.symm 0) (e.symm 1)]
      exact zero_ne_one this
    exact ⟨hcomp, hle, ⟨e⟩, hnot_sub, fun a b hab => by
      have h : (2 : ℤ) * a = 2 * b := hab; omega⟩
