import OMAStatements.S_mo_137216
import Mathlib

open OMA.S_mo_137216

theorem OMA.solution : type_of% @OMA.S_mo_137216.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ A _ _ G _ ρ
    have hmem : ∀ (g : G) (x : A), x ∈ nilradical A ↔ ρ g x ∈ nilradical A := by
      intro g x
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        change (ρ g x) ^ n = 0
        have hn0 : x ^ n = 0 := hn
        rw [← map_pow, hn0, map_zero]
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        change x ^ n = 0
        have hn0 : (ρ g x) ^ n = 0 := hn
        rw [← map_pow] at hn0
        have h := congrArg (ρ g⁻¹) hn0
        rw [map_zero] at h
        have hinv : ρ g⁻¹ (ρ g (x ^ n)) = x ^ n := by
          change (ρ g⁻¹ * ρ g) (x ^ n) = x ^ n; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [hinv] at h; exact h
    have hred : IsReduced (A ⧸ nilradical A) := by
      refine ⟨fun x ⟨n, hn⟩ => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_pow] at hn
      have ha : a ^ n ∈ nilradical A := Ideal.Quotient.eq_zero_iff_mem.mp hn
      obtain ⟨m, hm⟩ := ha
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨n * m, by rwa [pow_mul]⟩
    let mkRed : G → ((A ⧸ nilradical A) →ₐ[R] (A ⧸ nilradical A)) := fun g =>
      Ideal.Quotient.liftₐ (nilradical A)
        ((Ideal.Quotient.mkₐ R (nilradical A)).comp (ρ g).toAlgHom)
        (fun a ha => by
          change Ideal.Quotient.mk (nilradical A) (ρ g a) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem g a).mp ha))
    let mkEquiv : G → ((A ⧸ nilradical A) ≃ₐ[R] (A ⧸ nilradical A)) := fun g =>
      AlgEquiv.ofAlgHom (mkRed g) (mkRed g⁻¹)
        (AlgHom.ext fun x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk (nilradical A) (ρ g (ρ g⁻¹ a)) = _
          have : ρ g (ρ g⁻¹ a) = a := by
            change (ρ g * ρ g⁻¹) a = a; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [this]; rfl)
        (AlgHom.ext fun x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk (nilradical A) (ρ g⁻¹ (ρ g a)) = _
          have : ρ g⁻¹ (ρ g a) = a := by
            change (ρ g⁻¹ * ρ g) a = a; rw [← map_mul, inv_mul_cancel, map_one]; rfl
          rw [this]; rfl)
    let ρred : G →* ((A ⧸ nilradical A) ≃ₐ[R] (A ⧸ nilradical A)) :=
      { toFun := mkEquiv
        map_one' := AlgEquiv.ext fun x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk (nilradical A) (ρ 1 a) = _
          simp
        map_mul' := fun g h => AlgEquiv.ext fun x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk (nilradical A) (ρ (g * h) a) =
            Ideal.Quotient.mk (nilradical A) (ρ g (ρ h a))
          rw [map_mul]; rfl }
    exact ⟨hmem, hred, ρred, fun g x => rfl⟩
  · intro R _ A _ _ G _ ρ
    have hmem : ∀ (g : G) (x : A), x ∈ integralClosure R A ↔ ρ g x ∈ integralClosure R A := by
      intro g x
      constructor
      · intro hx
        exact hx.map (ρ g).toAlgHom
      · intro hx
        have h := hx.map (ρ g⁻¹).toAlgHom
        have hinv : ρ g⁻¹ (ρ g x) = x := by
          change (ρ g⁻¹ * ρ g) x = x; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        change IsIntegral R x
        rw [← hinv]; exact h
    have hred : IsReduced A → IsReduced (integralClosure R A) := by
      intro hA
      refine ⟨fun ⟨x, hx⟩ ⟨n, hn⟩ => ?_⟩
      apply Subtype.ext
      have hval : x ^ n = 0 := congrArg Subtype.val hn
      exact hA.eq_zero x ⟨n, hval⟩
    let mkN : G → (integralClosure R A ≃ₐ[R] integralClosure R A) := fun g =>
      { toFun := fun x => ⟨ρ g x.val, (hmem g x.val).mp x.2⟩
        invFun := fun x => ⟨ρ g⁻¹ x.val, (hmem g⁻¹ x.val).mp x.2⟩
        left_inv := fun x => Subtype.ext (by
          change (ρ g⁻¹ * ρ g) x.val = x.val; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
        right_inv := fun x => Subtype.ext (by
          change (ρ g * ρ g⁻¹) x.val = x.val; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
        map_mul' := fun x y => Subtype.ext (map_mul (ρ g) x.val y.val)
        map_add' := fun x y => Subtype.ext (map_add (ρ g) x.val y.val)
        commutes' := fun r => Subtype.ext ((ρ g).commutes r) }
    let ρnorm : G →* (integralClosure R A ≃ₐ[R] integralClosure R A) :=
      { toFun := mkN
        map_one' := AlgEquiv.ext fun x => Subtype.ext (by simp [mkN])
        map_mul' := fun g h => AlgEquiv.ext fun x => Subtype.ext (by
          change ρ (g * h) x.val = ρ g (ρ h x.val); rw [map_mul]; rfl) }
    exact ⟨hmem, hred, ρnorm, fun g x => rfl⟩
  · intro R _ A B _ _ _ _ f x hx
    exact hx.map f
