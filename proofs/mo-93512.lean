import OMAStatements.S_mo_93512
import Mathlib

open OMA.S_mo_93512

theorem OMA.solution : type_of% @OMA.S_mo_93512.main := by
  have hpart1 : ∀ (M : Type) [AddCommGroup M] (B : M →+ M →+ ℤ), (∀ x y, B x y = B y x) →
      (IsoForm (osum (fun x y => B x y) hyp) (osum (fun x y => B x y) pm) ↔ ∃ v, Odd (B v v)) := by
    intro M _ B hsym
    constructor
    · rintro ⟨e, he⟩
      let u := e.symm (0, (1, 0))
      have h1 : B u.1 u.1 + (u.2.1 * u.2.2 + u.2.2 * u.2.1) = 1 := by
        have := he u u
        simp only [u, AddEquiv.apply_symm_apply, osum, pm, hyp, map_zero,
          AddMonoidHom.zero_apply] at this
        linarith
      exact ⟨u.1, ⟨-(u.2.1 * u.2.2), by linarith⟩⟩
    · rintro ⟨v, k, hvv⟩
      let eFun : M × (ℤ × ℤ) → M × (ℤ × ℤ) := fun ⟨x, a, b⟩ =>
        (x + b • v, (a - b * k - B x v, a - b * (k + 1) - B x v))
      let eInv : M × (ℤ × ℤ) → M × (ℤ × ℤ) := fun ⟨x, p, q⟩ =>
        let b := p - q
        let x0 := x - b • v
        (x0, (p + b * k + B x0 v, b))
      let e : (M × (ℤ × ℤ)) ≃+ (M × (ℤ × ℤ)) :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun ⟨x, a, b⟩ => by
            dsimp only [eFun, eInv]
            have hb : a - b * k - B x v - (a - b * (k + 1) - B x v) = b := by ring
            have hx : x + b • v - (a - b * k - B x v - (a - b * (k + 1) - B x v)) • v = x := by
              rw [hb, add_sub_cancel_right]
            refine Prod.ext hx (Prod.ext ?_ hb)
            rw [hb, add_sub_cancel_right]; ring
          right_inv := fun ⟨x, p, q⟩ => by
            dsimp only [eFun, eInv]
            refine Prod.ext (sub_add_cancel _ _) (Prod.ext ?_ ?_)
            · ring
            · ring
          map_add' := fun ⟨x, a, b⟩ ⟨y, c, d⟩ => by
            dsimp only [eFun, Prod.mk_add_mk]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rw [add_smul]; abel
            · rw [map_add, AddMonoidHom.add_apply]; ring
            · rw [map_add, AddMonoidHom.add_apply]; ring }
      refine ⟨e, fun ⟨x, a, b⟩ ⟨y, c, d⟩ => ?_⟩
      change B (x + b • v) (y + d • v) +
          ((a - b * k - B x v) * (c - d * k - B y v) -
            (a - b * (k + 1) - B x v) * (c - d * (k + 1) - B y v)) =
        B x y + (a * d + b * c)
      have hB : B (x + b • v) (y + d • v) =
          B x y + d * B x v + b * B y v + b * d * (2 * k + 1) := by
        simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
          hsym v y, hvv, zsmul_eq_mul, Int.cast_id]
        ring
      rw [hB]; ring
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · let Bpos : ℤ →+ ℤ →+ ℤ :=
      { toFun := fun x =>
          { toFun := fun y => x * y
            map_zero' := mul_zero x
            map_add' := mul_add x }
        map_zero' := by ext y; simp
        map_add' := fun x₁ x₂ => by ext y; simp [add_mul] }
    exact (hpart1 ℤ Bpos (fun x y => mul_comm x y)).mpr ⟨1, ⟨0, by simp [Bpos]⟩⟩
  · rintro ⟨e, he⟩
    let u := e.symm (1, 0)
    have h1 : 2 * (u.1 * u.2) = 1 := by
      have := he u u
      simp only [u, AddEquiv.apply_symm_apply, pm, hyp] at this
      linarith
    omega
  · intro S _ a b c heq hne
    refine ⟨fun ι => ⟨fun e => ?_⟩, fun G _ f => ?_⟩
    · have h : e a + e c = e b + e c := by rw [← map_add, ← map_add, heq]
      exact hne (e.injective (add_right_cancel h))
    · have h : f a + f c = f b + f c := by rw [← map_add, ← map_add, heq]
      exact add_right_cancel h
