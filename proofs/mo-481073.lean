import OMAStatements.S_mo_481073
import Mathlib

section
open OMA.S_mo_481073

theorem OMA.solution : type_of% @OMA.S_mo_481073.main := by
  have hb : (Hclass - 1) ^ 2 = 0 := by
    rw [Hclass, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_pow, Ideal.Quotient.mk_singleton_self]
  let f : K0S2 →+* DualNumber ℤ := Ideal.Quotient.lift _ (Polynomial.aeval (1 + DualNumber.eps)).toRingHom
    fun a h => by obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 h; simp
  let g := DualNumber.lift ⟨(Algebra.ofId ℤ K0S2, bottEl), (sq _).symm.trans hb, fun _ => Commute.all _ _⟩
  have hH : f Hclass = 1 + DualNumber.eps := by simp [f, Hclass]
  have hf : f bottEl = DualNumber.eps := by simp [bottEl, hH]
  let e := RingEquiv.ofRingHom f g (DualNumber.ringHom_ext (RingHom.ext_int _ _) (by simp [g, hf]))
    (Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [f, g, bottEl, Hclass])))
  have hi : Function.Injective f := e.injective
  have hr : rankHom = (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom.comp f :=
    Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [rankHom, f]))
  have h0 : rankHom bottEl = 0 := by simp [hr, hf]
  have hd : ∀ x, rankHom x = 0 → x = (f x).snd • bottEl := fun x h =>
    hi (TrivSqZeroExt.ext (by simpa [hr, hf] using h) (by simp [hf]))
  have hs : ∀ a b : ℤ, a • bottEl = b • bottEl → a = b := fun a b h => by
    simpa [hf] using congrArg (fun y => (f y).snd) h
  refine ⟨⟨e, hH, hf⟩, hb, fun n => ?_, by rw [bottEl]; linear_combination -hb,
    fun x => ⟨fun h => ⟨_, hd x h⟩, by rintro ⟨n, rfl⟩; simp [h0]⟩, fun _ => hs,
    fun M _ => ⟨(TensorProduct.rid ℤ M).symm ≪≫ₗ LinearEquiv.lTensor M (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton ℤ _ ⟨bottEl, h0⟩) (by exact ⟨fun a b h => hs a b (congrArg Subtype.val h),
        fun k => ⟨(f k).snd, Subtype.ext (hd k k.2).symm⟩⟩))⟩,
    ⟨{ toFun := (· * LaurentPolynomial.T 1), invFun := (· * LaurentPolynomial.T (-1)),
       left_inv := fun _ => by simp, right_inv := fun _ => by simp, map_add' := fun _ _ => add_mul _ _ _ },
      fun _ => rfl, fun _ => rfl⟩,
    fun M _ => ?_, ?_⟩
  · induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, bottEl]; linear_combination n • hb
  · let c : AddCon (M × M) := ⟨grothSetoid M, fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e + e', by
      simpa [add_assoc, add_comm, add_left_comm] using congrArg₂ (· + ·) h h'⟩⟩
    let : AddCommMonoid (Groth M) := c.addCommMonoid
    let : Neg (Groth M) := ⟨Quotient.map Prod.swap fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
    let : AddCommGroup (Groth M) :=
      { zsmul := zsmulRec, neg_add_cancel := Quotient.ind fun _ => Quotient.sound ⟨0, by simp [add_comm]⟩ }
    let ι : M →+ Groth M := c.mk'.comp (.inl _ _)
    exact ⟨inferInstance, ι, fun _ => rfl, fun G _ f => ⟨c.lift (f.coprod (-f)) fun _ _ ⟨e, h⟩ =>
      sub_eq_zero.1 (by rw [← sub_eq_zero.2 (congrArg f h)]; simp; abel),
      fun m => show f m + -f 0 = f m by simp,
      fun Φ hΦ => AddMonoidHom.ext (Quotient.ind fun p => show Φ _ = f p.1 + -f p.2 by
        rw [show Quotient.mk _ p = ι p.1 + -ι p.2 from Quotient.sound ⟨0, by simp [add_comm]⟩,
          map_add, map_neg, hΦ, hΦ])⟩,
      fun hc a b h => let ⟨e, he⟩ := Quotient.exact h; hc a b e (by simpa using he)⟩
  · let φ : Groth ℕ ≃ ℤ := ⟨Quotient.lift (fun p => (p.1 : ℤ) - p.2) fun _ _ ⟨e, h⟩ => by omega,
      fun z => ⟦(z.toNat, (-z).toNat)⟧, Quotient.ind fun _ => Quotient.sound ⟨0, by dsimp; omega⟩,
      Int.toNat_sub_toNat_neg⟩
    exact ⟨φ.addCommGroup, φ.addEquiv, fun _ => rfl⟩

end
