import OMAStatements.S_mo_498573
import Mathlib

namespace OMA_Helpers

theorem enough (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity (Multiplicative (ZMod n)) n where
  prim := ⟨Multiplicative.ofAdd 1, by
    have h := IsPrimitiveRoot.orderOf (Multiplicative.ofAdd (1 : ZMod n))
    rwa [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h⟩
  cyc := by
    haveI : IsCyclic (Multiplicative (ZMod n))ˣ :=
      isCyclic_of_surjective (toUnits (G := Multiplicative (ZMod n))) toUnits.surjective
    infer_instance

theorem enough' (Q : Type) [AddCommGroup Q] (n : ℕ) [NeZero n] (h : ∀ x : Q, n • x = 0) :
    HasEnoughRootsOfUnity (Multiplicative (ZMod n)) (Monoid.exponent (Multiplicative Q)) := by
  haveI := enough n
  exact HasEnoughRootsOfUnity.of_dvd _
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun g => h g.toAdd)

theorem sep (Q : Type) [AddCommGroup Q] [Finite Q] (n : ℕ) [NeZero n]
    (h : ∀ x : Q, n • x = 0) (a : Q) (ha : a ≠ 0) : ∃ φ : Q →+ ZMod n, φ a ≠ 0 := by
  haveI := enough' Q n h
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative Q)
    (Multiplicative (ZMod n)) (a := Multiplicative.ofAdd a) ha
  refine ⟨AddMonoidHom.toMultiplicative.symm (toUnits.symm.toMonoidHom.comp φ), fun h0 => hφ ?_⟩
  exact (MulEquiv.map_eq_one_iff toUnits.symm).mp h0

theorem card_dual (Q : Type) [AddCommGroup Q] [Finite Q] (n : ℕ) [NeZero n]
    (h : ∀ x : Q, n • x = 0) : Nat.card (Q →+ ZMod n) = Nat.card Q := by
  haveI := enough' Q n h
  have h1 := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative Q)
    (Multiplicative (ZMod n))
  have h2 : Nat.card (Multiplicative Q) = Nat.card Q := rfl
  rw [← h2, ← h1]
  exact Nat.card_congr (AddMonoidHom.toMultiplicative.trans
    (MulEquiv.monoidHomCongrRight (toUnits (G := Multiplicative (ZMod n)))).toEquiv)

theorem modN_tors (G : Type) [AddCommGroup G] (n : ℕ) (x : OMA.S_mo_498573.ModN G n) :
    n • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H g => exact (QuotientAddGroup.eq_zero_iff (n • g)).mpr ⟨g, rfl⟩

theorem hom_tors (H : Type) [AddCommGroup H] (n : ℕ) (x : H →+ ZMod n) : n • x = 0 := by
  ext a
  simp

theorem lift_ex (G : Type) [AddCommGroup G] (n : ℕ) (χ : G →+ ZMod n) :
    ∃ φ : OMA.S_mo_498573.ModN G n →+ ZMod n, φ.comp (QuotientAddGroup.mk' _) = χ := by
  refine ⟨QuotientAddGroup.lift _ χ ?_, ?_⟩
  · rintro g ⟨x, rfl⟩
    change χ (n • x) = 0
    simp
  · ext g
    rfl

theorem eval_bij (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n] :
    Function.Bijective (OMA.S_mo_498573.evalModN G n) := by
  haveI : Finite (G →+ ZMod n) := DFunLike.finite _
  haveI : Finite ((G →+ ZMod n) →+ ZMod n) := DFunLike.finite _
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    obtain ⟨φ, hφ⟩ := sep _ n (modN_tors G n) a hne
    apply hφ
    induction a using QuotientAddGroup.induction_on with
    | H g => exact DFunLike.congr_fun ha (φ.comp (QuotientAddGroup.mk' _))
  · rw [card_dual _ n (hom_tors G n), ← card_dual _ n (modN_tors G n)]
    refine Nat.card_congr (Equiv.ofBijective
      (fun φ : OMA.S_mo_498573.ModN G n →+ ZMod n => φ.comp (QuotientAddGroup.mk' _))
      ⟨?_, lift_ex G n⟩)
    intro φ ψ h
    exact QuotientAddGroup.addMonoidHom_ext _ h

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_498573.main := by
  refine ⟨?_, fun G _ _ n _ => OMA_Helpers.eval_bij G n, ?_⟩
  · intro A E B _ _ _ n q d h1 h2 h3
    have hinj : Function.Injective (QuotientAddGroup.lift (nsmulAddMonoidHom n : A →+ A).range q
        (fun a ha => (h1 a).mpr ha)) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      induction a using QuotientAddGroup.induction_on with
      | H g => exact (QuotientAddGroup.eq_zero_iff g).mpr ((h1 g).mp ha)
    refine ⟨_, hinj, ?_, fun b hb => (h3 b).mp hb, fun hB => ⟨hinj, fun e => ?_⟩⟩
    · ext e
      constructor
      · rintro ⟨a, rfl⟩
        induction a using QuotientAddGroup.induction_on with
        | H g => exact (h2 _).mpr ⟨g, rfl⟩
      · intro he
        obtain ⟨a, ha⟩ := (h2 e).mp he
        exact ⟨QuotientAddGroup.mk a, ha⟩
    · obtain ⟨a, ha⟩ := (h2 e).mp (hB _ ((h3 (d e)).mpr ⟨e, rfl⟩))
      exact ⟨QuotientAddGroup.mk a, ha⟩
  · intro A G _ _ _ n _ r
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    exact Function.Bijective.of_comp_iff' (OMA_Helpers.eval_bij G n) _
