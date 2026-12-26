import OMAStatements.S_mo_371129

open Order Set Ordinal OMA.S_mo_371129

namespace OMA.P_mo_371129

theorem normal_iff {f : Ordinal.{0} → Ordinal.{0}} : IsNormalFun f ↔ IsNormal f := by
  simp only [IsNormalFun, Order.isNormal_iff, Ordinal.isSuccLimit_iff,
    isSuccPrelimit_iff_succ_lt, succ_eq_add_one, and_imp]

theorem enum_eq (P : Ordinal.{0} → Prop) : enumClub P = enumOrd {x | P x} := by
  funext a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [enumClub, WellFoundedLT.fix_eq, enumOrd]
    congr 1
    ext x
    change (P x ∧ ∀ b (hb : b < a), enumClub P b < x) ↔
      (P x ∧ ∀ b < a, enumOrd {z | P z} b < x)
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun b hb => ih b hb ▸ h b hb⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun b hb => (ih b hb).symm ▸ h b hb⟩

theorem enum_spec (P : Ordinal.{0} → Prop) (h : OMA.S_mo_371129.IsClub P) :
    IsNormalFun (enumClub P) ∧ (∀ a, P (enumClub P a)) ∧
      (∀ x, P x → ∃ a, enumClub P a = x) := by
  have hu : ¬ BddAbove {x | P x} := by
    rw [not_bddAbove_iff]
    intro a
    obtain ⟨x, hax, hx⟩ := h.1 (succ a)
    exact ⟨x, hx, (lt_succ a).trans_le hax⟩
  rw [enum_eq]
  refine ⟨normal_iff.mpr (isNormal_enumOrd ?_ hu), enumOrd_mem hu, ?_⟩
  · intro s hsub hs hb
    exact h.2 s hs (bddAbove_iff_small.mp hb) hsub
  · intro x hx
    exact enumOrd_surjective hu hx

theorem fixed_sSup {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormal f)
    {s : Set Ordinal.{0}} (hs : s.Nonempty) (hsmall : Small.{0} s)
    (h : ∀ x ∈ s, f x = x) : f (sSup s) = sSup s := by
  rw [hf.map_sSup hs bddAbove_of_small]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [h y hy]
  · intro hx
    exact ⟨x, hx, h x hx⟩

theorem common_club (a : Ordinal.{0}) (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (h : ∀ d < a, IsNormalFun (F d)) :
    OMA.S_mo_371129.IsClub (fun x => ∀ d < a, F d x = x) := by
  let G : Iio a → Ordinal.{0} → Ordinal.{0} := fun d => F d
  constructor
  · intro x
    exact ⟨nfpFamily G x, le_nfpFamily G x,
      fun d hd => nfpFamily_fp (f := G) (i := ⟨d, hd⟩) (normal_iff.mp (h d hd)) x⟩
  · intro s hs hsmall hx d hd
    exact fixed_sSup (normal_iff.mp (h d hd)) hs hsmall (fun x hxs => hx x hxs d hd)

theorem fixed_club {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormal f) :
    OMA.S_mo_371129.IsClub (fun x => f x = x) := by
  exact ⟨fun a => ⟨nfp f a, le_nfp f a, nfp_fp hf a⟩,
    fun _ hs hsmall h => fixed_sSup hf hs hsmall h⟩

theorem veblen_eq {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormal f) (a : Ordinal.{0}) :
    OMA.S_mo_371129.veblen f a = veblenWith f a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a
      rw [OMA.S_mo_371129.veblen, WellFoundedLT.fix_eq, if_pos rfl, veblenWith_zero]
    · rw [OMA.S_mo_371129.veblen, WellFoundedLT.fix_eq, if_neg ha]
      change enumClub (fun x => ∀ d < a, OMA.S_mo_371129.veblen f d x = x) = veblenWith f a
      rw [enum_eq, veblenWith_of_ne_zero f ha,
        derivFamily_eq_enumOrd (fun d : Iio a => isNormal_veblenWith hf d.val)]
      congr 1
      ext x
      rw [mem_iInter]
      change (∀ d < a, OMA.S_mo_371129.veblen f d x = x) ↔
        (∀ d : Iio a, veblenWith f d.val x = x)
      constructor
      · intro h d
        rw [← ih d.val d.property]
        exact h d.val d.property
      · intro h d hd
        rw [ih d hd]
        exact h ⟨d, hd⟩

theorem diag_normal {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormal f) (hp : 0 < f 0) :
    IsNormal (veblenDiag f) ∧ 0 < veblenDiag f 0 := by
  have he : veblenDiag f = (veblenWith f · 0) := by
    funext a
    exact congrFun (veblen_eq hf a) 0
  rw [he]
  exact ⟨isNormal_veblenWith_zero hf hp, veblenWith_pos hf hp⟩

end OMA.P_mo_371129

open OMA.P_mo_371129

theorem OMA.solution : type_of% @OMA.S_mo_371129.main := by
  refine ⟨enum_spec, common_club, ?_⟩
  intro f hf hp
  have H := normal_iff.mp hf
  have hd := diag_normal H hp
  refine ⟨?_, ?_, ⟨normal_iff.mpr hd.1, hd.2⟩, ?_, ?_⟩
  · intro a
    rw [veblen_eq H a]
    exact normal_iff.mpr (isNormal_veblenWith H a)
  · intro d a b h
    rw [veblen_eq H d, veblen_eq H a]
    exact veblenWith_veblenWith_of_lt H h b
  · exact enum_spec _ (fixed_club hd.1)
  · have hm : ∀ n, IsNormal (metaVeblen f n) ∧ 0 < metaVeblen f n 0 := by
      intro n
      induction n with
      | zero => exact ⟨H, hp⟩
      | succ n ih => exact diag_normal ih.1 ih.2
    intro n
    exact ⟨normal_iff.mpr (hm n).1, (hm n).2, (fixed_club (hm n).1).1⟩
