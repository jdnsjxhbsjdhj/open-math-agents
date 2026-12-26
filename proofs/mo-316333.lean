import OMAStatements.S_mo_316333
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_316333 TensorProduct

variable {k g M Q N : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [LieRing Q] [LieAlgebra k Q]
    [AddCommGroup N] [Module k N] [LieRingModule Q N] [LieModule k Q N]

/-- differential on 1-cochains -/
def d0 (F : g →ₗ[k] M) : g ⊗[k] g →ₗ[k] M :=
  TensorProduct.lift (LinearMap.mk₂ k (fun x y => ⁅x, F y⁆ - ⁅y, F x⁆ - F ⁅x, y⁆)
    (by intro a b c; simp only [add_lie, map_add, lie_add]; abel)
    (by intro c a b; simp only [smul_lie, map_smul, lie_smul, smul_sub])
    (by intro a b c; simp only [add_lie, map_add, lie_add]; abel)
    (by intro c a b; simp only [smul_lie, map_smul, lie_smul, smul_sub]))

theorem d0_tmul (F : g →ₗ[k] M) (x y : g) :
    d0 F (x ⊗ₜ[k] y) = ⁅x, F y⁆ - ⁅y, F x⁆ - F ⁅x, y⁆ := by
  simp [d0]

theorem d0_mem (F : g →ₗ[k] M) : d0 F ∈ Z2 k g M := by
  refine ⟨fun x => by simp [d0_tmul], fun x y z => ?_⟩
  have h1 : F ⁅⁅x, y⁆, z⁆ = F ⁅x, ⁅y, z⁆⁆ - F ⁅y, ⁅x, z⁆⁆ := by rw [lie_lie, map_sub]
  have h2 : F ⁅⁅x, z⁆, y⁆ = - F ⁅y, ⁅x, z⁆⁆ := by rw [← lie_skew, map_neg]
  have h3 : F ⁅⁅y, z⁆, x⁆ = - F ⁅x, ⁅y, z⁆⁆ := by rw [← lie_skew, map_neg]
  simp only [d0_tmul, lie_sub, h1, h2, h3, lie_lie x y (F z), lie_lie x z (F y),
    lie_lie y z (F x)]
  abel

theorem mk_mem_inv (u : LieIdeal k g) (f : Z1 k u M)
    (h : ∀ x : g, ∃ m : M, ∀ y : u,
      ⁅x, f.val y⁆ - f.val ⟨⁅x, y.val⁆, u.lie_mem y.prop⟩ = ⁅y.val, m⁆) :
    (Submodule.Quotient.mk f : H1 k u M) ∈ h1InvSub k g M u := by
  intro f' hf' x
  obtain ⟨m₀, hm₀⟩ := (Submodule.Quotient.eq _).mp hf'
  obtain ⟨m, hm⟩ := h x
  have e : ∀ y : u, f'.val y = f.val y + ⁅y.val, m₀⁆ := fun y =>
    eq_add_of_sub_eq' (hm₀ y)
  refine ⟨m + ⁅x, m₀⁆, fun y => ?_⟩
  change _ = ⁅y.val, m + ⁅x, m₀⁆⁆
  rw [e, e, lie_add, lie_add, ← hm y, leibniz_lie x y.val m₀]
  abel

/-- cochains whose differential vanishes on the ideal -/
def P (M : Type) [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (u : LieIdeal k g) : Submodule k (g →ₗ[k] M) where
  carrier := {F | ∀ x : g, ∀ y ∈ u, ⁅x, F y⁆ - F ⁅x, y⁆ = ⁅y, F x⁆}
  add_mem' := fun {a b} ha hb x y hy => by
    simp only [LinearMap.add_apply, lie_add, ← ha x y hy, ← hb x y hy]; abel
  zero_mem' := fun x y _ => by simp
  smul_mem' := fun c a ha x y hy => by
    simp only [LinearMap.smul_apply, lie_smul, ← ha x y hy, smul_sub]

/-- restriction to the ideal -/
def rP (u : LieIdeal k g) : P M u →ₗ[k] h1InvSub k g M u where
  toFun F := ⟨Submodule.Quotient.mk ⟨F.val.comp u.toSubmodule.subtype, fun x y => by
      have := F.2 x.val y.val y.2
      change F.val ⁅x.val, y.val⁆ = ⁅x.val, F.val y.val⁆ - ⁅y.val, F.val x.val⁆
      rw [← this]; abel⟩,
    mk_mem_inv u _ fun x => ⟨F.val x, fun y => F.2 x y.val y.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rP_surj (u : LieIdeal k g) : Function.Surjective (rP (M := M) u) := by
  rintro ⟨c, hc⟩
  induction c using Submodule.Quotient.induction_on with
  | H f =>
  have h := hc f rfl
  let W : Submodule k (g × M) :=
    { carrier := {w | ∀ y : u, ⁅w.1, f.val y⁆ - f.val ⟨⁅w.1, y.val⁆, u.lie_mem y.prop⟩
        = ⁅y.val, w.2⁆}
      add_mem' := fun {a b} ha hb y => by
        have e : (⟨⁅(a + b).1, y.val⁆, u.lie_mem y.prop⟩ : u) =
          ⟨⁅a.1, y.val⁆, u.lie_mem y.prop⟩ + ⟨⁅b.1, y.val⁆, u.lie_mem y.prop⟩ :=
          Subtype.ext (add_lie _ _ _)
        rw [e, map_add, Prod.fst_add, Prod.snd_add, add_lie, lie_add, ← ha y, ← hb y]
        abel
      zero_mem' := fun y => by
        have e : (⟨⁅(0 : g × M).1, y.val⁆, u.lie_mem y.prop⟩ : u) = 0 :=
          Subtype.ext (zero_lie _)
        rw [e]; simp
      smul_mem' := fun c a ha y => by
        have e : (⟨⁅(c • a).1, y.val⁆, u.lie_mem y.prop⟩ : u) =
          c • ⟨⁅a.1, y.val⁆, u.lie_mem y.prop⟩ :=
          Subtype.ext (smul_lie _ _ _)
        rw [e, map_smul, Prod.smul_fst, Prod.smul_snd, smul_lie, lie_smul, ← ha y, smul_sub] }
  have hs : Function.Surjective ((LinearMap.fst k g M).comp W.subtype) := fun x => by
    obtain ⟨m, hm⟩ := h x
    exact ⟨⟨(x, m), hm⟩, rfl⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hs)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective u.toSubmodule.subtype
    (Submodule.ker_subtype _)
  have hs' : ∀ x, (s x).val.1 = x := fun x => LinearMap.congr_fun hs x
  have hr' : ∀ x : u, r x.val = x := fun x => LinearMap.congr_fun hr x
  let j : g →ₗ[k] g := LinearMap.id - u.toSubmodule.subtype.comp r
  let F : g →ₗ[k] M := ((LinearMap.snd k g M).comp (W.subtype.comp s)).comp j + f.val.comp r
  have hFu : ∀ y : u, F y.val = f.val y := fun y => by
    have : j y.val = 0 := by
      change y.val - (r y.val).val = 0
      rw [hr', sub_self]
    change (s (j y.val)).val.2 + f.val (r y.val) = _
    rw [this, hr', map_zero]; simp
  have hF : ∀ x, (x, F x) ∈ W := fun x => by
    have h1 : ((r x).val, f.val (r x)) ∈ W := fun y => by
      have := f.2 (r x) y
      change f.val ⟨⁅(r x).val, y.val⁆, _⟩ = ⁅(r x).val, f.val y⁆ - ⁅y.val, f.val (r x)⁆ at this
      change ⁅(r x).val, f.val y⁆ - f.val ⟨⁅(r x).val, y.val⁆, _⟩ = ⁅y.val, f.val (r x)⁆
      rw [this]; abel
    have h2 := W.add_mem (s (j x)).2 h1
    convert h2 using 1
    refine Prod.ext ?_ rfl
    change x = (s (j x)).val.1 + (r x).val
    rw [hs']
    change x = x - (r x).val + (r x).val
    abel
  refine ⟨⟨F, fun x y hy => ?_⟩, ?_⟩
  · have := hF x ⟨y, hy⟩
    rw [← hFu, ← hFu] at this
    exact this
  · apply Subtype.ext
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    exact LinearMap.ext hFu

theorem five (u : LieIdeal k g) (p : g →ₗ[k] Q) (hp : Function.Surjective p)
    (hpl : ∀ x y, p ⁅x, y⁆ = ⁅p x, p y⁆) (hker : ∀ x, p x = 0 ↔ x ∈ u)
    (i : N →ₗ[k] M) (hi : Function.Injective i)
    (hr : ∀ m, (∀ x ∈ u, ⁅x, m⁆ = 0) ↔ ∃ n, i n = m)
    (hact : ∀ x n, i ⁅p x, n⁆ = ⁅x, i n⁆) :
    ∃ (inf1 : H1 k Q N →ₗ[k] H1 k g M) (inf2 : H2 k Q N →ₗ[k] H2 k g M)
      (tg : h1InvSub k g M u →ₗ[k] H2 k Q N), Function.Injective inf1 ∧
      (∀ c : H1 k g M, res1 u c ∈ h1InvSub k g M u) ∧
      (∀ c : H1 k g M, res1 u c = 0 ↔ c ∈ LinearMap.range inf1) ∧
      (∀ (c : h1InvSub k g M u), tg c = 0 ↔ ∃ c' : H1 k g M, res1 u c' = c.val) ∧
      (∀ c : H2 k Q N, inf2 c = 0 ↔ c ∈ LinearMap.range tg) ∧
      (Subsingleton (H1 k u M) → Function.Bijective inf1 ∧ Function.Injective inf2) := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.mpr hp)
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  have hσ' : ∀ x, p (σ x) = x := fun x => LinearMap.congr_fun hσ x
  have hρ' : ∀ x, ρ (i x) = x := fun x => LinearMap.congr_fun hρ x
  have hiρ : ∀ m, (∀ x ∈ u, ⁅x, m⁆ = 0) → i (ρ m) = m := fun m hm => by
    obtain ⟨n, rfl⟩ := (hr m).mp hm
    rw [hρ']
  have hσp : ∀ x, σ (p x) - x ∈ u := fun x => by
    rw [← hker, map_sub, hσ', sub_self]
  -- descent of 1-cochains
  have desc : ∀ F : g →ₗ[k] M, (∀ y ∈ u, F y = 0) → (∀ x, ∀ y ∈ u, ⁅y, F x⁆ = 0) →
      ∃ f : Q →ₗ[k] N, ∀ x, i (f (p x)) = F x := fun F h1 h2 => by
    refine ⟨ρ.comp (F.comp σ), fun x => ?_⟩
    change i (ρ (F (σ (p x)))) = F x
    rw [hiρ _ (h2 _)]
    have := h1 _ (hσp x)
    rwa [map_sub, sub_eq_zero] at this
  -- inflation on cocycles
  let I1 : Z1 k Q N →ₗ[k] Z1 k g M :=
    { toFun := fun f => ⟨i.comp (f.val.comp p), fun x y => by
        change i (f.val (p ⁅x, y⁆)) = ⁅x, i (f.val (p y))⁆ - ⁅y, i (f.val (p x))⁆
        rw [hpl, f.2, map_sub, hact, hact]⟩
      map_add' := fun a b => Subtype.ext (LinearMap.ext fun x => map_add i _ _)
      map_smul' := fun a b => Subtype.ext (LinearMap.ext fun x => map_smul i _ _) }
  let I2 : Z2 k Q N →ₗ[k] Z2 k g M :=
    { toFun := fun f => ⟨i.comp (f.val.comp (TensorProduct.map p p)), by
        refine ⟨fun x => ?_, fun x y z => ?_⟩
        · change i (f.val (p x ⊗ₜ p x)) = 0
          rw [f.2.1, map_zero]
        · have := congrArg i (f.2.2 (p x) (p y) (p z))
          simp only [map_add, map_sub, hact, ← hpl, map_zero] at this
          exact this⟩
      map_add' := fun a b => Subtype.ext (LinearMap.ext fun x => map_add i _ _)
      map_smul' := fun a b => Subtype.ext (LinearMap.ext fun x => map_smul i _ _) }
  have I1a : ∀ f x, (I1 f).val x = i (f.val (p x)) := fun _ _ => rfl
  have I2a : ∀ f x y, (I2 f).val (x ⊗ₜ y) = i (f.val (p x ⊗ₜ p y)) := fun _ _ _ => rfl
  let inf1 : H1 k Q N →ₗ[k] H1 k g M := (B1 k Q N).mapQ (B1 k g M) I1 (by
    rintro f ⟨n, hn⟩
    exact ⟨i n, fun x => by rw [I1a, hn, hact]⟩)
  let inf2 : H2 k Q N →ₗ[k] H2 k g M := (B2 k Q N).mapQ (B2 k g M) I2 (by
    rintro f ⟨n, hn⟩
    exact ⟨i.comp (n.comp p), fun x y => by
      rw [I2a, hn, map_sub, map_sub, hact, hact, ← hpl]; rfl⟩)
  -- the 2-cochain attached to F in P
  let T0 : (g →ₗ[k] M) →ₗ[k] (Q ⊗[k] Q →ₗ[k] N) :=
    { toFun := fun F => ρ.comp ((d0 F).comp (TensorProduct.map σ σ))
      map_add' := fun F G => TensorProduct.ext' fun x y => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, d0_tmul,
          lie_add, map_add, map_sub]
        abel
      map_smul' := fun c F => TensorProduct.ext' fun x y => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul, d0_tmul,
          lie_smul, map_smul, map_sub, smul_sub, RingHom.id_apply] }
  have key : ∀ F ∈ P M u, ∀ x y, i (T0 F (p x ⊗ₜ p y)) = d0 F (x ⊗ₜ y) := by
    intro F hF x y
    have r0 : ∀ x, ∀ y ∈ u, d0 F (x ⊗ₜ y) = 0 := fun x y hy => by
      rw [d0_tmul, ← hF x y hy]; abel
    have l0 : ∀ x, ∀ y ∈ u, d0 F (y ⊗ₜ x) = 0 := fun x y hy => by
      rw [d0_tmul, ← hF x y hy, ← lie_skew x y, map_neg]; abel
    change i (ρ (d0 F (σ (p x) ⊗ₜ σ (p y)))) = _
    rw [hiρ]
    · have e1 := l0 (σ (p y)) _ (hσp x)
      have e2 := r0 x _ (hσp y)
      rw [TensorProduct.sub_tmul, map_sub, sub_eq_zero] at e1
      rw [TensorProduct.tmul_sub, map_sub, sub_eq_zero] at e2
      rw [e1, e2]
    · intro z hz
      have := (d0_mem F).2 z (σ (p x)) (σ (p y))
      rw [l0 _ _ hz, l0 _ _ hz, r0 _ _ hz, l0 _ _ (lie_mem_left k g u _ _ hz),
        l0 _ _ (lie_mem_left k g u _ _ hz)] at this
      simpa using this
  let T : P M u →ₗ[k] Z2 k Q N := (T0.comp (P M u).subtype).codRestrict _ (fun F => by
    change T0 F.val ∈ _
    refine ⟨fun a => ?_, fun a b c => ?_⟩
    · obtain ⟨x, rfl⟩ := hp a
      apply hi
      rw [key _ F.2, (d0_mem F.val).1, map_zero]
    · obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      obtain ⟨z, rfl⟩ := hp c
      apply hi
      simp only [map_add, map_sub, hact, ← hpl, map_zero, key _ F.2]
      exact (d0_mem F.val).2 x y z)
  have Ta : ∀ F : P M u, ∀ x y, i ((T F).val (p x ⊗ₜ p y)) =
      ⁅x, F.val y⁆ - ⁅y, F.val x⁆ - F.val ⁅x, y⁆ := fun F x y => by
    rw [← d0_tmul]; exact key _ F.2 x y
  -- T F is a coboundary iff F differs from a cocycle by an inflated cochain
  have Tb : ∀ F : P M u, T F ∈ B2 k Q N ↔ ∃ h : Q →ₗ[k] N, ∀ x y,
      ⁅x, F.val y⁆ - ⁅y, F.val x⁆ - F.val ⁅x, y⁆ =
      ⁅x, i (h (p y))⁆ - ⁅y, i (h (p x))⁆ - i (h (p ⁅x, y⁆)) := fun F => by
    refine exists_congr fun h => ⟨fun H x y => ?_, fun H a b => ?_⟩
    · rw [← Ta, H, map_sub, map_sub, hact, hact, hpl]
    · obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      apply hi
      rw [Ta, H, map_sub, map_sub, hact, hact, hpl]
  let t : P M u →ₗ[k] H2 k Q N := (B2 k Q N).mkQ.comp T
  have t0 : ∀ F, t F = 0 ↔ T F ∈ B2 k Q N := fun F => Submodule.Quotient.mk_eq_zero _
  have r0 : ∀ F : P M u, rP u F = 0 ↔ ∃ m : M, ∀ y ∈ u, F.val y = ⁅y, m⁆ := fun F => by
    rw [← Subtype.coe_inj]
    refine (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun m => ?_)
    exact ⟨fun H y hy => H ⟨y, hy⟩, fun H y => H y.val y.2⟩
  have kerle : ∀ F, rP (M := M) u F = 0 → t F = 0 := fun F hF => by
    obtain ⟨m, hm⟩ := (r0 F).mp hF
    rw [t0, Tb]
    let E : g →ₗ[k] M := (LieModule.toEnd k g M : g →ₗ[k] Module.End k M).flip m
    have hE : ∀ x, E x = ⁅x, m⁆ := fun x => rfl
    obtain ⟨h, hh⟩ := desc (F.val - E) (fun y hy => by
      rw [LinearMap.sub_apply, hm y hy, hE, sub_self]) (fun x y hy => by
      rw [LinearMap.sub_apply, lie_sub, ← F.2 x y hy, hm y hy, hm _ (u.lie_mem hy), hE,
        leibniz_lie x y m]
      abel)
    refine ⟨h, fun x y => ?_⟩
    simp only [hh, LinearMap.sub_apply, hE, lie_sub, lie_lie]
    abel
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (rP (M := M) u)
    (LinearMap.range_eq_top.mpr (rP_surj u))
  have hs' : ∀ c, rP u (s c) = c := fun c => LinearMap.congr_fun hs c
  let tg : h1InvSub k g M u →ₗ[k] H2 k Q N := t.comp s
  have htg : ∀ F, tg (rP u F) = t F := fun F => by
    have := kerle (s (rP u F) - F) (by rw [map_sub, hs', sub_self])
    rwa [map_sub, sub_eq_zero] at this
  have cocP : ∀ f : Z1 k g M, f.val ∈ P M u := fun f x y _ => by
    rw [f.2 x y]; abel
  have resP : ∀ f : Z1 k g M, res1 u (Submodule.Quotient.mk f) = (rP u ⟨f.val, cocP f⟩).val :=
    fun f => rfl
  have ex3 : ∀ c : H1 k g M, res1 u c = 0 ↔ c ∈ LinearMap.range inf1 := by
    intro c
    induction c using Submodule.Quotient.induction_on with
    | H F =>
    constructor
    · intro h
      rw [resP] at h
      obtain ⟨m, hm⟩ := (r0 _).mp (Subtype.ext h)
      let E : g →ₗ[k] M := (LieModule.toEnd k g M : g →ₗ[k] Module.End k M).flip m
      have hE : ∀ x, E x = ⁅x, m⁆ := fun x => rfl
      have hm' : ∀ y ∈ u, F.val y = ⁅y, m⁆ := hm
      obtain ⟨h, hh⟩ := desc (F.val - E) (fun y hy => by
        rw [LinearMap.sub_apply, hm' y hy, hE, sub_self]) (fun x y hy => by
        rw [LinearMap.sub_apply, lie_sub, ← cocP F x y hy, hm' y hy, hm' _ (u.lie_mem hy), hE,
          leibniz_lie x y m]
        abel)
      refine ⟨Submodule.Quotient.mk ⟨h, fun a b => ?_⟩, ?_⟩
      · obtain ⟨x, rfl⟩ := hp a
        obtain ⟨y, rfl⟩ := hp b
        apply hi
        rw [← hpl, map_sub, hact, hact, hh, hh, hh]
        simp only [LinearMap.sub_apply, hE, lie_sub, lie_lie, F.2 x y]
        abel
      · refine (Submodule.Quotient.eq _).mpr ⟨-m, fun x => ?_⟩
        change i (h (p x)) - F.val x = _
        rw [hh, LinearMap.sub_apply, hE, lie_neg]; abel
    · rintro ⟨c, hc⟩
      rw [← hc]
      induction c using Submodule.Quotient.induction_on with
      | H f =>
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, fun y => ?_⟩
      change i (f.val (p y.val)) = _
      rw [(hker _).mpr y.2, map_zero, map_zero, lie_zero]
  have inj1 : Function.Injective inf1 := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    induction c using Submodule.Quotient.induction_on with
    | H f =>
    obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
    have hm' : ∀ x, i (f.val (p x)) = ⁅x, m⁆ := hm
    obtain ⟨n, rfl⟩ := (hr m).mp fun x hx => by
      rw [← hm', (hker _).mpr hx, map_zero, map_zero]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨n, fun a => ?_⟩
    obtain ⟨x, rfl⟩ := hp a
    apply hi
    rw [hm', hact]
  have ex5 : ∀ c : H2 k Q N, inf2 c = 0 ↔ c ∈ LinearMap.range tg := by
    intro c
    constructor
    · intro hc
      induction c using Submodule.Quotient.induction_on with
      | H f =>
      obtain ⟨F, hF⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
      have hF' : ∀ x y, i (f.val (p x ⊗ₜ p y)) = ⁅x, F y⁆ - ⁅y, F x⁆ - F ⁅x, y⁆ := hF
      have hFP : F ∈ P M u := fun x y hy => by
        have := hF' x y
        rw [(hker _).mpr hy, TensorProduct.tmul_zero, map_zero, map_zero] at this
        rw [← sub_eq_zero, this]; abel
      refine ⟨rP u ⟨F, hFP⟩, ?_⟩
      rw [htg]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      apply Subtype.ext
      refine TensorProduct.ext' fun a b => ?_
      obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      apply hi
      rw [Ta, hF']
    · rintro ⟨c, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(s c).val, fun x y => ?_⟩
      exact Ta (s c) x y
  refine ⟨inf1, inf2, tg, inj1, ?_, ex3, ?_, ex5, ?_⟩
  · intro c
    induction c using Submodule.Quotient.induction_on with
    | H F => rw [resP]; exact (rP u _).2
  · intro c
    constructor
    · intro hc
      obtain ⟨h, hh⟩ := (Tb _).mp ((t0 _).mp hc)
      refine ⟨Submodule.Quotient.mk ⟨(s c).val - i.comp (h.comp p), fun x y => ?_⟩, ?_⟩
      · have := hh x y
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, lie_sub]
        rw [sub_eq_iff_eq_add] at this
        rw [sub_sub_sub_comm, this]; abel
      · rw [resP]
        conv_rhs => rw [← hs' c]
        congr 1
        rw [← sub_eq_zero, ← map_sub, r0]
        refine ⟨0, fun y hy => ?_⟩
        change (s c).val y - i (h (p y)) - (s c).val y = _
        rw [(hker _).mpr hy]; simp
    · rintro ⟨c', hc'⟩
      induction c' using Submodule.Quotient.induction_on with
      | H F =>
      rw [resP] at hc'
      rw [← Subtype.ext hc', htg, t0, Tb]
      refine ⟨0, fun x y => ?_⟩
      change ⁅x, F.val y⁆ - ⁅y, F.val x⁆ - F.val ⁅x, y⁆ = _
      rw [F.2 x y]; simp
  · intro hsub
    refine ⟨⟨inj1, fun c => (ex3 c).mp (Subsingleton.elim _ _)⟩, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨d, rfl⟩ := (ex5 c).mp hc
    have : d = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [this, map_zero]

theorem part2 (A : Type) [Ring A] (I : TwoSidedIdeal A) (M N : Type) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (hN : ∀ a ∈ I, ∀ n : N, a • n = 0) (IM : Submodule A M)
    (hIM : IM = Submodule.span A {x : M | ∃ a ∈ I, ∃ m₀ : M, x = a • m₀}) :
    Nonempty (((M ⧸ IM) →ₗ[A] N) ≃+ (M →ₗ[A] N)) ∧
    (∀ (E : Type) [AddCommGroup E] [Module A E] (ι : N →ₗ[A] E) (π : E →ₗ[A] M ⧸ IM),
      Function.Injective ι → Function.Surjective π → LinearMap.range ι = LinearMap.ker π →
      ∃ φ : I → (M ⧸ IM) →+ N, (∀ (a : I) (e : E), ι (φ a (π e)) = a.val • e) ∧
      (∀ (r : A) (a : I) (m : M ⧸ IM),
        φ ⟨r * a.val, I.mul_mem_left r a.val a.prop⟩ m = r • φ a m) ∧
      ((∀ a ∈ I, ∀ e : E, a • e = 0) ↔ ∀ a : I, φ a = 0)) := by
  constructor
  · refine ⟨{ toFun := fun f => f.comp IM.mkQ
              invFun := fun f => IM.liftQ f ?_
              left_inv := fun f => ?_
              right_inv := fun f => ?_
              map_add' := fun f g => rfl }⟩
    · rw [hIM, Submodule.span_le]
      rintro x ⟨a, ha, m, rfl⟩
      change f (a • m) = 0
      rw [map_smul, hN a ha]
    · apply Submodule.linearMap_qext; exact Submodule.liftQ_mkQ _ _ _
    · exact Submodule.liftQ_mkQ _ _ _
  · intro E _ _ ι π hι hπ hex
    have h0 : ∀ a ∈ I, ∀ m : M ⧸ IM, a • m = 0 := fun a ha m => by
      induction m using Submodule.Quotient.induction_on with
      | H m =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hIM]
      exact Submodule.subset_span ⟨a, ha, m, rfl⟩
    have h1 : ∀ (a : I) (m : M ⧸ IM), ∃ n : N, ∀ e, π e = m → ι n = a.val • e := fun a m => by
      obtain ⟨e, rfl⟩ := hπ m
      have : a.val • e ∈ LinearMap.range ι := by
        rw [hex, LinearMap.mem_ker, map_smul, h0 _ a.2]
      obtain ⟨n, hn⟩ := this
      refine ⟨n, fun e' he' => ?_⟩
      have : e' - e ∈ LinearMap.range ι := by
        rw [hex, LinearMap.mem_ker, map_sub, he', sub_self]
      obtain ⟨n', hn'⟩ := this
      have h2 : a.val • (e' - e) = 0 := by
        rw [← hn', ← map_smul, hN _ a.2, map_zero]
      rw [smul_sub, sub_eq_zero] at h2
      rw [hn, h2]
    choose ψ hψ using h1
    have hψ' : ∀ a e, ι (ψ a (π e)) = a.val • e := fun a e => hψ a _ e rfl
    let φ : I → (M ⧸ IM) →+ N := fun a => AddMonoidHom.mk' (ψ a) fun x y => by
      obtain ⟨x, rfl⟩ := hπ x
      obtain ⟨y, rfl⟩ := hπ y
      apply hι
      rw [← map_add, hψ', map_add, hψ', hψ', smul_add]
    have hφ : ∀ (a : I) (e : E), ι (φ a (π e)) = a.val • e := hψ'
    refine ⟨φ, hφ, fun r a m => ?_, fun h a => ?_, fun h a ha e => ?_⟩
    · obtain ⟨e, rfl⟩ := hπ m
      apply hι
      rw [hφ, map_smul, hφ, mul_smul]
    · ext m
      obtain ⟨e, rfl⟩ := hπ m
      apply hι
      rw [hφ, h _ a.2]; simp
    · rw [← hφ ⟨a, ha⟩ e, h]; simp

theorem part3 (μ : Fin 3 → ℤ) (h1 : μ 0 < μ 1) (h2 : μ 1 < μ 2)
    (s1 s2 : Equiv.Perm (Fin 3)) (hs1 : s1 = Equiv.swap 0 1) (hs2 : s2 = Equiv.swap 1 2)
    (S : Finset (Equiv.Perm (Fin 3))) (hS : S = {1, s2, s2 * s1}) :
    (∀ y ∈ S, μ (y⁻¹ 0) < μ (y⁻¹ 1) ∧ μ ((s1 * y)⁻¹ 1) < μ ((s1 * y)⁻¹ 0)) ∧
    (∀ y ∈ S, ∀ w ∈ S, (fun i => μ (y⁻¹ i)) ≠ (fun i => μ ((s1 * w)⁻¹ i))) ∧
    (∀ w : Equiv.Perm (Fin 3), w ∈ S ∨ s1 * w ∈ S) := by
  subst hs1 hs2 hS
  have h3 := h1.trans h2
  have key : ∀ y ∈ ({1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} :
      Finset (Equiv.Perm (Fin 3))), μ (y⁻¹ 0) < μ (y⁻¹ 1) := by
    have hc : ∀ y ∈ ({1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} :
      Finset (Equiv.Perm (Fin 3))), (y⁻¹ 0 = 0 ∧ y⁻¹ 1 = 1) ∨ (y⁻¹ 0 = 0 ∧ y⁻¹ 1 = 2) ∨
        (y⁻¹ 0 = 1 ∧ y⁻¹ 1 = 2) := by decide
    intro y hy
    rcases hc y hy with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> assumption
  have e0 : ∀ y : Equiv.Perm (Fin 3),
      ((Equiv.swap 0 1 * y : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3)) 0 = y⁻¹ 1 := by decide
  have e1 : ∀ y : Equiv.Perm (Fin 3),
      ((Equiv.swap 0 1 * y : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3)) 1 = y⁻¹ 0 := by decide
  refine ⟨fun y hy => ⟨key y hy, ?_⟩, fun y hy w hw h => ?_, by decide⟩
  · rw [e0, e1]; exact key y hy
  · have a : μ (y⁻¹ 0) = μ (w⁻¹ 1) := (congrFun h 0).trans (congrArg μ (e0 w))
    have b : μ (y⁻¹ 1) = μ (w⁻¹ 0) := (congrFun h 1).trans (congrArg μ (e1 w))
    have := key y hy
    have := key w hw
    omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_316333.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k g M _ _ _ _ _ _ _ u
    letI : LieRingModule (g ⧸ u) (OMA.S_mo_316333.invU k g M u) :=
      OMA.S_mo_316333.invULieRingModule u
    letI : LieModule k (g ⧸ u) (OMA.S_mo_316333.invU k g M u) :=
      OMA.S_mo_316333.invULieModule u
    exact OMA_Helpers.five u (LieSubmodule.Quotient.mk' u : g →ₗ[k] g ⧸ u)
      (LieSubmodule.Quotient.surjective_mk' u) (fun _ _ => rfl)
      (fun x => LieSubmodule.Quotient.mk_eq_zero u)
      (OMA.S_mo_316333.invU k g M u).subtype Subtype.val_injective
      (fun m => ⟨fun h => ⟨⟨m, fun x => h x.val x.2⟩, rfl⟩,
        fun ⟨n, hn⟩ x hx => hn ▸ n.2 ⟨x, hx⟩⟩)
      (fun _ _ => rfl)
  · intro A _ I M N _ _ _ _ hN
    exact OMA_Helpers.part2 A I M N hN _ rfl
  · intro μ h1 h2
    exact OMA_Helpers.part3 μ h1 h2 _ _ rfl rfl _ rfl
