import OMAStatements.S_mo_418164
import Mathlib

open scoped TensorProduct
open OMA.S_mo_418164

namespace OMA418164

lemma part1 (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] (hr : ∃ r : B →ₗ[A] A, r 1 = 1) :
    Function.Injective (amitsur0 A B N) ∧
    LinearMap.ker (amitsur1 A B N) = LinearMap.range (amitsur0 A B N) := by
  obtain ⟨r, hr1⟩ := hr
  let ret0 : B ⊗[A] N →ₗ[A] N :=
    TensorProduct.lift {
      toFun := fun b => r b • LinearMap.id
      map_add' := fun b₁ b₂ => by ext n; simp [map_add, add_smul]
      map_smul' := fun a b => by ext n; simp [map_smul, mul_smul]
    }
  have hret0 : ∀ n : N, ret0 (amitsur0 A B N n) = n := fun n => by
    simp [ret0, amitsur0, hr1]
  have hinj : Function.Injective (amitsur0 A B N) :=
    Function.LeftInverse.injective hret0
  let mulR : B ⊗[A] B →ₗ[A] B :=
    TensorProduct.lift {
      toFun := fun b₁ =>
        { toFun := fun b₂ => r b₂ • b₁
          map_add' := fun x y => by simp [map_add, add_smul]
          map_smul' := fun a x => by simp [map_smul, mul_smul] }
      map_add' := fun x y => by ext b₂; simp [smul_add]
      map_smul' := fun a x => by ext b₂; dsimp; exact smul_comm _ _ _
    }
  let ret1 : (B ⊗[A] B) ⊗[A] N →ₗ[A] B ⊗[A] N := LinearMap.rTensor N mulR
  have hhom : ∀ x : B ⊗[A] N, ret1 (amitsur1 A B N x) = x - amitsur0 A B N (ret0 x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b n =>
      simp only [amitsur1, LinearMap.rTensor_tmul, LinearMap.sub_apply, incl1, incl2,
        AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, ret1, mulR, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, map_sub, hr1, one_smul, ret0,
        LinearMap.smul_apply, LinearMap.id_apply, amitsur0, TensorProduct.mk_apply,
        TensorProduct.sub_tmul]
      rw [TensorProduct.smul_tmul]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
  refine ⟨hinj, le_antisymm ?_ ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have := hhom x
    rw [hx, map_zero] at this
    exact ⟨ret0 x, (sub_eq_zero.mp this.symm).symm⟩
  · rintro _ ⟨n, rfl⟩
    rw [LinearMap.mem_ker]
    simp [amitsur1, amitsur0, incl1, incl2]

private lemma amitsur_lTensor_exact (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] :
    Function.Injective (LinearMap.lTensor B (amitsur0 A B N)) ∧
    LinearMap.ker (LinearMap.lTensor B (amitsur1 A B N)) ≤
      LinearMap.range (LinearMap.lTensor B (amitsur0 A B N)) := by
  let d0 := LinearMap.lTensor B (amitsur0 A B N)
  let d1 := LinearMap.lTensor B (amitsur1 A B N)
  let s0 : B ⊗[A] (B ⊗[A] N) →ₗ[A] B ⊗[A] N :=
    TensorProduct.lift {
      toFun := fun b₁ =>
        TensorProduct.lift {
          toFun := fun b₂ => TensorProduct.mk A B N (b₁ * b₂)
          map_add' := fun x y => by ext n; simp [mul_add]
          map_smul' := fun a x => by ext n; simp [TensorProduct.smul_tmul'] }
      map_add' := fun x y => by
        apply TensorProduct.ext'; intro b₂ n; simp [add_mul]
      map_smul' := fun a x => by
        apply TensorProduct.ext'; intro b₂ n; simp [TensorProduct.smul_tmul'] }
  have hs0 : ∀ x : B ⊗[A] N, s0 (d0 x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b n => simp [s0, d0, amitsur0]
    | add x y hx hy => simp [map_add, hx, hy]
  let s1_mid : B →ₗ[A] (B ⊗[A] B) →ₗ[A] (N →ₗ[A] B ⊗[A] (B ⊗[A] N)) :=
    { toFun := fun b₀ =>
        TensorProduct.lift {
          toFun := fun b₁ =>
            { toFun := fun b₂ =>
                (TensorProduct.mk A B (B ⊗[A] N) (b₀ * b₁)).comp (TensorProduct.mk A B N b₂)
              map_add' := fun x y => by ext n; simp [TensorProduct.tmul_add]
              map_smul' := fun a x => by
                ext n
                change (b₀ * b₁) ⊗ₜ[A] ((a • x) ⊗ₜ[A] n) = (a • (b₀ * b₁)) ⊗ₜ[A] (x ⊗ₜ[A] n)
                calc (b₀ * b₁) ⊗ₜ[A] ((a • x) ⊗ₜ[A] n)
                    = (b₀ * b₁) ⊗ₜ[A] (a • (x ⊗ₜ[A] n)) := by rw [← TensorProduct.smul_tmul']
                  _ = a • ((b₀ * b₁) ⊗ₜ[A] (x ⊗ₜ[A] n)) := TensorProduct.tmul_smul _ _ _
                  _ = (a • (b₀ * b₁)) ⊗ₜ[A] (x ⊗ₜ[A] n) := TensorProduct.smul_tmul' _ _ _ }
          map_add' := fun x y => by ext b₂ n; simp [mul_add]
          map_smul' := fun a x => by ext b₂ n; simp [TensorProduct.smul_tmul'] }
      map_add' := fun x y => by
        apply TensorProduct.ext'; intro b₁ b₂; ext n; simp [add_mul]
      map_smul' := fun a x => by
        apply TensorProduct.ext'; intro b₁ b₂; ext n; simp [TensorProduct.smul_tmul'] }
  let s1 : B ⊗[A] ((B ⊗[A] B) ⊗[A] N) →ₗ[A] B ⊗[A] (B ⊗[A] N) :=
    TensorProduct.lift {
      toFun := fun b₀ => TensorProduct.lift (s1_mid b₀)
      map_add' := fun x y => by
        apply TensorProduct.ext'; intro bb n
        induction bb using TensorProduct.induction_on with
        | zero => simp
        | tmul b₁ b₂ => simp [s1_mid, add_mul]
        | add u v hu hv =>
          simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul] at hu hv ⊢
          rw [hu, hv]
      map_smul' := fun a x => by
        apply TensorProduct.ext'; intro bb n
        induction bb using TensorProduct.induction_on with
        | zero => simp
        | tmul b₁ b₂ => simp [s1_mid, TensorProduct.smul_tmul']
        | add u v hu hv =>
          simp only [map_add, TensorProduct.add_tmul, map_smul, LinearMap.smul_apply] at hu hv ⊢
          rw [hu, hv] }
  have hs1 : ∀ y : B ⊗[A] (B ⊗[A] N), s1 (d1 y) = d0 (s0 y) - y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b₀ bn =>
      induction bn using TensorProduct.induction_on with
      | zero => simp
      | tmul b₁ n =>
        simp [s1, s1_mid, d1, d0, s0, amitsur1, amitsur0, incl1, incl2, map_sub, mul_one]
      | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]; abel
    | add x y hx hy => simp [map_add, hx, hy]; abel
  refine ⟨Function.LeftInverse.injective hs0, fun y hy => ?_⟩
  rw [LinearMap.mem_ker] at hy
  have h := hs1 y
  rw [hy, map_zero] at h
  exact ⟨s0 y, sub_eq_zero.mp h.symm⟩

private lemma ff_ker_eq_range_of_lTensor {A B M N P : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (hflat : ∀ (X Y : Type u) [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
      (f : X →ₗ[A] Y), Function.Injective f → Function.Injective (LinearMap.lTensor B f))
    (hfaith : ∀ (Q : Type u) [AddCommGroup Q] [Module A Q], Subsingleton (B ⊗[A] Q) → Subsingleton Q)
    (d0 : M →ₗ[A] N) (d1 : N →ₗ[A] P)
    (hcomp : d1.comp d0 = 0)
    (hd1_exact : LinearMap.ker (LinearMap.lTensor B d1) ≤ LinearMap.range (LinearMap.lTensor B d0)) :
    LinearMap.ker d1 = LinearMap.range d0 := by
  have hrange_le : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨m, rfl⟩
    exact LinearMap.congr_fun hcomp m
  let I0 : Submodule A N := LinearMap.range d0
  let d1_bar : (N ⧸ I0) →ₗ[A] P := I0.liftQ d1 hrange_le
  have hsurj : Function.Surjective (LinearMap.lTensor B I0.mkQ) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul b q =>
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I0 q
      exact ⟨b ⊗ₜ[A] x, rfl⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
  have hbar_lT_inj : Function.Injective (LinearMap.lTensor B d1_bar) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := hsurj z
    have hw_ker : w ∈ LinearMap.ker (LinearMap.lTensor B d1) := by
      rw [LinearMap.mem_ker]
      have hfac : d1_bar.comp I0.mkQ = d1 := by ext x; rfl
      rw [← hfac, LinearMap.lTensor_comp, LinearMap.comp_apply]
      exact hz
    obtain ⟨t, rfl⟩ := hd1_exact hw_ker
    change (LinearMap.lTensor B I0.mkQ ∘ₗ LinearMap.lTensor B d0) t = 0
    rw [← LinearMap.lTensor_comp]
    have h0 : I0.mkQ.comp d0 = 0 := by
      ext m; rw [LinearMap.comp_apply, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero I0).mpr ⟨m, rfl⟩
    rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hsubK : Subsingleton (B ⊗[A] LinearMap.ker d1_bar) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
    have hinjK : Function.Injective (LinearMap.lTensor B (LinearMap.ker d1_bar).subtype) :=
      hflat _ _ _ Subtype.val_injective
    apply hinjK; rw [map_zero]
    apply hbar_lT_inj; rw [map_zero]
    change (LinearMap.lTensor B d1_bar ∘ₗ LinearMap.lTensor B (LinearMap.ker d1_bar).subtype) z = 0
    rw [← LinearMap.lTensor_comp]
    have h0 : d1_bar.comp (LinearMap.ker d1_bar).subtype = 0 := by ext ⟨x, hx⟩; exact hx
    rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hK0 : Subsingleton (LinearMap.ker d1_bar) := hfaith _ hsubK
  have hbar_inj : Function.Injective d1_bar := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    exact congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : LinearMap.ker d1_bar) 0)
  refine le_antisymm ?_ hrange_le
  intro x hx
  have hq : d1_bar (I0.mkQ x) = 0 := hx
  have h0 : I0.mkQ x = 0 := hbar_inj (hq.trans (map_zero d1_bar).symm)
  exact (Submodule.Quotient.mk_eq_zero I0).mp h0

lemma amitsur_ff (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] (hff : IsFaithfullyFlat A B) :
    Function.Injective (amitsur0 A B N) ∧
    LinearMap.ker (amitsur1 A B N) = LinearMap.range (amitsur0 A B N) := by
  obtain ⟨hflat, hfaith⟩ := hff
  obtain ⟨hd0_inj, hd1_exact⟩ := amitsur_lTensor_exact A B N
  have hinj : Function.Injective (amitsur0 A B N) := by
    have hker : LinearMap.ker (amitsur0 A B N) = ⊥ := by
      have hsub : Subsingleton (B ⊗[A] LinearMap.ker (amitsur0 A B N)) := by
        refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
        have hinjK : Function.Injective (LinearMap.lTensor B (LinearMap.ker (amitsur0 A B N)).subtype) :=
          hflat _ _ _ Subtype.val_injective
        apply hinjK; rw [map_zero]
        apply hd0_inj; rw [map_zero]
        change (LinearMap.lTensor B (amitsur0 A B N) ∘ₗ
          LinearMap.lTensor B (LinearMap.ker (amitsur0 A B N)).subtype) z = 0
        rw [← LinearMap.lTensor_comp]
        have hz : (amitsur0 A B N).comp (LinearMap.ker (amitsur0 A B N)).subtype = 0 := by
          ext ⟨n, hn⟩; exact hn
        rw [hz, LinearMap.lTensor_zero, LinearMap.zero_apply]
      have hQ : Subsingleton (LinearMap.ker (amitsur0 A B N)) := hfaith _ hsub
      exact (Submodule.eq_bot_iff _).mpr fun x hx =>
        congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker (amitsur0 A B N)) 0)
    exact LinearMap.ker_eq_bot.mp hker
  have hcomp_zero : (amitsur1 A B N).comp (amitsur0 A B N) = 0 := by
    ext n; simp [amitsur1, amitsur0, incl1, incl2]
  exact ⟨hinj, ff_ker_eq_range_of_lTensor hflat hfaith (amitsur0 A B N) (amitsur1 A B N) hcomp_zero hd1_exact⟩

lemma descent_part (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (hff : IsFaithfullyFlat A B)
    (M N : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] :
    (∀ g : B ⊗[A] M →ₗ[B] B ⊗[A] N, PullbacksAgree g → ∃! f : M →ₗ[A] N, f.baseChange B = g) ∧
    (∀ f : M →ₗ[A] N, PullbacksAgree (f.baseChange B)) ∧
    (∀ (e : B ⊗[A] M ≃ₗ[B] B ⊗[A] N),
      PullbacksAgree e.toLinearMap → PullbacksAgree e.symm.toLinearMap →
      ∃! e₀ : M ≃ₗ[A] N, e₀.toLinearMap.baseChange B = e.toLinearMap) := by
  obtain ⟨hinj, hker⟩ := amitsur_ff A B N hff
  have hsub_eq : ∀ {P : Type u} [AddCommGroup P] [Module A P] (z : B ⊗[A] P),
      amitsur1 A B P z =
        LinearMap.rTensor P (incl1 A B).toLinearMap z -
        LinearMap.rTensor P (incl2 A B).toLinearMap z := fun z => by
    simp only [amitsur1]
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply]
  have hex : ∀ g : B ⊗[A] M →ₗ[B] B ⊗[A] N, PullbacksAgree g →
      ∃! f : M →ₗ[A] N, f.baseChange B = g := by
    intro g hg
    have hmem : ∀ m : M, g (1 ⊗ₜ[A] m) ∈ LinearMap.range (amitsur0 A B N) := by
      intro m
      rw [← hker, LinearMap.mem_ker, hsub_eq, hg m, sub_self]
    let fFun : M → N := fun m => (hmem m).choose
    have hfSpec : ∀ m : M, amitsur0 A B N (fFun m) = g (1 ⊗ₜ[A] m) :=
      fun m => (hmem m).choose_spec
    let f : M →ₗ[A] N :=
      { toFun := fFun
        map_add' := fun m₁ m₂ => hinj (by
          rw [hfSpec, map_add, hfSpec, hfSpec, TensorProduct.tmul_add, map_add])
        map_smul' := fun a m => hinj (by
          rw [hfSpec, map_smul, hfSpec, RingHom.id_apply]
          have hsmul : ∀ {P : Type u} [AddCommGroup P] [Module A P] (z : B ⊗[A] P),
              a • z = algebraMap A B a • z := fun z => by
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul b p => rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
            | add x y hx hy => rw [smul_add, smul_add, hx, hy]
          rw [hsmul, ← map_smul, ← hsmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']) }
    have hbc : f.baseChange B = g := by
      apply LinearMap.restrictScalars_injective A
      apply TensorProduct.ext'; intro b m
      change (f.baseChange B) (b ⊗ₜ[A] m) = g (b ⊗ₜ[A] m)
      have h1 : (b ⊗ₜ[A] m : B ⊗[A] M) = b • (1 ⊗ₜ[A] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [LinearMap.baseChange_tmul, h1, map_smul]
      have h2 := hfSpec m
      change (1 : B) ⊗ₜ[A] f m = g (1 ⊗ₜ[A] m) at h2
      rw [← h2, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    refine ⟨f, hbc, fun f' hf' => ?_⟩
    ext m
    apply hinj
    change (1 : B) ⊗ₜ[A] f' m = (1 : B) ⊗ₜ[A] f m
    have h1 := LinearMap.congr_fun hf' (1 ⊗ₜ[A] m)
    rw [LinearMap.baseChange_tmul] at h1
    rw [h1, ← hfSpec m]; rfl
  have hagree : ∀ f : M →ₗ[A] N, PullbacksAgree (f.baseChange B) := by
    intro f m
    simp [LinearMap.baseChange_tmul, incl1, incl2]
  have hiso : ∀ (e : B ⊗[A] M ≃ₗ[B] B ⊗[A] N),
      PullbacksAgree e.toLinearMap → PullbacksAgree e.symm.toLinearMap →
      ∃! e₀ : M ≃ₗ[A] N, e₀.toLinearMap.baseChange B = e.toLinearMap := by
    intro e he hes
    obtain ⟨f, hf, hf_uniq⟩ := hex e.toLinearMap he
    have ⟨hinjM, hkerM⟩ := amitsur_ff A B M hff
    have hmemM : ∀ n : N, e.symm (1 ⊗ₜ[A] n) ∈ LinearMap.range (amitsur0 A B M) := by
      intro n
      rw [← hkerM, LinearMap.mem_ker]
      have hgm : LinearMap.rTensor M (incl1 A B).toLinearMap (e.symm (1 ⊗ₜ[A] n)) =
          LinearMap.rTensor M (incl2 A B).toLinearMap (e.symm (1 ⊗ₜ[A] n)) := hes n
      rw [hsub_eq, hgm, sub_self]
    let gFun : N → M := fun n => (hmemM n).choose
    have hgSpec : ∀ n : N, (1 : B) ⊗ₜ[A] gFun n = e.symm (1 ⊗ₜ[A] n) :=
      fun n => (hmemM n).choose_spec
    let g : N →ₗ[A] M :=
      { toFun := gFun
        map_add' := fun n₁ n₂ => hinjM (by
          change (1 : B) ⊗ₜ[A] gFun (n₁ + n₂) = (1 : B) ⊗ₜ[A] (gFun n₁ + gFun n₂)
          rw [hgSpec, TensorProduct.tmul_add, map_add, ← hgSpec n₁, ← hgSpec n₂,
            TensorProduct.tmul_add])
        map_smul' := fun a n => hinjM (by
          have h1 : (a : A) • (1 ⊗ₜ[A] n : B ⊗[A] N) = algebraMap A B a • (1 ⊗ₜ[A] n) := by
            rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
          have h2 : ∀ z : B ⊗[A] M, a • z = algebraMap A B a • z := fun z => by
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul b m => rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
            | add x y hx hy => rw [smul_add, smul_add, hx, hy]
          change (1 : B) ⊗ₜ[A] gFun (a • n) = (1 : B) ⊗ₜ[A] (a • gFun n)
          calc (1 : B) ⊗ₜ[A] gFun (a • n)
              = e.symm (1 ⊗ₜ[A] (a • n)) := hgSpec (a • n)
            _ = e.symm (a • (1 ⊗ₜ[A] n)) := by rw [TensorProduct.tmul_smul]
            _ = e.symm (algebraMap A B a • (1 ⊗ₜ[A] n)) := by rw [h1]
            _ = algebraMap A B a • e.symm (1 ⊗ₜ[A] n) := map_smul e.symm _ _
            _ = a • e.symm (1 ⊗ₜ[A] n) := (h2 _).symm
            _ = a • ((1 : B) ⊗ₜ[A] gFun n) := by rw [← hgSpec n]
            _ = (1 : B) ⊗ₜ[A] (a • gFun n) := (TensorProduct.tmul_smul _ _ _).symm) }
    have hgf : ∀ m : M, g (f m) = m := fun m => hinjM (by
      change (1 : B) ⊗ₜ[A] gFun (f m) = (1 : B) ⊗ₜ[A] m
      rw [hgSpec]
      have h1 : (1 : B) ⊗ₜ[A] f m = e (1 ⊗ₜ[A] m) := by
        simpa [LinearMap.baseChange_tmul] using LinearMap.congr_fun hf (1 ⊗ₜ[A] m)
      rw [h1, e.symm_apply_apply])
    have hfg : ∀ n : N, f (g n) = n := fun n => hinj (by
      change (1 : B) ⊗ₜ[A] f (gFun n) = (1 : B) ⊗ₜ[A] n
      have h1 : (1 : B) ⊗ₜ[A] f (gFun n) = e (1 ⊗ₜ[A] gFun n) := by
        simpa [LinearMap.baseChange_tmul] using LinearMap.congr_fun hf (1 ⊗ₜ[A] gFun n)
      rw [h1, hgSpec, e.apply_symm_apply])
    refine ⟨LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf), hf, ?_⟩
    intro e₀' he₀'
    apply LinearEquiv.toLinearMap_injective
    exact hf_uniq e₀'.toLinearMap he₀'
  exact ⟨hex, hagree, hiso⟩

private noncomputable def intProdEquiv (Q : Type 0) [AddCommGroup Q] :
    ((ℤ × ℤ) ⊗[ℤ] Q) ≃ₗ[ℤ] Q × Q :=
  let bMap : (ℤ × ℤ) →ₗ[ℤ] (Q →ₗ[ℤ] Q × Q) :=
    { toFun := fun p =>
        { toFun := fun q => (p.1 • q, p.2 • q)
          map_add' := fun x y => Prod.ext (zsmul_add x y p.1) (zsmul_add x y p.2)
          map_smul' := fun a x =>
            Prod.ext (by change p.1 • (a • x) = a • (p.1 • x); rw [← mul_zsmul, ← mul_zsmul, mul_comm])
              (by change p.2 • (a • x) = a • (p.2 • x); rw [← mul_zsmul, ← mul_zsmul, mul_comm]) }
      map_add' := fun x y => LinearMap.ext fun q => Prod.ext (add_zsmul q x.1 y.1) (add_zsmul q x.2 y.2)
      map_smul' := fun a x => LinearMap.ext fun q =>
        Prod.ext (by change (a * x.1) • q = a • (x.1 • q); rw [mul_zsmul])
          (by change (a * x.2) • q = a • (x.2 • q); rw [mul_zsmul]) }
  let fwd : ((ℤ × ℤ) ⊗[ℤ] Q) →ₗ[ℤ] Q × Q := TensorProduct.lift bMap
  { toFun := fwd
    invFun := fun pq => ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] pq.1 + ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] pq.2
    left_inv := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        have hf : fwd (p ⊗ₜ[ℤ] q) = (p.1 • q, p.2 • q) := TensorProduct.lift.tmul p q
        rw [hf]
        change ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] (p.1 • q) + ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] (p.2 • q) = p ⊗ₜ[ℤ] q
        rw [show ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] (p.1 • q) = (p.1 • ((1, 0) : ℤ × ℤ)) ⊗ₜ[ℤ] q from
              (TensorProduct.tmul_smul p.1 (1, 0) q).trans (TensorProduct.smul_tmul' p.1 (1, 0) q),
            show ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] (p.2 • q) = (p.2 • ((0, 1) : ℤ × ℤ)) ⊗ₜ[ℤ] q from
              (TensorProduct.tmul_smul p.2 (0, 1) q).trans (TensorProduct.smul_tmul' p.2 (0, 1) q),
            ← TensorProduct.add_tmul]
        congr 1; exact Prod.ext (by simp) (by simp)
      | add x y hx hy =>
        change ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd (x + y)).1 + ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd (x + y)).2 = x + y
        rw [map_add fwd]
        change ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] ((fwd x).1 + (fwd y).1) +
          ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] ((fwd x).2 + (fwd y).2) = x + y
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
        dsimp only at hx hy
        calc ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd x).1 + ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd y).1 +
              (((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd x).2 + ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd y).2)
            = (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd x).1 + ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd x).2) +
              (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd y).1 + ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] (fwd y).2) := by abel
          _ = x + y := by rw [hx, hy]
    right_inv := fun pq => by
      change fwd (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] pq.1 + ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] pq.2) = pq
      rw [map_add fwd]
      have h1 : fwd (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] pq.1) = ((1 : ℤ) • pq.1, (0 : ℤ) • pq.1) :=
        TensorProduct.lift.tmul (1, 0) pq.1
      have h2 : fwd (((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] pq.2) = ((0 : ℤ) • pq.2, (1 : ℤ) • pq.2) :=
        TensorProduct.lift.tmul (0, 1) pq.2
      rw [h1, h2]
      exact Prod.ext (by simp) (by simp)
    map_add' := fun _ _ => map_add fwd _ _
    map_smul' := fun _ _ => map_smul fwd _ _ }

private lemma intProdEquiv_tmul (Q : Type 0) [AddCommGroup Q] (p : ℤ × ℤ) (q : Q) :
    intProdEquiv Q (p ⊗ₜ[ℤ] q) = (p.1 • q, p.2 • q) :=
  TensorProduct.lift.tmul p q

lemma int_prod_ff : IsFaithfullyFlat.{0} ℤ (ℤ × ℤ) := by
  refine ⟨?_, ?_⟩
  · intro P Q _ mP _ mQ f hf
    have h1 : mP = AddCommGroup.toIntModule P := Subsingleton.elim _ _
    have h2 : mQ = AddCommGroup.toIntModule Q := Subsingleton.elim _ _
    subst h1; subst h2
    have hcomp : ∀ x : (ℤ × ℤ) ⊗[ℤ] P,
        intProdEquiv Q (LinearMap.lTensor (ℤ × ℤ) f x) =
          Prod.map f f (intProdEquiv P x) := fun x => by
      induction x using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero, map_zero]
        exact Prod.ext (map_zero f).symm (map_zero f).symm
      | tmul p m =>
        rw [LinearMap.lTensor_tmul, intProdEquiv_tmul, intProdEquiv_tmul]
        exact Prod.ext (map_zsmul f p.1 m).symm (map_zsmul f p.2 m).symm
      | add x y hx hy =>
        rw [map_add, map_add, map_add, hx, hy]
        exact Prod.ext (map_add f _ _).symm (map_add f _ _).symm
    intro x y hxy
    apply (intProdEquiv P).injective
    have := congrArg (intProdEquiv Q) hxy
    rw [hcomp, hcomp] at this
    exact (hf.prodMap hf) this
  · intro Q _ mQ hsub
    have h1 : mQ = AddCommGroup.toIntModule Q := Subsingleton.elim _ _
    subst h1
    refine (subsingleton_iff_forall_eq 0).mpr fun q => ?_
    have h0 : intProdEquiv Q (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] q) = intProdEquiv Q 0 :=
      congrArg (intProdEquiv Q) (Subsingleton.elim _ _)
    rw [intProdEquiv_tmul, map_zero] at h0
    have := congrArg Prod.fst h0
    simpa using this

end OMA418164

theorem OMA.solution : type_of% @OMA.S_mo_418164.main := by
  intro A B _ _ _
  refine ⟨fun N _ _ hr => OMA418164.part1 A B N hr,
    fun hff => ⟨fun N _ _ => OMA418164.amitsur_ff A B N hff,
      fun M N _ _ _ _ => OMA418164.descent_part A B hff M N⟩,
    OMA418164.int_prod_ff⟩