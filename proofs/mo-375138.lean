import OMAStatements.S_mo_375138
import Mathlib

open OMA.S_mo_375138
open scoped TensorProduct DirectSum

namespace OMA375138

lemma g0Class_exact {R : Type u} [CommRing R] {P₁ P₂ P₃ : ModPres R}
    (f : PresMod P₁ →ₗ[R] PresMod P₂) (g : PresMod P₂ →ₗ[R] PresMod P₃)
    (hf : Function.Injective f) (hex : LinearMap.ker g = LinearMap.range f)
    (hg : Function.Surjective g) :
    g0Class P₁ + g0Class P₃ = g0Class P₂ := by
  have hmem : FreeAbelianGroup.of P₁ + FreeAbelianGroup.of P₃ - FreeAbelianGroup.of P₂ ∈ g0Rel R :=
    AddSubgroup.subset_closure ⟨P₁, P₂, P₃, f, g, hf, hex, hg, rfl⟩
  have h0 : (QuotientAddGroup.mk (FreeAbelianGroup.of P₁ + FreeAbelianGroup.of P₃ -
      FreeAbelianGroup.of P₂) : G0Pres R) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add] at h0
  exact sub_eq_zero.mp h0

lemma g0Class_equiv {R : Type u} [CommRing R] {P₁ P₂ : ModPres R}
    (e : PresMod P₁ ≃ₗ[R] PresMod P₂) :
    g0Class P₁ = g0Class P₂ := by
  have h0 : g0Class (⟨0, ⊥⟩ : ModPres R) = 0 := by
    have h := g0Class_exact (P₁ := ⟨0, ⊥⟩) (P₂ := ⟨0, ⊥⟩) (P₃ := ⟨0, ⊥⟩)
      (0 : PresMod ⟨0, ⊥⟩ →ₗ[R] PresMod ⟨0, ⊥⟩) (0 : PresMod ⟨0, ⊥⟩ →ₗ[R] PresMod ⟨0, ⊥⟩)
      (fun x y _ => Subsingleton.elim x y)
      (by apply Submodule.ext; intro x; simp [Subsingleton.elim x 0])
      (fun x => ⟨0, Subsingleton.elim _ _⟩)
    simpa using h
  have h1 := g0Class_exact (P₁ := P₁) (P₂ := P₂) (P₃ := ⟨0, ⊥⟩)
    e.toLinearMap 0 e.injective
    (by
      ext x; simp only [LinearMap.mem_ker, LinearMap.zero_apply, true_iff, LinearMap.mem_range]
      exact ⟨e.symm x, e.apply_symm_apply x⟩)
    (fun x => ⟨0, Subsingleton.elim _ _⟩)
  rw [h0, add_zero] at h1
  exact h1

lemma g0Class_zero {R : Type u} [CommRing R] {P : ModPres R}
    (hsub : Subsingleton (PresMod P)) : g0Class P = 0 := by
  have h := g0Class_exact (P₁ := P) (P₂ := P) (P₃ := P)
    0 0 (fun x y _ => Subsingleton.elim x y)
    (by ext x; simp [Subsingleton.elim x 0])
    (fun x => ⟨0, Subsingleton.elim _ _⟩)
  simpa using h

lemma g0Class_cyc_zero {R : Type u} [CommRing R] [IsDomain R] (f : R) (hf : f ≠ 0) :
    g0Class (⟨1, Submodule.span R {fun _ => f}⟩ : ModPres R) = 0 := by
  let P1 : ModPres R := ⟨1, ⊥⟩
  let Pq : ModPres R := ⟨1, Submodule.span R {fun _ => f}⟩
  let e1 : PresMod P1 ≃ₗ[R] (Fin 1 → R) := Submodule.quotEquivOfEqBot ⊥ rfl
  let mulF : PresMod P1 →ₗ[R] PresMod P1 :=
    e1.symm.toLinearMap.comp ((LinearMap.lsmul R (Fin 1 → R) f).comp e1.toLinearMap)
  let qF : PresMod P1 →ₗ[R] PresMod Pq :=
    (Submodule.span R {fun _ => f}).mkQ.comp e1.toLinearMap
  have hmul_inj : Function.Injective mulF := by
    intro x y hxy
    have := congrArg e1 hxy
    simp only [mulF, LinearMap.comp_apply, LinearEquiv.coe_coe, e1.apply_symm_apply,
      LinearMap.lsmul_apply] at this
    apply e1.injective; funext i
    have hi := congrFun this i
    exact mul_left_cancel₀ hf hi
  have hq_surj : Function.Surjective qF :=
    (Submodule.mkQ_surjective _).comp e1.surjective
  have hex : LinearMap.ker qF = LinearMap.range mulF := by
    ext x
    simp only [LinearMap.mem_ker, qF, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton,
      LinearMap.mem_range, mulF]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨e1.symm (fun _ => c), ?_⟩
      apply e1.injective; funext i
      have hi := congrFun hc i
      simp only [e1.apply_symm_apply, LinearMap.lsmul_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [mul_comm, hi]
    · rintro ⟨y, rfl⟩
      refine ⟨(e1 y) 0, ?_⟩
      funext i; fin_cases i
      simp only [e1.apply_symm_apply, LinearMap.lsmul_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]; rfl
  have hrel := g0Class_exact mulF qF hmul_inj hex hq_surj
  exact add_left_cancel (a := g0Class P1) (by simpa using hrel)

lemma g0Class_prod {R : Type u} [CommRing R] (P₁ P₂ : ModPres R) :
    g0Class (⟨P₁.1 + P₂.1,
      { carrier := { v | (fun i : Fin P₁.1 => v (Fin.castAdd P₂.1 i)) ∈ P₁.2 ∧
                         (fun j : Fin P₂.1 => v (Fin.natAdd P₁.1 j)) ∈ P₂.2 }
        add_mem' := fun ha hb => ⟨P₁.2.add_mem ha.1 hb.1, P₂.2.add_mem ha.2 hb.2⟩
        zero_mem' := ⟨P₁.2.zero_mem, P₂.2.zero_mem⟩
        smul_mem' := fun c _ ha => ⟨P₁.2.smul_mem c ha.1, P₂.2.smul_mem c ha.2⟩ }⟩ : ModPres R) =
    g0Class P₁ + g0Class P₂ := by
  let N12 : Submodule R (Fin (P₁.1 + P₂.1) → R) :=
    { carrier := { v | (fun i : Fin P₁.1 => v (Fin.castAdd P₂.1 i)) ∈ P₁.2 ∧
                       (fun j : Fin P₂.1 => v (Fin.natAdd P₁.1 j)) ∈ P₂.2 }
      add_mem' := fun ha hb => ⟨P₁.2.add_mem ha.1 hb.1, P₂.2.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨P₁.2.zero_mem, P₂.2.zero_mem⟩
      smul_mem' := fun c _ ha => ⟨P₁.2.smul_mem c ha.1, P₂.2.smul_mem c ha.2⟩ }
  let P12 : ModPres R := ⟨P₁.1 + P₂.1, N12⟩
  let inclRaw : (Fin P₁.1 → R) →ₗ[R] (Fin (P₁.1 + P₂.1) → R) :=
    { toFun := fun v t => if h : t.1 < P₁.1 then v ⟨t.1, h⟩ else 0
      map_add' := fun a b => by funext t; by_cases h : t.1 < P₁.1 <;> simp [h]
      map_smul' := fun c v => by funext t; by_cases h : t.1 < P₁.1 <;> simp [h] }
  let projRaw : (Fin (P₁.1 + P₂.1) → R) →ₗ[R] (Fin P₂.1 → R) :=
    { toFun := fun v j => v (Fin.natAdd P₁.1 j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : PresMod P₁ →ₗ[R] PresMod P12 :=
    Submodule.mapQ P₁.2 N12 inclRaw fun v hv =>
      ⟨by convert hv using 1; funext i; simp [inclRaw, i.2],
       by change (fun j : Fin P₂.1 => inclRaw v (Fin.natAdd P₁.1 j)) ∈ P₂.2
          have h0 : (fun j : Fin P₂.1 => inclRaw v (Fin.natAdd P₁.1 j)) = 0 := by
            funext j; simp [inclRaw, show ¬ P₁.1 + j.1 < P₁.1 by omega]
          rw [h0]; exact P₂.2.zero_mem⟩
  let g : PresMod P12 →ₗ[R] PresMod P₂ :=
    Submodule.mapQ N12 P₂.2 projRaw fun v hv => hv.2
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      rw [LinearMap.mem_ker] at hq
      change Submodule.Quotient.mk (inclRaw v) = (0 : PresMod P12) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      have hv1 : v ∈ P₁.2 := by
        convert hq.1 using 1; funext i; simp [inclRaw, i.2]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hv1
  have hg_surj : Function.Surjective g := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H w =>
      let v : Fin (P₁.1 + P₂.1) → R := fun t =>
        if h : t.1 < P₁.1 then 0 else w ⟨t.1 - P₁.1, by omega⟩
      refine ⟨Submodule.Quotient.mk v, ?_⟩
      change Submodule.Quotient.mk (projRaw v) = Submodule.Quotient.mk w
      congr 1; funext j
      simp [projRaw, v, show ¬ P₁.1 + j.1 < P₁.1 by omega]
  have hex : LinearMap.ker g = LinearMap.range f := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      simp only [LinearMap.mem_ker, g, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
        LinearMap.mem_range, f]
      constructor
      · intro hv2
        refine ⟨Submodule.Quotient.mk (fun i => v (Fin.castAdd P₂.1 i)), ?_⟩
        change Submodule.Quotient.mk (inclRaw (fun i => v (Fin.castAdd P₂.1 i))) =
          Submodule.Quotient.mk v
        rw [Submodule.Quotient.eq]
        refine ⟨?_, ?_⟩
        · have h0 : (fun i : Fin P₁.1 => inclRaw (fun i' => v (Fin.castAdd P₂.1 i')) (Fin.castAdd P₂.1 i) -
              v (Fin.castAdd P₂.1 i)) = 0 := by
            funext i; simp [inclRaw, i.2]
          change (fun i : Fin P₁.1 => inclRaw (fun i' => v (Fin.castAdd P₂.1 i')) (Fin.castAdd P₂.1 i) -
              v (Fin.castAdd P₂.1 i)) ∈ P₁.2
          rw [h0]; exact P₁.2.zero_mem
        · change (fun j : Fin P₂.1 => inclRaw (fun i' => v (Fin.castAdd P₂.1 i')) (Fin.natAdd P₁.1 j) -
              v (Fin.natAdd P₁.1 j)) ∈ P₂.2
          have hneg : (fun j : Fin P₂.1 => inclRaw (fun i' => v (Fin.castAdd P₂.1 i')) (Fin.natAdd P₁.1 j) -
              v (Fin.natAdd P₁.1 j)) = -(projRaw v) := by
            funext j; simp [inclRaw, projRaw, show ¬ P₁.1 + j.1 < P₁.1 by omega]
          rw [hneg]; exact P₂.2.neg_mem hv2
      · rintro ⟨q₁, hq₁⟩
        induction q₁ using Submodule.Quotient.induction_on with
        | H u =>
          change Submodule.Quotient.mk (inclRaw u) = Submodule.Quotient.mk v at hq₁
          rw [Submodule.Quotient.eq] at hq₁
          have hneg : projRaw v = -(fun j : Fin P₂.1 => inclRaw u (Fin.natAdd P₁.1 j) - v (Fin.natAdd P₁.1 j)) := by
            funext j; simp [inclRaw, projRaw, show ¬ P₁.1 + j.1 < P₁.1 by omega]
          rw [hneg]; exact P₂.2.neg_mem hq₁.2
  exact (g0Class_exact f g hf_inj hex hg_surj).symm

lemma g0Class_free {R : Type u} [CommRing R] (n : ℕ) :
    g0Class (⟨n, ⊥⟩ : ModPres R) = (n : ℤ) • g0Class (⟨1, ⊥⟩ : ModPres R) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_smul]
    exact g0Class_zero (Submodule.quotEquivOfEqBot ⊥ rfl |>.subsingleton)
  | succ m ih =>
    let P1 : ModPres R := ⟨m, ⊥⟩
    let P2 : ModPres R := ⟨1, ⊥⟩
    have hprod := g0Class_prod P1 P2
    have hbot : (⟨m + 1,
        { carrier := { v | (fun i : Fin m => v (Fin.castAdd 1 i)) ∈ (⊥ : Submodule R (Fin m → R)) ∧
                           (fun j : Fin 1 => v (Fin.natAdd m j)) ∈ (⊥ : Submodule R (Fin 1 → R)) }
          add_mem' := fun ha hb => ⟨(⊥ : Submodule R (Fin m → R)).add_mem ha.1 hb.1,
                                    (⊥ : Submodule R (Fin 1 → R)).add_mem ha.2 hb.2⟩
          zero_mem' := ⟨(⊥ : Submodule R (Fin m → R)).zero_mem, (⊥ : Submodule R (Fin 1 → R)).zero_mem⟩
          smul_mem' := fun c _ ha => ⟨(⊥ : Submodule R (Fin m → R)).smul_mem c ha.1,
                                      (⊥ : Submodule R (Fin 1 → R)).smul_mem c ha.2⟩ }⟩ : ModPres R) =
        ⟨m + 1, ⊥⟩ := by
      congr 1; ext v
      simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq,
        Submodule.mem_bot]
      constructor
      · rintro ⟨h1, h2⟩; funext t
        by_cases ht : t.1 < m
        · exact congrFun h1 ⟨t.1, ht⟩
        · have heq : t = Fin.natAdd m 0 := Fin.ext (by simp; omega)
          rw [heq]; exact congrFun h2 0
      · rintro rfl; exact ⟨rfl, rfl⟩
    rw [hbot] at hprod
    rw [hprod, ih, Nat.cast_succ, add_smul, one_smul]

set_option maxHeartbeats 800000 in
lemma part1 (k : Type u) [Field k] :
    (∀ f : Polynomial k, f ≠ 0 →
      g0Class ⟨1, Submodule.span (Polynomial k) {fun _ => f}⟩ = 0) ∧
    ∃ e : G0Pres (Polynomial k) ≃+ ℤ, e (g0Class ⟨1, ⊥⟩) = 1 := by
  let R := Polynomial k
  let K := FractionRing R
  have hcyc : ∀ f : R, f ≠ 0 → g0Class (⟨1, Submodule.span R {fun _ => f}⟩ : ModPres R) = 0 :=
    g0Class_cyc_zero
  refine ⟨hcyc, ?_⟩
  -- Generic rank homomorphism `G0Pres R →+ ℤ`
  let rk : ModPres R → ℤ := fun P =>
    (Module.finrank K (TensorProduct R K (PresMod P)) : ℤ)
  have hrk_add : ∀ (P₁ P₂ P₃ : ModPres R)
      (f : PresMod P₁ →ₗ[R] PresMod P₂) (g : PresMod P₂ →ₗ[R] PresMod P₃),
      Function.Injective f → LinearMap.ker g = LinearMap.range f → Function.Surjective g →
      rk P₁ + rk P₃ = rk P₂ := by
    intro P₁ P₂ P₃ f g hf hex hg
    haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    let fK : TensorProduct R K (PresMod P₁) →ₗ[K] TensorProduct R K (PresMod P₂) :=
      LinearMap.baseChange K f
    let gK : TensorProduct R K (PresMod P₂) →ₗ[K] TensorProduct R K (PresMod P₃) :=
      LinearMap.baseChange K g
    have hfK_inj : Function.Injective fK :=
      Module.Flat.lTensor_preserves_injective_linearMap f hf
    have hgK_surj : Function.Surjective gK :=
      LinearMap.lTensor_surjective K hg
    have hexK : LinearMap.ker gK = LinearMap.range fK := by
      have h := lTensor_exact K (show Function.Exact f g from fun x => by
        rw [← LinearMap.mem_ker, hex, LinearMap.mem_range]; rfl) hg
      ext x
      exact h x
    have hfin1 : Module.Finite K (TensorProduct R K (PresMod P₁)) := inferInstance
    have hfin2 : Module.Finite K (TensorProduct R K (PresMod P₂)) := inferInstance
    have hfin3 : Module.Finite K (TensorProduct R K (PresMod P₃)) := inferInstance
    have hrn := LinearMap.finrank_range_add_finrank_ker gK
    rw [LinearMap.range_eq_top.mpr hgK_surj, finrank_top, hexK,
      LinearMap.finrank_range_of_inj hfK_inj] at hrn
    dsimp only [rk]; omega
  let rkFree : FreeAbelianGroup (ModPres R) →+ ℤ := FreeAbelianGroup.lift rk
  let toZ : G0Pres R →+ ℤ :=
    QuotientAddGroup.lift (g0Rel R) rkFree fun x hx => by
      refine AddSubgroup.closure_induction ?_ (rkFree.ker.zero_mem)
        (fun a b _ _ ha hb => rkFree.ker.add_mem ha hb)
        (fun a _ ha => rkFree.ker.neg_mem ha) hx
      rintro _ ⟨P₁, P₂, P₃, f, g, hf, hex, hg, rfl⟩
      rw [AddMonoidHom.mem_ker]
      simp only [rkFree, map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      have := hrk_add P₁ P₂ P₃ f g hf hex hg
      omega
  let invZ : ℤ →+ G0Pres R :=
    zmultiplesHom (G0Pres R) (g0Class (⟨1, ⊥⟩ : ModPres R))
  have htoZ_one : toZ (g0Class ⟨1, ⊥⟩) = 1 := by
    change (Module.finrank K (TensorProduct R K ((Fin 1 → R) ⧸ (⊥ : Submodule R (Fin 1 → R)))) : ℤ) = 1
    let e1 : ((Fin 1 → R) ⧸ (⊥ : Submodule R (Fin 1 → R))) ≃ₗ[R] R :=
      (Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.funUnique (Fin 1) R R)
    let eK : TensorProduct R K ((Fin 1 → R) ⧸ (⊥ : Submodule R (Fin 1 → R))) ≃ₗ[K] K :=
      (LinearEquiv.baseChange R K _ _ e1).trans (TensorProduct.AlgebraTensorModule.rid R K K)
    rw [eK.finrank_eq, Module.finrank_self]; rfl
  have hright : ∀ n : ℤ, toZ (invZ n) = n := fun n => by
    change toZ (n • g0Class ⟨1, ⊥⟩) = n
    rw [map_zsmul, htoZ_one, smul_eq_mul, mul_one]
  -- Every presentation class equals `(toZ (g0Class P)) • [R]` via PID structure theorem!
  have htor_zero : ∀ (m : ℕ) (p : Fin m → R), (∀ i, p i ≠ 0) →
      ∀ (P : ModPres R),
        Nonempty (PresMod P ≃ₗ[R] ⨁ i : Fin m, R ⧸ Submodule.span R {p i}) →
        g0Class P = 0 := by
    intro m
    induction m with
    | zero =>
      intro p _ P ⟨e⟩
      exact g0Class_zero e.subsingleton
    | succ r ih =>
      intro p hp P ⟨e⟩
      let Q1 : ModPres R := ⟨1, Submodule.span R {fun _ => p 0}⟩
      let Qr : ModPres R := ⟨r, Submodule.span R (Set.range fun j : Fin r =>
        Pi.single j (p j.succ))⟩
      have hQr_equiv : Nonempty (PresMod Qr ≃ₗ[R] ⨁ j : Fin r, R ⧸ Submodule.span R {p j.succ}) := by
        let qmap : (Fin r → R) →ₗ[R] ⨁ j : Fin r, R ⧸ Submodule.span R {p j.succ} :=
          { toFun := fun v => ∑ j : Fin r, DirectSum.of (fun i : Fin r => R ⧸ Submodule.span R {p i.succ}) j
              (Submodule.Quotient.mk (v j))
            map_add' := fun a b => by
              simp only [Pi.add_apply, Submodule.Quotient.mk_add, map_add, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              simp only [Pi.smul_apply, Submodule.Quotient.mk_smul, Finset.smul_sum,
                RingHom.id_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              exact map_smul (DirectSum.lof R (Fin r) (fun i => R ⧸ Submodule.span R {p i.succ}) j) c _ }
        have hsurj : Function.Surjective qmap := by
          intro x
          refine ⟨fun j => (Submodule.mkQ_surjective _ (x j)).choose, ?_⟩
          ext j
          simp only [qmap, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.sum_apply]
          rw [Finset.sum_eq_single j]
          · rw [DirectSum.of_eq_same]
            exact (Submodule.mkQ_surjective _ (x j)).choose_spec
          · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
          · simp
        have hker : LinearMap.ker qmap = Qr.2 := by
          ext v
          simp only [LinearMap.mem_ker, Qr, Submodule.mem_span_range_iff_exists_fun]
          constructor
          · intro hv
            have hc : ∀ j : Fin r, ∃ c : R, c • p j.succ = v j := fun j => by
              have hj := congrArg (fun x => x j) hv
              simp only [qmap, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.sum_apply,
                DirectSum.zero_apply] at hj
              rw [Finset.sum_eq_single j] at hj
              · rw [DirectSum.of_eq_same] at hj
                exact (Submodule.mem_span_singleton).mp
                  ((Submodule.Quotient.mk_eq_zero _).mp hj)
              · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
              · simp
            refine ⟨fun j => (hc j).choose, ?_⟩
            funext j
            simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
            rw [Finset.sum_eq_single j]
            · simp [show (hc j).choose * p j.succ = v j from (hc j).choose_spec]
            · intro i _ hne; simp [hne.symm]
            · simp
          · rintro ⟨c, rfl⟩
            ext j
            simp only [qmap, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.sum_apply,
              DirectSum.zero_apply]
            rw [Finset.sum_eq_single j]
            · rw [DirectSum.of_eq_same]
              apply (Submodule.Quotient.mk_eq_zero _).mpr
              rw [Submodule.mem_span_singleton]
              refine ⟨c j, ?_⟩
              simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hne; simp [hne.symm]
              · simp
            · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
            · simp
        exact ⟨LinearEquiv.ofBijective
          (Qr.2.liftQ qmap fun v hv => by rw [← hker] at hv; exact hv)
          ⟨LinearMap.ker_eq_bot.mp (by
            rw [Submodule.eq_bot_iff]
            intro q hq
            induction q using Submodule.Quotient.induction_on with | H v =>
              exact (Submodule.Quotient.mk_eq_zero _).mpr (by rw [← hker]; exact hq)),
           fun y => let ⟨v, hv⟩ := hsurj y; ⟨Submodule.Quotient.mk v, hv⟩⟩⟩
      obtain ⟨eQr⟩ := hQr_equiv
      let q1Map : (Fin 1 → R) →ₗ[R] R ⧸ Submodule.span R {p 0} :=
        (Submodule.span R {p 0}).mkQ.comp (LinearEquiv.funUnique (Fin 1) R R).toLinearMap
      have hq1_ker : ∀ v : Fin 1 → R, v ∈ Q1.2 → q1Map v = 0 := by
        rintro v hv
        rw [Submodule.mem_span_singleton] at hv
        obtain ⟨c, hc⟩ := hv
        have h0 : v 0 = c * p 0 := congrFun hc.symm 0
        change Submodule.Quotient.mk (v 0) = 0
        rw [h0, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
        exact ⟨c, rfl⟩
      have hQ1_equiv : PresMod Q1 ≃ₗ[R] R ⧸ Submodule.span R {p 0} :=
        LinearEquiv.ofBijective (Q1.2.liftQ q1Map hq1_ker)
          ⟨LinearMap.ker_eq_bot.mp (by
            rw [Submodule.eq_bot_iff]
            intro q hq
            induction q using Submodule.Quotient.induction_on with | H v =>
              have h0 : Submodule.Quotient.mk (v 0) = (0 : R ⧸ Submodule.span R {p 0}) := hq
              rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
              obtain ⟨c, hc⟩ := h0
              apply (Submodule.Quotient.mk_eq_zero _).mpr
              rw [Submodule.mem_span_singleton]
              exact ⟨c, funext fun i => by fin_cases i; exact hc⟩),
           fun y => by
            induction y using Submodule.Quotient.induction_on with | H a =>
              exact ⟨Submodule.Quotient.mk (fun _ => a), rfl⟩⟩
      let eDS : (⨁ i : Fin (r + 1), R ⧸ Submodule.span R {p i}) ≃ₗ[R]
          (R ⧸ Submodule.span R {p 0}) × (⨁ j : Fin r, R ⧸ Submodule.span R {p j.succ}) :=
        { toFun := fun x =>
            (x 0, ∑ j : Fin r, DirectSum.of (fun i : Fin r => R ⧸ Submodule.span R {p i.succ}) j (x j.succ))
          invFun := fun ⟨a, y⟩ =>
            DirectSum.of (fun i : Fin (r + 1) => R ⧸ Submodule.span R {p i}) 0 a +
            ∑ j : Fin r, DirectSum.of (fun i : Fin (r + 1) => R ⧸ Submodule.span R {p i}) j.succ (y j)
          left_inv := fun x => by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp only [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.sum_apply]
              rw [Finset.sum_eq_zero fun j _ => DirectSum.of_eq_of_ne j.succ 0 _ (Fin.succ_ne_zero j).symm]
              simp
            · intro j
              simp only [DirectSum.add_apply, DirectSum.of_eq_of_ne 0 j.succ _ (Fin.succ_ne_zero j),
                zero_add, DirectSum.sum_apply]
              rw [Finset.sum_eq_single j]
              · rw [DirectSum.of_eq_same, Finset.sum_eq_single j]
                · exact DirectSum.of_eq_same _ _
                · intro i' _ hne; exact DirectSum.of_eq_of_ne i' j _ hne.symm
                · simp
              · intro i' _ hne
                exact DirectSum.of_eq_of_ne i'.succ j.succ _ (fun h => hne (Fin.succ_injective _ h).symm)
              · simp
          right_inv := fun ⟨a, y⟩ => by
            apply Prod.ext
            · simp only [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.sum_apply]
              rw [Finset.sum_eq_zero fun j _ => DirectSum.of_eq_of_ne j.succ 0 _ (Fin.succ_ne_zero j).symm]
              simp
            · ext j
              simp only [DirectSum.sum_apply]
              rw [Finset.sum_eq_single j]
              · rw [DirectSum.of_eq_same, DirectSum.add_apply,
                  DirectSum.of_eq_of_ne 0 j.succ _ (Fin.succ_ne_zero j), zero_add,
                  DirectSum.sum_apply, Finset.sum_eq_single j]
                · exact DirectSum.of_eq_same _ _
                · intro i' _ hne
                  exact DirectSum.of_eq_of_ne i'.succ j.succ _ (fun h => hne (Fin.succ_injective _ h).symm)
                · simp
              · intro i' _ hne; exact DirectSum.of_eq_of_ne i' j _ hne.symm
              · simp
          map_add' := fun a b => by
            apply Prod.ext
            · rfl
            · ext j; simp [DirectSum.sum_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun c a => by
            apply Prod.ext
            · rfl
            · simp only [RingHom.id_apply, DirectSum.smul_apply, Prod.smul_snd, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              exact map_smul (DirectSum.lof R (Fin r) (fun i => R ⧸ Submodule.span R {p i.succ}) j) c _ }
      have hprod_equiv : PresMod P ≃ₗ[R] PresMod Q1 × PresMod Qr :=
        e.trans (eDS.trans (hQ1_equiv.symm.prodCongr eQr.symm))
      have hQ10 : g0Class Q1 = 0 := hcyc (p 0) (hp 0)
      have hQr0 : g0Class Qr = 0 := ih (fun j => p j.succ) (fun j => hp j.succ) Qr ⟨eQr⟩
      have hrel := g0Class_exact
        (hprod_equiv.symm.toLinearMap.comp (LinearMap.inl R (PresMod Q1) (PresMod Qr)))
        ((LinearMap.snd R (PresMod Q1) (PresMod Qr)).comp hprod_equiv.toLinearMap)
        (hprod_equiv.symm.injective.comp (fun a b h => by simpa using congrArg Prod.fst h))
        (by
          ext x
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearMap.snd_apply, LinearMap.mem_range, LinearMap.inl_apply]
          constructor
          · intro hx
            refine ⟨(hprod_equiv x).1, ?_⟩
            apply hprod_equiv.injective
            rw [hprod_equiv.apply_symm_apply]
            exact Prod.ext rfl hx.symm
          · rintro ⟨y, rfl⟩; simp)
        (Prod.snd_surjective.comp hprod_equiv.surjective)
      rw [hQ10, hQr0, add_zero] at hrel
      exact hrel.symm
  have hgen : ∀ P : ModPres R, g0Class P = invZ (toZ (g0Class P)) := by
    intro P
    obtain ⟨n, ι, hfin, p, hp, ex, ⟨e⟩⟩ := Module.equiv_free_prod_directSum (R := R) (M := PresMod P)
    letI := hfin
    let eqI : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let q : Fin (Fintype.card ι) → R := fun j => p (eqI.symm j) ^ ex (eqI.symm j)
    have hq_ne : ∀ j, q j ≠ 0 := fun j => pow_ne_zero _ (hp (eqI.symm j)).ne_zero
    let Qtor : ModPres R := ⟨Fintype.card ι, Submodule.span R (Set.range fun j : Fin (Fintype.card ι) =>
      Pi.single j (q j))⟩
    have hQtor_e : Nonempty (PresMod Qtor ≃ₗ[R] ⨁ j : Fin (Fintype.card ι), R ⧸ Submodule.span R {q j}) := by
      let qmap : (Fin (Fintype.card ι) → R) →ₗ[R] ⨁ j : Fin (Fintype.card ι), R ⧸ Submodule.span R {q j} :=
        { toFun := fun v => ∑ j : Fin (Fintype.card ι),
            DirectSum.of (fun i => R ⧸ Submodule.span R {q i}) j (Submodule.Quotient.mk (v j))
          map_add' := fun a b => by
            simp only [Pi.add_apply, Submodule.Quotient.mk_add, map_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [Pi.smul_apply, Submodule.Quotient.mk_smul, Finset.smul_sum,
              RingHom.id_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact map_smul (DirectSum.lof R (Fin (Fintype.card ι)) (fun i => R ⧸ Submodule.span R {q i}) j) c _ }
      have hsurj : Function.Surjective qmap := by
        intro x
        refine ⟨fun j => (Submodule.mkQ_surjective _ (x j)).choose, ?_⟩
        ext j
        simp only [qmap, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.sum_apply]
        rw [Finset.sum_eq_single j]
        · rw [DirectSum.of_eq_same]
          exact (Submodule.mkQ_surjective _ (x j)).choose_spec
        · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
        · simp
      have hker : LinearMap.ker qmap = Qtor.2 := by
        ext v
        simp only [LinearMap.mem_ker, Qtor, Submodule.mem_span_range_iff_exists_fun]
        constructor
        · intro hv
          have hc : ∀ j, ∃ c : R, c • q j = v j := fun j => by
            have hj := congrArg (fun x => x j) hv
            simp only [qmap, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.sum_apply,
              DirectSum.zero_apply] at hj
            rw [Finset.sum_eq_single j] at hj
            · rw [DirectSum.of_eq_same] at hj
              exact (Submodule.mem_span_singleton).mp
                ((Submodule.Quotient.mk_eq_zero _).mp hj)
            · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
            · simp
          refine ⟨fun j => (hc j).choose, ?_⟩
          funext j
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · simp [show (hc j).choose * q j = v j from (hc j).choose_spec]
          · intro i _ hne; simp [hne.symm]
          · simp
        · rintro ⟨c, rfl⟩
          ext j
          simp only [qmap, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.sum_apply,
            DirectSum.zero_apply]
          rw [Finset.sum_eq_single j]
          · rw [DirectSum.of_eq_same]
            apply (Submodule.Quotient.mk_eq_zero _).mpr
            rw [Submodule.mem_span_singleton]
            refine ⟨c j, ?_⟩
            simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hne; simp [hne.symm]
            · simp
          · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
          · simp
      exact ⟨LinearEquiv.ofBijective
        (Qtor.2.liftQ qmap fun v hv => by rw [← hker] at hv; exact hv)
        ⟨LinearMap.ker_eq_bot.mp (by
          rw [Submodule.eq_bot_iff]
          intro q hq
          induction q using Submodule.Quotient.induction_on with | H v =>
            exact (Submodule.Quotient.mk_eq_zero _).mpr (by rw [← hker]; exact hq)),
         fun y => let ⟨v, hv⟩ := hsurj y; ⟨Submodule.Quotient.mk v, hv⟩⟩⟩
    obtain ⟨eTor⟩ := hQtor_e
    have htor0 : g0Class Qtor = 0 := htor_zero _ q hq_ne Qtor ⟨eTor⟩
    classical
    have hq_eq : ∀ i : ι, Submodule.span R {q (eqI i)} = Submodule.span R {p i ^ ex i} :=
      fun i => by simp [q]
    let eDir : (⨁ i : ι, R ⧸ Submodule.span R {p i ^ ex i}) ≃ₗ[R]
        (⨁ j : Fin (Fintype.card ι), R ⧸ Submodule.span R {q j}) :=
      LinearEquiv.ofLinear
        (DirectSum.toModule R ι _ fun i =>
          (DirectSum.lof R (Fin (Fintype.card ι)) (fun t => R ⧸ Submodule.span R {q t}) (eqI i)).comp
            (Submodule.quotEquivOfEq _ _ (hq_eq i).symm).toLinearMap)
        (DirectSum.toModule R (Fin (Fintype.card ι)) _ fun j =>
          DirectSum.lof R ι (fun t => R ⧸ Submodule.span R {p t ^ ex t}) (eqI.symm j))
        (by
          apply DirectSum.linearMap_ext; intro j
          apply LinearMap.ext; intro x
          induction x using Submodule.Quotient.induction_on with | H a =>
            simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof,
              LinearEquiv.coe_coe]
            change DirectSum.lof R (Fin (Fintype.card ι)) (fun t => R ⧸ Submodule.span R {q t})
              (eqI (eqI.symm j)) (Submodule.Quotient.mk a) =
              DirectSum.lof R (Fin (Fintype.card ι)) (fun t => R ⧸ Submodule.span R {q t})
              j (Submodule.Quotient.mk a)
            have h := eqI.apply_symm_apply j
            generalize eqI (eqI.symm j) = j' at h ⊢
            subst h; rfl)
        (by
          apply DirectSum.linearMap_ext; intro i
          apply LinearMap.ext; intro x
          induction x using Submodule.Quotient.induction_on with | H a =>
            simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof,
              LinearEquiv.coe_coe]
            change DirectSum.lof R ι (fun t => R ⧸ Submodule.span R {p t ^ ex t})
              (eqI.symm (eqI i)) (Submodule.Quotient.mk a) =
              DirectSum.lof R ι (fun t => R ⧸ Submodule.span R {p t ^ ex t})
              i (Submodule.Quotient.mk a)
            have h := eqI.symm_apply_apply i
            generalize eqI.symm (eqI i) = i' at h ⊢
            subst h; rfl)
    let Pfree : ModPres R := ⟨n, ⊥⟩
    let eFree : (Fin n →₀ R) ≃ₗ[R] PresMod Pfree :=
      (Finsupp.linearEquivFunOnFinite R R (Fin n)).trans (Submodule.quotEquivOfEqBot ⊥ rfl).symm
    let eSplit : PresMod P ≃ₗ[R] PresMod Pfree × PresMod Qtor :=
      e.trans (eFree.prodCongr (eDir.trans eTor.symm))
    have hP_eq : g0Class P = g0Class Pfree := by
      have hrel := g0Class_exact
        (eSplit.symm.toLinearMap.comp (LinearMap.inl R (PresMod Pfree) (PresMod Qtor)))
        ((LinearMap.snd R (PresMod Pfree) (PresMod Qtor)).comp eSplit.toLinearMap)
        (eSplit.symm.injective.comp (fun a b h => by simpa using congrArg Prod.fst h))
        (by
          ext x
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearMap.snd_apply, LinearMap.mem_range, LinearMap.inl_apply]
          constructor
          · intro hx
            refine ⟨(eSplit x).1, ?_⟩
            apply eSplit.injective
            rw [eSplit.apply_symm_apply]
            exact Prod.ext rfl hx.symm
          · rintro ⟨y, rfl⟩; simp)
        (Prod.snd_surjective.comp eSplit.surjective)
      rw [htor0, add_zero] at hrel
      exact hrel.symm
    rw [hP_eq, g0Class_free n]
    dsimp only [invZ]
    rw [zmultiplesHom_apply, map_zsmul, htoZ_one, smul_eq_mul, mul_one]
  have hleft : ∀ x : G0Pres R, invZ (toZ x) = x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      induction a using FreeAbelianGroup.induction_on with
      | zero => simp
      | of P => exact (hgen P).symm
      | neg P ih =>
        rw [QuotientAddGroup.mk_neg, map_neg, map_neg, ih]
      | add a b iha ihb =>
        rw [QuotientAddGroup.mk_add, map_add, map_add, iha, ihb]
  refine ⟨{ toFun := toZ, invFun := invZ, left_inv := hleft, right_inv := hright,
            map_add' := map_add toZ }, htoZ_one⟩

lemma part2 (GD GU GV GUV GC GCU GCV GCUV : Type u)
    [AddCommGroup GD] [AddCommGroup GU] [AddCommGroup GV] [AddCommGroup GUV]
    [AddCommGroup GC] [AddCommGroup GCU] [AddCommGroup GCV] [AddCommGroup GCUV]
    (iD : GD →+ GU × GV) (dD : GU × GV →+ GUV)
    (iC : GC →+ GCU × GCV) (dC : GCU × GCV →+ GCUV)
    (fD : GD →+ GC) (fU : GU →+ GCU) (fV : GV →+ GCV) (fUV : GUV →+ GCUV)
    (hiD : Function.Injective iD) (hexD : dD.ker = iD.range)
    (hiC : Function.Injective iC) (hexC : dC.ker = iC.range)
    (hcomm1 : ∀ x : GD, iC (fD x) = (fU (iD x).1, fV (iD x).2))
    (hcomm2 : ∀ p : GU × GV, dC (fU p.1, fV p.2) = fUV (dD p))
    (hfU : Function.Bijective fU) (hfV : Function.Bijective fV)
    (hfUV : Function.Bijective fUV) :
    Function.Bijective fD := by
  constructor
  · intro x y hxy
    apply hiD
    have h1 := hcomm1 x
    have h2 := hcomm1 y
    rw [hxy] at h1
    have heq := h1.symm.trans h2
    exact Prod.ext (hfU.1 (congrArg Prod.fst heq)) (hfV.1 (congrArg Prod.snd heq))
  · intro c
    obtain ⟨u, hu⟩ := hfU.2 (iC c).1
    obtain ⟨v, hv⟩ := hfV.2 (iC c).2
    have hker : dD (u, v) = 0 := by
      apply hfUV.1
      rw [map_zero, ← hcomm2 (u, v), hu, hv]
      exact (AddMonoidHom.mem_ker.mp (hexC.symm ▸ ⟨c, rfl⟩))
    obtain ⟨x, hx⟩ := (hexD ▸ (AddMonoidHom.mem_ker.mpr hker) : (u, v) ∈ iD.range)
    refine ⟨x, ?_⟩
    apply hiC
    rw [hcomm1 x, hx, hu, hv]

lemma part3 (GD GC : Type u) [AddCommGroup GD] [AddCommGroup GC]
    (f : GD →+ GC) (s : GC →+ GD) (hsec : s.comp f = AddMonoidHom.id GD) :
    Function.Injective f := by
  intro x y hxy
  have h := congrArg s hxy
  have hx : s (f x) = x := congrArg (fun g : GD →+ GD => g x) hsec
  have hy : s (f y) = y := congrArg (fun g : GD →+ GD => g y) hsec
  rwa [hx, hy] at h

lemma part4 (k : Type u) [Field k] : ¬ HasO2TorsorSection k := by
  rintro ⟨f₀, f₁, h⟩
  have hm := h (-1)
  norm_num at hm

end OMA375138

theorem OMA.solution : type_of% @OMA.S_mo_375138.main :=
  ⟨OMA375138.part1, OMA375138.part2, OMA375138.part3, OMA375138.part4⟩
