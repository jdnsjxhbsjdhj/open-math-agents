import OMAStatements.S_mo_477036

open OMA.S_mo_477036

section Helpers

private lemma projA_surj {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) (hg : Function.Surjective g) :
    Function.Surjective (projA f g) := by
  intro a
  obtain ⟨b, hb⟩ := hg (f a)
  exact ⟨⟨(a, b), hb.symm⟩, rfl⟩

private lemma projB_surj {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) (hf : Function.Surjective f) :
    Function.Surjective (projB f g) := by
  intro b
  obtain ⟨a, ha⟩ := hf (g b)
  exact ⟨⟨(a, b), ha⟩, rfl⟩

private lemma proj_comm {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) :
    f.comp (projA f g) = g.comp (projB f g) := by
  ext r
  exact r.2

private lemma fiber_univ {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C)
    (T : Type) [CommRing T] (φ : T →+* A) (ψ : T →+* B)
    (h : f.comp φ = g.comp ψ) :
    ∃! θ : T →+* FiberRing f g, (projA f g).comp θ = φ ∧ (projB f g).comp θ = ψ := by
  refine ⟨{
    toFun := fun t => ⟨(φ t, ψ t), by change f (φ t) = g (ψ t); exact RingHom.congr_fun h t⟩
    map_one' := by ext <;> simp
    map_mul' := fun x y => by ext <;> simp
    map_zero' := by ext <;> simp
    map_add' := fun x y => by ext <;> simp
  }, ⟨by ext t; rfl, by ext t; rfl⟩, ?_⟩
  intro θ ⟨hA, hB⟩
  ext t
  · exact RingHom.congr_fun hA t
  · exact RingHom.congr_fun hB t

private lemma ideals_props {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) :
    idealA f g ⊓ idealB f g = ⊥ ∧
    idealA f g * idealB f g = ⊥ ∧
    idealA f g ⊔ idealB f g = idealC f g := by
  have hinf : idealA f g ⊓ idealB f g = ⊥ := by
    rw [eq_bot_iff]
    intro r ⟨hrA, hrB⟩
    rw [Ideal.mem_bot]
    exact Subtype.ext (Prod.ext hrA hrB)
  have hmul : idealA f g * idealB f g = ⊥ := by
    rw [eq_bot_iff]
    exact le_trans Ideal.mul_le_inf (le_of_eq hinf)
  have hsup : idealA f g ⊔ idealB f g = idealC f g := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro r hr
        change f (projA f g r) = 0
        rw [show projA f g r = 0 from hr, map_zero]
      · intro r hr
        change f r.1.1 = 0
        have hfg : f r.1.1 = g r.1.2 := r.2
        have hrb : r.1.2 = 0 := hr
        rw [hfg, hrb, map_zero]
    · intro r hr
      change f r.1.1 = 0 at hr
      have hfg : f r.1.1 = g r.1.2 := r.2
      have hgb : g r.1.2 = 0 := by rw [← hfg, hr]
      have h1 : (⟨(0, r.1.2), by change f 0 = g r.1.2; simp [hgb]⟩ : FiberRing f g) ∈ idealA f g := rfl
      have h2 : (⟨(r.1.1, 0), by change f r.1.1 = g 0; simp [hr]⟩ : FiberRing f g) ∈ idealB f g := rfl
      have hsum : (⟨(0, r.1.2), by change f 0 = g r.1.2; simp [hgb]⟩ : FiberRing f g) +
          ⟨(r.1.1, 0), by change f r.1.1 = g 0; simp [hr]⟩ = r := by
        ext <;> simp
      rw [← hsum]
      exact Submodule.add_mem_sup h1 h2
  exact ⟨hinf, hmul, hsup⟩

private lemma mayer_vietoris {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) (hf : Function.Surjective f) :
    Function.Injective (fun r : FiberRing f g => r.1) ∧
    (∀ p : A × B, f p.1 - g p.2 = 0 ↔ ∃ r : FiberRing f g, r.1 = p) ∧
    Function.Surjective (fun p : A × B => f p.1 - g p.2) ∧
    (∀ (r : FiberRing f g) (p : A × B),
      f (r.1.1 * p.1) - g (r.1.2 * p.2) = projC f g r * (f p.1 - g p.2)) := by
  refine ⟨Subtype.val_injective, ?_, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      exact ⟨⟨p, sub_eq_zero.mp hp⟩, rfl⟩
    · rintro ⟨r, rfl⟩
      exact sub_eq_zero.mpr r.2
  · intro c
    obtain ⟨a, ha⟩ := hf c
    exact ⟨(a, 0), by simp [ha]⟩
  · intro r p
    change f (r.1.1 * p.1) - g (r.1.2 * p.2) = f r.1.1 * (f p.1 - g p.2)
    rw [map_mul, map_mul, ← r.2]
    ring

private lemma unique_descended_module {R S M : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (π : R →+* S)
    (hπ : Function.Surjective π)
    (hann : ∀ r ∈ RingHom.ker π, ∀ m : M, r • m = 0) :
    UniqueDescendedModule π (M := M) := by
  have hwell : ∀ r₁ r₂ : R, π r₁ = π r₂ → ∀ m : M, r₁ • m = r₂ • m := by
    intro r₁ r₂ heq m
    have hker : r₁ - r₂ ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, heq, sub_self]
    have h0 := hann (r₁ - r₂) hker m
    rw [sub_smul] at h0
    exact sub_eq_zero.mp h0
  let lift : S → R := fun s => Classical.choose (hπ s)
  have hlift : ∀ s : S, π (lift s) = s := fun s => Classical.choose_spec (hπ s)
  let inst : Module S M := {
    smul := fun s m => lift s • m
    one_smul := fun m => by
      change lift 1 • m = m
      rw [hwell (lift 1) 1 (by rw [hlift, map_one]) m, one_smul]
    mul_smul := fun s₁ s₂ m => by
      change lift (s₁ * s₂) • m = lift s₁ • (lift s₂ • m)
      rw [hwell _ (lift s₁ * lift s₂) (by rw [hlift, map_mul, hlift, hlift]) m, mul_smul]
    smul_zero := fun s => smul_zero (lift s)
    smul_add := fun s x y => smul_add (lift s) x y
    add_smul := fun s₁ s₂ m => by
      change lift (s₁ + s₂) • m = lift s₁ • m + lift s₂ • m
      rw [hwell _ (lift s₁ + lift s₂) (by rw [hlift, map_add, hlift, hlift]) m, add_smul]
    zero_smul := fun m => by
      change lift 0 • m = 0
      rw [hwell _ 0 (by rw [hlift, map_zero]) m, zero_smul]
  }
  refine ⟨inst, ?_, ?_⟩
  · intro r m
    exact hwell (lift (π r)) r (hlift (π r)) m
  · intro inst' hinst'
    ext s m
    obtain ⟨r, rfl⟩ := hπ s
    change @SMul.smul S M inst'.toSMul (π r) m = lift (π r) • m
    rw [hinst' r m]
    exact (hwell (lift (π r)) r (hlift (π r)) m).symm

private lemma part2_all {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      (φ : M →+ N),
      (∀ (r : FiberRing f g) (m : M), φ (projA f g r • m) = projA f g r • φ m) →
      ∀ (a : A) (m : M), φ (a • m) = a • φ m) ∧
    (∀ (M : Type) [AddCommGroup M] [Module (FiberRing f g) M],
      ((∀ r ∈ idealA f g, ∀ m : M, r • m = 0) ∧ (∀ r ∈ idealB f g, ∀ m : M, r • m = 0)) ↔
        (∀ r ∈ idealC f g, ∀ m : M, r • m = 0)) ∧
    (∀ (M : Type) [AddCommGroup M] [Module (FiberRing f g) M],
      (∀ r ∈ idealC f g, ∀ m : M, r • m = 0) →
      UniqueDescendedModule (projC f g) (M := M)) ∧
    (∀ (M : Type) [AddCommGroup M] [Module (FiberRing f g) M],
      let N : Submodule (FiberRing f g) M := idealA f g • ⊤
      (∀ r ∈ idealB f g, ∀ x : N, r • x = 0) ∧
      UniqueDescendedModule (projB f g) (M := N) ∧
      (∀ r ∈ idealA f g, ∀ x : M ⧸ N, r • x = 0) ∧
      UniqueDescendedModule (projA f g) (M := M ⧸ N) ∧
      Function.Injective N.subtype ∧
      Function.Surjective (Submodule.mkQ N) ∧
      LinearMap.ker (Submodule.mkQ N) = LinearMap.range N.subtype) := by
  have hpA := projA_surj f g hg
  have hpB := projB_surj f g hf
  have hpC : Function.Surjective (projC f g) := hf.comp hpA
  obtain ⟨_, hmul, hsup⟩ := ideals_props f g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N _ _ _ _ φ hφ a m
    obtain ⟨r, rfl⟩ := hpA a
    exact hφ r m
  · intro M _ _
    constructor
    · rintro ⟨hA, hB⟩ r hr m
      rw [← hsup, Submodule.mem_sup] at hr
      obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := hr
      rw [add_smul, hA r₁ hr₁ m, hB r₂ hr₂ m, add_zero]
    · intro hC
      refine ⟨fun r hr m => hC r ?_ m, fun r hr m => hC r ?_ m⟩
      · rw [← hsup]; exact Ideal.mem_sup_left hr
      · rw [← hsup]; exact Ideal.mem_sup_right hr
  · intro M _ _ hC
    exact unique_descended_module (projC f g) hpC hC
  · intro M _ _
    dsimp only
    set N : Submodule (FiberRing f g) M := idealA f g • ⊤
    have hJ_ann : ∀ r ∈ idealB f g, ∀ x : N, r • x = 0 := by
      intro r hr x
      apply Subtype.ext
      change r • (x : M) = 0
      have hx : (x : M) ∈ idealA f g • (⊤ : Submodule (FiberRing f g) M) := x.2
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha m _
        have hzero : a * r = 0 := by
          have : a * r ∈ idealA f g * idealB f g := Ideal.mul_mem_mul ha hr
          rw [hmul, Ideal.mem_bot] at this
          exact this
        rw [smul_smul, mul_comm, hzero, zero_smul]
      · intro x₁ x₂ h₁ h₂
        rw [smul_add, h₁, h₂, add_zero]
    have hI_ann : ∀ r ∈ idealA f g, ∀ x : M ⧸ N, r • x = 0 := by
      intro r hr x
      refine Quotient.inductionOn' x ?_
      intro m
      change Submodule.mkQ N (r • m) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    refine ⟨hJ_ann, unique_descended_module (projB f g) hpB hJ_ann,
            hI_ann, unique_descended_module (projA f g) hpA hI_ann,
            Subtype.val_injective, Submodule.mkQ_surjective N, ?_⟩
    rw [Submodule.ker_mkQ, Submodule.range_subtype]

private lemma ev0_surj (k : Type) [Field k] : Function.Surjective (ev0 k) := by
  intro c
  exact ⟨Polynomial.C c, by simp [ev0]⟩

private lemma poly_eval_zero_iff_X_dvd {k : Type} [Field k] (p : Polynomial k) :
    Polynomial.eval 0 p = 0 ↔ Polynomial.X ∣ p := by
  rw [Polynomial.X_dvd_iff, ← Polynomial.coeff_zero_eq_eval_zero]

private lemma nodal_ker_projA (k : Type) [Field k] (r : NodalRing k) :
    projA (ev0 k) (ev0 k) r = 0 ↔ r ∈ LinearMap.range (nodalDiff k 0) := by
  constructor
  · intro hr
    have hp : r.1.1 = 0 := hr
    have hq0 : Polynomial.eval 0 r.1.2 = 0 := by
      have h : Polynomial.eval 0 r.1.1 = Polynomial.eval 0 r.1.2 := r.2
      rw [hp, Polynomial.eval_zero] at h
      exact h.symm
    obtain ⟨q, hq⟩ := (poly_eval_zero_iff_X_dvd r.1.2).mp hq0
    let s : NodalRing k := ⟨(Polynomial.C (Polynomial.eval 0 q), q), by
      change ev0 k (Polynomial.C (Polynomial.eval 0 q)) = ev0 k q; simp [ev0]⟩
    refine ⟨s, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change (0 : Polynomial k) * Polynomial.C (Polynomial.eval 0 q) = r.1.1
      rw [zero_mul, hp]
    · change Polynomial.X * q = r.1.2
      exact hq.symm
  · rintro ⟨s, rfl⟩
    change (0 : Polynomial k) * s.1.1 = 0
    exact zero_mul _

private lemma nodal_ker_mulY (k : Type) [Field k] (r : NodalRing k) :
    nodalY k * r = 0 ↔ ∃ s : NodalRing k, nodalX k * s = r := by
  constructor
  · intro hr
    have hq : Polynomial.X * r.1.2 = 0 := congrArg (fun x : NodalRing k => x.1.2) hr
    have hr2 : r.1.2 = 0 := (mul_eq_zero.mp hq).resolve_left Polynomial.X_ne_zero
    have hp0 : Polynomial.eval 0 r.1.1 = 0 := by
      have h : Polynomial.eval 0 r.1.1 = Polynomial.eval 0 r.1.2 := r.2
      rw [hr2, Polynomial.eval_zero] at h
      exact h
    obtain ⟨p, hp⟩ := (poly_eval_zero_iff_X_dvd r.1.1).mp hp0
    let s : NodalRing k := ⟨(p, Polynomial.C (Polynomial.eval 0 p)), by
      change ev0 k p = ev0 k (Polynomial.C (Polynomial.eval 0 p)); simp [ev0]⟩
    refine ⟨s, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change Polynomial.X * p = r.1.1
      exact hp.symm
    · change (0 : Polynomial k) * Polynomial.C (Polynomial.eval 0 p) = r.1.2
      rw [zero_mul, hr2]
  · rintro ⟨s, rfl⟩
    apply Subtype.ext
    apply Prod.ext <;> simp [nodalX, nodalY]

private lemma nodal_ker_mulX (k : Type) [Field k] (r : NodalRing k) :
    nodalX k * r = 0 ↔ ∃ s : NodalRing k, nodalY k * s = r := by
  constructor
  · intro hr
    have hp : Polynomial.X * r.1.1 = 0 := congrArg (fun x : NodalRing k => x.1.1) hr
    have hr1 : r.1.1 = 0 := (mul_eq_zero.mp hp).resolve_left Polynomial.X_ne_zero
    have hq0 : Polynomial.eval 0 r.1.2 = 0 := by
      have h : Polynomial.eval 0 r.1.1 = Polynomial.eval 0 r.1.2 := r.2
      rw [hr1, Polynomial.eval_zero] at h
      exact h.symm
    obtain ⟨q, hq⟩ := (poly_eval_zero_iff_X_dvd r.1.2).mp hq0
    let s : NodalRing k := ⟨(Polynomial.C (Polynomial.eval 0 q), q), by
      change ev0 k (Polynomial.C (Polynomial.eval 0 q)) = ev0 k q; simp [ev0]⟩
    refine ⟨s, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change (0 : Polynomial k) * Polynomial.C (Polynomial.eval 0 q) = r.1.1
      rw [zero_mul, hr1]
    · change Polynomial.X * q = r.1.2
      exact hq.symm
  · rintro ⟨s, rfl⟩
    apply Subtype.ext
    apply Prod.ext <;> simp [nodalX, nodalY]

private lemma nodal_exact (k : Type) [Field k] (n : ℕ) :
    LinearMap.ker (nodalDiff k n) = LinearMap.range (nodalDiff k (n + 1)) := by
  ext r
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
    simp only [LinearMap.mem_ker, LinearMap.mem_range, nodalDiff, if_pos hn, if_neg hn1,
      LinearMap.mulLeft_apply]
    exact nodal_ker_mulY k r
  · have hn1 : Even (n + 1) := by rwa [Nat.even_add_one]
    simp only [LinearMap.mem_ker, LinearMap.mem_range, nodalDiff, if_neg hn, if_pos hn1,
      LinearMap.mulLeft_apply]
    exact nodal_ker_mulX k r

private lemma nodalDiffC_eq_zero (k : Type) [Field k] (n : ℕ) :
    nodalDiffC k n = 0 := by
  apply LinearMap.ext
  intro x
  simp only [nodalDiffC, LinearMap.mulLeft_apply, LinearMap.zero_apply]
  split_ifs
  · change Polynomial.eval (0 : k) (0 : Polynomial k) * x = 0
    simp
  · change Polynomial.eval (0 : k) (Polynomial.X : Polynomial k) * x = 0
    simp

private lemma homologyC_equiv (k : Type) [Field k] (n : ℕ) :
    Nonempty (HomologyAt k (nodalDiffC k) n ≃ₗ[k] k) := by
  have hout : chainOut k (nodalDiffC k) n = 0 := by
    cases n with
    | zero => rfl
    | succ m => exact nodalDiffC_eq_zero k m
  have hin : nodalDiffC k n = 0 := nodalDiffC_eq_zero k n
  have hker : LinearMap.ker (chainOut k (nodalDiffC k) n) = ⊤ := by
    rw [hout, LinearMap.ker_zero]
  have hcomap : (LinearMap.range (nodalDiffC k n)).comap
      (LinearMap.ker (chainOut k (nodalDiffC k) n)).subtype = ⊥ := by
    rw [hin, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  let e1 : HomologyAt k (nodalDiffC k) n ≃ₗ[k] LinearMap.ker (chainOut k (nodalDiffC k) n) :=
    (Submodule.quotEquivOfEq _ _ hcomap).trans (Submodule.quotEquivOfEqBot _ rfl)
  let e2 : LinearMap.ker (chainOut k (nodalDiffC k) n) ≃ₗ[k] (⊤ : Submodule k k) :=
    LinearEquiv.ofEq _ _ hker
  exact ⟨e1.trans (e2.trans Submodule.topEquiv)⟩

private lemma nodalDiffB_even (k : Type) [Field k] (m : ℕ) :
    ∀ p : Polynomial k, nodalDiffB k (2 * m) p = Polynomial.X * p := by
  intro p
  simp [nodalDiffB, projB, nodalY]

private lemma nodalDiffB_odd (k : Type) [Field k] (m : ℕ) :
    nodalDiffB k (2 * m + 1) = 0 := by
  ext p
  simp [nodalDiffB, projB, nodalX]

private lemma homologyB_even (k : Type) [Field k] (m : ℕ) :
    Nonempty (HomologyAt k (nodalDiffB k) (2 * m) ≃ₗ[k] k) := by
  have hout : chainOut k (nodalDiffB k) (2 * m) = 0 := by
    cases m with
    | zero => rfl
    | succ j =>
      have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [hidx]
      exact nodalDiffB_odd k j
  have hker : LinearMap.ker (chainOut k (nodalDiffB k) (2 * m)) = ⊤ := by
    rw [hout, LinearMap.ker_zero]
  let evLin : Polynomial k →ₗ[k] k := Polynomial.lcoeff k 0
  have hev_ker : LinearMap.ker evLin = LinearMap.range (nodalDiffB k (2 * m)) := by
    ext p
    simp only [LinearMap.mem_ker, LinearMap.mem_range, evLin, Polynomial.lcoeff_apply]
    constructor
    · intro hp
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hp
      exact ⟨q, by rw [nodalDiffB_even k m q, hq]⟩
    · rintro ⟨q, rfl⟩
      rw [nodalDiffB_even k m q]
      exact Polynomial.X_dvd_iff.mp (dvd_mul_right Polynomial.X q)
  have hev_surj : Function.Surjective evLin := by
    intro c
    exact ⟨Polynomial.C c, by simp [evLin]⟩
  let fTop : LinearMap.ker (chainOut k (nodalDiffB k) (2 * m)) ≃ₗ[k] Polynomial k :=
    (LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv
  let q_eq_top : HomologyAt k (nodalDiffB k) (2 * m) ≃ₗ[k]
      Polynomial k ⧸ LinearMap.range (nodalDiffB k (2 * m)) :=
    Submodule.Quotient.equiv _ _ fTop (by
      ext p
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hp
        exact ⟨⟨p, by rw [hker]; trivial⟩, hp, rfl⟩)
  let e_ev : (Polynomial k ⧸ LinearMap.range (nodalDiffB k (2 * m))) ≃ₗ[k] k :=
    (Submodule.quotEquivOfEq _ _ hev_ker.symm).trans (evLin.quotKerEquivOfSurjective hev_surj)
  exact ⟨q_eq_top.trans e_ev⟩

private lemma homologyB_odd (k : Type) [Field k] (m : ℕ) :
    Subsingleton (HomologyAt k (nodalDiffB k) (2 * m + 1)) := by
  have hsub : Subsingleton (LinearMap.ker (chainOut k (nodalDiffB k) (2 * m + 1))) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx0 : (x : Polynomial k) = 0 := by
      have h := x.2
      change nodalDiffB k (2 * m) (x : Polynomial k) = 0 at h
      rw [nodalDiffB_even k m] at h
      exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
    have hy0 : (y : Polynomial k) = 0 := by
      have h := y.2
      change nodalDiffB k (2 * m) (y : Polynomial k) = 0 at h
      rw [nodalDiffB_even k m] at h
      exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
    rw [hx0, hy0]
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂' a b fun x y => ?_
  exact congrArg _ (hsub.elim x y)

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_477036.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C _ _ _ f g hf hg
    exact ⟨projA_surj f g hg, projB_surj f g hf, proj_comm f g,
           fiber_univ f g, ideals_props f g, mayer_vietoris f g hf⟩
  · intro A B C _ _ _ f g hf hg
    exact part2_all f g hf hg
  · intro k _
    exact ⟨projA_surj (ev0 k) (ev0 k) (ev0_surj k),
           nodal_ker_projA k, nodal_exact k,
           homologyC_equiv k, homologyB_even k, homologyB_odd k⟩
