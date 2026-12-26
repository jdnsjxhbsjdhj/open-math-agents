import OMAStatements.S_mo_359872
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

noncomputable section

namespace M359872

open OMA.S_mo_359872 MulOpposite TensorProduct
/-! ### Section 1: Algebra transport, nilpotent Nakayama, projectivity, and triangular rank -/

lemma isSuperfluous_of_le_smul {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    (J : Ideal R) {t : ℕ}
    (ht : ∀ l : List R, l.length = t → (∀ r ∈ l, r ∈ J) → l.prod = 0)
    {N : Submodule R P} (hN : N ≤ J • (⊤ : Submodule R P)) : IsSuperfluous N := by
  intro H hH
  have htop : J • (⊤ : Submodule R P) ⊔ H = ⊤ :=
    top_unique (hH ▸ sup_le_sup_right hN H)
  have hmem : ∀ p : P, ∃ u ∈ J • (⊤ : Submodule R P), p - u ∈ H := fun p => by
    rcases Submodule.mem_sup.mp (htop.symm ▸ (Submodule.mem_top : p ∈ ⊤)) with ⟨u, hu, h, hh, rfl⟩
    exact ⟨u, hu, by simpa using hh⟩
  have step : ∀ (k : ℕ) (l : List R), l.length + k = t → (∀ r ∈ l, r ∈ J) →
      ∀ p : P, l.prod • p ∈ H := by
    intro k
    induction k with
    | zero =>
      intro l hl hJ p
      rw [ht l (by omega) hJ, zero_smul]; exact H.zero_mem
    | succ k ih =>
      intro l hl hJ p
      rcases hmem p with ⟨u, hu, hsub⟩
      have hlu : l.prod • u ∈ H := by
        refine Submodule.smul_induction_on hu (fun r hr q _ => ?_) (fun a b ha hb => ?_)
        · rw [smul_smul, show l.prod * r = (l ++ [r]).prod by simp]
          refine ih (l ++ [r]) (by simp; omega) (fun x hx => ?_) q
          rcases List.mem_append.mp hx with hx | hx
          · exact hJ x hx
          · rw [List.mem_singleton.mp hx]; exact hr
        · rw [smul_add]; exact add_mem ha hb
      have hlp : l.prod • (p - u) ∈ H := H.smul_mem l.prod hsub
      rw [smul_sub] at hlp
      simpa using add_mem hlp hlu
  refine top_unique fun x _ => ?_
  simpa using step t [] (by simp) (fun _ h => nomatch h) x

lemma isMinimalSyzygy_congr_right {R M N N' : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] {k : ℕ}
    (h : IsMinimalSyzygy R k M N) (e : N' ≃ₗ[R] N) : IsMinimalSyzygy R k M N' := by
  cases k with
  | zero => exact ⟨e.trans h.some⟩
  | succ k =>
    rcases h with ⟨L, hAL, hML, P, hAP, hMP, f, h1, h2, ⟨e0⟩⟩
    let _ := hAL; let _ := hML; let _ := hAP; let _ := hMP
    exact ⟨L, hAL, hML, P, hAP, hMP, f, h1, h2, ⟨e.trans e0⟩⟩

/-- Pull back a minimal syzygy along a ring isomorphism `σ : R ≃+* S`. -/
lemma isMinimalSyzygy_pullback {R S : Type} [Ring R] [Ring S] (σ : R ≃+* S) :
    ∀ (k : ℕ) {MR NR : Type} [AddCommGroup MR] [Module R MR] [AddCommGroup NR] [Module R NR]
      {MS NS : Type} [AddCommGroup MS] [Module S MS] [AddCommGroup NS] [Module S NS]
      (eM : MR ≃+ MS), (∀ (r : R) (x : MR), eM (r • x) = σ r • eM x) →
      ∀ (eN : NR ≃+ NS), (∀ (r : R) (x : NR), eN (r • x) = σ r • eN x) →
      IsMinimalSyzygy S k MS NS → IsMinimalSyzygy R k MR NR
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, eM, hM, eN, hN, ⟨φ⟩ =>
      ⟨{ toAddEquiv := eN.trans (φ.toAddEquiv.trans eM.symm)
         map_smul' := fun r x => eM.injective <| by
           change eM (eM.symm (φ (eN (r • x)))) = eM (r • eM.symm (φ (eN x)))
           rw [eM.apply_symm_apply, hN, hM, eM.apply_symm_apply]
           exact φ.map_smul (σ r) (eN x) }⟩
  | k + 1, _, _, _, _, _, _, _, _, _, _, _, _, eM, hM, eN, hN,
      ⟨L, hAL, hML, P, hAP, hMP, f, hk, ⟨hProj, hSurj, hSup⟩, ⟨φ⟩⟩ => by
      let _ := hAL; let _ := hML; let _ := hAP; let _ := hMP
      let mLR : Module R L := Module.compHom L σ.toRingHom
      let mPR : Module R P := Module.compHom P σ.toRingHom
      let fR : @LinearMap R R _ _ (RingHom.id R) P L hAP.toAddCommMonoid hAL.toAddCommMonoid
          mPR mLR :=
        @LinearMap.mk R R _ _ (RingHom.id R) P L hAP.toAddCommMonoid hAL.toAddCommMonoid mPR mLR
          f.toAddHom (fun r p => f.map_smul (σ r) p)
      have hkR : @IsMinimalSyzygy R _ k _ _ _ L hAL mLR :=
        @isMinimalSyzygy_pullback R S _ _ σ k _ L _ _ hAL mLR _ L _ _ hAL hML
          eM hM (AddEquiv.refl L) (fun _ _ => rfl) hk
      have hProjR : @Module.Projective R _ P hAP.toAddCommMonoid mPR := by
        let _ : Module R P := mPR
        refine Module.Projective.of_lifting_property' fun {E F} hAE hAF hME hMF g p hg => ?_
        let mES : Module S E := Module.compHom E σ.symm.toRingHom
        let mFS : Module S F := Module.compHom F σ.symm.toRingHom
        let gS : @LinearMap S S _ _ (RingHom.id S) E F hAE hAF
            mES mFS :=
          @LinearMap.mk S S _ _ (RingHom.id S) E F hAE hAF mES mFS
            g.toAddHom (fun s x => g.map_smul (σ.symm s) x)
        let pS : @LinearMap S S _ _ (RingHom.id S) P F hAP.toAddCommMonoid hAF
            hMP mFS :=
          @LinearMap.mk S S _ _ (RingHom.id S) P F hAP.toAddCommMonoid hAF hMP mFS
            p.toAddHom (fun s x => by
              have h1 : p (σ.symm s • x) = σ.symm s • p x := p.map_smul (σ.symm s) x
              have h2 : (σ.symm s : R) • x = s • x := by
                change σ (σ.symm s) • x = s • x; rw [σ.apply_symm_apply]
              rw [← h2]; exact h1)
        obtain ⟨lS, hlS⟩ :=
          letI : Module S E := mES
          letI : Module S F := mFS
          Module.projective_lifting_property gS pS hg
        let lR : P →ₗ[R] E :=
          { toFun := fun x => lS x
            map_add' := fun x y => lS.map_add x y
            map_smul' := fun r x => by
              have h1 : lS (σ r • x) = @SMul.smul S E mES.toSMul (σ r) (lS x) :=
                lS.map_smul (σ r) x
              change lS (σ r • x) = r • lS x
              rw [h1]; change σ.symm (σ r) • lS x = r • lS x; rw [σ.symm_apply_apply] }
        refine ⟨lR, LinearMap.ext fun x => LinearMap.congr_fun hlS x⟩
      have hSupR : @IsSuperfluous R P _ hAP mPR
          (letI : Module R P := mPR; letI : Module R L := mLR; LinearMap.ker fR) := by
        let _ : Module R P := mPR
        let _ : Module R L := mLR
        intro H hH
        let HS : Submodule S P :=
          { carrier := H.carrier
            add_mem' := H.add_mem'
            zero_mem' := H.zero_mem'
            smul_mem' := fun s x hx => by
              have h1 := H.smul_mem (σ.symm s) hx
              change σ (σ.symm s) • x ∈ H.carrier at h1
              rwa [σ.apply_symm_apply] at h1 }
        have htopS : LinearMap.ker f ⊔ HS = ⊤ := top_unique fun x _ => by
          rcases Submodule.mem_sup.mp (hH ▸ Submodule.mem_top : x ∈ LinearMap.ker fR ⊔ H)
            with ⟨u, hu, v, hv, rfl⟩
          exact Submodule.mem_sup.mpr ⟨u, hu, v, hv, rfl⟩
        have hHS := hSup HS htopS
        exact top_unique fun x _ => (Submodule.eq_top_iff'.mp hHS x : x ∈ HS)
      refine ⟨L, hAL, mLR, P, hAP, mPR, fR, hkR, ⟨hProjR, hSurj, hSupR⟩, ?_⟩
      let _ : Module R P := mPR
      let _ : Module R L := mLR
      exact ⟨{ toFun := fun x => ⟨(φ (eN x)).1, (φ (eN x)).2⟩
               invFun := fun y => eN.symm (φ.symm ⟨y.1, y.2⟩)
               left_inv := fun x => by change eN.symm (φ.symm (φ (eN x))) = x; simp
               right_inv := fun y => Subtype.ext (by change (φ (eN (eN.symm (φ.symm ⟨y.1, y.2⟩)))).1 = y.1; simp)
               map_add' := fun x y => by ext; simp [map_add]
               map_smul' := fun r x => by
                 ext
                 change (φ (eN (r • x))).1 = σ r • (φ (eN x)).1
                 rw [hN, φ.map_smul]; rfl }⟩

lemma isMinimalSyzygy_of_algEquiv {K A B : Type} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] (φ : A ≃ₐ[K] B) (k : ℕ)
    (h : IsMinimalSyzygy (EnvelopingAlgebra K B) k (DualBimodule K B) (RegularBimodule B)) :
    IsMinimalSyzygy (EnvelopingAlgebra K A) k (DualBimodule K A) (RegularBimodule A) := by
  let φop : Aᵐᵒᵖ ≃ₐ[K] Bᵐᵒᵖ :=
    { toFun := fun x => op (φ x.unop)
      invFun := fun y => op (φ.symm y.unop)
      left_inv := fun x => unop_injective (φ.symm_apply_apply x.unop)
      right_inv := fun y => unop_injective (φ.apply_symm_apply y.unop)
      map_mul' := fun x y => unop_injective (φ.map_mul y.unop x.unop)
      map_add' := fun x y => unop_injective (φ.map_add x.unop y.unop)
      commutes' := fun c => unop_injective (φ.commutes c) }
  let σ : EnvelopingAlgebra K A ≃+* EnvelopingAlgebra K B :=
    (Algebra.TensorProduct.congr φ φop).toRingEquiv
  let eD : DualBimodule K A ≃+ DualBimodule K B :=
    { toFun := fun f : Module.Dual K A => f.comp φ.symm.toLinearMap
      invFun := fun g : Module.Dual K B => g.comp φ.toLinearMap
      left_inv := fun f : Module.Dual K A => LinearMap.ext fun x => congrArg f (φ.symm_apply_apply x)
      right_inv := fun g : Module.Dual K B => LinearMap.ext fun y => congrArg g (φ.apply_symm_apply y)
      map_add' := fun _ _ => rfl }
  have hD : ∀ (r : EnvelopingAlgebra K A) (f : DualBimodule K A), eD (r • f) = σ r • eD f := by
    intro r
    refine TensorProduct.induction_on r
      (fun f => by
        have h1 : (0 : EnvelopingAlgebra K A) • f = 0 := by
          change dualBimoduleAction K A 0 f = 0; rw [map_zero]; rfl
        have h2 : (0 : EnvelopingAlgebra K B) • eD f = 0 := by
          change dualBimoduleAction K B 0 (eD f) = 0; rw [map_zero]; rfl
        rw [h1, map_zero, map_zero, h2])
      (fun a b f => ?_)
      (fun r₁ r₂ h₁ h₂ f => by rw [add_smul, map_add, h₁, h₂, map_add, add_smul])
    let f' : Module.Dual K A := f
    let lhs : Module.Dual K B := eD ((a ⊗ₜ[K] b : EnvelopingAlgebra K A) • f)
    let rhs : Module.Dual K B := σ (a ⊗ₜ[K] b) • eD f
    show lhs = rhs
    refine LinearMap.ext fun y => ?_
    have hl : lhs y = f' (b.unop * (φ.symm y * a)) := by
      change (dualBimoduleAction K A (a ⊗ₜ[K] b) f') (φ.symm y) = _
      simp [dualBimoduleAction, dualLeftAlgHom, dualRightAlgHom]
    have hr : rhs y = f' (φ.symm (φ b.unop * (y * φ a))) := by
      change (dualBimoduleAction K B (φ a ⊗ₜ[K] op (φ b.unop)) (f'.comp φ.symm.toLinearMap)) y = _
      simp [dualBimoduleAction, dualLeftAlgHom, dualRightAlgHom]
    rw [hl, hr]; simp only [map_mul, φ.symm_apply_apply]
  let eR : RegularBimodule A ≃+ RegularBimodule B := φ.toLinearEquiv.toAddEquiv
  have hR : ∀ (r : EnvelopingAlgebra K A) (x : RegularBimodule A), eR (r • x) = σ r • eR x := by
    intro r
    refine TensorProduct.induction_on r
      (fun x => by
        have h1 : (0 : EnvelopingAlgebra K A) • x = 0 := by
          change regularBimoduleAction K A 0 x = 0; rw [map_zero]; rfl
        have h2 : (0 : EnvelopingAlgebra K B) • eR x = 0 := by
          change regularBimoduleAction K B 0 (eR x) = 0; rw [map_zero]; rfl
        rw [h1, map_zero, map_zero, h2])
      (fun a b x => ?_)
      (fun r₁ r₂ h₁ h₂ x => by rw [add_smul, map_add, h₁, h₂, map_add, add_smul])
    let x' : A := x
    have hl : (eR ((a ⊗ₜ[K] b : EnvelopingAlgebra K A) • x) : B) = φ (a * (x' * b.unop)) := by
      change φ (regularBimoduleAction K A (a ⊗ₜ[K] b) x') = _
      simp [regularBimoduleAction, rightMulAlgHom]
    have hr : ((σ (a ⊗ₜ[K] b) • eR x : RegularBimodule B) : B) =
        φ a * (φ x' * φ b.unop) := by
      change regularBimoduleAction K B (φ a ⊗ₜ[K] op (φ b.unop)) (φ x') = _
      simp [regularBimoduleAction, rightMulAlgHom]
    exact hl.trans (by rw [hr, map_mul, map_mul])
  exact isMinimalSyzygy_pullback σ k eD hD eR hR h

/-- A minimal exact projective resolution of length `g ≥ 1` yields `IsMinimalSyzygy R g M N`. -/
lemma isMinimalSyzygy_of_resolution {R M N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (J : Ideal R) {t : ℕ} (ht : ∀ l : List R, l.length = t → (∀ r ∈ l, r ∈ J) → l.prod = 0)
    {m : ℕ} (hm : 1 ≤ m)
    (P : ℕ → Type) [∀ s, AddCommGroup (P s)] [∀ s, Module R (P s)]
    (hProj : ∀ s < 2 * m, Module.Projective R (P s))
    (ε : P 0 →ₗ[R] M) (hε : Function.Surjective ε)
    (δ : ∀ (s : ℕ), s + 1 < 2 * m → P (s + 1) →ₗ[R] P s)
    (hδJ : ∀ (s : ℕ) (hs : s + 1 < 2 * m), LinearMap.range (δ s hs) ≤ J • ⊤)
    (hEx0 : LinearMap.range (δ 0 (by omega)) = LinearMap.ker ε)
    (hExS : ∀ (s : ℕ) (hs : s + 2 < 2 * m),
      LinearMap.range (δ (s + 1) hs) = LinearMap.ker (δ s (by omega)))
    (ι : ∀ (s : ℕ), s + 2 = 2 * m → N →ₗ[R] P (s + 1))
    (hι : ∀ (s : ℕ) (hs : s + 2 = 2 * m), Function.Injective (ι s hs))
    (hιJ : ∀ (s : ℕ) (hs : s + 2 = 2 * m), LinearMap.range (ι s hs) ≤ J • ⊤)
    (hExEnd : ∀ (s : ℕ) (hs : s + 2 = 2 * m),
      LinearMap.range (ι s hs) = LinearMap.ker (δ s (by omega))) :
    IsMinimalSyzygy R (2 * m) M N := by
  have hKer0 : LinearMap.ker ε ≤ J • ⊤ := hEx0 ▸ hδJ 0 (by omega)
  have hKerS : ∀ (s : ℕ) (hs : s + 1 < 2 * m), LinearMap.ker (δ s hs) ≤ J • ⊤ := by
    intro s hs
    by_cases hlast : s + 2 = 2 * m
    · rw [← hExEnd s hlast]; exact hιJ s hlast
    · rw [← hExS s (by omega)]; exact hδJ (s + 1) (by omega)
  have h1 : IsMinimalSyzygy R 1 M (LinearMap.ker ε) :=
    ⟨M, inferInstance, inferInstance, P 0, inferInstance, inferInstance, ε,
      ⟨LinearEquiv.refl R M⟩,
      ⟨hProj 0 (by omega), hε, isSuperfluous_of_le_smul J ht hKer0⟩,
      ⟨LinearEquiv.refl R _⟩⟩
  have step : ∀ (s : ℕ) (hs : s + 1 < 2 * m),
      IsMinimalSyzygy R (s + 2) M (LinearMap.ker (δ s hs)) := by
    intro s
    induction s with
    | zero =>
      intro hs
      let f : P 1 →ₗ[R] LinearMap.ker ε := LinearMap.codRestrict (LinearMap.ker ε) (δ 0 hs)
        fun x => hEx0 ▸ LinearMap.mem_range_self _ x
      have hfS : Function.Surjective f := fun ⟨y, hy⟩ => by
        rw [← hEx0] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩
      have hfK : LinearMap.ker f = LinearMap.ker (δ 0 hs) := by
        ext x; exact Subtype.ext_iff
      exact ⟨LinearMap.ker ε, inferInstance, inferInstance, P 1, inferInstance, inferInstance, f,
        h1, ⟨hProj 1 (by omega), hfS, isSuperfluous_of_le_smul J ht (hfK ▸ hKerS 0 hs)⟩,
        ⟨LinearEquiv.ofEq _ _ hfK.symm⟩⟩
    | succ s ih =>
      intro hs
      have hs0 : s + 1 < 2 * m := by omega
      let K0 := LinearMap.ker (δ s hs0)
      let f : P (s + 2) →ₗ[R] K0 := LinearMap.codRestrict K0 (δ (s + 1) hs)
        fun x => by change _ ∈ LinearMap.ker (δ s hs0); rw [← hExS s hs]; exact LinearMap.mem_range_self _ x
      have hfS : Function.Surjective f := fun ⟨y, hy⟩ => by
        change y ∈ LinearMap.ker (δ s hs0) at hy
        rw [← hExS s hs] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩
      have hfK : LinearMap.ker f = LinearMap.ker (δ (s + 1) hs) := by
        ext x; exact Subtype.ext_iff
      exact ⟨K0, inferInstance, inferInstance, P (s + 2), inferInstance, inferInstance, f,
        ih hs0, ⟨hProj (s + 2) (by omega), hfS,
          isSuperfluous_of_le_smul J ht (hfK ▸ hKerS (s + 1) hs)⟩,
        ⟨LinearEquiv.ofEq _ _ hfK.symm⟩⟩
  have hfin : ∀ (k : ℕ) (he : (2 * m - 2) + 2 = k),
      IsMinimalSyzygy R k M (LinearMap.ker (δ (2 * m - 2) (by omega))) := by
    rintro _ rfl; exact step (2 * m - 2) (by omega)
  have hs : (2 * m - 2) + 2 = 2 * m := by omega
  exact isMinimalSyzygy_congr_right (hfin (2 * m) hs)
    ((LinearEquiv.ofInjective (ι (2 * m - 2) hs) (hι (2 * m - 2) hs)).trans
      (LinearEquiv.ofEq _ _ (hExEnd (2 * m - 2) hs)))

/-- Triangular rank bound: a subset of basis elements with nonzero diagonal entries and strictly
increasing rank `ρ` on off-diagonal support gives `P.card ≤ finrank K (range f)`. -/
lemma finrank_range_ge_of_tri {K S T : Type} [Field K]
    [Fintype S] [DecidableEq S] [Fintype T]
    (f : (S → K) →ₗ[K] (T → K)) (P : Finset S) (τ : S → T) (ρ : S → ℕ)
    (hdiag : ∀ s ∈ P, f (Pi.single s 1) (τ s) ≠ 0)
    (htri : ∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → f (Pi.single s 1) (τ s') ≠ 0 → ρ s < ρ s') :
    P.card ≤ Module.finrank K (LinearMap.range f) := by
  let g : P → LinearMap.range f := fun s => ⟨f (Pi.single s.1 1), LinearMap.mem_range_self f _⟩
  have hli : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    rcases hne with ⟨s₀, hs₀⟩
    classical
    let Q : Finset P := Finset.univ.filter fun s => c s ≠ 0
    have hQ : Q.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
    obtain ⟨s, hsQ, hmin⟩ := Q.exists_min_image (fun x : P => ρ x.1) hQ
    have hcs : c s ≠ 0 := (Finset.mem_filter.mp hsQ).2
    have heval : (∑ x : P, c x • f (Pi.single x.1 1)) (τ s.1) = 0 := by
      have := congrArg (fun v : LinearMap.range f => v.1 (τ s.1)) hc
      simpa [g] using this
    rw [Finset.sum_apply, Finset.sum_eq_single s] at heval
    · exact mul_ne_zero hcs (hdiag s.1 s.2) heval
    · intro x _ hxs
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hcx : c x = 0
      · simp [hcx]
      · have hle : ρ s.1 ≤ ρ x.1 := hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩)
        have hfz : f (Pi.single x.1 1) (τ s.1) = 0 := by
          by_contra hnz
          exact Nat.not_lt.mpr hle (htri x.1 x.2 s.1 s.2 (Subtype.coe_ne_coe.mpr hxs) hnz)
        simp [hfz]
    · intro h; exact absurd (Finset.mem_univ s) h
  have := LinearIndependent.fintype_card_le_finrank hli
  simpa [Fintype.card_coe] using this

lemma exact_of_comp_zero_and_ranks {K R U V W : Type} [Field K] [Ring R]
    [AddCommGroup U] [Module K U] [Module R U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [Module R V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [Module R W] [FiniteDimensional K W]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (fK : U →ₗ[K] V) (gK : V →ₗ[K] W) (hf : ∀ x, fK x = f x) (hg : ∀ x, gK x = g x)
    (hcomp : ∀ x, g (f x) = 0) {r₁ r₂ : ℕ}
    (hdim : Module.finrank K V ≤ r₁ + r₂)
    (hr₁ : r₁ ≤ Module.finrank K (LinearMap.range fK))
    (hr₂ : r₂ ≤ Module.finrank K (LinearMap.range gK)) :
    LinearMap.range f = LinearMap.ker g := by
  have hleK : LinearMap.range fK ≤ LinearMap.ker gK := by
    rintro _ ⟨x, rfl⟩; simp [hf, hg, hcomp]
  have hrr := LinearMap.finrank_range_add_finrank_ker gK
  have hle_fk := Submodule.finrank_mono hleK
  have heqK : LinearMap.range fK = LinearMap.ker gK :=
    Submodule.eq_of_le_of_finrank_eq hleK (by omega)
  ext y
  change (∃ x, f x = y) ↔ g y = 0
  simpa [hf, hg] using SetLike.ext_iff.mp heqK y

/-! ### Section 2: Monomial basis algebra `BAlg K m` and isomorphism with `SchurBlockAlgebra` -/

/-- Monomial basis of the opposite-indexed Schur block algebra with `n = m + 1` simples (`m ≥ 1`):
idempotents `e_i` (`0 ≤ i ≤ m`), arrows `a_i : i → i + 1` and `b_i : i + 1 → i` (`0 ≤ i < m`),
and length-2 loops `c_i = b_i a_i` at vertex `i + 1` (`= a_{i+1} b_{i+1}` for `i + 1 < m`). -/
inductive Bas (m : ℕ) : Type
  | e : Fin (m + 1) → Bas m
  | a : Fin m → Bas m
  | b : Fin m → Bas m
  | c : Fin m → Bas m
  deriving DecidableEq

def basEquiv (m : ℕ) : Bas m ≃ Fin (m + 1) ⊕ Fin m ⊕ Fin m ⊕ Fin m where
  toFun
    | .e i => .inl i
    | .a i => .inr (.inl i)
    | .b i => .inr (.inr (.inl i))
    | .c i => .inr (.inr (.inr i))
  invFun
    | .inl i => .e i
    | .inr (.inl i) => .a i
    | .inr (.inr (.inl i)) => .b i
    | .inr (.inr (.inr i)) => .c i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | i | i | i <;> rfl

instance instFintypeBas (m : ℕ) : Fintype (Bas m) :=
  Fintype.ofEquiv _ (basEquiv m).symm

lemma card_bas (m : ℕ) : Fintype.card (Bas m) = 4 * m + 1 := by
  rw [Fintype.card_congr (basEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

def bSrc {m : ℕ} : Bas m → Fin (m + 1)
  | .e i => i
  | .a i => i.castSucc
  | .b i => i.succ
  | .c i => i.succ

def bTgt {m : ℕ} : Bas m → Fin (m + 1)
  | .e i => i
  | .a i => i.succ
  | .b i => i.castSucc
  | .c i => i.succ

def bDeg {m : ℕ} : Bas m → ℕ
  | .e _ => 0
  | .a _ => 1
  | .b _ => 1
  | .c _ => 2

lemma bDeg_le_two {m : ℕ} (x : Bas m) : bDeg x ≤ 2 := by cases x <;> simp [bDeg]

def bmul {m : ℕ} : Bas m → Bas m → Option (Bas m)
  | .e i, y => if i = bSrc y then some y else none
  | x, .e j => if bTgt x = j then some x else none
  | .a i, .b j => if h : i = j ∧ 0 < i.1 then some (.c ⟨i.1 - 1, by omega⟩) else none
  | .b i, .a j => if i = j then some (.c i) else none
  | _, _ => none

lemma bmul_e_left {m : ℕ} (i : Fin (m + 1)) (y : Bas m) :
    bmul (.e i) y = if i = bSrc y then some y else none := by cases y <;> rfl

lemma bmul_e_right {m : ℕ} (x : Bas m) (j : Fin (m + 1)) :
    bmul x (.e j) = if bTgt x = j then some x else none := by
  cases x <;> simp only [bmul, bSrc, bTgt]
  split_ifs <;> simp_all

lemma bmul_endpoints {m : ℕ} {x y w : Bas m} (h : bmul x y = some w) :
    bSrc w = bSrc x ∧ bTgt w = bTgt y ∧ bTgt x = bSrc y ∧ bDeg w = bDeg x + bDeg y := by
  cases x <;> cases y <;> simp only [bmul] at h <;> try split_ifs at h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h; simp_all [bSrc, bTgt, bDeg, Fin.ext_iff]; try omega

lemma bmul_assoc {m : ℕ} (x y z : Bas m) :
    (bmul x y).bind (fun u => bmul u z) = (bmul y z).bind (fun v => bmul x v) := by
  by_cases hx : ∃ i, x = .e i
  · rcases hx with ⟨i, rfl⟩
    rw [bmul_e_left]
    cases h : bmul y z with
    | none => split_ifs <;> simp [h]
    | some v => simp only [Option.bind_some, bmul_e_left, (bmul_endpoints h).1]; split_ifs <;> simp [h]
  by_cases hz : ∃ k, z = .e k
  · rcases hz with ⟨k, rfl⟩
    rw [bmul_e_right]
    cases h : bmul x y with
    | none => split_ifs <;> simp [h]
    | some u => simp only [Option.bind_some, bmul_e_right, (bmul_endpoints h).2.1]; split_ifs <;> simp [h]
  by_cases hy : ∃ j, y = .e j
  · rcases hy with ⟨j, rfl⟩
    rw [bmul_e_right, bmul_e_left]
    by_cases h1 : bTgt x = j <;> by_cases h2 : j = bSrc z
    · rw [if_pos h1, if_pos h2]; rfl
    · rw [if_pos h1, if_neg h2, Option.bind_some, Option.bind_none]
      cases h : bmul x z with
      | none => rfl
      | some w => exact absurd (h1.symm.trans (bmul_endpoints h).2.2.1) h2
    · rw [if_neg h1, if_pos h2, Option.bind_none, Option.bind_some]
      cases h : bmul x z with
      | none => rfl
      | some w => exact absurd ((bmul_endpoints h).2.2.1.trans h2.symm) h1
    · rw [if_neg h1, if_neg h2]; rfl
  cases x <;> try exact absurd ⟨_, rfl⟩ hx
  all_goals cases y <;> try exact absurd ⟨_, rfl⟩ hy
  all_goals cases z <;> try exact absurd ⟨_, rfl⟩ hz
  all_goals
    simp only [bmul]
    repeat (first
      | rfl
      | split_ifs
      | simp only [Option.bind_some, Option.bind_none, bmul])

/-- Function-space realization of the `(4m + 1)`-dimensional Schur block algebra. -/
def BAlg (K : Type) (m : ℕ) : Type := Bas m → K

def balgMul {K : Type} [Field K] {m : ℕ} (p q : BAlg K m) : BAlg K m :=
  fun w => ∑ x : Bas m, ∑ y : Bas m, if bmul x y = some w then p x * q y else 0

def balgOne {K : Type} [Field K] {m : ℕ} : BAlg K m
  | .e _ => 1
  | _ => 0

instance instRingBAlg (K : Type) [Field K] (m : ℕ) : Ring (BAlg K m) :=
  { (Pi.addCommGroup : AddCommGroup (Bas m → K)) with
    mul := balgMul
    one := balgOne
    left_distrib := fun p q r => funext fun w => by
      change balgMul p (fun u => q u + r u) w = balgMul p q w + balgMul p r w
      simp only [balgMul, mul_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    right_distrib := fun p q r => funext fun w => by
      change balgMul (fun u => p u + q u) r w = balgMul p r w + balgMul q r w
      simp only [balgMul, add_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    zero_mul := fun p => funext fun w => by change balgMul (fun _ => 0) p w = 0; simp [balgMul]
    mul_zero := fun p => funext fun w => by change balgMul p (fun _ => 0) w = 0; simp [balgMul]
    one_mul := fun p => funext fun w => by
      change balgMul balgOne p w = p w
      simp only [balgMul]
      rw [Finset.sum_eq_single (Bas.e (bSrc w)), Finset.sum_eq_single w]
      · simp [balgOne, bmul_e_left]
      · intro y _ hy; simp only [bmul_e_left]
        by_cases h1 : bSrc w = bSrc y <;> simp [h1, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_
        cases x with
        | e k =>
          simp only [balgOne, one_mul, bmul_e_left]
          by_cases h1 : k = bSrc y
          · rw [if_pos h1]; split_ifs with h2
            · cases h2; exact absurd (congrArg Bas.e h1) hx
            · rfl
          · rw [if_neg h1]; simp
        | _ => simp [balgOne]
      · intro h; exact absurd (Finset.mem_univ _) h
    mul_one := fun p => funext fun w => by
      change balgMul p balgOne w = p w
      simp only [balgMul]
      rw [Finset.sum_eq_single w, Finset.sum_eq_single (Bas.e (bTgt w))]
      · simp [balgOne, bmul_e_right]
      · intro y _ hy
        cases y with
        | e k =>
          simp only [balgOne, mul_one, bmul_e_right]
          by_cases h1 : bTgt w = k
          · exact absurd (congrArg Bas.e h1.symm) hy
          · rw [if_neg h1]; simp
        | _ => simp [balgOne]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_
        cases y with
        | e k =>
          simp only [balgOne, mul_one, bmul_e_right]
          by_cases h1 : bTgt x = k
          · rw [if_pos h1]; split_ifs with h2
            · exact absurd (Option.some.inj h2) hx
            · rfl
          · rw [if_neg h1]; simp
        | _ => simp [balgOne]
      · intro h; exact absurd (Finset.mem_univ _) h
    mul_assoc := fun p q r => funext fun w => by
      have lhs : balgMul (balgMul p q) r w = ∑ x, ∑ y, ∑ z,
          if (bmul x y).bind (fun u => bmul u z) = some w then p x * q y * r z else 0 := by
        simp only [balgMul, Finset.sum_mul, ite_mul, zero_mul]
        trans ∑ u, ∑ z, ∑ x, ∑ y,
          if bmul u z = some w then if bmul x y = some u then p x * q y * r z else 0 else 0
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
          split_ifs <;> simp
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        cases h : bmul x y with
        | none => simp
        | some u =>
          rw [Finset.sum_eq_single u]
          · simp only [↓reduceIte, Option.bind_some]
          · intro u' _ hu'; simp only [Option.some.injEq, if_neg (Ne.symm hu'), ite_self]
          · intro hu; exact absurd (Finset.mem_univ _) hu
      have rhs : balgMul p (balgMul q r) w = ∑ x, ∑ y, ∑ z,
          if (bmul y z).bind (fun v => bmul x v) = some w then p x * (q y * r z) else 0 := by
        simp only [balgMul, Finset.mul_sum, mul_ite, mul_zero]
        refine Finset.sum_congr rfl fun x _ => ?_
        trans ∑ v, ∑ y, ∑ z,
          if bmul x v = some w then if bmul y z = some v then p x * (q y * r z) else 0 else 0
        · refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        cases h : bmul y z with
        | none => simp
        | some v =>
          rw [Finset.sum_eq_single v]
          · simp only [↓reduceIte, Option.bind_some]
          · intro v' _ hv'; simp only [Option.some.injEq, if_neg (Ne.symm hv'), ite_self]
          · intro hv; exact absurd (Finset.mem_univ _) hv
      change balgMul (balgMul p q) r w = balgMul p (balgMul q r) w
      rw [lhs, rhs]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      rw [bmul_assoc, mul_assoc] }

instance instModuleKBAlg (K : Type) [Field K] (m : ℕ) : Module K (BAlg K m) :=
  (Pi.module (Bas m) (fun _ => K) K)

instance instFiniteDimBAlg (K : Type) [Field K] (m : ℕ) : FiniteDimensional K (BAlg K m) :=
  Module.Finite.pi

instance instAlgebraBAlg (K : Type) [Field K] (m : ℕ) : Algebra K (BAlg K m) :=
  Algebra.ofModule
    (fun c p q => funext fun w => by
      change balgMul (fun u => c * p u) q w = c * balgMul p q w
      simp only [balgMul, Finset.mul_sum, mul_assoc, mul_ite, mul_zero])
    (fun c p q => funext fun w => by
      change balgMul p (fun u => c * q u) w = c * balgMul p q w
      simp only [balgMul, Finset.mul_sum, mul_ite, mul_zero]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring)

def eb (K : Type) [Field K] {m : ℕ} (x : Bas m) : BAlg K m := fun w => if w = x then 1 else 0

def oeb (K : Type) [Field K] {m : ℕ} : Option (Bas m) → BAlg K m
  | some w => eb K w
  | none => 0

lemma eb_mul {K : Type} [Field K] {m : ℕ} (x y : Bas m) :
    eb K x * eb K y = oeb K (bmul x y) := funext fun w => by
  change balgMul (eb K x) (eb K y) w = oeb K (bmul x y) w
  simp only [balgMul]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
  · cases h : bmul x y <;> simp only [eb, oeb, ↓reduceIte, mul_one, Option.some.injEq, reduceCtorEq] <;> [rfl; simp [eq_comm]]
  · intro y' _ hy'; simp [eb, hy']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => by simp [eb, hx']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma balg_sum_apply {K : Type} [Field K] {m : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → BAlg K m) (w : Bas m) : (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w :=
  Finset.sum_apply w s f

lemma balg_zero_apply {K : Type} [Field K] {m : ℕ} (w : Bas m) : (0 : BAlg K m) w = 0 := rfl
lemma balg_one_apply {K : Type} [Field K] {m : ℕ} (w : Bas m) :
    (1 : BAlg K m) w = balgOne w := rfl
lemma balg_add_apply {K : Type} [Field K] {m : ℕ} (p q : BAlg K m) (w : Bas m) :
    (p + q) w = p w + q w := rfl
lemma balg_smul_apply {K : Type} [Field K] {m : ℕ} (c : K) (p : BAlg K m) (w : Bas m) :
    (c • p) w = c * p w := rfl

lemma balg_eq_sum {K : Type} [Field K] {m : ℕ} (p : BAlg K m) :
    p = ∑ x : Bas m, p x • eb K x := funext fun w => by
  rw [balg_sum_apply]
  change p w = ∑ x : Bas m, p x * (if w = x then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ w p, if_pos (Finset.mem_univ w)]

lemma sum_eb_e (K : Type) [Field K] (m : ℕ) :
    (∑ i : Fin (m + 1), eb K (Bas.e i)) = 1 := funext fun w => by
  change (∑ i : Fin (m + 1), eb K (Bas.e i)) w = balgOne w
  rw [balg_sum_apply]
  cases w <;> simp [eb, balgOne]

/-- Vertex-reversing isomorphism `SchurBlockAlgebra K (m + 1) ≃ₐ[K] BAlg K m` (`m ≥ 1`). -/
def schurBlockAlgEquiv (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    SchurBlockAlgebra K (m + 1) ≃ₐ[K] BAlg K m := by
  let fGen : SchurQuiverGen (m + 1) → BAlg K m
    | .e i => eb K (.e ⟨m - i.1, by omega⟩)
    | .a j => eb K (.b ⟨m - 1 - j.1, by omega⟩)
    | .b j => eb K (.a ⟨m - 1 - j.1, by omega⟩)
  let fFree : FreeAlgebra K (SchurQuiverGen (m + 1)) →ₐ[K] BAlg K m := FreeAlgebra.lift K fGen
  have hfRel : ∀ {x y}, SchurBlockRel K (m + 1) x y → fFree x = fFree y := by
    intro x y hr
    cases hr with
    | sum_e =>
      simp only [fFree, map_sum, map_one, FreeAlgebra.lift_ι_apply, fGen]
      let rev : Fin (m + 1) ≃ Fin (m + 1) :=
        { toFun := fun i => ⟨m - i.1, by omega⟩
          invFun := fun i => ⟨m - i.1, by omega⟩
          left_inv := fun i => Fin.ext (by dsimp; omega)
          right_inv := fun i => Fin.ext (by dsimp; omega) }
      rw [← sum_eb_e K m]
      exact Fintype.sum_equiv rev _ _ fun _ => rfl
    | e_mul_e i j =>
      have := i.2; have := j.2
      simp only [fFree, map_mul, FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul_e_left,
        bSrc, Fin.ext_iff]
      split_ifs <;> simp_all [oeb] ; omega
    | e_mul_a i j =>
      have := i.2; have := j.2
      simp only [fFree, map_mul, FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul_e_left,
        bSrc, Fin.ext_iff, Fin.val_succ]
      split_ifs <;> simp_all [oeb] <;> omega
    | a_mul_e j i =>
      have := i.2; have := j.2
      simp only [fFree, map_mul, FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul_e_right,
        bTgt, Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> simp_all [oeb] <;> omega
    | e_mul_b i j =>
      have := i.2; have := j.2
      simp only [fFree, map_mul, FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul_e_left,
        bSrc, Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> simp_all [oeb] <;> omega
    | b_mul_e j i =>
      have := i.2; have := j.2
      simp only [fFree, map_mul, FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul_e_right,
        bTgt, Fin.ext_iff, Fin.val_succ]
      split_ifs <;> simp_all [oeb] <;> omega
    | b_last_mul_a_last j hj =>
      simp only [fFree, map_mul, map_zero, FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul]
      rw [dif_neg (fun g => by have := g.2; dsimp at this; omega)]; rfl
    | b_a_eq_a_b j k hjk =>
      simp only [fFree, map_mul, FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul]
      have hk2 := k.2; have hj2 := j.2
      simp only [true_and]
      rw [dif_pos (by omega)]
      simp only [oeb]; congr 2; ext; dsimp; omega
    | a_mul_a j k _ =>
      simp only [fFree, map_mul, map_zero, FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul, oeb]
    | b_mul_b j k _ =>
      simp only [fFree, map_mul, map_zero, FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul, oeb]
  let toB : SchurBlockAlgebra K (m + 1) →ₐ[K] BAlg K m :=
    RingQuot.liftAlgHom K ⟨fFree, fun _ _ h => hfRel h⟩
  let q : SchurQuiverGen (m + 1) → SchurBlockAlgebra K (m + 1) := fun g =>
    RingQuot.mkAlgHom K (SchurBlockRel K (m + 1)) (FreeAlgebra.ι K g)
  have mkRel : ∀ {x y}, SchurBlockRel K (m + 1) x y →
      RingQuot.mkAlgHom K (SchurBlockRel K (m + 1)) x =
        RingQuot.mkAlgHom K (SchurBlockRel K (m + 1)) y :=
    fun h => RingQuot.mkAlgHom_rel K h
  let gBas : Bas m → SchurBlockAlgebra K (m + 1)
    | .e i => q (.e ⟨m - i.1, by omega⟩)
    | .a i => q (.b ⟨m - 1 - i.1, by omega⟩)
    | .b i => q (.a ⟨m - 1 - i.1, by omega⟩)
    | .c i => q (.a ⟨m - 1 - i.1, by omega⟩) * q (.b ⟨m - 1 - i.1, by omega⟩)
  have hqe : ∀ (i j : Fin (m + 1)), q (.e i) * q (.e j) = if i = j then q (.e i) else 0 := by
    intro i j; have := mkRel (SchurBlockRel.e_mul_e i j); split_ifs at this ⊢ <;> simpa [q] using this
  have hqea : ∀ (i : Fin (m + 1)) (j : Fin (m + 1 - 1)),
      q (.e i) * q (.a j) = if i.1 = j.1 then q (.a j) else 0 := by
    intro i j; have := mkRel (SchurBlockRel.e_mul_a i j); split_ifs at this ⊢ <;> simpa [q] using this
  have hqae : ∀ (j : Fin (m + 1 - 1)) (i : Fin (m + 1)),
      q (.a j) * q (.e i) = if i.1 = j.1 + 1 then q (.a j) else 0 := by
    intro j i; have := mkRel (SchurBlockRel.a_mul_e j i); split_ifs at this ⊢ <;> simpa [q] using this
  have hqeb : ∀ (i : Fin (m + 1)) (j : Fin (m + 1 - 1)),
      q (.e i) * q (.b j) = if i.1 = j.1 + 1 then q (.b j) else 0 := by
    intro i j; have := mkRel (SchurBlockRel.e_mul_b i j); split_ifs at this ⊢ <;> simpa [q] using this
  have hqbe : ∀ (j : Fin (m + 1 - 1)) (i : Fin (m + 1)),
      q (.b j) * q (.e i) = if i.1 = j.1 then q (.b j) else 0 := by
    intro j i; have := mkRel (SchurBlockRel.b_mul_e j i); split_ifs at this ⊢ <;> simpa [q] using this
  have hqaa : ∀ (j k : Fin (m + 1 - 1)), q (.a j) * q (.a k) = 0 := by
    intro j k
    by_cases h : k.1 = j.1 + 1
    · simpa [q] using mkRel (SchurBlockRel.a_mul_a j k h)
    · have ha : q (.a j) = q (.a j) * q (.e ⟨j.1 + 1, by omega⟩) := by rw [hqae, if_pos rfl]
      rw [ha, mul_assoc, hqea, if_neg (by dsimp; omega), mul_zero]
  have hqbb : ∀ (j k : Fin (m + 1 - 1)), q (.b k) * q (.b j) = 0 := by
    intro j k
    by_cases h : k.1 = j.1 + 1
    · simpa [q] using mkRel (SchurBlockRel.b_mul_b j k h)
    · have hb : q (.b k) = q (.b k) * q (.e ⟨k.1, by omega⟩) := by rw [hqbe, if_pos rfl]
      rw [hb, mul_assoc, hqeb, if_neg (by dsimp; omega), mul_zero]
  have hqab_ne : ∀ (j k : Fin (m + 1 - 1)), j ≠ k → q (.a j) * q (.b k) = 0 := by
    intro j k h
    have ha : q (.a j) = q (.a j) * q (.e ⟨j.1 + 1, by omega⟩) := by rw [hqae, if_pos rfl]
    rw [ha, mul_assoc, hqeb, if_neg (by dsimp; intro e; exact h (Fin.ext (by omega))), mul_zero]
  have hqba_ne : ∀ (j k : Fin (m + 1 - 1)), j ≠ k → q (.b j) * q (.a k) = 0 := by
    intro j k h
    have hb : q (.b j) = q (.b j) * q (.e ⟨j.1, by omega⟩) := by rw [hqbe, if_pos rfl]
    rw [hb, mul_assoc, hqea, if_neg (by dsimp; intro e; exact h (Fin.ext (by omega))), mul_zero]
  have hqba : ∀ (j : Fin (m + 1 - 1)), q (.b j) * q (.a j) =
      if h : j.1 + 1 < m then q (.a ⟨j.1 + 1, by omega⟩) * q (.b ⟨j.1 + 1, by omega⟩) else 0 := by
    intro j
    by_cases h : j.1 + 1 < m
    · rw [dif_pos h]; simpa [q] using mkRel (SchurBlockRel.b_a_eq_a_b j ⟨j.1 + 1, by omega⟩ rfl)
    · rw [dif_neg h]; simpa [q] using mkRel (SchurBlockRel.b_last_mul_a_last j (by omega))
  have hqaba : ∀ (j k : Fin (m + 1 - 1)), q (.a j) * q (.b j) * q (.a k) = 0 := by
    intro j k; rw [mul_assoc]
    by_cases h : j = k
    · subst h; rw [hqba]; split_ifs with h1
      · rw [← mul_assoc, hqaa, zero_mul]
      · rw [mul_zero]
    · rw [hqba_ne j k h, mul_zero]
  have hqabb : ∀ (j k : Fin (m + 1 - 1)), q (.a j) * q (.b j) * q (.b k) = 0 := by
    intro j k; rw [mul_assoc, hqbb, mul_zero]
  have hqbab : ∀ (j k : Fin (m + 1 - 1)), q (.b k) * (q (.a j) * q (.b j)) = 0 := by
    intro j k; rw [← mul_assoc]
    by_cases h : k = j
    · subst h; rw [hqba]; split_ifs with h1
      · rw [mul_assoc, hqbb, mul_zero]
      · rw [zero_mul]
    · rw [hqba_ne k j h, zero_mul]
  have hgMul : ∀ x y : Bas m, gBas x * gBas y =
      match bmul x y with | some w => gBas w | none => 0 := by
    intro x y
    cases x with
    | e i =>
      rw [bmul_e_left]
      cases y with
      | e j =>
        have := i.2; have := j.2
        simp only [gBas, bSrc, hqe, Fin.ext_iff]
        split_ifs
        · dsimp only; congr 2; ext; dsimp; omega
        · omega
        · omega
        · rfl
      | a j =>
        simp only [gBas, bSrc, hqeb, Fin.ext_iff, Fin.val_castSucc]
        split_ifs <;> [rfl; omega; omega; rfl]
      | b j =>
        simp only [gBas, bSrc, hqea, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> [rfl; omega; omega; rfl]
      | c j =>
        simp only [gBas, bSrc, ← mul_assoc, hqea, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> [rfl; omega; omega; exact zero_mul _]
    | a i =>
      cases y with
      | e j =>
        have := i.2; have := j.2
        simp only [gBas, bmul_e_right, bTgt, hqbe, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> [rfl; omega; omega; rfl]
      | a j => simp [gBas, bmul, hqbb]
      | b j =>
        simp only [gBas, bmul]
        by_cases hij : i = j
        · subst hij
          rw [hqba]
          by_cases h0 : 0 < i.1
          · have h1 : (⟨m - 1 - i.1, by omega⟩ : Fin (m + 1 - 1)).1 + 1 < m := by dsimp; omega
            rw [dif_pos h1, dif_pos ⟨rfl, h0⟩]
            congr 3 <;> (apply Fin.ext; dsimp; omega)
          · have h1 : ¬ (⟨m - 1 - i.1, by omega⟩ : Fin (m + 1 - 1)).1 + 1 < m := by dsimp; omega
            rw [dif_neg h1, dif_neg (fun g => h0 g.2)]
        · rw [dif_neg (fun h => hij h.1), hqba_ne _ _ (fun h => hij (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)))]
      | c j => simp [gBas, bmul, hqbab]
    | b i =>
      cases y with
      | e j =>
        have := i.2; have := j.2
        simp only [gBas, bmul_e_right, bTgt, hqae, Fin.ext_iff, Fin.val_castSucc]
        split_ifs <;> [rfl; omega; omega; rfl]
      | a j =>
        simp only [gBas, bmul]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij, hqab_ne _ _ (fun h => hij (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)))]
      | b j => simp [gBas, bmul, hqaa]
      | c j => simp [gBas, bmul, ← mul_assoc, hqaa]
    | c i =>
      cases y with
      | e j =>
        have := i.2; have := j.2
        simp only [gBas, bmul_e_right, bTgt, mul_assoc, hqbe, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> [rfl; omega; omega; exact mul_zero _]
      | a j => simp [gBas, bmul, hqabb]
      | b j => simp [gBas, bmul, hqaba]
      | c j =>
        change q _ * q _ * (q _ * q _) = 0
        rw [← mul_assoc, hqaba, zero_mul]
  let ofB : BAlg K m →ₐ[K] SchurBlockAlgebra K (m + 1) :=
    { toFun := fun p => ∑ x : Bas m, p x • gBas x
      map_one' := by
        have hsum : (∑ i : Fin (m + 1), q (.e i)) = 1 := by
          simpa [q] using mkRel (SchurBlockRel.sum_e (K := K) (n := m + 1))
        have : (∑ x : Bas m, (1 : BAlg K m) x • gBas x) =
            ∑ i : Fin (m + 1), q (.e ⟨m - i.1, by omega⟩) := by
          simp_rw [← sum_eb_e K m, balg_sum_apply, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (Bas.e i)]
          · simp [eb, gBas]
          · intro x _ hx; simp [eb, hx]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        rw [this, ← hsum]
        let rev : Fin (m + 1) ≃ Fin (m + 1) :=
          { toFun := fun i => ⟨m - i.1, by omega⟩
            invFun := fun i => ⟨m - i.1, by omega⟩
            left_inv := fun i => Fin.ext (by dsimp; omega)
            right_inv := fun i => Fin.ext (by dsimp; omega) }
        exact Fintype.sum_equiv rev _ _ fun _ => rfl
      map_mul' := fun p r => by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hgMul]
        change (∑ w : Bas m, balgMul p r w • gBas w) = _
        simp only [balgMul, Finset.sum_smul, ite_smul, zero_smul]
        conv_rhs => rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases Option.eq_none_or_eq_some (bmul x y) with h | ⟨w, h⟩
        · rw [h]
          exact (Finset.sum_eq_zero fun w _ => if_neg (fun e => nomatch e)).trans
            (smul_zero (p x * r y)).symm
        · rw [h, Finset.sum_eq_single w]
          · exact if_pos rfl
          · intro w' _ hw'; exact if_neg (fun e => hw' (Option.some.inj e).symm)
          · intro hw; exact absurd (Finset.mem_univ _) hw
      map_zero' := by simp [balg_zero_apply]
      map_add' := fun p r => by simp [balg_add_apply, add_smul, Finset.sum_add_distrib]
      commutes' := fun c => by
        simp only [balg_smul_apply, mul_smul, ← Finset.smul_sum, Algebra.algebraMap_eq_smul_one]
        congr 1
        have hsum : (∑ i : Fin (m + 1), q (.e i)) = 1 := by
          simpa [q] using mkRel (SchurBlockRel.sum_e (K := K) (n := m + 1))
        simp_rw [← sum_eb_e K m, balg_sum_apply, Finset.sum_smul]
        rw [Finset.sum_comm, ← hsum]
        have h1 : ∀ i : Fin (m + 1),
            (∑ x : Bas m, eb K (Bas.e i) x • gBas x) = q (.e ⟨m - i.1, by omega⟩) := fun i => by
          rw [Finset.sum_eq_single (Bas.e i)]
          · simp [eb, gBas]
          · intro x _ hx; simp [eb, hx]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        simp_rw [h1]
        let rev : Fin (m + 1) ≃ Fin (m + 1) :=
          { toFun := fun i => ⟨m - i.1, by omega⟩
            invFun := fun i => ⟨m - i.1, by omega⟩
            left_inv := fun i => Fin.ext (by dsimp; omega)
            right_inv := fun i => Fin.ext (by dsimp; omega) }
        exact Fintype.sum_equiv rev _ _ fun _ => rfl }
  have hof_eb : ∀ x : Bas m, ofB (eb K x) = gBas x := fun x => by
    change (∑ y : Bas m, eb K x y • gBas y) = gBas x
    rw [Finset.sum_eq_single x]
    · simp [eb]
    · intro y _ hy; simp [eb, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine AlgEquiv.ofAlgHom toB ofB (AlgHom.ext fun p => ?_) ?_
  · simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [show toB (ofB p) = toB (ofB (∑ x, p x • eb K x)) from congrArg (toB ∘ ofB) (balg_eq_sum p)]
    conv_rhs => rw [balg_eq_sum p]
    simp only [map_sum, map_smul, hof_eb]
    refine Finset.sum_congr rfl fun x _ => congrArg (p x • ·) ?_
    cases x with
    | e i =>
      simp only [gBas, q, toB, RingQuot.liftAlgHom_mkAlgHom_apply, fFree,
        FreeAlgebra.lift_ι_apply, fGen]
      congr 2; ext; dsimp; omega
    | a i =>
      simp only [gBas, q, toB, RingQuot.liftAlgHom_mkAlgHom_apply, fFree,
        FreeAlgebra.lift_ι_apply, fGen]
      congr 2; ext; dsimp; omega
    | b i =>
      simp only [gBas, q, toB, RingQuot.liftAlgHom_mkAlgHom_apply, fFree,
        FreeAlgebra.lift_ι_apply, fGen]
      congr 2; ext; dsimp; omega
    | c i =>
      simp only [gBas, map_mul, q, toB, RingQuot.liftAlgHom_mkAlgHom_apply, fFree,
        FreeAlgebra.lift_ι_apply, fGen, eb_mul, bmul, ↓reduceIte, oeb]
      congr 2; ext; dsimp; omega
  · refine AlgHom.ext fun x => ?_
    rcases RingQuot.mkAlgHom_surjective K (SchurBlockRel K (m + 1)) x with ⟨y, rfl⟩
    let mk := RingQuot.mkAlgHom K (SchurBlockRel K (m + 1))
    have hext : (ofB.comp toB).comp mk = mk := by
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      change ofB (toB (mk (FreeAlgebra.ι K g))) = mk (FreeAlgebra.ι K g)
      cases g <;> simp only [mk, toB,
        RingQuot.liftAlgHom_mkAlgHom_apply, fFree, FreeAlgebra.lift_ι_apply, fGen, hof_eb, gBas, q]
      all_goals congr 3; ext; dsimp; omega
    exact DFunLike.congr_fun hext y

/-! ### Section 3: Enveloping-algebra radical `J^5 = ⊥` and projective modules `QMod K m r` -/

abbrev Env (K : Type) [Field K] (m : ℕ) : Type := EnvelopingAlgebra K (BAlg K m)

def envGen (K : Type) [Field K] {m : ℕ} (x y : Bas m) : Env K m :=
  eb K x ⊗ₜ[K] op (eb K y)

def radFilt (K : Type) [Field K] (m d : ℕ) : Submodule K (Env K m) :=
  Submodule.span K { z | ∃ x y : Bas m, d ≤ bDeg x + bDeg y ∧ z = envGen K x y }

lemma env_mem_radFilt_zero {K : Type} [Field K] {m : ℕ} (z : Env K m) :
    z ∈ radFilt K m 0 := by
  refine TensorProduct.induction_on z (zero_mem _) (fun p q => ?_) (fun _ _ => add_mem)
  rw [balg_eq_sum p]
  have hq : q = ∑ y : Bas m, q.unop y • op (eb K y) := by
    let opL : BAlg K m →ₗ[K] (BAlg K m)ᵐᵒᵖ := (MulOpposite.opLinearEquiv K).toLinearMap
    have h1 := congrArg opL (balg_eq_sum q.unop)
    rw [map_sum] at h1
    refine (show q = opL q.unop from rfl).trans (h1.trans (Finset.sum_congr rfl fun y _ => ?_))
    rw [LinearMapClass.map_smul]; rfl
  rw [hq]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  refine sum_mem fun y _ => Submodule.smul_mem _ _ (sum_mem fun x _ => ?_)
  rw [← TensorProduct.smul_tmul']
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (s := { z | ∃ a b : Bas m, 0 ≤ bDeg a + bDeg b ∧ z = envGen K a b })
    ⟨x, y, Nat.zero_le _, rfl⟩

lemma radFilt_mul_mem {K : Type} [Field K] {m d₁ d₂ : ℕ} {u v : Env K m}
    (hu : u ∈ radFilt K m d₁) (hv : v ∈ radFilt K m d₂) :
    u * v ∈ radFilt K m (d₁ + d₂) := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  | mem _ h₁' =>
    rcases h₁' with ⟨x₁, y₁, h₁, rfl⟩
    induction hv using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem _ h₂' =>
      rcases h₂' with ⟨x₂, y₂, h₂, rfl⟩
      simp only [envGen, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, eb_mul]
      cases hx : bmul x₁ x₂ with
      | none => simp [oeb]
      | some wx =>
        cases hy : bmul y₂ y₁ with
        | none => simp [oeb]
        | some wy =>
          have ex := (bmul_endpoints hx).2.2.2
          have ey := (bmul_endpoints hy).2.2.2
          exact Submodule.subset_span ⟨wx, wy, by omega, rfl⟩

def envRad (K : Type) [Field K] (m : ℕ) : Ideal (Env K m) where
  carrier := (radFilt K m 1).carrier
  add_mem' := (radFilt K m 1).add_mem'
  zero_mem' := (radFilt K m 1).zero_mem'
  smul_mem' r x hx := by
    have := radFilt_mul_mem (env_mem_radFilt_zero r) hx
    rwa [zero_add] at this

lemma envRad_prod_five (K : Type) [Field K] (m : ℕ) :
    ∀ l : List (Env K m), l.length = 5 → (∀ r ∈ l, r ∈ envRad K m) → l.prod = 0 := by
  have hpow : ∀ l : List (Env K m), (∀ r ∈ l, r ∈ envRad K m) →
      l.prod ∈ radFilt K m l.length := by
    intro l
    induction l with
    | nil => intro _; exact env_mem_radFilt_zero (1 : Env K m)
    | cons a l ih =>
      intro hl
      rw [List.prod_cons, List.length_cons, Nat.add_comm]
      exact radFilt_mul_mem (hl a List.mem_cons_self)
        (ih fun r hr => hl r (List.mem_cons_of_mem a hr))
  intro l hl hJ
  have hm5 : l.prod ∈ radFilt K m 5 := hl ▸ hpow l hJ
  have h5 : radFilt K m 5 = ⊥ := by
    rw [radFilt, Submodule.span_eq_bot]
    rintro _ ⟨x, y, hd, rfl⟩
    exact absurd hd (by have := bDeg_le_two x; have := bDeg_le_two y; omega)
  rw [h5] at hm5; exact hm5

lemma envGen_mem_envRad {K : Type} [Field K] {m : ℕ} {x y : Bas m}
    (h : 1 ≤ bDeg x + bDeg y) : envGen K x y ∈ envRad K m :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

/-- Basis index of the `r`-th Chebyshev-diamond projective bimodule
`Q_r = ⨁_{u=0}^{m-1-r} ⨁_{v=0}^r B e_{1+u+v} ⊗_K e_{1+u+r-v} B` (`0 ≤ r < m`). -/
structure QIdx (m r : ℕ) : Type where
  u : Fin (m - r)
  v : Fin (r + 1)
  x : Bas m
  y : Bas m
  hx : (bTgt x).1 = 1 + u.1 + v.1
  hy : (bSrc y).1 = 1 + u.1 + r - v.1
  deriving DecidableEq

lemma qidx_ext {m r : ℕ} {p q : QIdx m r}
    (hu : p.u = q.u) (hv : p.v = q.v) (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; cases hu; cases hv; cases hx; cases hy; rfl

def qidxEquiv (m r : ℕ) : QIdx m r ≃
    { t : Fin (m - r) × Fin (r + 1) × Bas m × Bas m //
      (bTgt t.2.2.1).1 = 1 + t.1.1 + t.2.1.1 ∧
        (bSrc t.2.2.2).1 = 1 + t.1.1 + r - t.2.1.1 } where
  toFun p := ⟨(p.u, p.v, p.x, p.y), p.hx, p.hy⟩
  invFun t := ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2, t.2.1, t.2.2⟩
  left_inv p := by cases p; rfl
  right_inv t := by rcases t with ⟨⟨_, _, _, _⟩, _, _⟩; rfl

instance instFintypeQIdx (m r : ℕ) : Fintype (QIdx m r) :=
  Fintype.ofEquiv _ (qidxEquiv m r).symm

lemma card_lbas {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    Fintype.card { x : Bas m // (bTgt x).1 = i } = if i < m then 4 else 3 := by
  rw [Fintype.card_subtype]
  by_cases h : i < m
  · rw [if_pos h]
    let s : Finset (Bas m) :=
      {.e ⟨i, by omega⟩, .a ⟨i - 1, by omega⟩, .c ⟨i - 1, by omega⟩, .b ⟨i, h⟩}
    have hs : (Finset.univ.filter fun x : Bas m => (bTgt x).1 = i) = s := by
      refine Finset.ext fun x => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, s, Finset.mem_insert, Finset.mem_singleton]
      rcases x with ⟨av, ha⟩ | ⟨av, ha⟩ | ⟨av, ha⟩ | ⟨av, ha⟩
      · change av = i ↔ _; simp
      · change av + 1 = i ↔ _; simp; omega
      · change av = i ↔ _; simp; try omega
      · change av + 1 = i ↔ _; simp; omega
    rw [hs]; simp [s]
  · rw [if_neg h]
    let s : Finset (Bas m) :=
      {.e ⟨i, by omega⟩, .a ⟨i - 1, by omega⟩, .c ⟨i - 1, by omega⟩}
    have hs : (Finset.univ.filter fun x : Bas m => (bTgt x).1 = i) = s := by
      refine Finset.ext fun x => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, s, Finset.mem_insert, Finset.mem_singleton]
      rcases x with ⟨av, ha⟩ | ⟨av, ha⟩ | ⟨av, ha⟩ | ⟨av, ha⟩
      · change av = i ↔ _; simp
      · change av + 1 = i ↔ _; simp; omega
      · change av = i ↔ _; simp; try omega
      · change av + 1 = i ↔ _; simp; omega
    rw [hs]; simp [s]

lemma card_rbas {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    Fintype.card { y : Bas m // (bSrc y).1 = j } = if j < m then 4 else 3 := by
  rw [Fintype.card_subtype]
  by_cases h : j < m
  · rw [if_pos h]
    let s : Finset (Bas m) :=
      {.e ⟨j, by omega⟩, .b ⟨j - 1, by omega⟩, .c ⟨j - 1, by omega⟩, .a ⟨j, h⟩}
    have hs : (Finset.univ.filter fun y : Bas m => (bSrc y).1 = j) = s := by
      refine Finset.ext fun y => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, s, Finset.mem_insert, Finset.mem_singleton]
      rcases y with ⟨av, ha⟩ | ⟨av, ha⟩ | ⟨av, ha⟩ | ⟨av, ha⟩
      · change av = j ↔ _; simp
      · change av = j ↔ _; simp; try omega
      · change av + 1 = j ↔ _; simp; omega
      · change av + 1 = j ↔ _; simp; omega
    rw [hs]; simp [s]
  · rw [if_neg h]
    let s : Finset (Bas m) :=
      {.e ⟨j, by omega⟩, .b ⟨j - 1, by omega⟩, .c ⟨j - 1, by omega⟩}
    have hs : (Finset.univ.filter fun y : Bas m => (bSrc y).1 = j) = s := by
      refine Finset.ext fun y => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, s, Finset.mem_insert, Finset.mem_singleton]
      rcases y with ⟨av, ha⟩ | ⟨av, ha⟩ | ⟨av, ha⟩ | ⟨av, ha⟩
      · change av = j ↔ _; simp
      · change av = j ↔ _; simp; try omega
      · change av + 1 = j ↔ _; simp; omega
      · change av + 1 = j ↔ _; simp; omega
    rw [hs]; simp [s]

lemma card_qidx {m r : ℕ} (hr : r < m) :
    Fintype.card (QIdx m r) = if r = 0 then 16 * m - 7 else 16 * (m - r) * (r + 1) - 8 := by
  let eq : QIdx m r ≃ Σ p : Fin (m - r) × Fin (r + 1),
      { x : Bas m // (bTgt x).1 = 1 + p.1.1 + p.2.1 } ×
      { y : Bas m // (bSrc y).1 = 1 + p.1.1 + r - p.2.1 } :=
    { toFun := fun q => ⟨(q.u, q.v), ⟨q.x, q.hx⟩, ⟨q.y, q.hy⟩⟩
      invFun := fun t => ⟨t.1.1, t.1.2, t.2.1.1, t.2.2.1, t.2.1.2, t.2.2.2⟩
      left_inv := fun q => by cases q; rfl
      right_inv := fun t => by rcases t with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  rw [Fintype.card_congr eq, Fintype.card_sigma]
  have hterm : ∀ p : Fin (m - r) × Fin (r + 1),
      Fintype.card ({ x : Bas m // (bTgt x).1 = 1 + p.1.1 + p.2.1 } ×
        { y : Bas m // (bSrc y).1 = 1 + p.1.1 + r - p.2.1 }) =
      (if 1 + p.1.1 + p.2.1 < m then 4 else 3) *
        (if 1 + p.1.1 + r - p.2.1 < m then 4 else 3) := fun p => by
    rw [Fintype.card_prod, card_lbas (by omega) (by omega), card_rbas (by omega) (by omega)]
  simp_rw [hterm]
  by_cases hr0 : r = 0
  · subst hr0; simp only [↓reduceIte, Nat.sub_zero]
    let pmax : Fin m × Fin 1 := (⟨m - 1, by omega⟩, ⟨0, Nat.one_pos⟩)
    have hsum : ∀ p : Fin m × Fin 1,
        (if 1 + p.1.1 + p.2.1 < m then 4 else 3) *
          (if 1 + p.1.1 + 0 - p.2.1 < m then 4 else 3) + (if p = pmax then 7 else 0) = 16 := by
      rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      have hv0 : v = 0 := by omega
      subst hv0
      simp only [pmax, Prod.ext_iff, Fin.ext_iff, Nat.add_zero, Nat.sub_zero, and_true]
      split_ifs <;> omega
    have h1 : (∑ p : Fin m × Fin 1,
          (if 1 + p.1.1 + p.2.1 < m then 4 else 3) * (if 1 + p.1.1 - p.2.1 < m then 4 else 3)) +
        ∑ p : Fin m × Fin 1, (if p = pmax then 7 else 0) = m * 1 * 16 := by
      have hc := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m × Fin 1)))
        (s₂ := Finset.univ) rfl (fun p _ => hsum p)
      simp only [Nat.add_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at hc
      exact hc
    have h2 : (∑ p : Fin m × Fin 1, if p = pmax then 7 else 0) = 7 := by
      refine (Finset.sum_eq_single pmax (fun p _ hp => if_neg hp)
        (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
    rw [h2, mul_one, mul_comm m 16] at h1; exact eq_tsub_of_add_eq h1
  · rw [if_neg hr0]
    let p1 : Fin (m - r) × Fin (r + 1) := (⟨m - r - 1, by omega⟩, ⟨r, by omega⟩)
    let p2 : Fin (m - r) × Fin (r + 1) := (⟨m - r - 1, by omega⟩, ⟨0, by omega⟩)
    have hp12 : p1 ≠ p2 := by simp [p1, p2, Fin.ext_iff]; omega
    have hsum : ∀ p : Fin (m - r) × Fin (r + 1),
        (if 1 + p.1.1 + p.2.1 < m then 4 else 3) *
          (if 1 + p.1.1 + r - p.2.1 < m then 4 else 3) +
        ((if p = p1 then 4 else 0) + (if p = p2 then 4 else 0)) = 16 := by
      rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      simp only [p1, p2, Prod.ext_iff, Fin.ext_iff]; split_ifs <;> omega
    have h1 : (∑ p : Fin (m - r) × Fin (r + 1),
          (if 1 + p.1.1 + p.2.1 < m then 4 else 3) *
            (if 1 + p.1.1 + r - p.2.1 < m then 4 else 3)) +
        ((∑ p : Fin (m - r) × Fin (r + 1), if p = p1 then 4 else 0) +
          ∑ p : Fin (m - r) × Fin (r + 1), if p = p2 then 4 else 0) =
        (m - r) * (r + 1) * 16 := by
      have hc := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (m - r) × Fin (r + 1))))
        (s₂ := Finset.univ) rfl (fun p _ => hsum p)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at hc
      exact hc
    have h2 : ∀ q : Fin (m - r) × Fin (r + 1),
        (∑ p : Fin (m - r) × Fin (r + 1), if p = q then 4 else 0) = 4 := fun q =>
      (Finset.sum_eq_single q (fun p _ hp => if_neg hp)
        (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
    rw [h2 p1, h2 p2] at h1
    have hge : 1 ≤ (m - r) * (r + 1) := Nat.mul_pos (by omega) (by omega)
    have hmul : 16 * (m - r) * (r + 1) = (m - r) * (r + 1) * 16 := by ring
    omega

abbrev QMod (K : Type) (m r : ℕ) : Type := QIdx m r → K

def qLeftAct (K : Type) [Field K] (m r : ℕ) : BAlg K m →ₐ[K] Module.End K (QMod K m r) where
  toFun a :=
    { toFun := fun f q => ∑ z : Bas m, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.y = q.y ∧ bmul z x0.x = some q.x then
          a z * f x0 else 0
      map_add' := fun f g => funext fun q => by
        simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      map_smul' := fun c f => funext fun q => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite,
          mul_zero]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x0 _ => ?_
        split_ifs <;> ring }
  map_one' := LinearMap.ext fun f => funext fun q => by
    change (∑ z : Bas m, ∑ x0 : QIdx m r, _) = f q
    rw [Finset.sum_eq_single (Bas.e (bSrc q.x)), Finset.sum_eq_single q]
    · simp [balg_one_apply, balgOne, bmul_e_left]
    · intro x0 _ hx0; rw [bmul_e_left]
      by_cases hs : bSrc q.x = bSrc x0.x
      · rw [if_pos hs]; split_ifs with h
        · exact absurd (qidx_ext h.1 h.2.1 (Option.some.inj h.2.2.2) h.2.2.1) hx0
        · rfl
      · rw [if_neg hs]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; refine Finset.sum_eq_zero fun x0 _ => ?_
      cases z with
      | e i =>
        rw [bmul_e_left]
        by_cases hs : i = bSrc x0.x
        · rw [if_pos hs]; split_ifs with h
          · exact absurd (congrArg Bas.e (hs.trans (congrArg bSrc (Option.some.inj h.2.2.2)))) hz
          · rfl
        · rw [if_neg hs]; simp
      | _ => simp [balg_one_apply, balgOne]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_mul' a₁ a₂ := LinearMap.ext fun f => funext fun q => by
    change (∑ w : Bas m, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.y = q.y ∧ bmul w x0.x = some q.x then
          balgMul a₁ a₂ w * f x0 else 0) =
      ∑ z₁ : Bas m, ∑ x1 : QIdx m r,
        if x1.u = q.u ∧ x1.v = q.v ∧ x1.y = q.y ∧ bmul z₁ x1.x = some q.x then
          a₁ z₁ * ∑ z₂ : Bas m, ∑ x0 : QIdx m r,
            if x0.u = x1.u ∧ x0.v = x1.v ∧ x0.y = x1.y ∧ bmul z₂ x0.x = some x1.x then
              a₂ z₂ * f x0 else 0 else 0
    have hl : (∑ w : Bas m, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.y = q.y ∧ bmul w x0.x = some q.x then
          balgMul a₁ a₂ w * f x0 else 0) =
      ∑ z₁, ∑ z₂, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.y = q.y ∧
            (bmul z₁ z₂).bind (fun w => bmul w x0.x) = some q.x then
          a₁ z₁ * a₂ z₂ * f x0 else 0 := by
      simp only [balgMul, Finset.sum_mul, ite_mul, zero_mul]
      trans ∑ w, ∑ x0 : QIdx m r, ∑ z₁, ∑ z₂,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.y = q.y ∧ bmul w x0.x = some q.x then
          if bmul z₁ z₂ = some w then a₁ z₁ * a₂ z₂ * f x0 else 0 else 0
      · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x0 _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun x0 _ => ?_
      cases h : bmul z₁ z₂ with
      | none => simp
      | some w =>
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hw'; simp [Ne.symm hw']
        · intro hw; exact absurd (Finset.mem_univ _) hw
    have hr : (∑ z₁ : Bas m, ∑ x1 : QIdx m r,
        if x1.u = q.u ∧ x1.v = q.v ∧ x1.y = q.y ∧ bmul z₁ x1.x = some q.x then
          a₁ z₁ * ∑ z₂ : Bas m, ∑ x0 : QIdx m r,
            if x0.u = x1.u ∧ x0.v = x1.v ∧ x0.y = x1.y ∧ bmul z₂ x0.x = some x1.x then
              a₂ z₂ * f x0 else 0 else 0) =
      ∑ z₁, ∑ z₂, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.y = q.y ∧
            (bmul z₂ x0.x).bind (fun v => bmul z₁ v) = some q.x then
          a₁ z₁ * (a₂ z₂ * f x0) else 0 := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      trans ∑ x1 : QIdx m r, ∑ z₂, ∑ x0 : QIdx m r,
        if x1.u = q.u ∧ x1.v = q.v ∧ x1.y = q.y ∧ bmul z₁ x1.x = some q.x then
          if x0.u = x1.u ∧ x0.v = x1.v ∧ x0.y = x1.y ∧ bmul z₂ x0.x = some x1.x then
            a₁ z₁ * (a₂ z₂ * f x0) else 0 else 0
      · refine Finset.sum_congr rfl fun x1 _ => ?_
        split_ifs <;> simp [Finset.mul_sum, mul_ite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      by_cases hc : x0.u = q.u ∧ x0.v = q.v ∧ x0.y = q.y
      · rcases hc with ⟨hu, hv, hy⟩
        cases h : bmul z₂ x0.x with
        | none => simp
        | some v =>
          let x1 : QIdx m r := ⟨q.u, q.v, v, q.y, by
            rw [(bmul_endpoints h).2.1, x0.hx, hu, hv], q.hy⟩
          rw [Finset.sum_eq_single x1]
          · simp [x1, hu, hv, hy]
          · intro x1' _ hne
            split_ifs with g1 g2
            · exfalso; refine hne (qidx_ext g1.1 g1.2.1 ?_ g1.2.2.1)
              exact (Option.some.inj g2.2.2.2).symm
            · rfl
            · rfl
          · intro hx1; exact absurd (Finset.mem_univ _) hx1
      · rw [if_neg (fun g => hc ⟨g.1, g.2.1, g.2.2.1⟩)]
        refine Finset.sum_eq_zero fun x1 _ => ?_
        split_ifs with g1 g2
        · exact absurd ⟨g2.1.trans g1.1, g2.2.1.trans g1.2.1, g2.2.2.1.trans g1.2.2.1⟩ hc
        · rfl
        · rfl
    rw [hl, hr]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
      Finset.sum_congr rfl fun x0 _ => ?_
    rw [bmul_assoc, mul_assoc]
  map_zero' := LinearMap.ext fun f => funext fun q => by simp [balg_zero_apply]
  map_add' a₁ a₂ := LinearMap.ext fun f => funext fun q => by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x0 _ => ?_
    change (if _ then (a₁ z + a₂ z) * f x0 else 0) = _
    split_ifs <;> ring
  commutes' c := LinearMap.ext fun f => funext fun q => by
    change (∑ z : Bas m, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.y = q.y ∧ bmul z x0.x = some q.x then
          (c • (1 : BAlg K m)) z * f x0 else 0) = c * f q
    rw [Finset.sum_eq_single (Bas.e (bSrc q.x)), Finset.sum_eq_single q]
    · change (if _ then (c * (1 : K)) * f q else 0) = c * f q; simp [bmul_e_left]
    · intro x0 _ hx0; rw [bmul_e_left]
      by_cases hs : bSrc q.x = bSrc x0.x
      · rw [if_pos hs]; split_ifs with h
        · exact absurd (qidx_ext h.1 h.2.1 (Option.some.inj h.2.2.2) h.2.2.1) hx0
        · rfl
      · rw [if_neg hs]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; refine Finset.sum_eq_zero fun x0 _ => ?_
      cases z with
      | e i =>
        rw [bmul_e_left]
        by_cases hs : i = bSrc x0.x
        · rw [if_pos hs]; split_ifs with h
          · exact absurd (congrArg Bas.e (hs.trans (congrArg bSrc (Option.some.inj h.2.2.2)))) hz
          · rfl
        · rw [if_neg hs]; simp
      | _ => simp [balg_smul_apply, balg_one_apply, balgOne]
    · intro h; exact absurd (Finset.mem_univ _) h

def qRightAct (K : Type) [Field K] (m r : ℕ) : (BAlg K m)ᵐᵒᵖ →ₐ[K] Module.End K (QMod K m r) where
  toFun b :=
    { toFun := fun f q => ∑ z : Bas m, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.x = q.x ∧ bmul x0.y z = some q.y then
          b.unop z * f x0 else 0
      map_add' := fun f g => funext fun q => by
        simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      map_smul' := fun c f => funext fun q => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite,
          mul_zero]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x0 _ => ?_
        split_ifs <;> ring }
  map_one' := LinearMap.ext fun f => funext fun q => by
    change (∑ z : Bas m, ∑ x0 : QIdx m r, _) = f q
    rw [Finset.sum_eq_single (Bas.e (bTgt q.y)), Finset.sum_eq_single q]
    · simp [balg_one_apply, balgOne, bmul_e_right]
    · intro x0 _ hx0; rw [bmul_e_right]
      by_cases hs : bTgt x0.y = bTgt q.y
      · rw [if_pos hs]; split_ifs with h
        · exact absurd (qidx_ext h.1 h.2.1 h.2.2.1 (Option.some.inj h.2.2.2)) hx0
        · rfl
      · rw [if_neg hs]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; refine Finset.sum_eq_zero fun x0 _ => ?_
      cases z with
      | e i =>
        rw [bmul_e_right]
        by_cases hs : bTgt x0.y = i
        · rw [if_pos hs]; split_ifs with h
          · exact absurd (congrArg Bas.e (hs.symm.trans (congrArg bTgt (Option.some.inj h.2.2.2)))) hz
          · rfl
        · rw [if_neg hs]; simp
      | _ => simp [balg_one_apply, balgOne]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_mul' b₁ b₂ := LinearMap.ext fun f => funext fun q => by
    change (∑ w : Bas m, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.x = q.x ∧ bmul x0.y w = some q.y then
          balgMul b₂.unop b₁.unop w * f x0 else 0) =
      ∑ z₁ : Bas m, ∑ x1 : QIdx m r,
        if x1.u = q.u ∧ x1.v = q.v ∧ x1.x = q.x ∧ bmul x1.y z₁ = some q.y then
          b₁.unop z₁ * ∑ z₂ : Bas m, ∑ x0 : QIdx m r,
            if x0.u = x1.u ∧ x0.v = x1.v ∧ x0.x = x1.x ∧ bmul x0.y z₂ = some x1.y then
              b₂.unop z₂ * f x0 else 0 else 0
    have hl : (∑ w : Bas m, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.x = q.x ∧ bmul x0.y w = some q.y then
          balgMul b₂.unop b₁.unop w * f x0 else 0) =
      ∑ z₁, ∑ z₂, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.x = q.x ∧
            (bmul z₂ z₁).bind (fun w => bmul x0.y w) = some q.y then
          b₂.unop z₂ * b₁.unop z₁ * f x0 else 0 := by
      simp only [balgMul, Finset.sum_mul, ite_mul, zero_mul]
      trans ∑ w, ∑ x0 : QIdx m r, ∑ z₂, ∑ z₁,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.x = q.x ∧ bmul x0.y w = some q.y then
          if bmul z₂ z₁ = some w then b₂.unop z₂ * b₁.unop z₁ * f x0 else 0 else 0
      · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x0 _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext z₂; arg 2; ext x0; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext z₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
        Finset.sum_congr rfl fun x0 _ => ?_
      cases h : bmul z₂ z₁ with
      | none => simp
      | some w =>
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hw'; simp [Ne.symm hw']
        · intro hw; exact absurd (Finset.mem_univ _) hw
    have hr : (∑ z₁ : Bas m, ∑ x1 : QIdx m r,
        if x1.u = q.u ∧ x1.v = q.v ∧ x1.x = q.x ∧ bmul x1.y z₁ = some q.y then
          b₁.unop z₁ * ∑ z₂ : Bas m, ∑ x0 : QIdx m r,
            if x0.u = x1.u ∧ x0.v = x1.v ∧ x0.x = x1.x ∧ bmul x0.y z₂ = some x1.y then
              b₂.unop z₂ * f x0 else 0 else 0) =
      ∑ z₁, ∑ z₂, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.x = q.x ∧
            (bmul x0.y z₂).bind (fun v => bmul v z₁) = some q.y then
          b₁.unop z₁ * (b₂.unop z₂ * f x0) else 0 := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      trans ∑ x1 : QIdx m r, ∑ z₂, ∑ x0 : QIdx m r,
        if x1.u = q.u ∧ x1.v = q.v ∧ x1.x = q.x ∧ bmul x1.y z₁ = some q.y then
          if x0.u = x1.u ∧ x0.v = x1.v ∧ x0.x = x1.x ∧ bmul x0.y z₂ = some x1.y then
            b₁.unop z₁ * (b₂.unop z₂ * f x0) else 0 else 0
      · refine Finset.sum_congr rfl fun x1 _ => ?_
        split_ifs <;> simp [Finset.mul_sum, mul_ite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      by_cases hc : x0.u = q.u ∧ x0.v = q.v ∧ x0.x = q.x
      · rcases hc with ⟨hu, hv, hx⟩
        cases h : bmul x0.y z₂ with
        | none => simp
        | some v =>
          let x1 : QIdx m r := ⟨q.u, q.v, q.x, v, q.hx, by
            rw [(bmul_endpoints h).1, x0.hy, hu, hv]⟩
          rw [Finset.sum_eq_single x1]
          · simp [x1, hu, hv, hx]
          · intro x1' _ hne
            split_ifs with g1 g2
            · exfalso; refine hne (qidx_ext g1.1 g1.2.1 g1.2.2.1 ?_)
              exact (Option.some.inj g2.2.2.2).symm
            · rfl
            · rfl
          · intro hx1; exact absurd (Finset.mem_univ _) hx1
      · rw [if_neg (fun g => hc ⟨g.1, g.2.1, g.2.2.1⟩)]
        refine Finset.sum_eq_zero fun x1 _ => ?_
        split_ifs with g1 g2
        · exact absurd ⟨g2.1.trans g1.1, g2.2.1.trans g1.2.1, g2.2.2.1.trans g1.2.2.1⟩ hc
        · rfl
        · rfl
    rw [hl, hr]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
      Finset.sum_congr rfl fun x0 _ => ?_
    rw [← bmul_assoc]; split_ifs <;> ring
  map_zero' := LinearMap.ext fun f => funext fun q => by simp [balg_zero_apply]
  map_add' b₁ b₂ := LinearMap.ext fun f => funext fun q => by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x0 _ => ?_
    change (if _ then (b₁.unop z + b₂.unop z) * f x0 else 0) = _
    split_ifs <;> ring
  commutes' c := LinearMap.ext fun f => funext fun q => by
    change (∑ z : Bas m, ∑ x0 : QIdx m r,
        if x0.u = q.u ∧ x0.v = q.v ∧ x0.x = q.x ∧ bmul x0.y z = some q.y then
          (c • (1 : BAlg K m)) z * f x0 else 0) = c * f q
    rw [Finset.sum_eq_single (Bas.e (bTgt q.y)), Finset.sum_eq_single q]
    · change (if _ then (c * (1 : K)) * f q else 0) = c * f q; simp [bmul_e_right]
    · intro x0 _ hx0; rw [bmul_e_right]
      by_cases hs : bTgt x0.y = bTgt q.y
      · rw [if_pos hs]; split_ifs with h
        · exact absurd (qidx_ext h.1 h.2.1 h.2.2.1 (Option.some.inj h.2.2.2)) hx0
        · rfl
      · rw [if_neg hs]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; refine Finset.sum_eq_zero fun x0 _ => ?_
      cases z with
      | e i =>
        rw [bmul_e_right]
        by_cases hs : bTgt x0.y = i
        · rw [if_pos hs]; split_ifs with h
          · exact absurd (congrArg Bas.e (hs.symm.trans (congrArg bTgt (Option.some.inj h.2.2.2)))) hz
          · rfl
        · rw [if_neg hs]; simp
      | _ => simp [balg_smul_apply, balg_one_apply, balgOne]
    · intro h; exact absurd (Finset.mem_univ _) h

def qEnvAct (K : Type) [Field K] (m r : ℕ) : Env K m →ₐ[K] Module.End K (QMod K m r) :=
  Algebra.TensorProduct.lift (qLeftAct K m r) (qRightAct K m r) fun a b =>
    LinearMap.ext fun f => funext fun q => by
      change (∑ z₁ : Bas m, ∑ x1 : QIdx m r,
          if x1.u = q.u ∧ x1.v = q.v ∧ x1.y = q.y ∧ bmul z₁ x1.x = some q.x then
            a z₁ * ∑ z₂ : Bas m, ∑ x0 : QIdx m r,
              if x0.u = x1.u ∧ x0.v = x1.v ∧ x0.x = x1.x ∧ bmul x0.y z₂ = some x1.y then
                b.unop z₂ * f x0 else 0 else 0) =
        ∑ z₂ : Bas m, ∑ x2 : QIdx m r,
          if x2.u = q.u ∧ x2.v = q.v ∧ x2.x = q.x ∧ bmul x2.y z₂ = some q.y then
            b.unop z₂ * ∑ z₁ : Bas m, ∑ x0 : QIdx m r,
              if x0.u = x2.u ∧ x0.v = x2.v ∧ x0.y = x2.y ∧ bmul z₁ x0.x = some x2.x then
                a z₁ * f x0 else 0 else 0
      have hl : (∑ z₁ : Bas m, ∑ x1 : QIdx m r,
          if x1.u = q.u ∧ x1.v = q.v ∧ x1.y = q.y ∧ bmul z₁ x1.x = some q.x then
            a z₁ * ∑ z₂ : Bas m, ∑ x0 : QIdx m r,
              if x0.u = x1.u ∧ x0.v = x1.v ∧ x0.x = x1.x ∧ bmul x0.y z₂ = some x1.y then
                b.unop z₂ * f x0 else 0 else 0) =
        ∑ z₁, ∑ z₂, ∑ x0 : QIdx m r,
          if x0.u = q.u ∧ x0.v = q.v ∧ bmul z₁ x0.x = some q.x ∧ bmul x0.y z₂ = some q.y then
            a z₁ * (b.unop z₂ * f x0) else 0 := by
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        trans ∑ x1 : QIdx m r, ∑ z₂, ∑ x0 : QIdx m r,
          if x1.u = q.u ∧ x1.v = q.v ∧ x1.y = q.y ∧ bmul z₁ x1.x = some q.x then
            if x0.u = x1.u ∧ x0.v = x1.v ∧ x0.x = x1.x ∧ bmul x0.y z₂ = some x1.y then
              a z₁ * (b.unop z₂ * f x0) else 0 else 0
        · refine Finset.sum_congr rfl fun x1 _ => ?_
          split_ifs <;> simp [Finset.mul_sum, mul_ite]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x0 _ => ?_
        by_cases hc : x0.u = q.u ∧ x0.v = q.v
        · let x10 : QIdx m r := ⟨q.u, q.v, x0.x, q.y, by rw [← hc.1, ← hc.2, x0.hx], q.hy⟩
          rw [Finset.sum_eq_single x10]
          · by_cases h1 : bmul z₁ x0.x = some q.x <;> by_cases h2 : bmul x0.y z₂ = some q.y <;>
              simp [x10, hc.1, hc.2, h1, h2]
          · intro x1' _ hne; split_ifs with g1 g2
            · have heq : x1' = x10 := qidx_ext g1.1 g1.2.1 g2.2.2.1.symm g1.2.2.1
              exact absurd heq hne
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg (fun g => hc ⟨g.1, g.2.1⟩)]
          refine Finset.sum_eq_zero fun x1' _ => ?_
          split_ifs with g1 g2
          · exact absurd ⟨g2.1.trans g1.1, g2.2.1.trans g1.2.1⟩ hc
          · rfl
          · rfl
      have hr : (∑ z₂ : Bas m, ∑ x2 : QIdx m r,
          if x2.u = q.u ∧ x2.v = q.v ∧ x2.x = q.x ∧ bmul x2.y z₂ = some q.y then
            b.unop z₂ * ∑ z₁ : Bas m, ∑ x0 : QIdx m r,
              if x0.u = x2.u ∧ x0.v = x2.v ∧ x0.y = x2.y ∧ bmul z₁ x0.x = some x2.x then
                a z₁ * f x0 else 0 else 0) =
        ∑ z₁, ∑ z₂, ∑ x0 : QIdx m r,
          if x0.u = q.u ∧ x0.v = q.v ∧ bmul z₁ x0.x = some q.x ∧ bmul x0.y z₂ = some q.y then
            b.unop z₂ * (a z₁ * f x0) else 0 := by
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        trans ∑ x2 : QIdx m r, ∑ z₁, ∑ x0 : QIdx m r,
          if x2.u = q.u ∧ x2.v = q.v ∧ x2.x = q.x ∧ bmul x2.y z₂ = some q.y then
            if x0.u = x2.u ∧ x0.v = x2.v ∧ x0.y = x2.y ∧ bmul z₁ x0.x = some x2.x then
              b.unop z₂ * (a z₁ * f x0) else 0 else 0
        · refine Finset.sum_congr rfl fun x2 _ => ?_
          split_ifs <;> simp [Finset.mul_sum, mul_ite]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x0 _ => ?_
        by_cases hc : x0.u = q.u ∧ x0.v = q.v
        · let x20 : QIdx m r := ⟨q.u, q.v, q.x, x0.y, q.hx, by rw [← hc.1, ← hc.2, x0.hy]⟩
          rw [Finset.sum_eq_single x20]
          · by_cases h1 : bmul z₁ x0.x = some q.x <;> by_cases h2 : bmul x0.y z₂ = some q.y <;>
              simp [x20, hc.1, hc.2, h1, h2]
          · intro x2' _ hne; split_ifs with g1 g2
            · have heq : x2' = x20 := qidx_ext g1.1 g1.2.1 g1.2.2.1 g2.2.2.1.symm
              exact absurd heq hne
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg (fun g => hc ⟨g.1, g.2.1⟩)]
          refine Finset.sum_eq_zero fun x2' _ => ?_
          split_ifs with g1 g2
          · exact absurd ⟨g2.1.trans g1.1, g2.2.1.trans g1.2.1⟩ hc
          · rfl
          · rfl
      rw [hl, hr]
      refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
        Finset.sum_congr rfl fun x0 _ => ?_
      split_ifs <;> ring

instance instModuleEnvQMod (K : Type) [Field K] (m r : ℕ) : Module (Env K m) (QMod K m r) :=
  Module.compHom (QMod K m r) (qEnvAct K m r).toRingHom

def qBasis (K : Type) [Field K] {m r : ℕ} (p : QIdx m r) : QMod K m r := Pi.single p 1

def qOpt (K : Type) [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1)) :
    ∀ (ox oy : Option (Bas m)),
      (∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1) →
      (∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + r - v.1) → QMod K m r
  | some wx, some wy, hx, hy => qBasis K ⟨u, v, wx, wy, hx wx rfl, hy wy rfl⟩
  | _, _, _, _ => 0

lemma qOpt_some {K : Type} [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1))
    {ox oy : Option (Bas m)} {wx wy : Bas m} (h1 : ox = some wx) (h2 : oy = some wy)
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + r - v.1) :
    qOpt K u v ox oy hx hy = qBasis K ⟨u, v, wx, wy, hx wx h1, hy wy h2⟩ := by
  subst h1; subst h2; rfl

lemma qOpt_none_left {K : Type} [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1))
    {ox oy : Option (Bas m)} (h1 : ox = none)
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + r - v.1) :
    qOpt K u v ox oy hx hy = 0 := by
  subst h1; cases oy <;> rfl

lemma qOpt_none_right {K : Type} [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1))
    {ox oy : Option (Bas m)} (h2 : oy = none)
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + r - v.1) :
    qOpt K u v ox oy hx hy = 0 := by
  subst h2; cases ox <;> rfl

lemma envGen_smul_qBasis {K : Type} [Field K] {m r : ℕ} (a b : Bas m) (p : QIdx m r) :
    envGen K a b • qBasis K p =
      qOpt K p.u p.v (bmul a p.x) (bmul p.y b)
        (fun _ h => by rw [(bmul_endpoints h).2.1, p.hx])
        (fun _ h => by rw [(bmul_endpoints h).1, p.hy]) := funext fun q => by
  change qLeftAct K m r (eb K a) (qRightAct K m r (op (eb K b)) (qBasis K p)) q = _
  have hR : ∀ q1 : QIdx m r, qRightAct K m r (op (eb K b)) (qBasis K p) q1 =
      if p.u = q1.u ∧ p.v = q1.v ∧ p.x = q1.x ∧ bmul p.y b = some q1.y then 1 else 0 := by
    intro q1
    change (∑ z : Bas m, ∑ x0 : QIdx m r, _) = _
    rw [Finset.sum_eq_single b, Finset.sum_eq_single p]
    · simp [eb, qBasis]
    · intro x0 _ hx0; simp [qBasis, Pi.single_eq_of_ne hx0]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; refine Finset.sum_eq_zero fun x0 _ => by simp [eb, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (∑ z : Bas m, ∑ x1 : QIdx m r,
      if x1.u = q.u ∧ x1.v = q.v ∧ x1.y = q.y ∧ bmul z x1.x = some q.x then
        eb K a z * qRightAct K m r (op (eb K b)) (qBasis K p) x1 else 0) = _
  rw [Finset.sum_eq_single a]
  · simp only [eb, ↓reduceIte, one_mul, hR]
    rcases Option.eq_none_or_eq_some (bmul a p.x) with ha | ⟨wx, ha⟩
    · rw [qOpt_none_left _ _ ha, Pi.zero_apply]
      refine Finset.sum_eq_zero fun x1 _ => ?_
      split_ifs with g1 g2 <;> try rfl
      rw [← g2.2.2.1, ha] at g1; cases g1.2.2.2
    · rcases Option.eq_none_or_eq_some (bmul p.y b) with hb | ⟨wy, hb⟩
      · rw [qOpt_none_right _ _ hb, Pi.zero_apply]
        refine Finset.sum_eq_zero fun x1 _ => ?_
        split_ifs with g1 g2 <;> try rfl
        rw [hb] at g2; cases g2.2.2.2
      · rw [qOpt_some _ _ ha hb]; simp only [qBasis, Pi.single_apply]
        by_cases hq : q = ⟨p.u, p.v, wx, wy, by rw [(bmul_endpoints ha).2.1, p.hx],
            by rw [(bmul_endpoints hb).1, p.hy]⟩
        · rw [if_pos hq]
          let x10 : QIdx m r := ⟨p.u, p.v, p.x, wy, p.hx, by rw [(bmul_endpoints hb).1, p.hy]⟩
          rw [Finset.sum_eq_single x10]
          · subst hq; simp [x10, ha, hb]
          · intro x1 _ hne; split_ifs with g1 g2 <;> try rfl
            subst hq
            have heq : x1 = x10 := qidx_ext g1.1 g1.2.1 g2.2.2.1.symm g1.2.2.1
            exact absurd heq hne
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hq]
          refine Finset.sum_eq_zero fun x1 _ => ?_
          split_ifs with g1 g2 <;> try rfl
          exfalso; refine hq (qidx_ext ?_ ?_ ?_ ?_)
          · exact (g2.1.trans g1.1).symm
          · exact (g2.2.1.trans g1.2.1).symm
          · rw [← g2.2.2.1, ha] at g1; exact (Option.some.inj g1.2.2.2).symm
          · rw [← g1.2.2.1]; exact (Option.some.inj (hb.symm.trans g2.2.2.2)).symm
  · intro z _ hz; refine Finset.sum_eq_zero fun x1 _ => by simp [eb, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma smul_qMod_comm_scalar {K : Type} [Field K] {m r : ℕ} (z : Env K m) (c : K)
    (f : QMod K m r) : z • (c • f) = c • (z • f) :=
  (qEnvAct K m r z).map_smul c f

def qTopIdx {m r : ℕ} (hr : r < m) (u : Fin (m - r)) (v : Fin (r + 1)) : QIdx m r :=
  ⟨u, v, .e ⟨1 + u.1 + v.1, by omega⟩, .e ⟨1 + u.1 + r - v.1, by omega⟩, rfl, rfl⟩

lemma qBasis_eq_envGen_smul {K : Type} [Field K] {m r : ℕ} (hr : r < m) (p : QIdx m r) :
    envGen K p.x p.y • qBasis K (qTopIdx hr p.u p.v) = qBasis K p := by
  rw [envGen_smul_qBasis, qOpt_some _ _
    (show bmul p.x (qTopIdx hr p.u p.v).x = some p.x by
      rw [qTopIdx, bmul_e_right, if_pos (Fin.ext p.hx)])
    (show bmul (qTopIdx hr p.u p.v).y p.y = some p.y by
      rw [qTopIdx, bmul_e_left, if_pos (Fin.ext p.hy.symm)])]
  rfl

def qProjPhiK (K : Type) [Field K] {m r : ℕ} (uv : Fin (m - r) × Fin (r + 1)) :
    QMod K m r →ₗ[K] Env K m where
  toFun g := ∑ p : QIdx m r, if p.u = uv.1 ∧ p.v = uv.2 then g p • envGen K p.x p.y else 0
  map_add' g₁ g₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [add_smul]
  map_smul' c g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [mul_smul]

lemma qProjPhiK_smul {K : Type} [Field K] {m r : ℕ} (uv : Fin (m - r) × Fin (r + 1))
    (z : Env K m) (f : QMod K m r) : qProjPhiK K uv (z • f) = z * qProjPhiK K uv f := by
  have hbas : ∀ (za zb : Bas m) (q : QIdx m r),
      qProjPhiK K uv (envGen K za zb • qBasis K q) =
        envGen K za zb * qProjPhiK K uv (qBasis K q) := fun za zb q => by
    have hΦq : ∀ q0 : QIdx m r, qProjPhiK K uv (qBasis K q0) =
        if q0.u = uv.1 ∧ q0.v = uv.2 then envGen K q0.x q0.y else 0 := fun q0 => by
      change (∑ p : QIdx m r, _) = _
      rw [Finset.sum_eq_single q0]
      · simp [qBasis]
      · intro p _ hp; simp [qBasis, Pi.single_eq_of_ne hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hΦq q, envGen_smul_qBasis, mul_ite, mul_zero]
    simp only [envGen, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, eb_mul]
    rcases Option.eq_none_or_eq_some (bmul za q.x) with h1 | ⟨wx, h1⟩
    · rw [qOpt_none_left _ _ h1, h1, map_zero]; simp [oeb]
    · rcases Option.eq_none_or_eq_some (bmul q.y zb) with h2 | ⟨wy, h2⟩
      · rw [qOpt_none_right _ _ h2, h2, map_zero]; simp [oeb]
      · rw [qOpt_some _ _ h1 h2, h1, h2, hΦq]; simp [oeb, envGen]
  induction (env_mem_radFilt_zero z) using Submodule.span_induction with
  | zero =>
    have h0 : (0 : Env K m) • f = 0 := by change qEnvAct K m r 0 f = 0; rw [map_zero]; rfl
    rw [h0, map_zero, zero_mul]
  | add _ _ _ _ h1 h2 => rw [add_smul, map_add, h1, h2, add_mul]
  | smul c w _ hw =>
    have hsc : (c • w) • f = c • (w • f) :=
      congrFun (congrArg DFunLike.coe (LinearMapClass.map_smul (qEnvAct K m r) c w)) f
    rw [hsc, map_smul, hw, smul_mul_assoc]
  | mem _ hz =>
    rcases hz with ⟨za, zb, _, rfl⟩
    have hf : f = ∑ q : QIdx m r, f q • qBasis K q :=
      funext fun w => by simp [qBasis, Finset.sum_apply, Pi.single_apply]
    have hss : envGen K za zb • f = ∑ q : QIdx m r, f q • (envGen K za zb • qBasis K q) := by
      conv_lhs => rw [hf]
      change qEnvAct K m r (envGen K za zb) (∑ q : QIdx m r, f q • qBasis K q) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun q _ => smul_qMod_comm_scalar _ _ _
    rw [hss, map_sum]
    conv_rhs => rw [hf]
    simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, hbas]

lemma projective_qMod (K : Type) [Field K] {m r : ℕ} (hr : r < m) :
    Module.Projective (Env K m) (QMod K m r) := by
  let I := Fin (m - r) × Fin (r + 1)
  let φ : QMod K m r →ₗ[Env K m] (I → Env K m) :=
    { toFun := fun f uv => qProjPhiK K uv f
      map_add' := fun f g => funext fun uv => map_add (qProjPhiK K uv) f g
      map_smul' := fun z f => funext fun uv => qProjPhiK_smul uv z f }
  let ψ : (I → Env K m) →ₗ[Env K m] QMod K m r :=
    { toFun := fun g => ∑ uv : I, g uv • qBasis K (qTopIdx hr uv.1 uv.2)
      map_add' := fun g₁ g₂ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun uv _ => add_smul (g₁ uv) (g₂ uv) _
      map_smul' := fun z g => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun uv _ => mul_smul z (g uv) _ }
  refine Module.Projective.of_split φ ψ (LinearMap.ext fun f => ?_)
  change (∑ uv : I, (qProjPhiK K uv f) • qBasis K (qTopIdx hr uv.1 uv.2)) = f
  have hsc : ∀ (c : K) (w : Env K m) (g : QMod K m r), (c • w) • g = c • (w • g) := fun c w g =>
    congrFun (congrArg DFunLike.coe (LinearMapClass.map_smul (qEnvAct K m r) c w)) g
  have h0s : ∀ g : QMod K m r, (0 : Env K m) • g = 0 := fun g => by
    change qEnvAct K m r 0 g = 0; rw [map_zero]; rfl
  simp only [qProjPhiK, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul, ite_smul, hsc, h0s]
  rw [Finset.sum_comm]
  trans ∑ p : QIdx m r, f p • qBasis K p
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (p.u, p.v)]
    · simp [qBasis_eq_envGen_smul hr p]
    · intro uv _ huv; rw [if_neg (fun ⟨h1, h2⟩ => huv (Prod.ext h1 h2).symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact funext fun q => by simp [qBasis, Finset.sum_apply, Pi.single_apply]

/-- Elementary `Env K m`-linear step `(u, v, x, y) ↦ c • (u', v', x * rx, ly * y)`. -/
def elemStep (K : Type) [Field K] {m r₁ r₂ : ℕ}
    (u : Fin (m - r₁)) (v : Fin (r₁ + 1)) (u' : Fin (m - r₂)) (v' : Fin (r₂ + 1))
    (rx ly : Bas m) (hrx : (bTgt rx).1 = 1 + u'.1 + v'.1)
    (hly : (bSrc ly).1 = 1 + u'.1 + r₂ - v'.1) (c : K) :
    QMod K m r₁ →ₗ[Env K m] QMod K m r₂ where
  toFun f := ∑ p : QIdx m r₁,
    if p.u = u ∧ p.v = v then
      (c * f p) • qOpt K u' v' (bmul p.x rx) (bmul ly p.y)
        (fun _ h => by rw [(bmul_endpoints h).2.1, hrx])
        (fun _ h => by rw [(bmul_endpoints h).1, hly])
    else 0
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, add_smul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  map_smul' z f := by
    have hK : ∀ (t : K) (g : QMod K m r₁),
        (∑ p : QIdx m r₁, if p.u = u ∧ p.v = v then
          (c * (t • g) p) • qOpt K u' v' (bmul p.x rx) (bmul ly p.y)
            (fun _ h => by rw [(bmul_endpoints h).2.1, hrx])
            (fun _ h => by rw [(bmul_endpoints h).1, hly]) else 0) =
        t • ∑ p : QIdx m r₁, if p.u = u ∧ p.v = v then
          (c * g p) • qOpt K u' v' (bmul p.x rx) (bmul ly p.y)
            (fun _ h => by rw [(bmul_endpoints h).2.1, hrx])
            (fun _ h => by rw [(bmul_endpoints h).1, hly]) else 0 := fun t g => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [smul_smul, mul_left_comm]
    have hGen : ∀ (a b : Bas m) (p0 : QIdx m r₁),
        (∑ p : QIdx m r₁, if p.u = u ∧ p.v = v then
          (c * (envGen K a b • qBasis K p0) p) • qOpt K u' v' (bmul p.x rx) (bmul ly p.y)
            (fun _ h => by rw [(bmul_endpoints h).2.1, hrx])
            (fun _ h => by rw [(bmul_endpoints h).1, hly]) else 0) =
        envGen K a b • (if p0.u = u ∧ p0.v = v then
          c • qOpt K u' v' (bmul p0.x rx) (bmul ly p0.y)
            (fun _ h => by rw [(bmul_endpoints h).2.1, hrx])
            (fun _ h => by rw [(bmul_endpoints h).1, hly]) else 0) := by
      intro a b p0
      rw [envGen_smul_qBasis]
      by_cases h0 : p0.u = u ∧ p0.v = v
      · rw [if_pos h0, smul_qMod_comm_scalar]
        have hl : (∑ p : QIdx m r₁, if p.u = u ∧ p.v = v then
            (c * qOpt K p0.u p0.v (bmul a p0.x) (bmul p0.y b)
              (fun _ h => by rw [(bmul_endpoints h).2.1, p0.hx])
              (fun _ h => by rw [(bmul_endpoints h).1, p0.hy]) p) •
            qOpt K u' v' (bmul p.x rx) (bmul ly p.y)
              (fun _ h => by rw [(bmul_endpoints h).2.1, hrx])
              (fun _ h => by rw [(bmul_endpoints h).1, hly]) else 0) =
          c • qOpt K u' v' ((bmul a p0.x).bind fun wx => bmul wx rx)
            ((bmul p0.y b).bind fun wy => bmul ly wy)
            (fun _ h => by
              rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
              rw [(bmul_endpoints h2).2.1, hrx])
            (fun _ h => by
              rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
              rw [(bmul_endpoints h2).1, hly]) := by
          rcases Option.eq_none_or_eq_some (bmul a p0.x) with h1 | ⟨wx, h1⟩
          · rw [qOpt_none_left _ _ h1, qOpt_none_left _ _ (by simp only [h1, Option.bind_none])]; simp
          · rcases Option.eq_none_or_eq_some (bmul p0.y b) with h2 | ⟨wy, h2⟩
            · rw [qOpt_none_right _ _ h2, qOpt_none_right _ _ (by simp only [h2, Option.bind_none])]; simp
            · rw [qOpt_some _ _ h1 h2]
              let p1 : QIdx m r₁ := ⟨p0.u, p0.v, wx, wy,
                by rw [(bmul_endpoints h1).2.1, p0.hx], by rw [(bmul_endpoints h2).1, p0.hy]⟩
              rw [Finset.sum_eq_single p1]
              · simp only [p1, h0.1, h0.2, and_self, ↓reduceIte, qBasis, Pi.single_eq_same,
                  mul_one]
                congr 1
                rcases Option.eq_none_or_eq_some (bmul wx rx) with g1 | ⟨ux, g1⟩
                · rw [qOpt_none_left _ _ g1,
                    qOpt_none_left _ _ (by simp only [h1, Option.bind_some, g1])]
                · rcases Option.eq_none_or_eq_some (bmul ly wy) with g2 | ⟨uy, g2⟩
                  · rw [qOpt_none_right _ _ g2,
                      qOpt_none_right _ _ (by simp only [h2, Option.bind_some, g2])]
                  · rw [qOpt_some _ _ g1 g2,
                      qOpt_some _ _ (show _ = some ux by rw [h1, Option.bind_some, g1])
                        (show _ = some uy by rw [h2, Option.bind_some, g2])]
              · intro p _ hp
                simp only [qBasis, Pi.single_apply]
                rw [if_neg (show p ≠ p1 from hp), mul_zero, zero_smul, ite_self]
              · intro h; exact absurd (Finset.mem_univ _) h
        have hr : envGen K a b • qOpt K u' v' (bmul p0.x rx) (bmul ly p0.y)
            (fun _ h => by rw [(bmul_endpoints h).2.1, hrx])
            (fun _ h => by rw [(bmul_endpoints h).1, hly]) =
          qOpt K u' v' ((bmul p0.x rx).bind fun vx => bmul a vx)
            ((bmul ly p0.y).bind fun vy => bmul vy b)
            (fun _ h => by
              rcases Option.bind_eq_some_iff.mp h with ⟨_, h1', h2'⟩
              rw [(bmul_endpoints h2').2.1, (bmul_endpoints h1').2.1, hrx])
            (fun _ h => by
              rcases Option.bind_eq_some_iff.mp h with ⟨_, h1', h2'⟩
              rw [(bmul_endpoints h2').1, (bmul_endpoints h1').1, hly]) := by
          rcases Option.eq_none_or_eq_some (bmul p0.x rx) with h1 | ⟨vx, h1⟩
          · rw [qOpt_none_left _ _ h1, qOpt_none_left _ _ (by simp only [h1, Option.bind_none])]; exact smul_zero _
          · rcases Option.eq_none_or_eq_some (bmul ly p0.y) with h2 | ⟨vy, h2⟩
            · rw [qOpt_none_right _ _ h2, qOpt_none_right _ _ (by simp only [h2, Option.bind_none])]; exact smul_zero _
            · rw [qOpt_some _ _ h1 h2, envGen_smul_qBasis]
              rcases Option.eq_none_or_eq_some (bmul a vx) with g1 | ⟨ux, g1⟩
              · rw [qOpt_none_left _ _ g1,
                  qOpt_none_left _ _ (by simp only [h1, Option.bind_some, g1])]
              · rcases Option.eq_none_or_eq_some (bmul vy b) with g2 | ⟨uy, g2⟩
                · rw [qOpt_none_right _ _ g2,
                    qOpt_none_right _ _ (by simp only [h2, Option.bind_some, g2])]
                · rw [qOpt_some _ _ g1 g2,
                    qOpt_some _ _ (show _ = some ux by rw [h1, Option.bind_some, g1])
                      (show _ = some uy by rw [h2, Option.bind_some, g2])]
        rw [hl, hr]; congr 1
        have ea := bmul_assoc a p0.x rx
        have eb' := (bmul_assoc ly p0.y b).symm
        rcases Option.eq_none_or_eq_some ((bmul a p0.x).bind fun wx => bmul wx rx) with g1 | ⟨ux, g1⟩
        · rw [qOpt_none_left _ _ g1, qOpt_none_left _ _ (ea ▸ g1)]
        · rcases Option.eq_none_or_eq_some ((bmul p0.y b).bind fun wy => bmul ly wy) with g2 | ⟨uy, g2⟩
          · rw [qOpt_none_right _ _ g2, qOpt_none_right _ _ (eb' ▸ g2)]
          · rw [qOpt_some _ _ g1 g2, qOpt_some _ _ (ea ▸ g1) (eb' ▸ g2)]
      · rw [if_neg h0, smul_zero]
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hp <;> try rfl
        rcases Option.eq_none_or_eq_some (bmul a p0.x) with h1 | ⟨wx, h1⟩
        · rw [qOpt_none_left _ _ h1]; simp
        · rcases Option.eq_none_or_eq_some (bmul p0.y b) with h2 | ⟨wy, h2⟩
          · rw [qOpt_none_right _ _ h2]; simp
          · rw [qOpt_some _ _ h1 h2]; simp only [qBasis, Pi.single_apply]
            split_ifs with he
            · exfalso; apply h0; cases he; exact hp
            · simp
    let mkF : QMod K m r₁ →ₗ[K] QMod K m r₂ :=
      { toFun := fun g => ∑ p : QIdx m r₁, if p.u = u ∧ p.v = v then
          (c * g p) • qOpt K u' v' (bmul p.x rx) (bmul ly p.y)
            (fun _ h => by rw [(bmul_endpoints h).2.1, hrx])
            (fun _ h => by rw [(bmul_endpoints h).1, hly]) else 0
        map_add' := fun g₁ g₂ => by
          simp only [Pi.add_apply, mul_add, add_smul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        map_smul' := hK }
    change mkF (z • f) = z • mkF f
    induction (env_mem_radFilt_zero z) using Submodule.span_induction with
    | zero =>
      have h0a : (0 : Env K m) • f = 0 := by change qEnvAct K m r₁ 0 f = 0; rw [map_zero]; rfl
      have h0b : (0 : Env K m) • mkF f = 0 := by
        change qEnvAct K m r₂ 0 (mkF f) = 0; rw [map_zero]; rfl
      rw [h0a, map_zero, h0b]
    | add _ _ _ _ h1 h2 => simp [add_smul, map_add, h1, h2]
    | smul t w _ hw =>
      have hsc : ∀ {r0} (g : QMod K m r0), (t • w) • g = t • (w • g) := fun {r0} g =>
        congrFun (congrArg DFunLike.coe (LinearMapClass.map_smul (qEnvAct K m r0) t w)) g
      rw [hsc, map_smul, hw, hsc]
    | mem _ hz =>
      rcases hz with ⟨a, b, _, rfl⟩
      have hf : f = ∑ p0 : QIdx m r₁, f p0 • qBasis K p0 :=
        funext fun w => by simp [qBasis, Finset.sum_apply, Pi.single_apply]
      have hss1 : envGen K a b • f =
          ∑ p0 : QIdx m r₁, f p0 • (envGen K a b • qBasis K p0) := by
        conv_lhs => rw [hf]
        change qEnvAct K m r₁ (envGen K a b) _ = _; rw [map_sum]
        exact Finset.sum_congr rfl fun p0 _ => smul_qMod_comm_scalar _ _ _
      have hss2 : envGen K a b • mkF f =
          ∑ p0 : QIdx m r₁, f p0 • (envGen K a b • mkF (qBasis K p0)) := by
        conv_lhs => rw [hf]; rw [map_sum mkF]
        change qEnvAct K m r₂ (envGen K a b) _ = _; rw [map_sum]
        exact Finset.sum_congr rfl fun p0 _ => by
          rw [map_smul]; exact smul_qMod_comm_scalar _ _ _
      rw [hss1, map_sum, hss2]
      refine Finset.sum_congr rfl fun p0 _ => by
        rw [map_smul]; refine congrArg (f p0 • ·) ((hGen a b p0).trans ?_)
        refine congrArg (envGen K a b • ·) (Eq.symm ?_)
        change (∑ p : QIdx m r₁, _) = _
        rw [Finset.sum_eq_single p0]
        · simp [qBasis]
        · intro p _ hp; simp [qBasis, Pi.single_eq_of_ne hp]
        · intro h; exact absurd (Finset.mem_univ _) h

lemma elemStep_qBasis {K : Type} [Field K] {m r₁ r₂ : ℕ}
    (u : Fin (m - r₁)) (v : Fin (r₁ + 1)) (u' : Fin (m - r₂)) (v' : Fin (r₂ + 1))
    (rx ly : Bas m) (hrx : (bTgt rx).1 = 1 + u'.1 + v'.1)
    (hly : (bSrc ly).1 = 1 + u'.1 + r₂ - v'.1) (c : K) (p : QIdx m r₁) :
    elemStep K u v u' v' rx ly hrx hly c (qBasis K p) =
      if p.u = u ∧ p.v = v then
        c • qOpt K u' v' (bmul p.x rx) (bmul ly p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1, hrx])
          (fun _ h => by rw [(bmul_endpoints h).1, hly])
      else 0 := by
  change (∑ q : QIdx m r₁, _) = _
  rw [Finset.sum_eq_single p]
  · simp [qBasis]
  · intro q _ hq; simp [qBasis, Pi.single_eq_of_ne hq]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma elemStep_range_le_rad {K : Type} [Field K] {m r₁ r₂ : ℕ} (hr₂ : r₂ < m)
    (u : Fin (m - r₁)) (v : Fin (r₁ + 1)) (u' : Fin (m - r₂)) (v' : Fin (r₂ + 1))
    (rx ly : Bas m) (hrx : (bTgt rx).1 = 1 + u'.1 + v'.1)
    (hly : (bSrc ly).1 = 1 + u'.1 + r₂ - v'.1) (c : K)
    (hdeg : 1 ≤ bDeg rx + bDeg ly) :
    LinearMap.range (elemStep K u v u' v' rx ly hrx hly c) ≤ envRad K m • ⊤ := by
  rintro _ ⟨f, rfl⟩
  refine sum_mem fun p _ => ?_
  split_ifs
  · rcases Option.eq_none_or_eq_some (bmul p.x rx) with h1 | ⟨wx, h1⟩
    · rw [qOpt_none_left _ _ h1]; simp
    · rcases Option.eq_none_or_eq_some (bmul ly p.y) with h2 | ⟨wy, h2⟩
      · rw [qOpt_none_right _ _ h2]; simp
      · rw [qOpt_some _ _ h1 h2]
        rw [← qBasis_eq_envGen_smul hr₂ ⟨u', v', wx, wy,
          by rw [(bmul_endpoints h1).2.1, hrx], by rw [(bmul_endpoints h2).1, hly]⟩]
        have hsc : (c * f p) • (envGen K wx wy • qBasis K (qTopIdx hr₂ u' v')) =
            ((c * f p) • envGen K wx wy) • qBasis K (qTopIdx hr₂ u' v') := by
          change _ = qEnvAct K m r₂ _ _; rw [LinearMapClass.map_smul]; rfl
        rw [hsc]
        refine Submodule.smul_mem_smul ?_ Submodule.mem_top
        have d1 := (bmul_endpoints h1).2.2.2
        have d2 := (bmul_endpoints h2).2.2.2
        exact Submodule.smul_mem (radFilt K m 1) (c * f p) (envGen_mem_envRad (by omega))
  · exact zero_mem _

lemma qMod_hom_ext {K : Type} [Field K] {m r : ℕ} {M : Type} [AddCommGroup M]
    [Module (Env K m) M] {f g : QMod K m r →ₗ[Env K m] M}
    (_hsc : ∀ (c : K) (x : QMod K m r), f (c • x) = g (c • x) ∨ True)
    (h : ∀ p : QIdx m r, f (qBasis K p) = g (qBasis K p)) : f = g := by
  refine LinearMap.ext fun φ => ?_
  have hφ : φ = ∑ p : QIdx m r, (algebraMap K (Env K m) (φ p)) • qBasis K p := funext fun q => by
    have : ∀ (c : K) (x : QMod K m r), algebraMap K (Env K m) c • x = c • x := fun c x => by
      change qEnvAct K m r (algebraMap K (Env K m) c) x = c • x
      rw [AlgHom.commutes]; rfl
    simp_rw [this]; simp [qBasis, Finset.sum_apply, Pi.single_apply]
  rw [hφ, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, map_smul, h p]

lemma qOpt_mem_rad {K : Type} [Field K] {m r : ℕ} (hr : r < m)
    (u : Fin (m - r)) (v : Fin (r + 1)) (ox oy : Option (Bas m))
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + r - v.1)
    (hd : ∀ wx wy, ox = some wx → oy = some wy → 1 ≤ bDeg wx + bDeg wy) :
    qOpt K u v ox oy hx hy ∈ (envRad K m • ⊤ : Submodule (Env K m) (QMod K m r)) := by
  rcases Option.eq_none_or_eq_some ox with h1 | ⟨wx, h1⟩
  · rw [qOpt_none_left _ _ h1]; simp
  · rcases Option.eq_none_or_eq_some oy with h2 | ⟨wy, h2⟩
    · rw [qOpt_none_right _ _ h2]; simp
    · rw [qOpt_some _ _ h1 h2]
      rw [← qBasis_eq_envGen_smul hr ⟨u, v, wx, wy, hx wx h1, hy wy h2⟩]
      exact Submodule.smul_mem_smul (envGen_mem_envRad (hd wx wy h1 h2)) Submodule.mem_top

lemma qOpt_congr {K : Type} [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1))
    {ox₁ ox₂ oy₁ oy₂ : Option (Bas m)} (h1 : ox₁ = ox₂) (h2 : oy₁ = oy₂)
    {hx₁ hy₁ hx₂ hy₂} :
    qOpt K u v ox₁ oy₁ hx₁ hy₁ = qOpt K u v ox₂ oy₂ hx₂ hy₂ := by
  subst h1; subst h2; rfl

lemma smul_qOpt_congr {K : Type} [Field K] {m r : ℕ} (c : K) (u : Fin (m - r)) (v : Fin (r + 1))
    {ox₁ ox₂ oy₁ oy₂ : Option (Bas m)} (h1 : ox₁ = ox₂) (h2 : oy₁ = oy₂) {hx₁ hy₁ hx₂ hy₂} :
    c • qOpt K u v ox₁ oy₁ hx₁ hy₁ = c • qOpt K u v ox₂ oy₂ hx₂ hy₂ :=
  congrArg (c • ·) (qOpt_congr u v h1 h2)

lemma qnL_eq {K : Type} [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1))
    (oy : Option (Bas m)) {hx hy} : qOpt K u v none oy hx hy = 0 := rfl

lemma qnR_eq {K : Type} [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1))
    (ox : Option (Bas m)) {hx hy} : qOpt K u v ox none hx hy = 0 := by cases ox <;> rfl

lemma op_sum_balg {K : Type} [Field K] {m : ℕ} {ι : Type} (s : Finset ι) (f : ι → BAlg K m) :
    op (∑ i ∈ s, f i) = ∑ i ∈ s, op (f i) :=
  map_sum (MulOpposite.opLinearEquiv K : BAlg K m ≃ₗ[K] (BAlg K m)ᵐᵒᵖ).toLinearMap f s

/-! ### Section 4: Chebyshev-diamond differentials and `d ∘ d = 0` -/

def sgn (K : Type) [Field K] (t : ℕ) : K := (-1 : K) ^ t

lemma sgn_succ (K : Type) [Field K] (t : ℕ) : sgn K (t + 1) = -sgn K t := by
  simp [sgn, pow_succ]

lemma sgn_add (K : Type) [Field K] (a b : ℕ) : sgn K (a + b) = sgn K a * sgn K b :=
  pow_add (-1 : K) a b

lemma sgn_ne_zero (K : Type) [Field K] (t : ℕ) : sgn K t ≠ 0 :=
  pow_ne_zero t (neg_ne_zero.mpr one_ne_zero)

/-- Lower differentials `d_k : Q_k → Q_{k-1}` for `1 ≤ k < m`. -/
def dLow (K : Type) [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    QMod K m k →ₗ[Env K m] QMod K m (k - 1) :=
  ∑ u : Fin (m - k), ∑ v : Fin (k + 1),
    ((if hv : 0 < v.1 then
        elemStep K u v ⟨u.1, by omega⟩ ⟨v.1 - 1, by omega⟩
          (.b ⟨u.1 + v.1, by omega⟩) (.e ⟨1 + u.1 + k - v.1, by omega⟩)
          (by simp [bTgt]; omega) (by simp [bSrc]; omega) 1 +
        elemStep K u v ⟨u.1 + 1, by omega⟩ ⟨v.1 - 1, by omega⟩
          (.e ⟨1 + u.1 + v.1, by omega⟩) (.b ⟨1 + u.1 + k - v.1, by omega⟩)
          (by simp [bTgt]; omega) (by simp [bSrc]; omega) (sgn K v.1)
      else 0) +
     (if hvk : v.1 < k then
        elemStep K u v ⟨u.1, by omega⟩ ⟨v.1, by omega⟩
          (.e ⟨1 + u.1 + v.1, by omega⟩) (.a ⟨u.1 + k - v.1, by omega⟩)
          (by simp [bTgt]) (by simp [bSrc]; omega) (sgn K k) +
        elemStep K u v ⟨u.1 + 1, by omega⟩ ⟨v.1, by omega⟩
          (.a ⟨1 + u.1 + v.1, by omega⟩) (.e ⟨1 + u.1 + k - v.1, by omega⟩)
          (by simp [bTgt]; omega) (by simp [bSrc]; omega) (sgn K v.1)
      else 0))

/-- Middle reflection differential `d_m : Q_{m-1} → Q_{m-1}` for `1 ≤ m`. -/
def dMid (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    QMod K m (m - 1) →ₗ[Env K m] QMod K m (m - 1) :=
  let u0 : Fin (m - (m - 1)) := ⟨0, by omega⟩
  ∑ v : Fin (m - 1 + 1),
    (elemStep K u0 v u0 v (.c ⟨v.1, by omega⟩) (.e ⟨m - v.1, by omega⟩)
        (by simp [bTgt, u0]; omega) (by simp [bSrc, u0]; omega) (sgn K (m * v.1)) +
     elemStep K u0 v u0 v (.e ⟨1 + v.1, by omega⟩) (.c ⟨m - 1 - v.1, by omega⟩)
        (by simp [bTgt, u0]) (by simp [bSrc, u0]; omega) (sgn K (m * (v.1 + 1))) +
     (if hv : 0 < v.1 then
        elemStep K u0 v u0 ⟨v.1 - 1, by omega⟩
          (.b ⟨v.1, by omega⟩) (.b ⟨m - v.1, by omega⟩)
          (by simp [bTgt, u0]; omega) (by simp [bSrc, u0]; omega) (sgn K (m * v.1))
      else 0) +
     (if hvm : v.1 + 1 < m then
        elemStep K u0 v u0 ⟨v.1 + 1, by omega⟩
          (.a ⟨1 + v.1, by omega⟩) (.a ⟨m - 1 - v.1, by omega⟩)
          (by simp [bTgt, u0]; omega) (by simp [bSrc, u0]; omega) (sgn K (m * (v.1 + 1)))
      else 0))

/-- Upper differentials `d_{2m-k} : Q_{k-1} → Q_k` for `1 ≤ k < m`. -/
def dHigh (K : Type) [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    QMod K m (k - 1) →ₗ[Env K m] QMod K m k :=
  ∑ u : Fin (m - (k - 1)), ∑ v : Fin (k - 1 + 1),
    ((if hu : u.1 < m - k then
        elemStep K u v ⟨u.1, hu⟩ ⟨v.1 + 1, by omega⟩
          (.a ⟨1 + u.1 + v.1, by omega⟩) (.e ⟨1 + u.1 + (k - 1) - v.1, by omega⟩)
          (by simp [bTgt]; omega) (by simp [bSrc]; omega) 1 +
        elemStep K u v ⟨u.1, hu⟩ ⟨v.1, by omega⟩
          (.e ⟨1 + u.1 + v.1, by omega⟩) (.b ⟨1 + u.1 + (k - 1) - v.1, by omega⟩)
          (by simp [bTgt]) (by simp [bSrc]; omega) (sgn K k)
      else 0) +
     (if hu0 : 0 < u.1 then
        elemStep K u v ⟨u.1 - 1, by omega⟩ ⟨v.1, by omega⟩
          (.b ⟨u.1 + v.1, by omega⟩) (.e ⟨1 + u.1 + (k - 1) - v.1, by omega⟩)
          (by simp [bTgt]; omega) (by simp [bSrc]; omega) (sgn K v.1) +
        elemStep K u v ⟨u.1 - 1, by omega⟩ ⟨v.1 + 1, by omega⟩
          (.e ⟨1 + u.1 + v.1, by omega⟩) (.a ⟨u.1 + (k - 1) - v.1, by omega⟩)
          (by simp [bTgt]; omega) (by simp [bSrc]; omega) (-sgn K v.1)
      else 0))

lemma sum_le_rad {R P Q : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {J : Ideal R} {ι : Type} (s : Finset ι)
    (F : ι → P →ₗ[R] Q) (h : ∀ i ∈ s, LinearMap.range (F i) ≤ J • ⊤) :
    LinearMap.range (∑ i ∈ s, F i) ≤ J • ⊤ := by
  rintro _ ⟨x, rfl⟩; rw [LinearMap.sum_apply]
  exact sum_mem fun i hi => h i hi (LinearMap.mem_range_self _ x)

lemma add_le_rad {R P Q : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {J : Ideal R} {f g : P →ₗ[R] Q}
    (hf : LinearMap.range f ≤ J • ⊤) (hg : LinearMap.range g ≤ J • ⊤) :
    LinearMap.range (f + g) ≤ J • ⊤ := by
  rintro _ ⟨x, rfl⟩; exact add_mem (hf ⟨x, rfl⟩) (hg ⟨x, rfl⟩)

lemma dLow_range_le_rad (K : Type) [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    LinearMap.range (dLow K hk1 hkm) ≤ envRad K m • ⊤ := by
  have hk0 : k - 1 < m := by omega
  refine sum_le_rad _ _ fun u _ => sum_le_rad _ _ fun v _ => add_le_rad ?_ ?_
  · split_ifs
    · exact add_le_rad (elemStep_range_le_rad hk0 _ _ _ _ _ _ _ _ _ (by simp [bDeg]))
        (elemStep_range_le_rad hk0 _ _ _ _ _ _ _ _ _ (by simp [bDeg]))
    · simp
  · split_ifs
    · exact add_le_rad (elemStep_range_le_rad hk0 _ _ _ _ _ _ _ _ _ (by simp [bDeg]))
        (elemStep_range_le_rad hk0 _ _ _ _ _ _ _ _ _ (by simp [bDeg]))
    · simp

lemma dMid_range_le_rad (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    LinearMap.range (dMid K hm) ≤ envRad K m • ⊤ := by
  have hm0 : m - 1 < m := by omega
  refine sum_le_rad _ _ fun v _ => add_le_rad (add_le_rad (add_le_rad ?_ ?_) ?_) ?_
  · exact elemStep_range_le_rad hm0 _ _ _ _ _ _ _ _ _ (by simp [bDeg])
  · exact elemStep_range_le_rad hm0 _ _ _ _ _ _ _ _ _ (by simp [bDeg])
  · split_ifs
    · exact elemStep_range_le_rad hm0 _ _ _ _ _ _ _ _ _ (by simp [bDeg])
    · simp
  · split_ifs
    · exact elemStep_range_le_rad hm0 _ _ _ _ _ _ _ _ _ (by simp [bDeg])
    · simp

lemma dHigh_range_le_rad (K : Type) [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    LinearMap.range (dHigh K hk1 hkm) ≤ envRad K m • ⊤ := by
  refine sum_le_rad _ _ fun u _ => sum_le_rad _ _ fun v _ => add_le_rad ?_ ?_
  · split_ifs
    · exact add_le_rad (elemStep_range_le_rad hkm _ _ _ _ _ _ _ _ _ (by simp [bDeg]))
        (elemStep_range_le_rad hkm _ _ _ _ _ _ _ _ _ (by simp [bDeg]))
    · simp
  · split_ifs
    · exact add_le_rad (elemStep_range_le_rad hkm _ _ _ _ _ _ _ _ _ (by simp [bDeg]))
        (elemStep_range_le_rad hkm _ _ _ _ _ _ _ _ _ (by simp [bDeg]))
    · simp

/-- Augmentation `ε : Q_0 → D(BAlg K m)`, `(u, 0, x, y) ↦ (z ↦ tr_c(y * z * x))`. -/
def trC {K : Type} [Field K] {m : ℕ} : BAlg K m →ₗ[K] K where
  toFun p := ∑ i : Fin m, p (.c i)
  map_add' p q := by simp [balg_add_apply, Finset.sum_add_distrib]
  map_smul' c p := by simp [balg_smul_apply, Finset.mul_sum]

def dualTo {K A : Type} [Field K] [Ring A] [Algebra K A]
    (f : DualBimodule K A) : Module.Dual K A := f

lemma dualTo_zero {K A : Type} [Field K] [Ring A] [Algebra K A] :
    dualTo (0 : DualBimodule K A) = 0 := rfl

lemma dualTo_add {K A : Type} [Field K] [Ring A] [Algebra K A]
    (f g : DualBimodule K A) : dualTo (f + g) = dualTo f + dualTo g := rfl

def epsMapK (K : Type) [Field K] (m : ℕ) : QMod K m 0 →ₗ[K] Module.Dual K (BAlg K m) where
  toFun g :=
    { toFun := fun z => ∑ p : QIdx m 0, g p * trC (eb K p.y * z * eb K p.x)
      map_add' := fun z₁ z₂ => by
        simp only [mul_add, add_mul, map_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  map_add' g₁ g₂ := LinearMap.ext fun z => by
    simp [LinearMap.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c g := LinearMap.ext fun z => by
    simp [LinearMap.smul_apply, Finset.mul_sum, mul_assoc]

def epsMap (K : Type) [Field K] (m : ℕ) :
    QMod K m 0 →ₗ[Env K m] DualBimodule K (BAlg K m) where
  toFun f := epsMapK K m f
  map_add' f g := map_add (epsMapK K m) f g
  map_smul' r f := by
    let E := epsMapK K m
    have hgen : ∀ a b : Bas m,
        E (envGen K a b • f) = dualBimoduleAction K (BAlg K m) (envGen K a b) (E f) :=
      fun a b => by
      have hf : f = ∑ p : QIdx m 0, f p • qBasis K p :=
        funext fun q => by simp [qBasis, Finset.sum_apply, Pi.single_apply]
      have h1s : envGen K a b • f = ∑ p : QIdx m 0, f p • (envGen K a b • qBasis K p) := by
        conv_lhs => rw [hf]
        change qEnvAct K m 0 (envGen K a b) _ = _; rw [map_sum]
        exact Finset.sum_congr rfl fun p _ => smul_qMod_comm_scalar _ _ _
      have h2s : dualBimoduleAction K (BAlg K m) (envGen K a b) (E f) =
          ∑ p : QIdx m 0, f p • dualBimoduleAction K (BAlg K m) (envGen K a b) (E (qBasis K p)) := by
        conv_lhs => rw [hf]; rw [map_sum E]
        refine (map_sum (dualBimoduleAction K (BAlg K m) (envGen K a b)) _ _).trans
          (Finset.sum_congr rfl fun p _ => ?_)
        rw [map_smul]; exact (dualBimoduleAction K (BAlg K m) (envGen K a b)).map_smul _ _

      rw [h1s, map_sum, h2s]
      refine Finset.sum_congr rfl fun p _ => by
        rw [map_smul]; refine congrArg (f p • ·) (LinearMap.ext fun z => ?_)
        have hEq : ∀ (q : QIdx m 0) (w : BAlg K m),
            E (qBasis K q) w = trC (eb K q.y * w * eb K q.x) := fun q w => by
          change (∑ q' : QIdx m 0, qBasis K q q' * _) = _
          rw [Finset.sum_eq_single q]
          · simp [qBasis]
          · intro q' _ hq'; simp [qBasis, Pi.single_eq_of_ne hq']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [envGen_smul_qBasis]
        have hrhs : (dualBimoduleAction K (BAlg K m) (envGen K a b) (E (qBasis K p))) z =
            E (qBasis K p) (eb K b * (z * eb K a)) := by
          rfl
        change (E (qOpt K p.u p.v _ _ _ _)) z =
          (dualBimoduleAction K (BAlg K m) (envGen K a b) (E (qBasis K p))) z
        rw [hrhs, hEq]
        have hassoc : eb K p.y * (eb K b * (z * eb K a)) * eb K p.x =
            (eb K p.y * eb K b) * z * (eb K a * eb K p.x) := by simp only [mul_assoc]
        rw [hassoc, eb_mul, eb_mul]
        rcases Option.eq_none_or_eq_some (bmul a p.x) with ha | ⟨wx, ha⟩
        · rw [qOpt_none_left _ _ ha, ha, map_zero, LinearMap.zero_apply]; simp [oeb, mul_zero, map_zero]
        · rcases Option.eq_none_or_eq_some (bmul p.y b) with hb | ⟨wy, hb⟩
          · rw [qOpt_none_right _ _ hb, hb, map_zero, LinearMap.zero_apply]; simp [oeb, zero_mul, map_zero]
          · rw [qOpt_some _ _ ha hb, ha, hb]; exact hEq _ _
    change E (r • f) = dualBimoduleAction K (BAlg K m) r (E f)
    induction (env_mem_radFilt_zero r) using Submodule.span_induction with
    | zero =>
      have h1 : (0 : Env K m) • f = 0 := by change qEnvAct K m 0 0 f = 0; rw [map_zero]; rfl
      rw [h1, map_zero, map_zero]; rfl
    | add _ _ _ _ h1 h2 => rw [add_smul, map_add, h1, h2, map_add]; rfl
    | smul c w _ hw =>
      have h1 : (c • w) • f = c • (w • f) :=
        congrFun (congrArg DFunLike.coe (LinearMapClass.map_smul (qEnvAct K m 0) c w)) f
      rw [h1, map_smul, hw, LinearMapClass.map_smul]; rfl
    | mem _ hr => rcases hr with ⟨a, b, _, rfl⟩; exact hgen a b

/-- Central Casimir element `w ∈ Q_0` and coaugmentation `ι : BAlg K m → Q_0`, `z ↦ z • w`. -/
def casimir (K : Type) [Field K] (m : ℕ) : QMod K m 0 :=
  ∑ u : Fin m,
    (qBasis K ⟨⟨u.1, by omega⟩, 0, .c u, .e u.succ, by simp [bTgt]; omega,
        by simp [bSrc]; omega⟩ +
     qBasis K ⟨⟨u.1, by omega⟩, 0, .e u.succ, .c u, by simp [bTgt]; omega,
        by simp [bSrc]; omega⟩ +
     qBasis K ⟨⟨u.1, by omega⟩, 0, .a u, .b u, by simp [bTgt]; omega,
        by simp [bSrc]; omega⟩ +
     if hu : u.1 + 1 < m then
       qBasis K ⟨⟨u.1, by omega⟩, 0, .b ⟨u.1 + 1, hu⟩, .a ⟨u.1 + 1, hu⟩,
         by simp [bTgt]; omega, by simp [bSrc]; omega⟩
     else 0)

lemma casimir_comm (K : Type) [Field K] (m : ℕ) (b : BAlg K m) :
    ((b ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) • casimir K m =
      (((1 : BAlg K m) ⊗ₜ[K] op b) : Env K m) • casimir K m := by
  have stepL : ∀ (z : Bas m) (p : QIdx m 0),
      ((eb K z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) • qBasis K p =
        qOpt K p.u p.v (bmul z p.x) (some p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1, p.hx])
          (fun _ h => by cases h; exact p.hy) := by
    intro z p
    have h1 : (1 : (BAlg K m)ᵐᵒᵖ) = ∑ i : Fin (m + 1), op (eb K (.e i)) := by
      rw [← op_sum_balg, sum_eb_e]; rfl
    rw [h1, TensorProduct.tmul_sum, Finset.sum_smul, Finset.sum_eq_single (bTgt p.y)]
    · change envGen K z (.e (bTgt p.y)) • qBasis K p = _
      rw [envGen_smul_qBasis]; exact qOpt_congr _ _ rfl (by simp [bmul_e_right])
    · intro i _ hi; change envGen K z (.e i) • qBasis K p = 0
      rw [envGen_smul_qBasis]; exact qOpt_none_right _ _ (by simp [bmul_e_right, Ne.symm hi]) _ _
    · intro h; exact absurd (Finset.mem_univ _) h
  have stepR : ∀ (z : Bas m) (p : QIdx m 0),
      (((1 : BAlg K m) ⊗ₜ[K] op (eb K z)) : Env K m) • qBasis K p =
        qOpt K p.u p.v (some p.x) (bmul p.y z)
          (fun _ h => by cases h; exact p.hx)
          (fun _ h => by rw [(bmul_endpoints h).1, p.hy]) := by
    intro z p
    rw [← sum_eb_e K m, TensorProduct.sum_tmul, Finset.sum_smul, Finset.sum_eq_single (bSrc p.x)]
    · change envGen K (.e (bSrc p.x)) z • qBasis K p = _
      rw [envGen_smul_qBasis]; exact qOpt_congr _ _ (by simp [bmul_e_left]) rfl
    · intro i _ hi; change envGen K (.e i) z • qBasis K p = 0
      rw [envGen_smul_qBasis]; exact qOpt_none_left _ _ (by simp [bmul_e_left, hi]) _ _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [balg_eq_sum b]
  have hsc : ∀ (c : K) (r : Env K m), (c • r) • casimir K m = c • (r • casimir K m) := fun c r =>
    congrFun (congrArg DFunLike.coe (LinearMapClass.map_smul (qEnvAct K m 0) c r)) (casimir K m)
  simp only [TensorProduct.sum_tmul, op_sum_balg, op_smul, TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, Finset.sum_smul, hsc]
  refine Finset.sum_congr rfl fun z _ => congrArg (b z • ·) ?_
  unfold casimir
  have hsumE : ∀ (w : Env K m) (fn : Fin m → QMod K m 0),
      w • (∑ u : Fin m, fn u) = ∑ u : Fin m, w • fn u := fun w fn =>
    map_sum (qEnvAct K m 0 w) fn Finset.univ
  rw [hsumE, hsumE]
  have h0s : ∀ w : Env K m, w • (0 : QMod K m 0) = 0 := fun w => map_zero (qEnvAct K m 0 w)
  simp only [smul_add, apply_dite (((eb K z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) • ·),
    apply_dite ((((1 : BAlg K m) ⊗ₜ[K] op (eb K z)) : Env K m) • ·), h0s, stepL, stepR]
  have qL0 : ∀ {u v ox oy hx hy}, ox = none → qOpt K (m := m) (r := 0) u v ox oy hx hy = 0 :=
    fun h => qOpt_none_left _ _ h _ _
  have qR0 : ∀ {u v ox oy hx hy}, oy = none → qOpt K (m := m) (r := 0) u v ox oy hx hy = 0 :=
    fun h => qOpt_none_right _ _ h _ _
  have qS : ∀ {u v ox oy hx hy} (wx wy : Bas m) (h1 : ox = some wx) (h2 : oy = some wy),
      qOpt K (m := m) (r := 0) u v ox oy hx hy =
        qBasis K ⟨u, v, wx, wy, hx wx h1, hy wy h2⟩ :=
    fun _ _ h1 h2 => qOpt_some _ _ h1 h2 _ _
  have eqE : ∀ (i : Fin (m + 1)) (u : Fin (m - 0)) (x y : Bas m) (hs : bSrc x = bTgt y)
      {hx1 hy1 hx2 hy2},
      qOpt K (r := 0) u 0 (bmul (.e i) x) (some y) hx1 hy1 =
        qOpt K (r := 0) u 0 (some x) (bmul y (.e i)) hx2 hy2 := by
    intro i u x y hs hx1 hy1 hx2 hy2
    by_cases hi : i = bSrc x
    · rw [qS x y (by rw [bmul_e_left, if_pos hi]) rfl,
        qS x y rfl (by rw [bmul_e_right, ← hs, if_pos hi.symm])]
    · rw [qL0 (by rw [bmul_e_left, if_neg hi]),
        qR0 (by rw [bmul_e_right, ← hs, if_neg (Ne.symm hi)])]
  cases z with
  | e i =>
    refine Finset.sum_congr rfl fun u _ => ?_
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (eqE i _ _ _ rfl) (eqE i _ _ _ rfl)) (eqE i _ _ _ rfl)) ?_
    by_cases hu : u.1 + 1 < m
    · rw [dif_pos hu, dif_pos hu]; exact eqE i _ _ _ rfl
    · rw [dif_neg hu, dif_neg hu]
  | a i =>
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Eq.trans ?_ ?_ (b := (if u = i then qBasis K (r := 0) ⟨⟨i.1, i.2⟩, 0, .a i, .c i,
        by simp [bTgt]; omega, by simp [bSrc]; omega⟩ else 0) +
      (if h : u.1 + 1 = i.1 then qBasis K (r := 0) ⟨⟨u.1, u.2⟩, 0, .c u, .a i,
        by simp [bTgt]; omega, by simp [bSrc]; omega⟩ else 0))
    ·
      rw [qL0 (rfl : bmul (.a i) (.c u) = none), zero_add,
        qL0 (rfl : bmul (.a i) (.a u) = none), add_zero]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases h : u = i
        · subst h; rw [if_pos rfl]
          have he : bTgt (Bas.a u) = u.succ := rfl
          exact qS (.a u) (.c u) (by rw [bmul_e_right, if_pos he]) rfl
        · rw [if_neg h]
          exact qL0 (by
            simp only [bmul_e_right, bTgt]
            exact if_neg fun e => h (Fin.succ_inj.mp e).symm)
      · by_cases hu : u.1 + 1 < m
        · rw [dif_pos hu]
          by_cases h : u.1 + 1 = i.1
          · have he : i = ⟨u.1 + 1, hu⟩ := Fin.ext (by dsimp; omega)
            rw [dif_pos h, qS (.c ⟨i.1 - 1, by omega⟩) (.a ⟨u.1 + 1, hu⟩)
              (by simp only [bmul]; exact dif_pos ⟨he, by omega⟩) rfl]
            exact congrArg (qBasis K) (qidx_ext rfl rfl
              (congrArg Bas.c (Fin.ext (by dsimp; omega))) (congrArg Bas.a he.symm))
          · rw [dif_neg h]; refine qL0 (by
              simp only [bmul]; exact dif_neg fun ⟨he, _⟩ =>
                h (by have := congrArg Fin.val he; dsimp at this; omega))
        · rw [dif_neg hu, dif_neg (by have := i.2; omega)]
    · symm
      rw [qR0 (rfl : bmul (.c u) (.a i) = none), add_zero]
      have hd : (if hu : u.1 + 1 < m then
          qOpt K (r := 0) ⟨u.1, by omega⟩ 0 (some (.b ⟨u.1 + 1, hu⟩))
            (bmul (.a ⟨u.1 + 1, hu⟩) (.a i))
            (fun _ g => by cases g; dsimp [bTgt]; omega)
            (fun _ g => by cases g) else 0) = 0 := by
        split_ifs with hu
        · exact qR0 rfl
        · rfl
      rw [hd, add_zero, add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases h : u = i
        · subst h; rw [if_pos rfl]
          exact qS (.a u) (.c u) rfl (by simp only [bmul, ↓reduceIte])
        · rw [if_neg h]; exact qR0 (by simp [bmul, h])
      · by_cases h : u.1 + 1 = i.1
        · rw [dif_pos h]
          exact qS (.c u) (.a i) rfl
            (by rw [bmul_e_left, if_pos (Fin.ext (show u.1 + 1 = i.1 from h))])
        · rw [dif_neg h]; exact qR0 (by
            rw [bmul_e_left, if_neg (fun e =>
              h (by have := congrArg Fin.val e; dsimp [bSrc] at this; omega))])
  | b i =>
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Eq.trans ?_ ?_ (b := (if u = i then qBasis K (r := 0) ⟨⟨i.1, i.2⟩, 0, .c i, .b i,
        by simp [bTgt]; omega, by simp [bSrc]; omega⟩ else 0) +
      (if h : u.1 + 1 = i.1 then qBasis K (r := 0) ⟨⟨u.1, u.2⟩, 0, .b i, .c u,
        by simp [bTgt]; omega, by simp [bSrc]; omega⟩ else 0))
    · rw [qL0 (rfl : bmul (.b i) (.c u) = none), zero_add]
      have hd : (if hu : u.1 + 1 < m then
          qOpt K (r := 0) ⟨u.1, by omega⟩ 0 (bmul (.b i) (.b ⟨u.1 + 1, hu⟩))
            (some (.a ⟨u.1 + 1, hu⟩))
            (fun _ g => by cases g)
            (fun _ g => by cases g; dsimp [bSrc]; omega) else 0) = 0 := by
        split_ifs with hu
        · exact qL0 rfl
        · rfl
      rw [hd, add_zero, add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases h : u = i
        · subst h; rw [if_pos rfl]
          exact qS (.c u) (.b u) (by simp only [bmul, ↓reduceIte]) rfl
        · rw [if_neg h]; exact qL0 (by simp [bmul, Ne.symm h])
      · by_cases h : u.1 + 1 = i.1
        · rw [dif_pos h]
          exact qS (.b i) (.c u)
            (by rw [bmul_e_right, if_pos (Fin.ext (show i.1 = u.1 + 1 from h.symm))]) rfl
        · rw [dif_neg h]; exact qL0 (by
            rw [bmul_e_right, if_neg (fun e =>
              h (by have := congrArg Fin.val e; dsimp [bTgt] at this; omega))])
    · symm
      rw [qR0 (rfl : bmul (.c u) (.b i) = none), add_zero,
        qR0 (rfl : bmul (.b u) (.b i) = none), add_zero]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases h : u = i
        · subst h; rw [if_pos rfl]
          have he : u.succ = bSrc (Bas.b u) := rfl
          exact qS (.c u) (.b u) rfl (by rw [bmul_e_left, if_pos he])
        · rw [if_neg h]
          exact qR0 (by
            simp only [bmul_e_left, bSrc]
            exact if_neg fun e => h (Fin.succ_inj.mp e))
      · by_cases hu : u.1 + 1 < m
        · rw [dif_pos hu]
          by_cases h : u.1 + 1 = i.1
          · have he : (⟨u.1 + 1, hu⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            rw [dif_pos h, qS (.b ⟨u.1 + 1, hu⟩) (.c ⟨u.1 + 1 - 1, by omega⟩)
              rfl (by simp only [bmul]; exact dif_pos ⟨he, by omega⟩)]
            exact congrArg (qBasis K) (qidx_ext rfl rfl (congrArg Bas.b he)
              (congrArg Bas.c (Fin.ext (show u.1 + 1 - 1 = u.1 by omega))))
          · rw [dif_neg h]; exact qR0 (by
              simp only [bmul]; exact dif_neg fun ⟨he, _⟩ =>
                h (by have := congrArg Fin.val he; dsimp at this; omega))
        · rw [dif_neg hu, dif_neg (by have := i.2; omega)]
  | c i =>
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdL : (if hu : u.1 + 1 < m then
        qOpt K (r := 0) ⟨u.1, by omega⟩ 0 (bmul (.c i) (.b ⟨u.1 + 1, hu⟩))
          (some (.a ⟨u.1 + 1, hu⟩))
          (fun _ g => by cases g)
          (fun _ g => by cases g; dsimp [bSrc]; omega) else 0) = 0 := by
      split_ifs with hu
      · exact qL0 rfl
      · rfl
    have hdR : (if hu : u.1 + 1 < m then
        qOpt K (r := 0) ⟨u.1, by omega⟩ 0 (some (.b ⟨u.1 + 1, hu⟩))
          (bmul (.a ⟨u.1 + 1, hu⟩) (.c i))
          (fun _ g => by cases g; dsimp [bTgt]; omega)
          (fun _ g => by cases g) else 0) = 0 := by
      split_ifs with hu
      · exact qR0 rfl
      · rfl
    simp only [hdL, hdR,
      qL0 (rfl : bmul (.c i) (.c u) = none), qL0 (rfl : bmul (.c i) (.a u) = none),
      qR0 (rfl : bmul (.c u) (.c i) = none), qR0 (rfl : bmul (.b u) (.c i) = none),
      zero_add, add_zero]
    by_cases h : i = u
    · subst h
      have he1 : bTgt (Bas.c i) = i.succ := rfl
      have he2 : i.succ = bSrc (Bas.c i) := rfl
      rw [qS (.c i) (.c i) (by rw [bmul_e_right, if_pos he1]) rfl,
        qS (.c i) (.c i) rfl (by rw [bmul_e_left, if_pos he2])]
    · have hs1 : bTgt (Bas.c i) ≠ u.succ := fun e => h (Fin.succ_inj.mp e)
      have hs2 : u.succ ≠ bSrc (Bas.c i) := fun e => h (Fin.succ_inj.mp e.symm)
      rw [qL0 (by rw [bmul_e_right, if_neg hs1]), qR0 (by rw [bmul_e_left, if_neg hs2])]

def regTo {A : Type} (z : RegularBimodule A) : A := z

def iotaMap (K : Type) [Field K] (m : ℕ) :
    RegularBimodule (BAlg K m) →ₗ[Env K m] QMod K m 0 where
  toFun z := ((regTo z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) • casimir K m
  map_add' z₁ z₂ := by
    change (((regTo z₁ + regTo z₂) ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) • casimir K m = _
    rw [TensorProduct.add_tmul, add_smul]
  map_smul' r z := by
    refine TensorProduct.induction_on r
      (by
        have h1 : regTo ((0 : Env K m) • z) = 0 := by
          change regularBimoduleAction K (BAlg K m) 0 (regTo z) = 0; rw [map_zero]; rfl
        have h2 : ∀ g : QMod K m 0, (0 : Env K m) • g = 0 := fun g => by
          change qEnvAct K m 0 0 g = 0; rw [map_zero]; rfl
        simp only [RingHom.id_apply, h1, TensorProduct.zero_tmul, h2])
      (fun a b => ?_)
      (fun r₁ r₂ h₁ h₂ => by
        simp only [RingHom.id_apply] at h₁ h₂ ⊢
        have ha : regTo ((r₁ + r₂) • z) = regTo (r₁ • z) + regTo (r₂ • z) := add_smul r₁ r₂ z
        rw [ha, TensorProduct.add_tmul, add_smul, h₁, h₂, add_smul])
    simp only [RingHom.id_apply]
    have hm1 : regTo ((a ⊗ₜ[K] b : Env K m) • z) = a * regTo z * b.unop := by
      change regularBimoduleAction K (BAlg K m) (a ⊗ₜ[K] b) (regTo z) = _
      simp [regularBimoduleAction, rightMulAlgHom, mul_assoc]
    rw [hm1]
    have hfac : (((a * regTo z * b.unop) ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) =
        (((a * regTo z) ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) *
          ((b.unop ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hfac2 : (((a * regTo z) ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) *
          (((1 : BAlg K m) ⊗ₜ[K] op b.unop) : Env K m) =
        ((a ⊗ₜ[K] b) : Env K m) * ((regTo z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, op_unop]
    rw [hfac, mul_smul, casimir_comm, ← mul_smul, hfac2, mul_smul]

lemma iotaMap_range_le_rad (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    LinearMap.range (iotaMap K m) ≤ envRad K m • ⊤ := by
  have hm0 : 0 < m := hm
  have hcas : casimir K m ∈ (envRad K m • ⊤ : Submodule (Env K m) (QMod K m 0)) := by
    refine sum_mem fun u _ => ?_
    have mk : ∀ p : QIdx m 0, 1 ≤ bDeg p.x + bDeg p.y →
        qBasis K p ∈ (envRad K m • ⊤ : Submodule (Env K m) (QMod K m 0)) := fun p hd => by
      rw [← qBasis_eq_envGen_smul hm0 p]
      exact Submodule.smul_mem_smul (envGen_mem_envRad hd) Submodule.mem_top
    refine add_mem (add_mem (add_mem (mk _ (by simp [bDeg])) (mk _ (by simp [bDeg])))
      (mk _ (by simp [bDeg]))) ?_
    split_ifs
    · exact mk _ (by simp [bDeg])
    · exact zero_mem _
  rintro _ ⟨z, rfl⟩
  exact (envRad K m • (⊤ : Submodule (Env K m) (QMod K m 0))).smul_mem
    ((regTo z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) hcas

/-! #### Evaluating differentials on `qBasis` and verifying `d ∘ d = 0` -/

lemma dLow_qBasis {K : Type} [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (p : QIdx m k) :
    dLow K hk1 hkm (qBasis K p) =
      (if hv : 0 < p.v.1 then
        qOpt K ⟨p.u.1, by have := p.u.2; have := p.v.2; omega⟩ ⟨p.v.1 - 1, by have := p.u.2; have := p.v.2; omega⟩
          (bmul p.x (.b ⟨p.u.1 + p.v.1, by have := p.u.2; have := p.v.2; omega⟩)) (some p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1]; have := p.u.2; have := p.v.2; simp [bTgt]; omega)
          (fun _ h => by cases h; rw [p.hy]; dsimp; have := p.u.2; have := p.v.2; omega) +
        sgn K p.v.1 • qOpt K ⟨p.u.1 + 1, by have := p.u.2; have := p.v.2; omega⟩ ⟨p.v.1 - 1, by have := p.u.2; have := p.v.2; omega⟩
          (some p.x) (bmul (.b ⟨1 + p.u.1 + k - p.v.1, by have := p.u.2; have := p.v.2; omega⟩) p.y)
          (fun _ h => by cases h; rw [p.hx]; dsimp; have := p.u.2; have := p.v.2; omega)
          (fun _ h => by rw [(bmul_endpoints h).1]; have := p.u.2; have := p.v.2; simp [bSrc]; omega)
      else 0) +
      (if hvk : p.v.1 < k then
        sgn K k • qOpt K ⟨p.u.1, by have := p.u.2; have := p.v.2; omega⟩ ⟨p.v.1, by have := p.u.2; have := p.v.2; omega⟩
          (some p.x) (bmul (.a ⟨p.u.1 + k - p.v.1, by have := p.u.2; have := p.v.2; omega⟩) p.y)
          (fun _ h => by cases h; exact p.hx)
          (fun _ h => by rw [(bmul_endpoints h).1]; have := p.u.2; have := p.v.2; simp [bSrc]; omega) +
        sgn K p.v.1 • qOpt K ⟨p.u.1 + 1, by have := p.u.2; have := p.v.2; omega⟩ ⟨p.v.1, by have := p.u.2; have := p.v.2; omega⟩
          (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by have := p.u.2; have := p.v.2; omega⟩)) (some p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1]; have := p.u.2; have := p.v.2; simp [bTgt]; omega)
          (fun _ h => by cases h; rw [p.hy]; dsimp; have := p.u.2; have := p.v.2; omega)
      else 0) := by
  unfold dLow
  simp only [LinearMap.sum_apply, LinearMap.add_apply]
  rw [Finset.sum_eq_single p.u, Finset.sum_eq_single p.v]
  · have heR : ∀ hk0, bmul (.e ⟨1 + p.u.1 + k - p.v.1, hk0⟩) p.y = some p.y := fun _ => by
      rw [bmul_e_left, if_pos (Fin.ext p.hy.symm)]
    have heL : ∀ hk0, bmul p.x (.e ⟨1 + p.u.1 + p.v.1, hk0⟩) = some p.x := fun _ => by
      rw [bmul_e_right, if_pos (Fin.ext p.hx)]
    congr 1
    · split_ifs
      · change (elemStep K _ _ _ _ _ _ _ _ _) (qBasis K p) + (elemStep K _ _ _ _ _ _ _ _ _) (qBasis K p) = _
        refine congrArg₂ (· + ·) ?_ ?_
        · refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨rfl, rfl⟩, one_smul]; exact qOpt_congr _ _ rfl (heR _)
        · refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨rfl, rfl⟩]; exact smul_qOpt_congr _ _ _ (heL _) rfl
      · rfl
    · split_ifs
      · change (elemStep K _ _ _ _ _ _ _ _ _) (qBasis K p) + (elemStep K _ _ _ _ _ _ _ _ _) (qBasis K p) = _
        refine congrArg₂ (· + ·) ?_ ?_
        · refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨rfl, rfl⟩]; exact smul_qOpt_congr _ _ _ (heL _) rfl
        · refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨rfl, rfl⟩]; exact smul_qOpt_congr _ _ _ rfl (heR _)
      · rfl
  · intro v _ hv
    have hz : ∀ u' v' rx ly hrx hly c, elemStep K (r₁ := k) (r₂ := k - 1) p.u v u' v' rx ly hrx hly c (qBasis K p) = 0 :=
      fun _ _ _ _ _ _ _ => (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans (if_neg fun h => hv h.2.symm)
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m (k - 1)))
    · split_ifs
      · exact (congrArg₂ (· + ·) (hz _ _ _ _ _ _ _) (hz _ _ _ _ _ _ _)).trans (add_zero _)
      · rfl
    · split_ifs
      · exact (congrArg₂ (· + ·) (hz _ _ _ _ _ _ _) (hz _ _ _ _ _ _ _)).trans (add_zero _)
      · rfl
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; refine Finset.sum_eq_zero fun v _ => ?_
    have hz : ∀ u' v' rx ly hrx hly c, elemStep K (r₁ := k) (r₂ := k - 1) u v u' v' rx ly hrx hly c (qBasis K p) = 0 :=
      fun _ _ _ _ _ _ _ => (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans (if_neg fun h => hu h.1.symm)
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m (k - 1)))
    · split_ifs
      · exact (congrArg₂ (· + ·) (hz _ _ _ _ _ _ _) (hz _ _ _ _ _ _ _)).trans (add_zero _)
      · rfl
    · split_ifs
      · exact (congrArg₂ (· + ·) (hz _ _ _ _ _ _ _) (hz _ _ _ _ _ _ _)).trans (add_zero _)
      · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dMid_qBasis {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m) (p : QIdx m (m - 1)) :
    dMid K hm (qBasis K p) =
      let u0 : Fin (m - (m - 1)) := ⟨0, by have := p.u.2; have := p.v.2; omega⟩
      sgn K (m * p.v.1) • qOpt K u0 p.v
        (bmul p.x (.c ⟨p.v.1, by have := p.u.2; have := p.v.2; omega⟩)) (some p.y)
        (fun _ h => by rw [(bmul_endpoints h).2.1]; simp [bTgt, u0]; omega)
        (fun _ h => by cases h; have := p.u.2; rw [p.hy]; dsimp [u0]; omega) +
      sgn K (m * (p.v.1 + 1)) • qOpt K u0 p.v
        (some p.x) (bmul (.c ⟨m - 1 - p.v.1, by have := p.u.2; have := p.v.2; omega⟩) p.y)
        (fun _ h => by cases h; have := p.u.2; rw [p.hx]; dsimp [u0]; omega)
        (fun _ h => by rw [(bmul_endpoints h).1]; simp [bSrc, u0]; omega) +
      (if hv : 0 < p.v.1 then
        sgn K (m * p.v.1) • qOpt K u0 ⟨p.v.1 - 1, by have := p.u.2; have := p.v.2; omega⟩
          (bmul p.x (.b ⟨p.v.1, by have := p.u.2; have := p.v.2; omega⟩)) (bmul (.b ⟨m - p.v.1, by have := p.u.2; have := p.v.2; omega⟩) p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1]; simp [bTgt, u0]; omega)
          (fun _ h => by rw [(bmul_endpoints h).1]; simp [bSrc, u0]; omega)
      else 0) +
      (if hvm : p.v.1 + 1 < m then
        sgn K (m * (p.v.1 + 1)) • qOpt K u0 ⟨p.v.1 + 1, by have := p.u.2; have := p.v.2; omega⟩
          (bmul p.x (.a ⟨1 + p.v.1, by have := p.u.2; have := p.v.2; omega⟩)) (bmul (.a ⟨m - 1 - p.v.1, by have := p.u.2; have := p.v.2; omega⟩) p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1]; simp [bTgt, u0]; omega)
          (fun _ h => by rw [(bmul_endpoints h).1]; simp [bSrc, u0]; omega)
      else 0) := by
  have hu : p.u = ⟨0, by have := p.u.2; have := p.v.2; omega⟩ := Fin.ext (by have := p.u.2; dsimp; omega)
  unfold dMid
  simp only [LinearMap.sum_apply, LinearMap.add_apply]
  rw [Finset.sum_eq_single p.v]
  · have heR : ∀ hk0, bmul (.e ⟨m - p.v.1, hk0⟩) p.y = some p.y := fun _ => by
      rw [bmul_e_left, if_pos (Fin.ext (by rw [p.hy, hu]; dsimp; omega))]
    have heL : ∀ hk0, bmul p.x (.e ⟨1 + p.v.1, hk0⟩) = some p.x := fun _ => by
      rw [bmul_e_right, if_pos (Fin.ext (by rw [p.hx, hu]; dsimp))]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (by refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨hu, rfl⟩]; exact smul_qOpt_congr _ _ _ rfl (heR _))
      (by refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨hu, rfl⟩]; exact smul_qOpt_congr _ _ _ (heL _) rfl)) ?_) ?_
    · split_ifs; · exact (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans (by rw [if_pos ⟨hu, rfl⟩])
      · rfl
    · split_ifs; · exact (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans (by rw [if_pos ⟨hu, rfl⟩])
      · rfl
  · intro v _ hv
    have hz : ∀ u0 u' v' rx ly hrx hly c, elemStep K (r₁ := m - 1) (r₂ := m - 1) u0 v u' v' rx ly hrx hly c (qBasis K p) = 0 :=
      fun _ _ _ _ _ _ _ _ => (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans (if_neg fun h => hv h.2.symm)
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      ((congrArg₂ (· + ·) (hz _ _ _ _ _ _ _ _) (hz _ _ _ _ _ _ _ _)).trans (add_zero _))
      ?_) ?_).trans (by rw [add_zero, add_zero])
    · split_ifs
      · exact hz _ _ _ _ _ _ _ _
      · rfl
    · split_ifs
      · exact hz _ _ _ _ _ _ _ _
      · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dHigh_qBasis {K : Type} [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (p : QIdx m (k - 1)) :
    dHigh K hk1 hkm (qBasis K p) =
      (if hu : p.u.1 < m - k then
        qOpt K ⟨p.u.1, hu⟩ ⟨p.v.1 + 1, by have := p.u.2; have := p.v.2; omega⟩
          (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by have := p.u.2; have := p.v.2; omega⟩)) (some p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1]; have := p.u.2; have := p.v.2; simp [bTgt]; omega)
          (fun _ h => by cases h; rw [p.hy]; dsimp; have := p.u.2; have := p.v.2; omega) +
        sgn K k • qOpt K ⟨p.u.1, hu⟩ ⟨p.v.1, by have := p.u.2; have := p.v.2; omega⟩
          (some p.x) (bmul (.b ⟨1 + p.u.1 + (k - 1) - p.v.1, by have := p.u.2; have := p.v.2; omega⟩) p.y)
          (fun _ h => by cases h; exact p.hx)
          (fun _ h => by rw [(bmul_endpoints h).1]; have := p.u.2; have := p.v.2; simp [bSrc]; omega)
      else 0) +
      (if hu0 : 0 < p.u.1 then
        sgn K p.v.1 • qOpt K ⟨p.u.1 - 1, by have := p.u.2; have := p.v.2; omega⟩ ⟨p.v.1, by have := p.u.2; have := p.v.2; omega⟩
          (bmul p.x (.b ⟨p.u.1 + p.v.1, by have := p.u.2; have := p.v.2; omega⟩)) (some p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1]; have := p.u.2; have := p.v.2; simp [bTgt]; omega)
          (fun _ h => by cases h; rw [p.hy]; dsimp; have := p.u.2; have := p.v.2; omega) +
        (-sgn K p.v.1) • qOpt K ⟨p.u.1 - 1, by have := p.u.2; have := p.v.2; omega⟩ ⟨p.v.1 + 1, by have := p.u.2; have := p.v.2; omega⟩
          (some p.x) (bmul (.a ⟨p.u.1 + (k - 1) - p.v.1, by have := p.u.2; have := p.v.2; omega⟩) p.y)
          (fun _ h => by cases h; rw [p.hx]; dsimp; have := p.u.2; have := p.v.2; omega)
          (fun _ h => by rw [(bmul_endpoints h).1]; have := p.u.2; have := p.v.2; simp [bSrc]; omega)
      else 0) := by
  unfold dHigh
  simp only [LinearMap.sum_apply, LinearMap.add_apply]
  rw [Finset.sum_eq_single p.u, Finset.sum_eq_single p.v]
  · have heR : ∀ hk0, bmul (.e ⟨1 + p.u.1 + (k - 1) - p.v.1, hk0⟩) p.y = some p.y := fun _ => by
      rw [bmul_e_left, if_pos (Fin.ext p.hy.symm)]
    have heL : ∀ hk0, bmul p.x (.e ⟨1 + p.u.1 + p.v.1, hk0⟩) = some p.x := fun _ => by
      rw [bmul_e_right, if_pos (Fin.ext p.hx)]
    congr 1
    · split_ifs
      · change (elemStep K _ _ _ _ _ _ _ _ _) (qBasis K p) + (elemStep K _ _ _ _ _ _ _ _ _) (qBasis K p) = _
        refine congrArg₂ (· + ·) ?_ ?_
        · refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨rfl, rfl⟩, one_smul]; exact qOpt_congr _ _ rfl (heR _)
        · refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨rfl, rfl⟩]; exact smul_qOpt_congr _ _ _ (heL _) rfl
      · rfl
    · split_ifs
      · change (elemStep K _ _ _ _ _ _ _ _ _) (qBasis K p) + (elemStep K _ _ _ _ _ _ _ _ _) (qBasis K p) = _
        refine congrArg₂ (· + ·) ?_ ?_
        · refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨rfl, rfl⟩]; exact smul_qOpt_congr _ _ _ rfl (heR _)
        · refine (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans ?_; rw [if_pos ⟨rfl, rfl⟩]; exact smul_qOpt_congr _ _ _ (heL _) rfl
      · rfl
  · intro v _ hv
    have hz : ∀ u' v' rx ly hrx hly c, elemStep K (r₁ := k - 1) (r₂ := k) p.u v u' v' rx ly hrx hly c (qBasis K p) = 0 :=
      fun _ _ _ _ _ _ _ => (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans (if_neg fun h => hv h.2.symm)
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m k))
    · split_ifs
      · exact (congrArg₂ (· + ·) (hz _ _ _ _ _ _ _) (hz _ _ _ _ _ _ _)).trans (add_zero _)
      · rfl
    · split_ifs
      · exact (congrArg₂ (· + ·) (hz _ _ _ _ _ _ _) (hz _ _ _ _ _ _ _)).trans (add_zero _)
      · rfl
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; refine Finset.sum_eq_zero fun v _ => ?_
    have hz : ∀ u' v' rx ly hrx hly c, elemStep K (r₁ := k - 1) (r₂ := k) u v u' v' rx ly hrx hly c (qBasis K p) = 0 :=
      fun _ _ _ _ _ _ _ => (elemStep_qBasis _ _ _ _ _ _ _ _ _ _).trans (if_neg fun h => hu h.1.symm)
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m k))
    · split_ifs
      · exact (congrArg₂ (· + ·) (hz _ _ _ _ _ _ _) (hz _ _ _ _ _ _ _)).trans (add_zero _)
      · rfl
    · split_ifs
      · exact (congrArg₂ (· + ·) (hz _ _ _ _ _ _ _) (hz _ _ _ _ _ _ _)).trans (add_zero _)
      · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma map_qOpt_step {K : Type} [Field K] {m r₁ r₂ : ℕ}
    (F : QMod K m r₁ →ₗ[Env K m] QMod K m r₂)
    (u : Fin (m - r₁)) (v : Fin (r₁ + 1)) (ox oy : Option (Bas m))
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + r₁ - v.1) :
    F (qOpt K u v ox oy hx hy) =
      match ox, oy, hx, hy with
      | some wx, some wy, hx, hy => F (qBasis K ⟨u, v, wx, wy, hx wx rfl, hy wy rfl⟩)
      | none, _, _, _ => 0
      | some _, none, _, _ => 0 := by
  cases ox <;> cases oy <;> simp [qOpt]

lemma map_smulK {K : Type} [Field K] {m r₁ r₂ : ℕ}
    (F : QMod K m r₁ →ₗ[Env K m] QMod K m r₂) (c : K) (x : QMod K m r₁) :
    F (c • x) = c • F x := by
  have hk : ∀ {r : ℕ} (y : QMod K m r), algebraMap K (Env K m) c • y = c • y := fun {r} y => by
    change qEnvAct K m r (algebraMap K (Env K m) c) y = c • y; rw [AlgHom.commutes]; rfl
  rw [← hk x, F.map_smul, hk]

lemma qOpt_bind_zero_left {K : Type} [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1))
    (x r₁ r₂ : Bas m) (oy : Option (Bas m)) (hz : bmul r₁ r₂ = none)
    (hx : ∀ wx, (bmul x r₁).bind (fun t => bmul t r₂) = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + r - v.1) :
    qOpt K u v ((bmul x r₁).bind fun t => bmul t r₂) oy hx hy = 0 := by
  exact qOpt_none_left _ _ (by rw [bmul_assoc, hz, Option.bind_none]) _ _

lemma qOpt_bind_zero_right {K : Type} [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1))
    (ox : Option (Bas m)) (l₂ l₁ y : Bas m) (hz : bmul l₂ l₁ = none)
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, (bmul l₁ y).bind (fun t => bmul l₂ t) = some wy →
      (bSrc wy).1 = 1 + u.1 + r - v.1) :
    qOpt K u v ox ((bmul l₁ y).bind fun t => bmul l₂ t) hx hy = 0 := by
  exact qOpt_none_right _ _ (by rw [← bmul_assoc, hz, Option.bind_none]) _ _

lemma qbL_aa {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {x : Bas m} {i j : Fin m} {oy : Option (Bas m)} {hx hy} :
    qOpt K u v ((bmul x (.a i)).bind fun t => bmul t (.a j)) oy hx hy = 0 :=
  qOpt_bind_zero_left u v x (.a i) (.a j) oy rfl hx hy
lemma qbL_bb {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {x : Bas m} {i j : Fin m} {oy : Option (Bas m)} {hx hy} :
    qOpt K u v ((bmul x (.b i)).bind fun t => bmul t (.b j)) oy hx hy = 0 :=
  qOpt_bind_zero_left u v x (.b i) (.b j) oy rfl hx hy
lemma qbL_ca {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {x : Bas m} {i j : Fin m} {oy : Option (Bas m)} {hx hy} :
    qOpt K u v ((bmul x (.c i)).bind fun t => bmul t (.a j)) oy hx hy = 0 :=
  qOpt_bind_zero_left u v x (.c i) (.a j) oy rfl hx hy
lemma qbL_cb {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {x : Bas m} {i j : Fin m} {oy : Option (Bas m)} {hx hy} :
    qOpt K u v ((bmul x (.c i)).bind fun t => bmul t (.b j)) oy hx hy = 0 :=
  qOpt_bind_zero_left u v x (.c i) (.b j) oy rfl hx hy
lemma qbR_aa {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {ox : Option (Bas m)} {i j : Fin m} {y : Bas m} {hx hy} :
    qOpt K u v ox ((bmul (.a i) y).bind fun t => bmul (.a j) t) hx hy = 0 :=
  qOpt_bind_zero_right u v ox (.a j) (.a i) y rfl hx hy
lemma qbR_bb {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {ox : Option (Bas m)} {i j : Fin m} {y : Bas m} {hx hy} :
    qOpt K u v ox ((bmul (.b i) y).bind fun t => bmul (.b j) t) hx hy = 0 :=
  qOpt_bind_zero_right u v ox (.b j) (.b i) y rfl hx hy
lemma qbR_ca {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {ox : Option (Bas m)} {i j : Fin m} {y : Bas m} {hx hy} :
    qOpt K u v ox ((bmul (.c i) y).bind fun t => bmul (.a j) t) hx hy = 0 :=
  qOpt_bind_zero_right u v ox (.a j) (.c i) y rfl hx hy
lemma qbR_cb {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {ox : Option (Bas m)} {i j : Fin m} {y : Bas m} {hx hy} :
    qOpt K u v ox ((bmul (.c i) y).bind fun t => bmul (.b j) t) hx hy = 0 :=
  qOpt_bind_zero_right u v ox (.b j) (.c i) y rfl hx hy
lemma qbL_ac {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {x : Bas m} {i j : Fin m} {oy : Option (Bas m)} {hx hy} :
    qOpt K u v ((bmul x (.a i)).bind fun t => bmul t (.c j)) oy hx hy = 0 :=
  qOpt_bind_zero_left u v x (.a i) (.c j) oy rfl hx hy
lemma qbL_bc {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {x : Bas m} {i j : Fin m} {oy : Option (Bas m)} {hx hy} :
    qOpt K u v ((bmul x (.b i)).bind fun t => bmul t (.c j)) oy hx hy = 0 :=
  qOpt_bind_zero_left u v x (.b i) (.c j) oy rfl hx hy
lemma qbR_ac {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {ox : Option (Bas m)} {i j : Fin m} {y : Bas m} {hx hy} :
    qOpt K u v ox ((bmul (.a i) y).bind fun t => bmul (.c j) t) hx hy = 0 :=
  qOpt_bind_zero_right u v ox (.c j) (.a i) y rfl hx hy
lemma qbR_bc {K : Type} [Field K] {m r : ℕ} {u : Fin (m - r)} {v : Fin (r + 1)}
    {ox : Option (Bas m)} {i j : Fin m} {y : Bas m} {hx hy} :
    qOpt K u v ox ((bmul (.b i) y).bind fun t => bmul (.c j) t) hx hy = 0 :=
  qOpt_bind_zero_right u v ox (.c j) (.b i) y rfl hx hy

lemma qOpt_eq {K : Type} [Field K] {m r : ℕ} {u₁ u₂ : Fin (m - r)} {v₁ v₂ : Fin (r + 1)}
    {ox₁ ox₂ oy₁ oy₂ : Option (Bas m)} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (hox : ox₁ = ox₂) (hoy : oy₁ = oy₂) {hx₁ hy₁ hx₂ hy₂} :
    qOpt K u₁ v₁ ox₁ oy₁ hx₁ hy₁ = qOpt K u₂ v₂ ox₂ oy₂ hx₂ hy₂ := by
  subst hu; subst hv; subst hox; subst hoy; rfl

lemma dLow_map_qOpt {K : Type} [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (u : Fin (m - k)) (v : Fin (k + 1)) (ox oy : Option (Bas m))
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + k - v.1) :
    dLow K hk1 hkm (qOpt K u v ox oy hx hy) =
      (if hv : 0 < v.1 then
        qOpt K (r := k - 1) ⟨u.1, by have := u.2; have := v.2; omega⟩ ⟨v.1 - 1, by have := u.2; have := v.2; omega⟩
          (ox.bind fun wx => bmul wx (.b ⟨u.1 + v.1, by have := u.2; have := v.2; omega⟩)) oy
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).2.1]; have := u.2; have := v.2; simp [bTgt]; omega)
          (fun _ h => by rw [hy _ h]; have := u.2; have := v.2; dsimp; omega) +
        sgn K v.1 • qOpt K (r := k - 1) ⟨u.1 + 1, by have := u.2; have := v.2; omega⟩ ⟨v.1 - 1, by have := u.2; have := v.2; omega⟩
          ox (oy.bind fun wy => bmul (.b ⟨1 + u.1 + k - v.1, by have := u.2; have := v.2; omega⟩) wy)
          (fun _ h => by rw [hx _ h]; have := u.2; have := v.2; dsimp; omega)
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).1]; have := u.2; have := v.2; simp [bSrc]; omega)
      else 0) +
      (if hvk : v.1 < k then
        sgn K k • qOpt K (r := k - 1) ⟨u.1, by have := u.2; have := v.2; omega⟩ ⟨v.1, by have := u.2; have := v.2; omega⟩
          ox (oy.bind fun wy => bmul (.a ⟨u.1 + k - v.1, by have := u.2; have := v.2; omega⟩) wy)
          hx
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).1]; have := u.2; have := v.2; simp [bSrc]; omega) +
        sgn K v.1 • qOpt K (r := k - 1) ⟨u.1 + 1, by have := u.2; have := v.2; omega⟩ ⟨v.1, by have := u.2; have := v.2; omega⟩
          (ox.bind fun wx => bmul wx (.a ⟨1 + u.1 + v.1, by have := u.2; have := v.2; omega⟩)) oy
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).2.1]; have := u.2; have := v.2; simp [bTgt]; omega)
          (fun _ h => by rw [hy _ h]; have := u.2; have := v.2; dsimp; omega)
      else 0) := by
  cases ox with
  | none =>
    rw [qnL_eq, map_zero]; symm
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m (k - 1))) <;>
      (split_ifs <;> simp [qnL_eq])
  | some wx =>
    cases oy with
    | none =>
      rw [qnR_eq, map_zero]; symm
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m (k - 1))) <;>
        (split_ifs <;> simp [qnR_eq])
    | some wy => exact dLow_qBasis hk1 hkm ⟨u, v, wx, wy, hx wx rfl, hy wy rfl⟩

lemma dMid_map_qOpt {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (u : Fin (m - (m - 1))) (v : Fin (m - 1 + 1)) (ox oy : Option (Bas m))
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + (m - 1) - v.1) :
    dMid K hm (qOpt K u v ox oy hx hy) =
      let u0 : Fin (m - (m - 1)) := ⟨0, by have := u.2; have := v.2; omega⟩
      sgn K (m * v.1) • qOpt K (r := m - 1) u0 v (ox.bind fun wx => bmul wx (.c ⟨v.1, by have := u.2; have := v.2; omega⟩)) oy
        (fun _ h => by
          rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
          rw [(bmul_endpoints h2).2.1]; simp [bTgt, u0]; omega)
        (fun _ h => by have := u.2; rw [hy _ h]; dsimp [u0]; omega) +
      sgn K (m * (v.1 + 1)) • qOpt K (r := m - 1) u0 v ox
        (oy.bind fun wy => bmul (.c ⟨m - 1 - v.1, by have := u.2; have := v.2; omega⟩) wy)
        (fun _ h => by have := u.2; rw [hx _ h]; dsimp [u0]; omega)
        (fun _ h => by
          rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
          rw [(bmul_endpoints h2).1]; simp [bSrc, u0]; omega) +
      (if hv : 0 < v.1 then
        sgn K (m * v.1) • qOpt K (r := m - 1) u0 ⟨v.1 - 1, by have := u.2; have := v.2; omega⟩
          (ox.bind fun wx => bmul wx (.b ⟨v.1, by have := u.2; have := v.2; omega⟩))
          (oy.bind fun wy => bmul (.b ⟨m - v.1, by have := u.2; have := v.2; omega⟩) wy)
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).2.1]; simp [bTgt, u0]; omega)
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).1]; simp [bSrc, u0]; omega)
      else 0) +
      (if hvm : v.1 + 1 < m then
        sgn K (m * (v.1 + 1)) • qOpt K (r := m - 1) u0 ⟨v.1 + 1, by have := u.2; have := v.2; omega⟩
          (ox.bind fun wx => bmul wx (.a ⟨1 + v.1, by have := u.2; have := v.2; omega⟩))
          (oy.bind fun wy => bmul (.a ⟨m - 1 - v.1, by have := u.2; have := v.2; omega⟩) wy)
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).2.1]; simp [bTgt, u0]; omega)
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).1]; simp [bSrc, u0]; omega)
      else 0) := by
  cases ox with
  | none =>
    rw [qnL_eq, map_zero]; symm
    simp only [Option.bind_none, qnL_eq, smul_zero, zero_add]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m (m - 1))) <;>
      (split_ifs <;> rfl)
  | some wx =>
    cases oy with
    | none =>
      rw [qnR_eq, map_zero]; symm
      simp only [Option.bind_none, qnR_eq, smul_zero, zero_add]
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m (m - 1))) <;>
        (split_ifs <;> rfl)
    | some wy => exact dMid_qBasis hm ⟨u, v, wx, wy, hx wx rfl, hy wy rfl⟩

lemma dHigh_map_qOpt {K : Type} [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (u : Fin (m - (k - 1))) (v : Fin (k - 1 + 1)) (ox oy : Option (Bas m))
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + (k - 1) - v.1) :
    dHigh K hk1 hkm (qOpt K u v ox oy hx hy) =
      (if hu : u.1 < m - k then
        qOpt K (r := k) ⟨u.1, hu⟩ ⟨v.1 + 1, by have := u.2; have := v.2; omega⟩
          (ox.bind fun wx => bmul wx (.a ⟨1 + u.1 + v.1, by have := u.2; have := v.2; omega⟩)) oy
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).2.1]; have := u.2; have := v.2; simp [bTgt]; omega)
          (fun _ h => by rw [hy _ h]; have := u.2; have := v.2; dsimp; omega) +
        sgn K k • qOpt K (r := k) ⟨u.1, hu⟩ ⟨v.1, by have := u.2; have := v.2; omega⟩
          ox (oy.bind fun wy => bmul (.b ⟨1 + u.1 + (k - 1) - v.1, by have := u.2; have := v.2; omega⟩) wy)
          hx
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).1]; have := u.2; have := v.2; simp [bSrc]; omega)
      else 0) +
      (if hu0 : 0 < u.1 then
        sgn K v.1 • qOpt K (r := k) ⟨u.1 - 1, by have := u.2; have := v.2; omega⟩ ⟨v.1, by have := u.2; have := v.2; omega⟩
          (ox.bind fun wx => bmul wx (.b ⟨u.1 + v.1, by have := u.2; have := v.2; omega⟩)) oy
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).2.1]; have := u.2; have := v.2; simp [bTgt]; omega)
          (fun _ h => by rw [hy _ h]; have := u.2; have := v.2; dsimp; omega) +
        (-sgn K v.1) • qOpt K (r := k) ⟨u.1 - 1, by have := u.2; have := v.2; omega⟩ ⟨v.1 + 1, by have := u.2; have := v.2; omega⟩
          ox (oy.bind fun wy => bmul (.a ⟨u.1 + (k - 1) - v.1, by have := u.2; have := v.2; omega⟩) wy)
          (fun _ h => by rw [hx _ h]; have := u.2; have := v.2; dsimp; omega)
          (fun _ h => by
            rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h2⟩
            rw [(bmul_endpoints h2).1]; have := u.2; have := v.2; simp [bSrc]; omega)
      else 0) := by
  cases ox with
  | none =>
    rw [qnL_eq, map_zero]; symm
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m (k))) <;>
      (split_ifs <;> simp [qnL_eq])
  | some wx =>
    cases oy with
    | none =>
      rw [qnR_eq, map_zero]; symm
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : QMod K m (k))) <;>
        (split_ifs <;> simp [qnR_eq])
    | some wy => exact dHigh_qBasis hk1 hkm ⟨u, v, wx, wy, hx wx rfl, hy wy rfl⟩

lemma trC_eb {K : Type} [Field K] {m : ℕ} (x : Bas m) :
    trC (eb K x) = match x with | .c _ => 1 | _ => 0 := by
  change (∑ i : Fin m, eb K x (.c i)) = _
  cases x with
  | c j => simp [eb]
  | _ => simp [eb]

lemma trC_comm_pos {K : Type} [Field K] {m : ℕ} (r : Bas m)
    (hr : ∀ i : Fin m, r = .a i → 0 < i.1) (hrb : ∀ i : Fin m, r = .b i → 0 < i.1)
    (w : BAlg K m) : trC (w * eb K r) = trC (eb K r * w) := by
  rw [balg_eq_sum w]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun z _ => congrArg (w z • ·) ?_
  rw [eb_mul, eb_mul]
  cases r with
  | e i =>
    cases z with
    | c j =>
      simp only [bmul_e_left, bmul_e_right, bSrc, bTgt]
      by_cases h : j.succ = i
      · simp only [h, ↓reduceIte]
      · simp only [h, Ne.symm h, ↓reduceIte, oeb, map_zero]
    | _ =>
      simp only [bmul_e_left, bmul_e_right]
      split_ifs <;> simp [oeb, trC_eb]
  | a i =>
    have hi := hr i rfl
    cases z with
    | b j =>
      simp only [bmul]
      by_cases h : j = i
      · subst h; simp only [true_and, hi, ↓reduceIte, ↓reduceDIte, oeb, trC_eb]
      · rw [if_neg h, dif_neg (fun g => h g.1.symm)]
    | e j => simp only [bmul_e_left, bmul_e_right]; split_ifs <;> simp [oeb, trC_eb]
    | a j => simp [bmul, oeb]
    | c j => simp [bmul, oeb]
  | b i =>
    have hi := hrb i rfl
    cases z with
    | a j =>
      simp only [bmul]
      by_cases h : j = i
      · subst h; simp only [true_and, hi, ↓reduceIte, ↓reduceDIte, oeb, trC_eb]
      · rw [dif_neg (fun g => h g.1), if_neg (Ne.symm h)]
    | e j => simp only [bmul_e_left, bmul_e_right]; split_ifs <;> simp [oeb, trC_eb]
    | b j => simp [bmul, oeb]
    | c j => simp [bmul, oeb]
  | c i =>
    cases z with
    | e j =>
      simp only [bmul_e_left, bmul_e_right, bSrc, bTgt]
      by_cases h : i.succ = j
      · simp only [h, ↓reduceIte]
      · simp only [h, Ne.symm h, ↓reduceIte, oeb, map_zero]
    | _ => simp [bmul, oeb]

lemma epsMap_qOpt {K : Type} [Field K] {m : ℕ} (u : Fin (m - 0)) (v : Fin 1)
    (ox oy : Option (Bas m))
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + 0 - v.1) (z : BAlg K m) :
    dualTo (epsMap K m (qOpt K u v ox oy hx hy)) z = trC (oeb K oy * z * oeb K ox) := by
  rcases Option.eq_none_or_eq_some ox with h1 | ⟨wx, h1⟩
  · rw [qOpt_none_left _ _ h1, h1, map_zero]; simp [dualTo_zero, oeb]
  · rcases Option.eq_none_or_eq_some oy with h2 | ⟨wy, h2⟩
    · rw [qOpt_none_right _ _ h2, h2, map_zero]; simp [dualTo_zero, oeb]
    · rw [qOpt_some _ _ h1 h2, h1, h2]
      let p0 : QIdx m 0 := ⟨u, v, wx, wy, hx wx h1, hy wy h2⟩
      change (∑ p : QIdx m 0, qBasis K p0 p * _) = trC (eb K wy * z * eb K wx)
      rw [Finset.sum_eq_single p0]
      · simp [p0, qBasis]
      · intro p _ hp; simp [qBasis, Pi.single_eq_of_ne hp]
      · intro h; exact absurd (Finset.mem_univ _) h

lemma epsMap_comp_dLow {K : Type} [Field K] {m : ℕ} (hm : 1 < m) (f : QMod K m 1) :
    epsMap K m (dLow K le_rfl hm f) = 0 := by
  suffices h : (epsMap K m).comp (dLow K le_rfl hm) = 0 from LinearMap.congr_fun h f
  refine qMod_hom_ext (fun _ _ => Or.inr trivial) fun p => LinearMap.ext fun z => ?_
  have hpu := p.u.2; have hpv := p.v.2
  have hsc : ∀ (c : K) (g : QMod K m 0),
      dualTo (epsMap K m (c • g)) z = c * dualTo (epsMap K m g) z := fun c g =>
    LinearMap.congr_fun (map_smul (epsMapK K m) c g) z
  change dualTo (epsMap K m (dLow K le_rfl hm (qBasis K p))) z = 0
  rw [dLow_qBasis]
  have hv : p.v.1 = 0 ∨ p.v.1 = 1 := by omega
  have hoeb : ∀ a b : Bas m, oeb K (bmul a b) = eb K a * eb K b := fun a b => (eb_mul a b).symm
  rcases hv with hv0 | hv1
  · simp only [hv0, lt_self_iff_false, ↓reduceDIte, zero_lt_one, zero_add, map_add,
      dualTo_add, LinearMap.add_apply, hsc, epsMap_qOpt, sgn, pow_one, pow_zero, one_mul,
      neg_one_mul, Nat.sub_zero]
    simp_rw [hoeb]; simp only [oeb]
    have heq : trC (eb K (.a ⟨p.u.1 + 1, by omega⟩) * eb K p.y * z * eb K p.x) =
        trC (eb K p.y * z * (eb K p.x * eb K (.a ⟨1 + p.u.1 + 0, by omega⟩))) := by
      have hidx : (⟨1 + p.u.1 + 0, by omega⟩ : Fin m) = ⟨p.u.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, ← mul_assoc (eb K p.y * z), trC_comm_pos (.a ⟨p.u.1 + 1, by omega⟩) (fun _ e => by cases e; dsimp; omega)
        (fun _ e => nomatch e)]
      simp only [mul_assoc]
    rw [heq]; ring
  · simp only [hv1, zero_lt_one, lt_self_iff_false, ↓reduceDIte, add_zero, map_add,
      dualTo_add, LinearMap.add_apply, hsc, epsMap_qOpt, sgn, pow_one, neg_one_mul]
    simp_rw [hoeb]; simp only [oeb]
    have hidx : (⟨1 + p.u.1 + 1 - 1, by omega⟩ : Fin m) = ⟨p.u.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, ← mul_assoc (eb K p.y * z),
      trC_comm_pos (.b ⟨p.u.1 + 1, by omega⟩) (fun _ e => by cases e)
        (fun _ e => by cases e; dsimp; omega)]
    simp only [mul_assoc]; ring

lemma epsMap_comp_dMid_one {K : Type} [Field K] (f : QMod K 1 0) :
    epsMap K 1 (dMid K le_rfl f) = 0 := by
  suffices h : (epsMap K 1).comp (dMid K le_rfl) = 0 from LinearMap.congr_fun h f
  refine qMod_hom_ext (fun _ _ => Or.inr trivial) fun p => LinearMap.ext fun z => ?_
  have hsc : ∀ (c : K) (g : QMod K 1 0),
      dualTo (epsMap K 1 (c • g)) z = c * dualTo (epsMap K 1 g) z := fun c g =>
    LinearMap.congr_fun (map_smul (epsMapK K 1) c g) z
  have hv0 : p.v.1 = 0 := by have := p.v.2; omega
  change dualTo (epsMap K 1 (dMid K le_rfl (qBasis K p))) z = 0
  rw [dMid_qBasis]
  simp only [hv0, lt_self_iff_false, ↓reduceDIte, add_zero, map_add,
    dualTo_add, LinearMap.add_apply, hsc, epsMap_qOpt, sgn, mul_zero, pow_zero, one_mul]
  simp_rw [← eb_mul]; simp only [oeb]
  rw [← mul_assoc (eb K p.y * z),
    trC_comm_pos (.c ⟨0, Nat.one_pos⟩) (fun _ e => by cases e) (fun _ e => by cases e)]
  simp only [mul_assoc]; ring

lemma dLow_comp_dLow {K : Type} [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 < m)
    (f : QMod K m (k + 1)) :
    dLow K hk1 (Nat.lt_of_succ_lt hkm) (dLow K (by omega) hkm f) = 0 := by
  suffices h : (dLow K hk1 (Nat.lt_of_succ_lt hkm)).comp (dLow K (by omega) hkm) = 0 from
    LinearMap.congr_fun h f
  refine qMod_hom_ext (fun _ _ => Or.inr trivial) fun p => ?_
  have _hpu := p.u.2; have _hpv := p.v.2
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dLow_qBasis (by omega : 1 ≤ k + 1) hkm,
    map_add]
  have zbb : ∀ (x : Bas m) (i j : Fin m), (bmul x (.b i)).bind (fun t => bmul t (.b j)) = none :=
    fun x i j => by rw [bmul_assoc]; rfl
  have zaa : ∀ (x : Bas m) (i j : Fin m), (bmul x (.a i)).bind (fun t => bmul t (.a j)) = none :=
    fun x i j => by rw [bmul_assoc]; rfl
  have zbbR : ∀ (i j : Fin m) (y : Bas m), (bmul (.b i) y).bind (fun t => bmul (.b j) t) = none :=
    fun i j y => by rw [← bmul_assoc]; rfl
  have zaaR : ∀ (i j : Fin m) (y : Bas m), (bmul (.a i) y).bind (fun t => bmul (.a j) t) = none :=
    fun i j y => by rw [← bmul_assoc]; rfl
  have hba_eq_ab : ∀ (x : Bas m) (i j : Fin m), j.1 = i.1 + 1 →
      (bmul x (.b i)).bind (fun t => bmul t (.a i)) =
        (bmul x (.a j)).bind (fun t => bmul t (.b j)) := fun x i j hij => by
    rw [bmul_assoc, bmul_assoc]; simp only [bmul, ↓reduceIte]
    simp only [true_and]; rw [dif_pos (by omega)]; congr 3; ext; dsimp; omega
  have hba_eq_abR : ∀ (i j : Fin m) (y : Bas m), j.1 = i.1 + 1 →
      (bmul (.b j) y).bind (fun t => bmul (.a j) t) =
        (bmul (.a i) y).bind (fun t => bmul (.b i) t) := fun i j y hij => by
    rw [← bmul_assoc, ← bmul_assoc]; simp only [bmul, ↓reduceIte]
    simp only [true_and]; rw [dif_pos (by omega)]; congr 3; ext; dsimp; omega
  let u := p.u.1; let v := p.v.1
  -- Expand the 4 branches uniformly with clean cancellation of all 6 pairs!

  simp only [apply_dite (dLow K hk1 (Nat.lt_of_succ_lt hkm)), map_zero, map_add, map_smulK,
    dLow_map_qOpt, Option.bind_some, smul_add]
  -- Eliminate the 4 `a*a = 0` and `b*b = 0` terms:
  simp only [qbL_aa, qbL_bb, qbR_aa, qbR_bb]
  have qnL : ∀ {u' v' oy hx hy}, qOpt K (m := m) (r := k - 1) u' v' none oy hx hy = 0 := rfl
  have qnR : ∀ {u' v' ox hx hy}, qOpt K (m := m) (r := k - 1) u' v' ox none hx hy = 0 := by
    intro _ _ ox _ _; cases ox <;> rfl
  have hsm : ∀ (c : K) (P : Prop) [Decidable P] (g : P → QMod K m (k - 1)),
      c • (if h : P then g h else 0) = if h : P then c • g h else 0 :=
    fun _ _ _ _ => by split_ifs <;> simp
  simp only [smul_zero, add_zero, zero_add]
  -- Six remaining pairs: (1) (u+1,v-2) [v>1], (2) (u,v-1) [0<v<k+1], (3) (u+1,v-1) L-loop [0<v<k+1],
  -- (4) (u+1,v-1) R-loop [0<v<k+1], (5) (u+2,v-1) [0<v<k+1], (6) (u+1,v) [v<k].
  by_cases hv0 : p.v.1 = 0
  · have h1 : ¬ 0 < p.v.1 := by omega
    have h2 : p.v.1 < k + 1 := by omega
    have h3 : p.v.1 < k := by omega
    simp only [h1, h2, h3, ↓reduceDIte, zero_add]
    have eq1 : qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1, by omega⟩
        (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩))
        (bmul (.a ⟨p.u.1 + (k + 1) - p.v.1, by omega⟩) p.y)
        (fun _ h => by rw [(bmul_endpoints h).2.1]; simp [bTgt]; try omega)
        (fun _ h => by rw [(bmul_endpoints h).1]; simp [bSrc]; try omega) =
      qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1, by omega⟩
        (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩))
        (bmul (.a ⟨p.u.1 + 1 + k - p.v.1, by omega⟩) p.y)
        (fun _ h => by rw [(bmul_endpoints h).2.1]; simp [bTgt]; try omega)
        (fun _ h => by rw [(bmul_endpoints h).1]; simp [bSrc]; try omega) :=
      qOpt_eq rfl rfl rfl (by congr 2; apply Fin.ext; dsimp; omega)
    simp only [smul_zero, zero_add, smul_smul]
    exact (congrArg₂ (· + ·) (congrArg _ eq1) rfl).trans (by rw [← add_smul, sgn_succ]; simp [mul_comm])
  · by_cases hvk1 : p.v.1 = k + 1
    · have h1 : 0 < p.v.1 := by omega
      have h2 : ¬ p.v.1 < k + 1 := by omega
      have h3 : 0 < p.v.1 - 1 := by omega
      have h4 : ¬ p.v.1 - 1 < k := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, add_zero]
      have eq1 : qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1 - 1 - 1, by omega⟩
          (bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩))
          (bmul (.b ⟨1 + p.u.1 + k - (p.v.1 - 1), by omega⟩) p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1]; simp [bTgt]; try omega)
          (fun _ h => by rw [(bmul_endpoints h).1]; simp [bSrc]; try omega) =
        qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1 - 1 - 1, by omega⟩
          (bmul p.x (.b ⟨p.u.1 + 1 + (p.v.1 - 1), by omega⟩))
          (bmul (.b ⟨1 + p.u.1 + (k + 1) - p.v.1, by omega⟩) p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1]; simp [bTgt]; try omega)
          (fun _ h => by rw [(bmul_endpoints h).1]; simp [bSrc]; try omega) :=
        qOpt_eq rfl rfl (by congr 2; apply Fin.ext; dsimp; omega) (by congr 2; apply Fin.ext; dsimp; omega)
      simp only [smul_zero, add_zero]
      have hs : sgn K p.v.1 = -sgn K (p.v.1 - 1) := by
        conv_lhs => rw [show p.v.1 = (p.v.1 - 1) + 1 by omega]; exact sgn_succ K _
      exact (congrArg₂ (· + ·) (congrArg _ eq1) rfl).trans (by rw [hs, neg_smul, add_neg_cancel])
    · have h1 : 0 < p.v.1 := by omega
      have h2 : p.v.1 < k + 1 := by omega
      have h3 : p.v.1 - 1 < k := by omega
      have hs : sgn K p.v.1 = -sgn K (p.v.1 - 1) := by
        conv_lhs => rw [show p.v.1 = (p.v.1 - 1) + 1 by omega]; exact sgn_succ K _
      have hk_s : sgn K (k + 1) = -sgn K k := sgn_succ K k
      simp only [h1, h2, h3, ↓reduceDIte, hsm, smul_add, smul_smul]
      have cA : (if h : 0 < p.v.1 - 1 then
          sgn K (p.v.1 - 1) • qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1 - 1 - 1, by omega⟩
            (bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩))
            (bmul (.b ⟨1 + p.u.1 + k - (p.v.1 - 1), by omega⟩) p.y)
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) +
        (if h : 0 < p.v.1 - 1 then
          sgn K p.v.1 • qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1 - 1 - 1, by omega⟩
            (bmul p.x (.b ⟨p.u.1 + 1 + (p.v.1 - 1), by omega⟩))
            (bmul (.b ⟨1 + p.u.1 + (k + 1) - p.v.1, by omega⟩) p.y)
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) = 0 := by
        split_ifs with h
        · have i1 : (⟨p.u.1 + p.v.1, by omega⟩ : Fin m) = ⟨p.u.1 + 1 + (p.v.1 - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have i2 : (⟨1 + p.u.1 + k - (p.v.1 - 1), by omega⟩ : Fin m) =
            ⟨1 + p.u.1 + (k + 1) - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact (congrArg₂ (· + ·) (congrArg (sgn K (p.v.1 - 1) • ·)
            (qOpt_eq rfl rfl (by rw [i1]) (by rw [i2]))) rfl).trans
            (by rw [hs, neg_smul, add_neg_cancel])
        · simp
      have cF : (if h : p.v.1 < k then
          (sgn K (k + 1) * sgn K p.v.1) •
            qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1, by omega⟩
              (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩))
              (bmul (.a ⟨p.u.1 + (k + 1) - p.v.1, by omega⟩) p.y)
              (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
              (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) +
        (if h : p.v.1 < k then
          (sgn K p.v.1 * sgn K k) •
            qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1, by omega⟩
              (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩))
              (bmul (.a ⟨p.u.1 + 1 + k - p.v.1, by omega⟩) p.y)
              (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
              (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) = 0 := by
        split_ifs with h
        · have i2 : (⟨p.u.1 + (k + 1) - p.v.1, by omega⟩ : Fin m) =
            ⟨p.u.1 + 1 + k - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact (congrArg₂ (· + ·) (congrArg ((sgn K (k + 1) * sgn K p.v.1) • ·)
            (qOpt_eq rfl rfl rfl (by rw [i2]))) rfl).trans
            (by rw [← add_smul, show sgn K (k + 1) * sgn K p.v.1 + sgn K p.v.1 * sgn K k = 0 by
              rw [hk_s]; ring, zero_smul])
        · simp
      have eB : qOpt K (r := k - 1) ⟨p.u.1, by omega⟩ ⟨p.v.1 - 1, by omega⟩
          (bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩))
          (bmul (.a ⟨p.u.1 + k - (p.v.1 - 1), by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) =
        qOpt K (r := k - 1) ⟨p.u.1, by omega⟩ ⟨p.v.1 - 1, by omega⟩
          (bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩))
          (bmul (.a ⟨p.u.1 + (k + 1) - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) :=
        qOpt_eq rfl rfl rfl (by congr 2; apply Fin.ext; dsimp; omega)
      have eC : qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1 - 1, by omega⟩
          ((bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩)).bind fun wx =>
            bmul wx (.a ⟨1 + p.u.1 + (p.v.1 - 1), by omega⟩)) (some p.y)
          (fun _ g => by
            rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
            rw [(bmul_endpoints g2).2.1]; simp [bTgt]; omega)
          (fun _ g => by cases g; rw [p.hy]; dsimp; omega) =
        qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1 - 1, by omega⟩
          ((bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩)).bind fun wx =>
            bmul wx (.b ⟨p.u.1 + 1 + p.v.1, by omega⟩)) (some p.y)
          (fun _ g => by
            rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
            rw [(bmul_endpoints g2).2.1]; simp [bTgt]; omega)
          (fun _ g => by cases g; rw [p.hy]; dsimp; omega) := by
        refine qOpt_eq rfl rfl ?_ rfl
        have h1 : (⟨1 + p.u.1 + (p.v.1 - 1), by omega⟩ : Fin m) = ⟨p.u.1 + p.v.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨p.u.1 + 1 + p.v.1, by omega⟩ : Fin m) = ⟨1 + p.u.1 + p.v.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hba_eq_ab p.x _ _ (by dsimp; omega)
      have eD : qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1 - 1, by omega⟩ (some p.x)
          ((bmul (.b ⟨1 + p.u.1 + (k + 1) - p.v.1, by omega⟩) p.y).bind fun wy =>
            bmul (.a ⟨p.u.1 + 1 + k - (p.v.1 - 1), by omega⟩) wy)
          (fun _ g => by cases g; rw [p.hx]; dsimp; omega)
          (fun _ g => by
            rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
            rw [(bmul_endpoints g2).1]; simp [bSrc]; omega) =
        qOpt K (r := k - 1) ⟨p.u.1 + 1, by omega⟩ ⟨p.v.1 - 1, by omega⟩ (some p.x)
          ((bmul (.a ⟨p.u.1 + (k + 1) - p.v.1, by omega⟩) p.y).bind fun wy =>
            bmul (.b ⟨1 + p.u.1 + k - p.v.1, by omega⟩) wy)
          (fun _ g => by cases g; rw [p.hx]; dsimp; omega)
          (fun _ g => by
            rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
            rw [(bmul_endpoints g2).1]; simp [bSrc]; omega) := by
        refine qOpt_eq rfl rfl rfl ?_
        have h1 : (⟨p.u.1 + 1 + k - (p.v.1 - 1), by omega⟩ : Fin m) =
            ⟨1 + p.u.1 + (k + 1) - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨1 + p.u.1 + k - p.v.1, by omega⟩ : Fin m) =
            ⟨p.u.1 + (k + 1) - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hba_eq_abR _ _ p.y (by dsimp; omega)
      have eE : qOpt K (r := k - 1) ⟨p.u.1 + 1 + 1, by omega⟩ ⟨p.v.1 - 1, by omega⟩
          (bmul p.x (.a ⟨1 + (p.u.1 + 1) + (p.v.1 - 1), by omega⟩))
          (bmul (.b ⟨1 + p.u.1 + (k + 1) - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) =
        qOpt K (r := k - 1) ⟨p.u.1 + 1 + 1, by omega⟩ ⟨p.v.1 - 1, by omega⟩
          (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩))
          (bmul (.b ⟨1 + (p.u.1 + 1) + k - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) :=
        qOpt_eq rfl rfl (by congr 2; apply Fin.ext; dsimp; omega) (by congr 2; apply Fin.ext; dsimp; omega)
      have cB := (congrArg₂ (· + ·) (congrArg (sgn K k • ·) eB)
        (rfl : sgn K (k + 1) • _ = _)).trans
        (by rw [← add_smul, hk_s, add_neg_cancel, zero_smul])
      have cC := (congrArg₂ (· + ·) (congrArg (sgn K (p.v.1 - 1) • ·) eC)
        (rfl : sgn K p.v.1 • _ = _)).trans
        (by rw [← add_smul, hs, add_neg_cancel, zero_smul])
      have cD := (congrArg₂ (· + ·) (congrArg ((sgn K p.v.1 * sgn K k) • ·) eD)
        (rfl : (sgn K (k + 1) * sgn K p.v.1) • _ = _)).trans
        (by rw [← add_smul, show sgn K p.v.1 * sgn K k + sgn K (k + 1) * sgn K p.v.1 = 0 by
          rw [hk_s]; ring, zero_smul])
      have cE := (congrArg₂ (· + ·) (congrArg ((sgn K p.v.1 * sgn K (p.v.1 - 1)) • ·) eE)
        (rfl : (sgn K p.v.1 * sgn K p.v.1) • _ = _)).trans
        (by rw [← add_smul,
          show sgn K p.v.1 * sgn K (p.v.1 - 1) + sgn K p.v.1 * sgn K p.v.1 = 0 by
            rw [hs]; ring, zero_smul])
      have hadd12 : ∀ a1 b1 c1 a2 d1 e1 b2 d2 f1 c2 e2 f2 : QMod K m (k - 1),
          a1 + a2 = 0 → b1 + b2 = 0 → c1 + c2 = 0 → d1 + d2 = 0 → e1 + e2 = 0 → f1 + f2 = 0 →
          ((a1 + (b1 + c1)) + (a2 + (d1 + e1))) + (((b2 + d2) + f1) + ((c2 + e2) + f2)) = 0 := by
        intro a1 b1 c1 a2 d1 e1 b2 d2 f1 c2 e2 f2 h1 h2 h3 h4 h5 h6
        rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2,
          eq_neg_of_add_eq_zero_left h3, eq_neg_of_add_eq_zero_left h4,
          eq_neg_of_add_eq_zero_left h5, eq_neg_of_add_eq_zero_left h6]; abel
      exact hadd12 _ _ _ _ _ _ _ _ _ _ _ _ cA cB cC cD cE cF

lemma dLow_comp_dMid {K : Type} [Field K] {m : ℕ} (hm : 1 < m) (f : QMod K m (m - 1)) :
    dLow K (by omega) (by omega : m - 1 < m) (dMid K (by omega) f) = 0 := by
  suffices h : (dLow K (by omega) (by omega : m - 1 < m)).comp (dMid K (by omega)) = 0 from
    LinearMap.congr_fun h f
  refine qMod_hom_ext (fun _ _ => Or.inr trivial) fun p => ?_
  have _hpu := p.u.2; have _hpv := p.v.2
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dMid_qBasis (by omega : 1 ≤ m),
    map_add, map_smulK, apply_dite (dLow K (by omega) (by omega : m - 1 < m)), map_zero,
    dLow_map_qOpt, Option.bind_some, smul_add]
  have zL : ∀ (x : Bas m) (i j : Fin m),
      (bmul x (.c i)).bind (fun t => bmul t (.b j)) = none ∧
      (bmul x (.c i)).bind (fun t => bmul t (.a j)) = none ∧
      (bmul x (.b i)).bind (fun t => bmul t (.b j)) = none ∧
      (bmul x (.a i)).bind (fun t => bmul t (.a j)) = none :=
    fun x i j => by refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [bmul_assoc]; simp [bmul])
  have zR : ∀ (i j : Fin m) (y : Bas m),
      (bmul (.c i) y).bind (fun t => bmul (.b j) t) = none ∧
      (bmul (.c i) y).bind (fun t => bmul (.a j) t) = none ∧
      (bmul (.b i) y).bind (fun t => bmul (.b j) t) = none ∧
      (bmul (.a i) y).bind (fun t => bmul (.a j) t) = none :=
    fun i j y => by refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [← bmul_assoc]; simp [bmul])
  clear zL zR
  simp only [qbL_cb, qbL_ca, qbL_bb, qbL_aa, qbR_cb, qbR_ca, qbR_bb, qbR_aa]
  have qnL : ∀ {u' v' oy hx hy}, qOpt K (m := m) (r := m - 1 - 1) u' v' none oy hx hy = 0 := rfl
  have qnR : ∀ {u' v' ox hx hy}, qOpt K (m := m) (r := m - 1 - 1) u' v' ox none hx hy = 0 := by
    intro _ _ ox _ _; cases ox <;> rfl
  simp only [smul_zero, add_zero, zero_add]
  have sgn_id : ∀ v : ℕ, sgn K (m * (v + 1)) * sgn K (m - 1) = -(sgn K (m * v) * sgn K (v + 1)) |>
      fun _ => sgn K (m * v) * sgn K (m - 1) = -(sgn K (m * (v + 1)) * sgn K (v + 1)) |>
      fun _ => True := fun _ => trivial
  clear sgn_id
  -- Algebra of signs: `sgn(m*(v+1)) = sgn(m*v) * sgn(m)` and `sgn(m - 1) = -sgn(m)` and `sgn(v)^2 = 1`.
  have sM : sgn K (m - 1) = -sgn K m := by
    have : sgn K m = -sgn K (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]; exact sgn_succ K _
    rw [this, neg_neg]
  have sMV : sgn K (m * (p.v.1 + 1)) = sgn K (m * p.v.1) * sgn K m := by
    rw [mul_add, mul_one, sgn_add]
  have sSq : ∀ t : ℕ, sgn K t * sgn K t = 1 := fun t => by
    rw [← sgn_add, show t + t = 2 * t by omega]; simp [sgn, pow_mul]
  have c1 : (if hv : 0 < p.v.1 then
      (sgn K (m * p.v.1) * sgn K p.v.1) •
        qOpt K (r := m - 1 - 1) ⟨0 + 1, by omega⟩ ⟨p.v.1 - 1, by omega⟩
          (bmul p.x (.c ⟨p.v.1, by omega⟩))
          (bmul (.b ⟨1 + 0 + (m - 1) - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) +
    (if hv : 0 < p.v.1 then
      (if h : p.v.1 - 1 < m - 1 then
        (sgn K (m * p.v.1) * sgn K (p.v.1 - 1)) •
          qOpt K (r := m - 1 - 1) ⟨0 + 1, by omega⟩ ⟨p.v.1 - 1, by omega⟩
            ((bmul p.x (.b ⟨p.v.1, by omega⟩)).bind fun wx =>
              bmul wx (.a ⟨1 + 0 + (p.v.1 - 1), by omega⟩))
            (bmul (.b ⟨m - p.v.1, by omega⟩) p.y)
            (fun _ g => by
              rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
              rw [(bmul_endpoints g2).2.1]; simp [bTgt]; omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega)
       else 0) else 0) = 0 := by
    split_ifs with hv h
    · have ex : ((bmul p.x (.b ⟨p.v.1, by omega⟩)).bind fun wx =>
          bmul wx (.a ⟨1 + 0 + (p.v.1 - 1), by omega⟩)) = bmul p.x (.c ⟨p.v.1, by omega⟩) := by
        rw [bmul_assoc]; rw [show bmul (.b ⟨p.v.1, by omega⟩) (.a ⟨1 + 0 + (p.v.1 - 1), by omega⟩) = some (.c ⟨p.v.1, by omega⟩) from by simp only [bmul]; exact if_pos (Fin.ext (by dsimp; omega)), Option.bind_some]
      have hs : sgn K p.v.1 = -sgn K (p.v.1 - 1) := by
        conv_lhs => rw [show p.v.1 = (p.v.1 - 1) + 1 by omega]; exact sgn_succ K _
      have iy : (⟨m - p.v.1, by omega⟩ : Fin m) = ⟨1 + 0 + (m - 1) - p.v.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact (congrArg₂ (· + ·) rfl (congrArg ((sgn K (m * p.v.1) * sgn K (p.v.1 - 1)) • ·)
        (qOpt_eq rfl rfl ex (by rw [iy])))).trans
        (by rw [← add_smul, show sgn K (m * p.v.1) * sgn K p.v.1 +
          sgn K (m * p.v.1) * sgn K (p.v.1 - 1) = 0 by rw [hs]; ring, zero_smul])
    · exfalso; have := p.v.2; omega
    · simp
  have c2 : (if hv : 0 < p.v.1 then
      sgn K (m * (p.v.1 + 1)) •
        qOpt K (r := m - 1 - 1) ⟨0, by omega⟩ ⟨p.v.1 - 1, by omega⟩
          (bmul p.x (.b ⟨0 + p.v.1, by omega⟩))
          (bmul (.c ⟨m - 1 - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) +
    (if hv : 0 < p.v.1 then
      (if h : p.v.1 - 1 < m - 1 then
        (sgn K (m * p.v.1) * sgn K (m - 1)) •
          qOpt K (r := m - 1 - 1) ⟨0, by omega⟩ ⟨p.v.1 - 1, by omega⟩
            (bmul p.x (.b ⟨p.v.1, by omega⟩))
            ((bmul (.b ⟨m - p.v.1, by omega⟩) p.y).bind fun wy =>
              bmul (.a ⟨0 + (m - 1) - (p.v.1 - 1), by omega⟩) wy)
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
            (fun _ g => by
              rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
              rw [(bmul_endpoints g2).1]; simp [bSrc]; omega)
       else 0) else 0) = 0 := by
    split_ifs with hv h
    · have ey : ((bmul (.b ⟨m - p.v.1, by omega⟩) p.y).bind fun wy =>
          bmul (.a ⟨0 + (m - 1) - (p.v.1 - 1), by omega⟩) wy) =
          bmul (.c ⟨m - 1 - p.v.1, by omega⟩) p.y := by
        rw [← bmul_assoc]; simp only [bmul]
        rw [dif_pos ⟨Fin.ext (by dsimp; omega), by omega⟩, Option.bind_some]
        congr 2; apply Fin.ext; dsimp; omega
      have ix : (⟨p.v.1, by omega⟩ : Fin m) = ⟨0 + p.v.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact (congrArg₂ (· + ·) rfl (congrArg ((sgn K (m * p.v.1) * sgn K (m - 1)) • ·)
        (qOpt_eq rfl rfl (by rw [ix]) ey))).trans
        (by rw [← add_smul, show sgn K (m * (p.v.1 + 1)) +
          sgn K (m * p.v.1) * sgn K (m - 1) = 0 by rw [sMV, sM]; ring, zero_smul])
    · exfalso; have := p.v.2; omega
    · simp
  have c3 : (if hvk : p.v.1 < m - 1 then
      (sgn K (m * p.v.1) * sgn K (m - 1)) •
        qOpt K (r := m - 1 - 1) ⟨0, by omega⟩ ⟨p.v.1, by omega⟩
          (bmul p.x (.c ⟨p.v.1, by omega⟩))
          (bmul (.a ⟨0 + (m - 1) - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) +
    (if hvm : p.v.1 + 1 < m then
      (if h : 0 < p.v.1 + 1 then
        sgn K (m * (p.v.1 + 1)) •
          qOpt K (r := m - 1 - 1) ⟨0, by omega⟩ ⟨p.v.1 + 1 - 1, by omega⟩
            ((bmul p.x (.a ⟨1 + p.v.1, by omega⟩)).bind fun wx =>
              bmul wx (.b ⟨0 + (p.v.1 + 1), by omega⟩))
            (bmul (.a ⟨m - 1 - p.v.1, by omega⟩) p.y)
            (fun _ g => by
              rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
              rw [(bmul_endpoints g2).2.1]; simp [bTgt]; omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega)
       else 0) else 0) = 0 := by
    by_cases hvk : p.v.1 < m - 1
    · have hvm : p.v.1 + 1 < m := by omega
      have h : 0 < p.v.1 + 1 := by omega
      simp only [hvk, hvm, h, ↓reduceDIte]
      have ex : ((bmul p.x (.a ⟨1 + p.v.1, by omega⟩)).bind fun wx =>
          bmul wx (.b ⟨0 + (p.v.1 + 1), by omega⟩)) = bmul p.x (.c ⟨p.v.1, by omega⟩) := by
        rw [bmul_assoc]; simp only [bmul]
        rw [dif_pos ⟨Fin.ext (by dsimp; omega), by omega⟩, Option.bind_some]
        congr 2; apply Fin.ext; dsimp; omega
      have iv : (⟨p.v.1 + 1 - 1, by omega⟩ : Fin (m - 1 - 1 + 1)) = ⟨p.v.1, by omega⟩ := rfl
      have iy : (⟨m - 1 - p.v.1, by omega⟩ : Fin m) = ⟨0 + (m - 1) - p.v.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact (congrArg₂ (· + ·) rfl (congrArg (sgn K (m * (p.v.1 + 1)) • ·)
        (qOpt_eq rfl iv ex (by rw [iy])))).trans
        (by rw [← add_smul, show sgn K (m * p.v.1) * sgn K (m - 1) +
          sgn K (m * (p.v.1 + 1)) = 0 by rw [sMV, sM]; ring, zero_smul])
    · have hvm : ¬ p.v.1 + 1 < m := by omega
      simp [hvk, hvm]
  have c4 : (if hvk : p.v.1 < m - 1 then
      (sgn K (m * (p.v.1 + 1)) * sgn K p.v.1) •
        qOpt K (r := m - 1 - 1) ⟨0 + 1, by omega⟩ ⟨p.v.1, by omega⟩
          (bmul p.x (.a ⟨1 + 0 + p.v.1, by omega⟩))
          (bmul (.c ⟨m - 1 - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) +
    (if hvm : p.v.1 + 1 < m then
      (if h : 0 < p.v.1 + 1 then
        (sgn K (m * (p.v.1 + 1)) * sgn K (p.v.1 + 1)) •
          qOpt K (r := m - 1 - 1) ⟨0 + 1, by omega⟩ ⟨p.v.1 + 1 - 1, by omega⟩
            (bmul p.x (.a ⟨1 + p.v.1, by omega⟩))
            ((bmul (.a ⟨m - 1 - p.v.1, by omega⟩) p.y).bind fun wy =>
              bmul (.b ⟨1 + 0 + (m - 1) - (p.v.1 + 1), by omega⟩) wy)
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
            (fun _ g => by
              rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
              rw [(bmul_endpoints g2).1]; simp [bSrc]; omega)
       else 0) else 0) = 0 := by
    by_cases hvk : p.v.1 < m - 1
    · have hvm : p.v.1 + 1 < m := by omega
      have h : 0 < p.v.1 + 1 := by omega
      simp only [hvk, hvm, h, ↓reduceDIte]
      have ey : ((bmul (.a ⟨m - 1 - p.v.1, by omega⟩) p.y).bind fun wy =>
          bmul (.b ⟨1 + 0 + (m - 1) - (p.v.1 + 1), by omega⟩) wy) =
          bmul (.c ⟨m - 1 - p.v.1, by omega⟩) p.y := by
        rw [← bmul_assoc]; simp only [bmul]
        rw [if_pos (Fin.ext (by dsimp; omega)), Option.bind_some]; congr 2; apply Fin.ext; dsimp; omega
      have iv : (⟨p.v.1 + 1 - 1, by omega⟩ : Fin (m - 1 - 1 + 1)) = ⟨p.v.1, by omega⟩ := rfl
      have ix : (⟨1 + p.v.1, by omega⟩ : Fin m) = ⟨1 + 0 + p.v.1, by omega⟩ :=
        Fin.ext (show 1 + p.v.1 = 1 + 0 + p.v.1 by omega)
      exact (congrArg₂ (· + ·) rfl (congrArg ((sgn K (m * (p.v.1 + 1)) * sgn K (p.v.1 + 1)) • ·)
        (qOpt_eq rfl iv (by rw [ix]) ey))).trans
        (by rw [← add_smul, show sgn K (m * (p.v.1 + 1)) * sgn K p.v.1 +
          sgn K (m * (p.v.1 + 1)) * sgn K (p.v.1 + 1) = 0 by
            rw [sgn_succ K p.v.1]; ring, zero_smul])
    · have hvm : ¬ p.v.1 + 1 < m := by omega
      simp [hvk, hvm]
  have hadd : ∀ x1 x2 y1 y2 z0 z1 z2 w0 w1 w2 : QMod K m (m - 1 - 1),
      x1 + z2 = 0 → y1 + z1 = 0 → x2 + w1 = 0 → y2 + w2 = 0 → z0 = 0 → w0 = 0 →
      (x1 + x2) + (y1 + y2) + (z0 + (z1 + z2)) + ((w1 + w2) + w0) = 0 := by
    intro x1 x2 y1 y2 z0 z1 z2 w0 w1 w2 h1 h2 h3 h4 hz hw
    rw [hz, hw, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2,
      eq_neg_of_add_eq_zero_left h3, eq_neg_of_add_eq_zero_left h4]; abel
  have hd : ∀ (P : Prop) [Decidable P] (f g : P → QMod K m (m - 1 - 1)),
      (if h : P then f h + g h else 0) = (if h : P then f h else 0) + (if h : P then g h else 0) :=
    fun P _ f g => by split_ifs <;> simp
  have hsm : ∀ (c : K) (P : Prop) [Decidable P] (g : P → QMod K m (m - 1 - 1)),
      c • (if h : P then g h else 0) = if h : P then c • g h else 0 :=
    fun _ _ _ _ => by split_ifs <;> simp
  simp only [hsm, smul_add, hd, smul_smul] at c1 c2 c3 c4 ⊢
  exact hadd _ _ _ _ _ _ _ _ _ _ c1 c2 c3 c4 (by split_ifs <;> simp) (by split_ifs <;> simp)

lemma dMid_comp_dHigh {K : Type} [Field K] {m : ℕ} (hm : 1 < m) (f : QMod K m (m - 1 - 1)) :
    dMid K (by omega) (dHigh K (by omega) (by omega : m - 1 < m) f) = 0 := by
  suffices h : (dMid K (by omega)).comp (dHigh K (by omega) (by omega : m - 1 < m)) = 0 from
    LinearMap.congr_fun h f
  refine qMod_hom_ext (fun _ _ => Or.inr trivial) fun p => ?_
  have _hpu := p.u.2; have _hpv := p.v.2
  have hu_cases : p.u.1 = 0 ∨ p.u.1 = 1 := by have := p.u.2; omega
  have zL : ∀ (x : Bas m) (i j : Fin m),
      (bmul x (.a i)).bind (fun t => bmul t (.c j)) = none ∧
      (bmul x (.b i)).bind (fun t => bmul t (.c j)) = none ∧
      (bmul x (.a i)).bind (fun t => bmul t (.a j)) = none ∧
      (bmul x (.b i)).bind (fun t => bmul t (.b j)) = none :=
    fun x i j => by refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [bmul_assoc]; simp [bmul])
  have zR : ∀ (i j : Fin m) (y : Bas m),
      (bmul (.b i) y).bind (fun t => bmul (.c j) t) = none ∧
      (bmul (.a i) y).bind (fun t => bmul (.c j) t) = none ∧
      (bmul (.b i) y).bind (fun t => bmul (.b j) t) = none ∧
      (bmul (.a i) y).bind (fun t => bmul (.a j) t) = none :=
    fun i j y => by refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [← bmul_assoc]; simp [bmul])
  have qnL : ∀ {u' v' oy hx hy}, qOpt K (m := m) (r := m - 1) u' v' none oy hx hy = 0 := rfl
  have qnR : ∀ {u' v' ox hx hy}, qOpt K (m := m) (r := m - 1) u' v' ox none hx hy = 0 := by
    intro _ _ ox _ _; cases ox <;> rfl
  have sM : sgn K (m - 1) = -sgn K m := by
    have : sgn K m = -sgn K (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]; exact sgn_succ K _
    rw [this, neg_neg]
  have sMV : ∀ t : ℕ, sgn K (m * (t + 1)) = sgn K (m * t) * sgn K m := fun t => by
    rw [mul_add, mul_one, sgn_add]
  have sSq : sgn K m * sgn K m = 1 := by
    rw [← sgn_add, show m + m = 2 * m by omega]; simp [sgn, pow_mul]
  have hvlt : p.v.1 + 1 < m := by have := p.v.2; omega
  simp only [LinearMap.comp_apply, LinearMap.zero_apply,
    dHigh_qBasis (by omega : 1 ≤ m - 1) (by omega : m - 1 < m)]
  rcases hu_cases with hu0 | hu1
  · have c1 : p.u.1 < m - (m - 1) := by omega
    have c2 : ¬ 0 < p.u.1 := by omega
    simp only [c1, c2, ↓reduceDIte, add_zero, map_add, map_smulK,
      dMid_map_qOpt (by omega : 1 ≤ m), Option.bind_some, smul_add, smul_smul]
    simp only [qbL_aa, qbR_bb, qbL_ac, qbR_bc, smul_zero, Nat.succ_pos, hvlt, ↓reduceDIte,
      dite_eq_ite, ite_self, add_zero, zero_add]
    have e1 : qOpt K (r := m - 1) ⟨0, by omega⟩ ⟨p.v.1 + 1, by omega⟩
        (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩))
        (bmul (.c ⟨m - 1 - (p.v.1 + 1), by omega⟩) p.y)
        (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
        (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega) =
      qOpt K (r := m - 1) ⟨0, by omega⟩ ⟨p.v.1 + 1, by omega⟩
        (bmul p.x (.a ⟨1 + p.v.1, by omega⟩))
        ((bmul (.b ⟨1 + p.u.1 + (m - 1 - 1) - p.v.1, by omega⟩) p.y).bind fun wy =>
          bmul (.a ⟨m - 1 - p.v.1, by omega⟩) wy)
        (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
        (fun _ g => by
          rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
          rw [(bmul_endpoints g2).1]; simp [bSrc]; try omega) := by
      refine qOpt_eq rfl rfl (by congr 2; apply Fin.ext; simp; omega) ?_
      symm; rw [← bmul_assoc]
      rw [show bmul (.a ⟨m - 1 - p.v.1, by omega⟩)
          (.b ⟨1 + p.u.1 + (m - 1 - 1) - p.v.1, by omega⟩) =
          some (.c ⟨m - 1 - p.v.1 - 1, by omega⟩) from by
        simp only [bmul]; exact dif_pos ⟨Fin.ext (by dsimp; omega), by omega⟩, Option.bind_some]
      exact congrArg (bmul · p.y) (congrArg Bas.c (Fin.ext (by dsimp; omega)))
    have e2 : qOpt K (r := m - 1) ⟨0, by omega⟩ ⟨p.v.1 + 1 - 1, by omega⟩
        ((bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩)).bind fun wx =>
          bmul wx (.b ⟨p.v.1 + 1, by omega⟩))
        (bmul (.b ⟨m - (p.v.1 + 1), by omega⟩) p.y)
        (fun _ g => by
          rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
          rw [(bmul_endpoints g2).2.1]; simp [bTgt]; try omega)
        (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega) =
      qOpt K (r := m - 1) ⟨0, by omega⟩ ⟨p.v.1, by omega⟩
        (bmul p.x (.c ⟨p.v.1, by omega⟩))
        (bmul (.b ⟨1 + p.u.1 + (m - 1 - 1) - p.v.1, by omega⟩) p.y)
        (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
        (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega) := by
      refine qOpt_eq rfl (Fin.ext (by simp)) ?_ (by congr 2; apply Fin.ext; simp; omega)
      rw [bmul_assoc]
      rw [show bmul (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) (.b ⟨p.v.1 + 1, by omega⟩) =
          some (.c ⟨1 + p.u.1 + p.v.1 - 1, by omega⟩) from by
        simp only [bmul]; exact dif_pos ⟨Fin.ext (by dsimp; omega), by omega⟩, Option.bind_some]
      exact congrArg (bmul p.x) (congrArg Bas.c (Fin.ext (by dsimp; omega)))
    have k1 : sgn K (m - 1) * sgn K (m * (p.v.1 + 1)) = -sgn K (m * (p.v.1 + 1 + 1)) := by
      rw [sM, sMV (p.v.1 + 1)]; ring
    have k2 : sgn K (m - 1) * sgn K (m * p.v.1) = -sgn K (m * (p.v.1 + 1)) := by
      rw [sM, sMV p.v.1]; ring
    have sgn1 := congrArg (sgn K (m * (p.v.1 + 1 + 1)) • ·) e1
    have sgn2 := congrArg (sgn K (m * (p.v.1 + 1)) • ·) e2
    simp only [smul_smul, k1, k2, neg_smul]
    rw [sgn1, sgn2]; abel
  · have c1 : ¬ p.u.1 < m - (m - 1) := by omega
    have c2 : 0 < p.u.1 := by omega
    simp only [c1, c2, ↓reduceDIte, zero_add, map_add, map_smulK,
      dMid_map_qOpt (by omega : 1 ≤ m), Option.bind_some, smul_add, smul_smul]
    simp only [qbL_bb, qbR_aa, qbL_bc, qbR_ac, smul_zero, Nat.succ_pos, hvlt, ↓reduceDIte,
      dite_eq_ite, ite_self, add_zero, zero_add]
    have e1 : qOpt K (r := m - 1) ⟨0, by omega⟩ ⟨p.v.1, by omega⟩
        (bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩))
        (bmul (.c ⟨m - 1 - p.v.1, by omega⟩) p.y)
        (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
        (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega) =
      qOpt K (r := m - 1) ⟨0, by omega⟩ ⟨p.v.1 + 1 - 1, by omega⟩
        (bmul p.x (.b ⟨p.v.1 + 1, by omega⟩))
        ((bmul (.a ⟨p.u.1 + (m - 1 - 1) - p.v.1, by omega⟩) p.y).bind fun wy =>
          bmul (.b ⟨m - (p.v.1 + 1), by omega⟩) wy)
        (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
        (fun _ g => by
          rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
          rw [(bmul_endpoints g2).1]; simp [bSrc]; try omega) := by
      refine qOpt_eq rfl (Fin.ext (by simp)) (by congr 2; apply Fin.ext; simp; omega) ?_
      symm; rw [← bmul_assoc]
      rw [show bmul (.b ⟨m - (p.v.1 + 1), by omega⟩)
          (.a ⟨p.u.1 + (m - 1 - 1) - p.v.1, by omega⟩) =
          some (.c ⟨m - (p.v.1 + 1), by omega⟩) from by
        simp only [bmul]; exact if_pos (Fin.ext (by dsimp; omega)), Option.bind_some]
      exact congrArg (bmul · p.y) (congrArg Bas.c (Fin.ext (by dsimp; omega)))
    have e2 : qOpt K (r := m - 1) ⟨0, by omega⟩ ⟨p.v.1 + 1, by omega⟩
        ((bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩)).bind fun wx =>
          bmul wx (.a ⟨1 + p.v.1, by omega⟩))
        (bmul (.a ⟨m - 1 - p.v.1, by omega⟩) p.y)
        (fun _ g => by
          rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
          rw [(bmul_endpoints g2).2.1]; simp [bTgt]; try omega)
        (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega) =
      qOpt K (r := m - 1) ⟨0, by omega⟩ ⟨p.v.1 + 1, by omega⟩
        (bmul p.x (.c ⟨p.v.1 + 1, by omega⟩))
        (bmul (.a ⟨p.u.1 + (m - 1 - 1) - p.v.1, by omega⟩) p.y)
        (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
        (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega) := by
      refine qOpt_eq rfl rfl ?_ (by congr 2; apply Fin.ext; simp; omega)
      rw [bmul_assoc]
      rw [show bmul (.b ⟨p.u.1 + p.v.1, by omega⟩) (.a ⟨1 + p.v.1, by omega⟩) =
          some (.c ⟨p.u.1 + p.v.1, by omega⟩) from by
        simp only [bmul]; exact if_pos (Fin.ext (by dsimp; omega)), Option.bind_some]
      exact congrArg (bmul p.x) (congrArg Bas.c (Fin.ext (by dsimp; omega)))
    have sgn1 := congrArg ((sgn K p.v.1 * sgn K (m * (p.v.1 + 1))) • ·) e1
    have sgn2 := congrArg ((sgn K p.v.1 * sgn K (m * (p.v.1 + 1))) • ·) e2
    simp only [smul_smul, neg_mul, neg_smul]
    rw [← sgn1, sgn2]; abel

lemma dHigh_comp_dHigh {K : Type} [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 < m)
    (f : QMod K m (k - 1)) :
    dHigh K (by omega) hkm (dHigh K hk1 (Nat.lt_of_succ_lt hkm) f) = 0 := by
  suffices h : (dHigh K (by omega) hkm).comp (dHigh K hk1 (Nat.lt_of_succ_lt hkm)) = 0 from
    LinearMap.congr_fun h f
  refine qMod_hom_ext (fun _ _ => Or.inr trivial) fun p => ?_
  have _hpu := p.u.2; have _hpv := p.v.2
  have zbb : ∀ (x : Bas m) (i j : Fin m), (bmul x (.b i)).bind (fun t => bmul t (.b j)) = none :=
    fun x i j => by rw [bmul_assoc]; rfl
  have zaa : ∀ (x : Bas m) (i j : Fin m), (bmul x (.a i)).bind (fun t => bmul t (.a j)) = none :=
    fun x i j => by rw [bmul_assoc]; rfl
  have zbbR : ∀ (i j : Fin m) (y : Bas m), (bmul (.b i) y).bind (fun t => bmul (.b j) t) = none :=
    fun i j y => by rw [← bmul_assoc]; rfl
  have zaaR : ∀ (i j : Fin m) (y : Bas m), (bmul (.a i) y).bind (fun t => bmul (.a j) t) = none :=
    fun i j y => by rw [← bmul_assoc]; rfl
  have hba_eq_ab : ∀ (x : Bas m) (i j : Fin m), j.1 = i.1 + 1 →
      (bmul x (.b i)).bind (fun t => bmul t (.a i)) =
        (bmul x (.a j)).bind (fun t => bmul t (.b j)) := fun x i j hij => by
    rw [bmul_assoc, bmul_assoc]; simp only [bmul, ↓reduceIte]
    simp only [true_and]; rw [dif_pos (by omega)]; congr 3; ext; dsimp; omega
  have hba_eq_abR : ∀ (i j : Fin m) (y : Bas m), j.1 = i.1 + 1 →
      (bmul (.b j) y).bind (fun t => bmul (.a j) t) =
        (bmul (.a i) y).bind (fun t => bmul (.b i) t) := fun i j y hij => by
    rw [← bmul_assoc, ← bmul_assoc]; simp only [bmul, ↓reduceIte]
    simp only [true_and]; rw [dif_pos (by omega)]; congr 3; ext; dsimp; omega
  have qnL : ∀ {u' v' oy hx hy}, qOpt K (m := m) (r := k + 1) u' v' none oy hx hy = 0 := rfl
  have qnR : ∀ {u' v' ox hx hy}, qOpt K (m := m) (r := k + 1) u' v' ox none hx hy = 0 := by
    intro _ _ ox _ _; cases ox <;> rfl
  simp only [LinearMap.comp_apply, LinearMap.zero_apply,
    dHigh_qBasis hk1 (Nat.lt_of_succ_lt hkm), map_add,
    apply_dite (dHigh K (by omega) hkm), map_zero, map_smulK,
    dHigh_map_qOpt (by omega : 1 ≤ k + 1) hkm, Option.bind_some, smul_add]
  simp only [qbL_aa, qbL_bb, qbR_aa, qbR_bb]
  simp only [smul_zero, add_zero, zero_add]
  have hsm : ∀ (c : K) (P : Prop) [Decidable P] (g : P → QMod K m (k + 1)),
      c • (if h : P then g h else 0) = if h : P then c • g h else 0 :=
    fun _ _ _ _ => by split_ifs <;> simp
  have hk_s : sgn K (k + 1) = -sgn K k := sgn_succ K k
  have hv_s : sgn K (p.v.1 + 1) = -sgn K p.v.1 := sgn_succ K p.v.1
  by_cases hu0 : p.u.1 = 0
  · have h1 : p.u.1 < m - k := by omega
    have h2 : p.u.1 < m - (k + 1) := by omega
    have h3 : ¬ 0 < p.u.1 := by omega
    have iy : (⟨1 + p.u.1 + (k + 1 - 1) - (p.v.1 + 1), by omega⟩ : Fin m) =
      ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
    simp only [h1, h2, h3, ↓reduceDIte, smul_zero, add_zero]
    exact (congrArg₂ (· + ·) (congrArg (sgn K (k + 1) • ·)
      (qOpt_eq rfl rfl rfl (by rw [iy]))) rfl).trans
      (by rw [hk_s, neg_smul, neg_add_cancel])
  · by_cases hum : p.u.1 = m - k
    · have h1 : ¬ p.u.1 < m - k := by omega
      have h2 : 0 < p.u.1 := by omega
      have h3 : ¬ p.u.1 - 1 < m - (k + 1) := by omega
      have h4 : 0 < p.u.1 - 1 := by omega
      have ix : (⟨p.u.1 + p.v.1, by omega⟩ : Fin m) =
        ⟨p.u.1 - 1 + (p.v.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have iy : (⟨p.u.1 - 1 + (k + 1 - 1) - p.v.1, by omega⟩ : Fin m) =
        ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [h1, h2, h3, h4, ↓reduceDIte, smul_zero, zero_add, smul_smul]
      exact (congrArg₂ (· + ·) (congrArg ((sgn K p.v.1 * -sgn K p.v.1) • ·)
        (qOpt_eq rfl rfl (by rw [ix]) (by rw [iy]))) rfl).trans
        (by rw [← add_smul, show sgn K p.v.1 * -sgn K p.v.1 +
          -sgn K p.v.1 * sgn K (p.v.1 + 1) = 0 by rw [hv_s]; ring, zero_smul])
    · have h1 : p.u.1 < m - k := by have := p.u.2; omega
      have h2 : 0 < p.u.1 := by omega
      have h3 : p.u.1 - 1 < m - (k + 1) := by omega
      simp only [h1, h2, h3, ↓reduceDIte, hsm, smul_add, smul_smul]
      have cA : (if h : p.u.1 < m - (k + 1) then
          sgn K (k + 1) • qOpt K (r := k + 1) ⟨p.u.1, h⟩ ⟨p.v.1 + 1, by omega⟩
            (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩))
            (bmul (.b ⟨1 + p.u.1 + (k + 1 - 1) - (p.v.1 + 1), by omega⟩) p.y)
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) +
        (if h : p.u.1 < m - (k + 1) then
          sgn K k • qOpt K (r := k + 1) ⟨p.u.1, h⟩ ⟨p.v.1 + 1, by omega⟩
            (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩))
            (bmul (.b ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y)
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) = 0 := by
        split_ifs with h
        · have iy : (⟨1 + p.u.1 + (k + 1 - 1) - (p.v.1 + 1), by omega⟩ : Fin m) =
            ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact (congrArg₂ (· + ·) (congrArg (sgn K (k + 1) • ·)
            (qOpt_eq rfl rfl rfl (by rw [iy]))) rfl).trans
            (by rw [hk_s, neg_smul, neg_add_cancel])
        · simp
      have cF : (if h : 0 < p.u.1 - 1 then
          (sgn K p.v.1 * -sgn K p.v.1) •
            qOpt K (r := k + 1) ⟨p.u.1 - 1 - 1, by omega⟩ ⟨p.v.1 + 1, by omega⟩
              (bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩))
              (bmul (.a ⟨p.u.1 - 1 + (k + 1 - 1) - p.v.1, by omega⟩) p.y)
              (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
              (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) +
        (if h : 0 < p.u.1 - 1 then
          (-sgn K p.v.1 * sgn K (p.v.1 + 1)) •
            qOpt K (r := k + 1) ⟨p.u.1 - 1 - 1, by omega⟩ ⟨p.v.1 + 1, by omega⟩
              (bmul p.x (.b ⟨p.u.1 - 1 + (p.v.1 + 1), by omega⟩))
              (bmul (.a ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y)
              (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
              (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) else 0) = 0 := by
        split_ifs with h
        · have ix : (⟨p.u.1 + p.v.1, by omega⟩ : Fin m) =
            ⟨p.u.1 - 1 + (p.v.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          have iy : (⟨p.u.1 - 1 + (k + 1 - 1) - p.v.1, by omega⟩ : Fin m) =
            ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact (congrArg₂ (· + ·) (congrArg ((sgn K p.v.1 * -sgn K p.v.1) • ·)
            (qOpt_eq rfl rfl (by rw [ix]) (by rw [iy]))) rfl).trans
            (by rw [← add_smul, show sgn K p.v.1 * -sgn K p.v.1 +
              -sgn K p.v.1 * sgn K (p.v.1 + 1) = 0 by rw [hv_s]; ring, zero_smul])
        · simp
      have eB : qOpt K (r := k + 1) ⟨p.u.1 - 1, by omega⟩ ⟨p.v.1 + 1, by omega⟩
          ((bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩)).bind fun wx =>
            bmul wx (.b ⟨p.u.1 + (p.v.1 + 1), by omega⟩)) (some p.y)
          (fun _ g => by
            rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
            rw [(bmul_endpoints g2).2.1]; simp [bTgt]; omega)
          (fun _ g => by cases g; rw [p.hy]; dsimp; omega) =
        qOpt K (r := k + 1) ⟨p.u.1 - 1, by omega⟩ ⟨p.v.1 + 1, by omega⟩
          ((bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩)).bind fun wx =>
            bmul wx (.a ⟨1 + (p.u.1 - 1) + p.v.1, by omega⟩)) (some p.y)
          (fun _ g => by
            rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
            rw [(bmul_endpoints g2).2.1]; simp [bTgt]; omega)
          (fun _ g => by cases g; rw [p.hy]; dsimp; omega) := by
        refine qOpt_eq rfl rfl ?_ rfl
        have i1 : (⟨p.u.1 + (p.v.1 + 1), by omega⟩ : Fin m) = ⟨1 + p.u.1 + p.v.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have i2 : (⟨1 + (p.u.1 - 1) + p.v.1, by omega⟩ : Fin m) = ⟨p.u.1 + p.v.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [i1, i2]; exact (hba_eq_ab p.x _ _ (by dsimp; omega)).symm
      have eC : qOpt K (r := k + 1) ⟨p.u.1 - 1, by omega⟩ ⟨p.v.1 + 1 + 1, by omega⟩
          (bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩))
          (bmul (.a ⟨p.u.1 + (k + 1 - 1) - (p.v.1 + 1), by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) =
        qOpt K (r := k + 1) ⟨p.u.1 - 1, by omega⟩ ⟨p.v.1 + 1 + 1, by omega⟩
          (bmul p.x (.a ⟨1 + (p.u.1 - 1) + (p.v.1 + 1), by omega⟩))
          (bmul (.a ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) :=
        qOpt_eq rfl rfl (by congr 2; apply Fin.ext; dsimp; omega) (by congr 2; apply Fin.ext; dsimp; omega)
      have eD : qOpt K (r := k + 1) ⟨p.u.1 - 1, by omega⟩ ⟨p.v.1, by omega⟩
          (bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩))
          (bmul (.b ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) =
        qOpt K (r := k + 1) ⟨p.u.1 - 1, by omega⟩ ⟨p.v.1, by omega⟩
          (bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩))
          (bmul (.b ⟨1 + (p.u.1 - 1) + (k + 1 - 1) - p.v.1, by omega⟩) p.y)
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; omega) :=
        qOpt_eq rfl rfl rfl (by congr 2; apply Fin.ext; dsimp; omega)
      have eE : qOpt K (r := k + 1) ⟨p.u.1 - 1, by omega⟩ ⟨p.v.1 + 1, by omega⟩ (some p.x)
          ((bmul (.b ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y).bind fun wy =>
            bmul (.a ⟨p.u.1 + (k + 1 - 1) - p.v.1, by omega⟩) wy)
          (fun _ g => by cases g; rw [p.hx]; dsimp; omega)
          (fun _ g => by
            rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
            rw [(bmul_endpoints g2).1]; simp [bSrc]; omega) =
        qOpt K (r := k + 1) ⟨p.u.1 - 1, by omega⟩ ⟨p.v.1 + 1, by omega⟩ (some p.x)
          ((bmul (.a ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y).bind fun wy =>
            bmul (.b ⟨1 + (p.u.1 - 1) + (k + 1 - 1) - (p.v.1 + 1), by omega⟩) wy)
          (fun _ g => by cases g; rw [p.hx]; dsimp; omega)
          (fun _ g => by
            rcases Option.bind_eq_some_iff.mp g with ⟨_, _, g2⟩
            rw [(bmul_endpoints g2).1]; simp [bSrc]; omega) := by
        refine qOpt_eq rfl rfl rfl ?_
        have i1 : (⟨p.u.1 + (k + 1 - 1) - p.v.1, by omega⟩ : Fin m) =
            ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
        have i2 : (⟨1 + (p.u.1 - 1) + (k + 1 - 1) - (p.v.1 + 1), by omega⟩ : Fin m) =
            ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [i1, i2]; exact hba_eq_abR _ _ p.y (by dsimp; omega)
      have cB := (congrArg₂ (· + ·) (congrArg (sgn K (p.v.1 + 1) • ·) eB) rfl).trans
        (by rw [← add_smul, hv_s, neg_add_cancel, zero_smul])
      have cC := (congrArg₂ (· + ·) (congrArg ((-sgn K (p.v.1 + 1)) • ·) eC) rfl).trans
        (by rw [← add_smul, hv_s, neg_neg, add_neg_cancel, zero_smul])
      have cD := (congrArg₂ (· + ·) (congrArg ((sgn K k * sgn K p.v.1) • ·) eD)
        (rfl : (sgn K p.v.1 * sgn K (k + 1)) • _ = _)).trans
        (by rw [← add_smul, show sgn K k * sgn K p.v.1 + sgn K p.v.1 * sgn K (k + 1) = 0 by
          rw [hk_s]; ring, zero_smul])
      have cE := (congrArg₂ (· + ·) (congrArg ((sgn K k * -sgn K p.v.1) • ·) eE)
        (rfl : (-sgn K p.v.1 * sgn K (k + 1)) • _ = _)).trans
        (by rw [← add_smul, show sgn K k * -sgn K p.v.1 + -sgn K p.v.1 * sgn K (k + 1) = 0 by
          rw [hk_s]; ring, zero_smul])
      have hadd12 : ∀ a1 b1 c1 a2 d1 e1 b2 d2 f1 c2 e2 f2 : QMod K m (k + 1),
          a1 + a2 = 0 → b1 + b2 = 0 → c1 + c2 = 0 → d1 + d2 = 0 → e1 + e2 = 0 → f1 + f2 = 0 →
          ((a1 + (b1 + c1)) + (a2 + (d1 + e1))) + (((b2 + d2) + f1) + ((c2 + e2) + f2)) = 0 := by
        intro a1 b1 c1 a2 d1 e1 b2 d2 f1 c2 e2 f2 h1 h2 h3 h4 h5 h6
        rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2,
          eq_neg_of_add_eq_zero_left h3, eq_neg_of_add_eq_zero_left h4,
          eq_neg_of_add_eq_zero_left h5, eq_neg_of_add_eq_zero_left h6]; abel
      exact hadd12 _ _ _ _ _ _ _ _ _ _ _ _ cA cB cC cD cE cF

lemma dHigh_comp_iota {K : Type} [Field K] {m : ℕ} (hm : 1 < m)
    (z : RegularBimodule (BAlg K m)) :
    dHigh K le_rfl hm (iotaMap K m z) = 0 := by
  change dHigh K le_rfl hm (((regTo z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) • casimir K m) = 0
  rw [map_smul]
  suffices h : dHigh K le_rfl hm (casimir K m) = 0 by rw [h, smul_zero]
  unfold casimir
  simp only [map_sum, map_add, apply_dite (dHigh K le_rfl hm), map_zero, dHigh_qBasis, sgn,
    pow_one, one_smul, neg_smul]
  have qnL : ∀ {u' v' oy hx hy}, qOpt K (m := m) (r := 1) u' v' none oy hx hy = 0 := rfl
  have qnR : ∀ {u' v' ox hx hy}, qOpt K (m := m) (r := 1) u' v' ox none hx hy = 0 := by
    intro _ _ ox _ _; cases ox <;> rfl
  -- Compute each summand u: Telescoping `T(u) - T(u - 1)` with `T(m - 1) = 0`!
  let T : ℕ → QMod K m 1 := fun u =>
    if h : u < m - 1 then
      qBasis K ⟨⟨u, h⟩, ⟨1, by omega⟩, .a ⟨1 + u, by omega⟩, .c ⟨u, by omega⟩,
        by simp [bTgt]; try omega, by simp [bSrc]; try omega⟩ -
      qBasis K ⟨⟨u, h⟩, ⟨0, by omega⟩, .c ⟨u, by omega⟩, .b ⟨1 + u, by omega⟩,
        by simp [bTgt]; try omega, by simp [bSrc]; try omega⟩ +
      qBasis K ⟨⟨u, h⟩, ⟨1, by omega⟩, .c ⟨1 + u, by omega⟩, .a ⟨1 + u, by omega⟩,
        by simp [bTgt]; try omega, by simp [bSrc]; try omega⟩ -
      qBasis K ⟨⟨u, h⟩, ⟨0, by omega⟩, .b ⟨1 + u, by omega⟩, .c ⟨1 + u, by omega⟩,
        by simp [bTgt]; try omega, by simp [bSrc]; try omega⟩
    else 0
  have hterm : ∀ u : Fin m,
      ((if hu : u.1 < m - 1 then
          qOpt K ⟨u.1, hu⟩ ⟨1, by omega⟩ (bmul (.c u) (.a ⟨1 + u.1 + 0, by omega⟩))
            (some (.e u.succ))
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
            (fun _ g => by cases g; simp [bSrc]; try omega) -
          qOpt K ⟨u.1, hu⟩ ⟨0, by omega⟩ (some (.c u))
            (bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.e u.succ))
            (fun _ g => by cases g; simp [bTgt]; try omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)
        else 0) +
       (if hu0 : 0 < u.1 then
          qOpt K ⟨u.1 - 1, by omega⟩ ⟨0, by omega⟩ (bmul (.c u) (.b ⟨u.1 + 0, by omega⟩))
            (some (.e u.succ))
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
            (fun _ g => by cases g; simp [bSrc]; try omega) -
          qOpt K ⟨u.1 - 1, by omega⟩ ⟨1, by omega⟩ (some (.c u))
            (bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.e u.succ))
            (fun _ g => by cases g; simp [bTgt]; try omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)
        else 0)) +
      ((if hu : u.1 < m - 1 then
          qOpt K ⟨u.1, hu⟩ ⟨1, by omega⟩ (bmul (.e u.succ) (.a ⟨1 + u.1 + 0, by omega⟩))
            (some (.c u))
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
            (fun _ g => by cases g; simp [bSrc]; try omega) -
          qOpt K ⟨u.1, hu⟩ ⟨0, by omega⟩ (some (.e u.succ))
            (bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.c u))
            (fun _ g => by cases g; simp [bTgt]; try omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)
        else 0) +
       (if hu0 : 0 < u.1 then
          qOpt K ⟨u.1 - 1, by omega⟩ ⟨0, by omega⟩ (bmul (.e u.succ) (.b ⟨u.1 + 0, by omega⟩))
            (some (.c u))
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
            (fun _ g => by cases g; simp [bSrc]; try omega) -
          qOpt K ⟨u.1 - 1, by omega⟩ ⟨1, by omega⟩ (some (.e u.succ))
            (bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.c u))
            (fun _ g => by cases g; simp [bTgt]; try omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)
        else 0)) +
      ((if hu : u.1 < m - 1 then
          qOpt K ⟨u.1, hu⟩ ⟨1, by omega⟩ (bmul (.a u) (.a ⟨1 + u.1 + 0, by omega⟩))
            (some (.b u))
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
            (fun _ g => by cases g; simp [bSrc]; try omega) -
          qOpt K ⟨u.1, hu⟩ ⟨0, by omega⟩ (some (.a u))
            (bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.b u))
            (fun _ g => by cases g; simp [bTgt]; try omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)
        else 0) +
       (if hu0 : 0 < u.1 then
          qOpt K ⟨u.1 - 1, by omega⟩ ⟨0, by omega⟩ (bmul (.a u) (.b ⟨u.1 + 0, by omega⟩))
            (some (.b u))
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
            (fun _ g => by cases g; simp [bSrc]; try omega) -
          qOpt K ⟨u.1 - 1, by omega⟩ ⟨1, by omega⟩ (some (.a u))
            (bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.b u))
            (fun _ g => by cases g; simp [bTgt]; try omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)
        else 0)) +
      (if hu1 : u.1 + 1 < m then
        (if hu : u.1 < m - 1 then
          qOpt K ⟨u.1, hu⟩ ⟨1, by omega⟩
            (bmul (.b ⟨u.1 + 1, hu1⟩) (.a ⟨1 + u.1 + 0, by omega⟩))
            (some (.a ⟨u.1 + 1, hu1⟩))
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
            (fun _ g => by cases g; simp [bSrc]; try omega) -
          qOpt K ⟨u.1, hu⟩ ⟨0, by omega⟩ (some (.b ⟨u.1 + 1, hu1⟩))
            (bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.a ⟨u.1 + 1, hu1⟩))
            (fun _ g => by cases g; simp [bTgt]; try omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)
        else 0) +
        (if hu0 : 0 < u.1 then
          qOpt K ⟨u.1 - 1, by omega⟩ ⟨0, by omega⟩
            (bmul (.b ⟨u.1 + 1, hu1⟩) (.b ⟨u.1 + 0, by omega⟩))
            (some (.a ⟨u.1 + 1, hu1⟩))
            (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
            (fun _ g => by cases g; simp [bSrc]; try omega) -
          qOpt K ⟨u.1 - 1, by omega⟩ ⟨1, by omega⟩ (some (.b ⟨u.1 + 1, hu1⟩))
            (bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.a ⟨u.1 + 1, hu1⟩))
            (fun _ g => by cases g; simp [bTgt]; try omega)
            (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)
        else 0)
       else 0) = T u.1 - (if 0 < u.1 then T (u.1 - 1) else 0) := by
    intro u
    have hPos : (if hu : u.1 < m - 1 then
        (qOpt K ⟨u.1, hu⟩ ⟨1, by omega⟩ (bmul (.c u) (.a ⟨1 + u.1 + 0, by omega⟩))
          (some (.e u.succ))
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
          (fun _ g => by cases g; simp [bSrc]; try omega) -
         qOpt K ⟨u.1, hu⟩ ⟨0, by omega⟩ (some (.c u))
          (bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.e u.succ))
          (fun _ g => by cases g; simp [bTgt]; try omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)) +
        (qOpt K ⟨u.1, hu⟩ ⟨1, by omega⟩ (bmul (.e u.succ) (.a ⟨1 + u.1 + 0, by omega⟩))
          (some (.c u))
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
          (fun _ g => by cases g; simp [bSrc]; try omega) -
         qOpt K ⟨u.1, hu⟩ ⟨0, by omega⟩ (some (.e u.succ))
          (bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.c u))
          (fun _ g => by cases g; simp [bTgt]; try omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)) +
        (qOpt K ⟨u.1, hu⟩ ⟨1, by omega⟩ (bmul (.a u) (.a ⟨1 + u.1 + 0, by omega⟩))
          (some (.b u))
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
          (fun _ g => by cases g; simp [bSrc]; try omega) -
         qOpt K ⟨u.1, hu⟩ ⟨0, by omega⟩ (some (.a u))
          (bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.b u))
          (fun _ g => by cases g; simp [bTgt]; try omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)) +
        (qOpt K ⟨u.1, hu⟩ ⟨1, by omega⟩
          (bmul (.b ⟨u.1 + 1, by omega⟩) (.a ⟨1 + u.1 + 0, by omega⟩))
          (some (.a ⟨u.1 + 1, by omega⟩))
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
          (fun _ g => by cases g; simp [bSrc]; try omega) -
         qOpt K ⟨u.1, hu⟩ ⟨0, by omega⟩ (some (.b ⟨u.1 + 1, by omega⟩))
          (bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.a ⟨u.1 + 1, by omega⟩))
          (fun _ g => by cases g; simp [bTgt]; try omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega))
      else 0) = T u.1 := by
      dsimp only [T]
      split_ifs with hu
      · have hu1m : 1 + u.1 < m := by omega
        have b1 : bmul (.b ⟨1 + u.1 + 0 - 0, hu1m⟩) (.e u.succ) =
            some (.b ⟨1 + u.1, hu1m⟩) := by
          have he : bTgt (.b (⟨1 + u.1 + 0 - 0, hu1m⟩ : Fin m)) = u.succ :=
            Fin.ext (show 1 + u.1 + 0 - 0 = u.1 + 1 by omega)
          rw [bmul_e_right, if_pos he]; rfl
        have b2 : bmul (.e u.succ) (.a ⟨1 + u.1 + 0, hu1m⟩) =
            some (.a ⟨1 + u.1, hu1m⟩) := by
          have he : u.succ = bSrc (.a (⟨1 + u.1 + 0, hu1m⟩ : Fin m)) :=
            Fin.ext (show u.1 + 1 = 1 + u.1 + 0 by omega)
          rw [bmul_e_left, if_pos he]; rfl
        have b3 : bmul (.b ⟨u.1 + 1, by omega⟩) (.a ⟨1 + u.1 + 0, hu1m⟩) =
            some (.c ⟨u.1 + 1, by omega⟩) := by
          simp only [bmul]; exact if_pos (Fin.ext (show u.1 + 1 = 1 + u.1 + 0 by omega))
        have b4 : bmul (.b ⟨1 + u.1 + 0 - 0, hu1m⟩) (.a ⟨u.1 + 1, by omega⟩) =
            some (.c ⟨u.1 + 1, by omega⟩) := by
          have he : (⟨1 + u.1 + 0 - 0, hu1m⟩ : Fin m) = ⟨u.1 + 1, by omega⟩ :=
            Fin.ext (show 1 + u.1 + 0 - 0 = u.1 + 1 by omega)
          simp only [bmul]; rw [if_pos he]; exact congrArg some (congrArg Bas.c he)
        have z1 : bmul (.c u) (.a ⟨1 + u.1 + 0, by omega⟩) = none := rfl
        have z2 : bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.c u) = none := rfl
        have z3 : bmul (.a u) (.a ⟨1 + u.1 + 0, by omega⟩) = none := rfl
        have z4 : bmul (.b ⟨1 + u.1 + 0 - 0, by omega⟩) (.b u) = none := rfl
        rw [qOpt_none_left _ _ z1, qOpt_some _ _ rfl b1, qOpt_some _ _ b2 rfl,
          qOpt_none_right _ _ z2, qOpt_none_left _ _ z3, qOpt_none_right _ _ z4,
          qOpt_some _ _ b3 rfl, qOpt_some _ _ rfl b4]
        have f1 : (⟨u.1 + 1, by omega⟩ : Fin m) = ⟨1 + u.1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [f1]; abel
      · rfl
    have hNeg : (if hu0 : 0 < u.1 then
        (qOpt K ⟨u.1 - 1, by omega⟩ ⟨0, by omega⟩ (bmul (.c u) (.b ⟨u.1 + 0, by omega⟩))
          (some (.e u.succ))
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
          (fun _ g => by cases g; simp [bSrc]; try omega) -
         qOpt K ⟨u.1 - 1, by omega⟩ ⟨1, by omega⟩ (some (.c u))
          (bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.e u.succ))
          (fun _ g => by cases g; simp [bTgt]; try omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)) +
        (qOpt K ⟨u.1 - 1, by omega⟩ ⟨0, by omega⟩ (bmul (.e u.succ) (.b ⟨u.1 + 0, by omega⟩))
          (some (.c u))
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
          (fun _ g => by cases g; simp [bSrc]; try omega) -
         qOpt K ⟨u.1 - 1, by omega⟩ ⟨1, by omega⟩ (some (.e u.succ))
          (bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.c u))
          (fun _ g => by cases g; simp [bTgt]; try omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega)) +
        (qOpt K ⟨u.1 - 1, by omega⟩ ⟨0, by omega⟩ (bmul (.a u) (.b ⟨u.1 + 0, by omega⟩))
          (some (.b u))
          (fun _ g => by rw [(bmul_endpoints g).2.1]; simp [bTgt]; try omega)
          (fun _ g => by cases g; simp [bSrc]; try omega) -
         qOpt K ⟨u.1 - 1, by omega⟩ ⟨1, by omega⟩ (some (.a u))
          (bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.b u))
          (fun _ g => by cases g; simp [bTgt]; try omega)
          (fun _ g => by rw [(bmul_endpoints g).1]; simp [bSrc]; try omega))
      else 0) = -(if 0 < u.1 then T (u.1 - 1) else 0) := by
      split_ifs with hu0
      · dsimp only [T]; rw [dif_pos (by omega : u.1 - 1 < m - 1)]
        have b1 : bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.e u.succ) = some (.a u) := by
          rw [bmul_e_right, if_pos (Fin.ext (by dsimp [bTgt]))]; rfl
        have b2 : bmul (.e u.succ) (.b ⟨u.1 + 0, by omega⟩) = some (.b u) := by
          rw [bmul_e_left, if_pos (Fin.ext (by dsimp [bSrc]))]; rfl
        have b3 : bmul (.a u) (.b ⟨u.1 + 0, by omega⟩) = some (.c ⟨u.1 - 1, by omega⟩) := by
          simp only [bmul]; exact dif_pos ⟨Fin.ext rfl, hu0⟩
        have b4 : bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.b u) = some (.c ⟨u.1 - 1, by omega⟩) := by
          simp only [bmul]; exact dif_pos ⟨Fin.ext rfl, hu0⟩
        have z1 : bmul (.c u) (.b ⟨u.1 + 0, by omega⟩) = none := rfl
        have z2 : bmul (.a ⟨u.1 + 0 - 0, by omega⟩) (.c u) = none := rfl
        rw [qOpt_none_left _ _ z1, qOpt_some _ _ rfl b1, qOpt_some _ _ b2 rfl,
          qOpt_none_right _ _ z2, qOpt_some _ _ b3 rfl, qOpt_some _ _ rfl b4]
        have f1 : (⟨1 + (u.1 - 1), by omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
        simp only [f1]; abel
      · simp
    rw [← hPos, sub_eq_add_neg, ← hNeg]
    by_cases hu : u.1 < m - 1 <;> by_cases hu0 : 0 < u.1
    · have hu1 : u.1 + 1 < m := by omega
      simp only [hu, hu0, hu1, ↓reduceDIte, bmul, qOpt, sub_self, add_zero]; abel
    · have hu1 : u.1 + 1 < m := by omega
      simp only [hu, hu0, hu1, ↓reduceDIte, add_zero]
    · have hu1 : ¬ u.1 + 1 < m := by omega
      simp only [hu, hu0, hu1, ↓reduceDIte, zero_add, add_zero]
    · omega
  have hconv : (∑ u : Fin m, (T u.1 - if 0 < u.1 then T (u.1 - 1) else 0)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => T k - if 0 < k then T (k - 1) else 0) m]
    have htel : ∀ r : ℕ, (∑ k ∈ Finset.range (r + 1),
        (T k - if 0 < k then T (k - 1) else 0)) = T r := by
      intro r; induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; simp
    have htm := htel (m - 1)
    rw [show m - 1 + 1 = m by omega] at htm
    rw [htm]
    dsimp [T]; rw [dif_neg (by omega)]
  have hconv' : (∑ u : Fin m, (T u.1 + -(if 0 < u.1 then T (u.1 - 1) else 0))) = 0 := by
    simpa only [sub_eq_add_neg] using hconv
  refine (Finset.sum_congr rfl fun u _ => ?_).trans hconv'
  simpa only [Fin.val_zero, Nat.sub_self, pow_zero, sub_eq_add_neg, neg_smul, one_smul] using
    hterm u

lemma dMid_comp_iota_one {K : Type} [Field K] (z : RegularBimodule (BAlg K 1)) :
    dMid K le_rfl (iotaMap K 1 z) = 0 := by
  change dMid K le_rfl (((regTo z ⊗ₜ[K] (1 : (BAlg K 1)ᵐᵒᵖ)) : Env K 1) • casimir K 1) = 0
  rw [map_smul]
  suffices h : dMid K le_rfl (casimir K 1) = 0 by rw [h, smul_zero]
  unfold casimir
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.not_lt.mpr le_rfl, ↓reduceDIte, add_zero, map_add,
    dMid_qBasis le_rfl, sgn, mul_zero, zero_add, mul_one, pow_zero, pow_one, Nat.sub_zero]
  rw [qOpt_none_left _ _ (rfl : bmul (.c (0 : Fin 1)) (.c ⟨0, _⟩) = none),
    qOpt_some _ _ rfl (rfl : bmul (.c ⟨1 - 1, _⟩) (.e (Fin.succ 0)) = some (.c 0)),
    qOpt_some _ _ (rfl : bmul (.e (Fin.succ 0)) (.c ⟨0, _⟩) = some (.c 0)) rfl,
    qOpt_none_right _ _ (rfl : bmul (.c ⟨1 - 1, _⟩) (.c (0 : Fin 1)) = none),
    qOpt_none_left _ _ (rfl : bmul (.a (0 : Fin 1)) (.c ⟨0, _⟩) = none),
    qOpt_none_right _ _ (rfl : bmul (.c ⟨1 - 1, _⟩) (.b (0 : Fin 1)) = none)]
  simp only [smul_zero, zero_add, add_zero, neg_smul, one_smul, neg_add_cancel]

/-! ### Section 5: Characteristic-free triangular `±1` pivot rank bounds -/

def epsK (K : Type) [Field K] (m : ℕ) : (QIdx m 0 → K) →ₗ[K] (Bas m → K) where
  toFun f z := dualTo (epsMap K m f) (eb K z)
  map_add' f g := funext fun z => by
    change (epsMapK K m (f + g)) (eb K z) = (epsMapK K m f) (eb K z) + (epsMapK K m g) (eb K z)
    rw [map_add]; rfl
  map_smul' c f := funext fun z => by
    change (∑ p, (c * f p) * _) = c * ∑ p, f p * _
    simp [Finset.mul_sum, mul_assoc]

lemma rank_eps (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    4 * m + 1 ≤ Module.finrank K (LinearMap.range (epsK K m)) := by
  have heval : ∀ (p : QIdx m 0) (z : Bas m),
      epsK K m (Pi.single p 1) z =
        match (bmul p.y z).bind (fun w => bmul w p.x) with
        | some (.c _) => 1
        | _ => 0 := fun p z => by
    change (∑ q : QIdx m 0, (Pi.single p (1 : K) : QIdx m 0 → K) q *
      trC (eb K q.y * eb K z * eb K q.x)) = _
    rw [Finset.sum_eq_single p]
    · simp only [Pi.single_eq_same, one_mul, eb_mul]
      cases h1 : bmul p.y z with
      | none => simp only [oeb, zero_mul, Option.bind_none, map_zero]
      | some w =>
        simp only [oeb, eb_mul, Option.bind_some]
        cases h2 : bmul w p.x with
        | none => exact map_zero trC
        | some v => dsimp only [oeb]; rw [trC_eb]; cases v <;> rfl
    · intro q _ hq; simp [Pi.single_eq_of_ne hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  let srcOf : Bas m → QIdx m 0
    | .e i =>
      if hi : i.1 = 0 then
        ⟨⟨0, hm⟩, 0, .a ⟨0, hm⟩, .b ⟨0, hm⟩, by simp [bTgt], by simp [bSrc]⟩
      else
        ⟨⟨i.1 - 1, by omega⟩, 0, .c ⟨i.1 - 1, by omega⟩, .e ⟨i.1, by omega⟩,
          by simp [bTgt]; omega, by simp [bSrc]; omega⟩
    | .a i =>
      if hi : i.1 = 0 then
        ⟨⟨0, hm⟩, 0, .e ⟨1, by omega⟩, .b ⟨0, hm⟩, by simp [bTgt], by simp [bSrc]⟩
      else
        ⟨⟨i.1 - 1, by omega⟩, 0, .b i, .e ⟨i.1, by omega⟩,
          by simp [bTgt]; omega, by simp [bSrc]; omega⟩
    | .b i =>
      if hi : i.1 = 0 then
        ⟨⟨0, hm⟩, 0, .a ⟨0, hm⟩, .e ⟨1, by omega⟩, by simp [bTgt], by simp [bSrc]⟩
      else
        ⟨⟨i.1 - 1, by omega⟩, 0, .e ⟨i.1, by omega⟩, .a i,
          by simp [bTgt]; omega, by simp [bSrc]; omega⟩
    | .c i =>
      ⟨⟨i.1, i.2⟩, 0, .e i.succ, .e i.succ, by simp [bTgt]; omega, by simp [bSrc]; omega⟩
  have hInj : Function.Injective srcOf := by
    intro z₁ z₂ h
    have hx := congrArg QIdx.x h; have hy := congrArg QIdx.y h; have hu := congrArg QIdx.u h
    cases z₁ <;> cases z₂ <;> dsimp only [srcOf] at hx hy hu <;>
      try split_ifs at hx hy hu
    all_goals simp [Fin.ext_iff] at hx hy hu ⊢; try omega
  let P : Finset (QIdx m 0) := Finset.univ.image srcOf
  have hcard : P.card = 4 * m + 1 := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, card_bas]
  let τ : QIdx m 0 → Bas m := fun p =>
    if h : ∃ z, srcOf z = p then Classical.choose h else .e 0
  have hτ : ∀ z : Bas m, τ (srcOf z) = z := fun z => by
    have h : ∃ w, srcOf w = srcOf z := ⟨z, rfl⟩
    simp only [τ, dif_pos h]; exact hInj (Classical.choose_spec h)
  let ρ : QIdx m 0 → ℕ := fun p => match τ p with | .c _ => 1 | _ => 0
  rw [← hcard]
  refine finrank_range_ge_of_tri (epsK K m) P τ ρ ?_ ?_
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
    rw [hτ, heval]
    cases z with
    | e i =>
      dsimp only [srcOf]; split_ifs with hi
      · have h1 : bmul (Bas.b ⟨0, hm⟩) (Bas.e i) = some (Bas.b ⟨0, hm⟩) := by
          rw [bmul_e_right, if_pos (Fin.ext (show 0 = i.1 by omega))]
        have h2 : bmul (Bas.b ⟨0, hm⟩) (Bas.a ⟨0, hm⟩) = some (Bas.c ⟨0, hm⟩) := by simp [bmul]
        rw [h1, Option.bind_some, h2]; exact one_ne_zero
      · have hi2 := i.2
        have h1 : bmul (Bas.e ⟨i.1, hi2⟩) (Bas.e i) = some (Bas.e i) := by
          have he : (⟨i.1, hi2⟩ : Fin (m + 1)) = bSrc (Bas.e i) := Fin.ext rfl
          rw [bmul_e_left, if_pos he]
        have h2 : bmul (Bas.e i) (Bas.c ⟨i.1 - 1, by omega⟩) = some (Bas.c ⟨i.1 - 1, by omega⟩) := by
          rw [bmul_e_left, if_pos (Fin.ext (show i.1 = i.1 - 1 + 1 by omega))]
        dsimp only; rw [h1, Option.bind_some, h2]; exact one_ne_zero
    | a i =>
      dsimp only [srcOf]; split_ifs with hi
      · have h1 : bmul (Bas.b ⟨0, hm⟩) (Bas.a i) = some (Bas.c ⟨0, hm⟩) := by
          simp only [bmul]; exact if_pos (Fin.ext (show 0 = i.1 by omega))
        have h2 : bmul (Bas.c ⟨0, hm⟩) (Bas.e ⟨1, by omega⟩) = some (Bas.c ⟨0, hm⟩) := by
          rw [bmul_e_right, if_pos (Fin.ext (show 0 + 1 = 1 from rfl))]
        dsimp only; rw [h1, Option.bind_some, h2]; exact one_ne_zero
      · have hi2 := i.2
        have h1 : bmul (Bas.e ⟨i.1, by omega⟩) (Bas.a i) = some (Bas.a i) := by
          have he : (⟨i.1, by omega⟩ : Fin (m + 1)) = bSrc (Bas.a i) := Fin.ext rfl
          rw [bmul_e_left, if_pos he]
        have h2 : bmul (Bas.a i) (Bas.b i) = some (Bas.c ⟨i.1 - 1, by omega⟩) := by
          dsimp only [bmul]; exact dif_pos ⟨rfl, show 0 < i.1 by omega⟩
        dsimp only; rw [h1, Option.bind_some, h2]; exact one_ne_zero
    | b i =>
      dsimp only [srcOf]; split_ifs with hi
      · have h1 : bmul (Bas.e ⟨1, by omega⟩) (Bas.b i) = some (Bas.b i) := by
          rw [bmul_e_left, if_pos (Fin.ext (show 1 = i.1 + 1 by omega))]
        have h2 : bmul (Bas.b i) (Bas.a ⟨0, hm⟩) = some (Bas.c i) := by
          simp only [bmul]; exact if_pos (Fin.ext (show i.1 = 0 from hi))
        dsimp only; rw [h1, Option.bind_some, h2]; exact one_ne_zero
      · have hi2 := i.2
        have hi1 : i.1 - 1 < m := by omega
        have hi2' : i.1 < m + 1 := by omega
        have h1 : bmul (Bas.a i) (Bas.b i) = some (Bas.c ⟨i.1 - 1, hi1⟩) := by
          dsimp only [bmul]; exact dif_pos ⟨rfl, show 0 < i.1 by omega⟩
        have h2 : bmul (Bas.c ⟨i.1 - 1, hi1⟩) (Bas.e ⟨i.1, hi2'⟩) =
            some (Bas.c ⟨i.1 - 1, hi1⟩) := by
          have he : bTgt (Bas.c ⟨i.1 - 1, hi1⟩) = ⟨i.1, hi2'⟩ :=
            Fin.ext (show i.1 - 1 + 1 = i.1 by omega)
          rw [bmul_e_right, if_pos he]
        dsimp only; rw [h1, Option.bind_some, h2]; exact one_ne_zero
    | c i =>
      dsimp only [srcOf]
      have h1 : bmul (Bas.e i.succ) (Bas.c i) = some (Bas.c i) := by
        have he : i.succ = bSrc (Bas.c i) := rfl; rw [bmul_e_left, if_pos he]
      have h2 : bmul (Bas.c i) (Bas.e i.succ) = some (Bas.c i) := by
        have he : bTgt (Bas.c i) = i.succ := rfl; rw [bmul_e_right, if_pos he]
      rw [h1, Option.bind_some, h2]; exact one_ne_zero
  · intro s hs s' hs' hne hnz
    rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp hs' with ⟨z', _, rfl⟩
    have hzz : z ≠ z' := fun e => hne (congrArg srcOf e)
    rw [hτ, heval] at hnz
    dsimp only [ρ]; simp only [hτ]
    cases z' with
    | c w =>
      cases z with
      | e _ | a _ | b _ => exact Nat.zero_lt_one
      | c i =>
        exfalso; dsimp only [srcOf] at hnz
        rw [bmul_e_left] at hnz; split_ifs at hnz with g
        · exact hzz (congrArg Bas.c (Fin.succ_inj.mp g))
        · exact hnz rfl
    | e j =>
      exfalso; apply hnz
      cases z <;> dsimp only [srcOf] <;> (try split_ifs with hi)
      · rw [bmul_e_right]; split_ifs with g
        · exact absurd (congrArg Bas.e (Fin.ext (by
            have := congrArg Fin.val g; dsimp [bTgt] at this; omega))) hzz
        · rfl
      · rw [bmul_e_right]; split_ifs with g
        · exact absurd (congrArg Bas.e (Fin.ext (by
            have := congrArg Fin.val g; dsimp [bTgt] at this; omega))) hzz
        · rfl
      · rw [bmul_e_right]; split_ifs <;> simp only [Option.bind_some, Option.bind_none, bmul_e_right]
        split_ifs <;> rfl
      · rw [bmul_e_left]; split_ifs <;> simp only [Option.bind_some, Option.bind_none, bmul_e_left]
        split_ifs <;> rfl
      · rw [bmul_e_left]; split_ifs <;> simp only [Option.bind_some, Option.bind_none, bmul_e_left]
        split_ifs <;> rfl
      · rw [bmul_e_right]; split_ifs <;> simp only [Option.bind_some, Option.bind_none, bmul_e_right]
        split_ifs <;> rfl
      · rw [bmul_e_left]; split_ifs <;> simp only [Option.bind_some, Option.bind_none, bmul_e_right]
        split_ifs <;> rfl
    | a j =>
      exfalso; apply hnz
      cases z <;> dsimp only [srcOf] <;> (try split_ifs with hi)
      · simp only [bmul]; split_ifs <;> rfl
      · rw [bmul_e_left]; split_ifs <;> rfl
      · simp only [bmul]; split_ifs with g
        · exact absurd (congrArg Bas.a (Fin.ext (by
            have := congrArg Fin.val g; dsimp at this; omega))) hzz
        · rfl
      · rw [bmul_e_left]; split_ifs with g
        · exact absurd (congrArg Bas.a (Fin.ext (by
            have := congrArg Fin.val g; dsimp [bSrc] at this; omega))) hzz
        · rfl
      · rw [bmul_e_left]; split_ifs <;> rfl
      · rfl
      · rw [bmul_e_left]; split_ifs <;> simp only [Option.bind_some, Option.bind_none, bmul_e_right]
        split_ifs <;> rfl
    | b j =>
      exfalso; apply hnz
      cases z <;> dsimp only [srcOf] <;> (try split_ifs with hi)
      · rfl
      · rw [bmul_e_left]; split_ifs <;> rfl
      · rfl
      · rw [bmul_e_left]; split_ifs <;> rfl
      · rw [bmul_e_left]; split_ifs with g
        · exact absurd (congrArg Bas.b (Fin.ext (by
            have := congrArg Fin.val g; dsimp [bSrc] at this; omega))) hzz
        · rfl
      · simp only [bmul]; split_ifs with g
        · exact absurd (congrArg Bas.b g.1) hzz
        · rfl
      · rw [bmul_e_left]; split_ifs <;> simp only [Option.bind_some, Option.bind_none, bmul_e_right]
        split_ifs <;> rfl

lemma epsMap_surjective (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (epsMap K m) := by
  have hr := rank_eps K hm
  have htop : Module.finrank K (Bas m → K) = 4 * m + 1 := by
    rw [Module.finrank_pi, card_bas]
  have hre : LinearMap.range (epsK K m) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  intro φ
  obtain ⟨f, hf⟩ := Submodule.eq_top_iff'.mp hre (fun z => dualTo φ (eb K z))
  refine ⟨f, LinearMap.ext fun p => ?_⟩
  change dualTo (epsMap K m f) p = dualTo φ p
  conv_lhs => rw [balg_eq_sum p]
  conv_rhs => rw [balg_eq_sum p]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun z _ => by
    rw [map_smul, map_smul]; exact congrArg (p z • ·) (congrFun hf z)

def iotaK (K : Type) [Field K] (m : ℕ) : (Bas m → K) →ₗ[K] (QIdx m 0 → K) where
  toFun z := iotaMap K m z
  map_add' := (iotaMap K m).map_add
  map_smul' c z := by
    let z1 : Env K m := (z : BAlg K m) ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)
    let cz1 : Env K m := ((c • (z : BAlg K m)) : BAlg K m) ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)
    have hcz : cz1 = c • z1 := TensorProduct.smul_tmul' c (z : BAlg K m) (1 : (BAlg K m)ᵐᵒᵖ)
    change cz1 • casimir K m = c • (z1 • casimir K m)
    rw [hcz]
    exact congrFun (congrArg DFunLike.coe ((qEnvAct K m 0).toLinearMap.map_smul c z1)) _

lemma rank_iota (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    4 * m + 1 ≤ Module.finrank K (LinearMap.range (iotaK K m)) := by
  have stepL : ∀ (z : Bas m) (p : QIdx m 0),
      (((eb K z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) • qBasis K p) =
        qOpt K p.u p.v (bmul z p.x) (some p.y)
          (fun _ h => by rw [(bmul_endpoints h).2.1, p.hx])
          (fun _ h => by cases h; exact p.hy) := by
    intro z p
    have h1 : ((eb K z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) =
        ∑ i : Fin (m + 1), envGen K z (.e i) := by
      have he : (1 : (BAlg K m)ᵐᵒᵖ) = ∑ i : Fin (m + 1), op (eb K (.e i)) := by
        rw [← op_one, ← sum_eb_e]; exact map_sum opAddEquiv _ _
      rw [he, TensorProduct.tmul_sum]; rfl
    rw [h1, Finset.sum_smul, Finset.sum_eq_single (bTgt p.y)]
    · change envGen K z (.e (bTgt p.y)) • qBasis K p = _
      have qeq : ∀ (oy₁ oy₂ : Option (Bas m)) (hx hy₁ hy₂), oy₁ = oy₂ →
          qOpt K p.u p.v (bmul z p.x) oy₁ hx hy₁ = qOpt K p.u p.v (bmul z p.x) oy₂ hx hy₂ := by
        rintro _ oy₂ _ _ _ rfl; rfl
      exact (envGen_smul_qBasis (K := K) z (Bas.e (bTgt p.y)) p).trans
        (qeq _ _ _ _ _ (by rw [bmul_e_right, if_pos rfl]))
    · intro i _ hi; change envGen K z (.e i) • qBasis K p = 0
      have qz : ∀ (oy : Option (Bas m)) (hx hy), oy = none →
          qOpt K p.u p.v (bmul z p.x) oy hx hy = 0 := by
        rintro _ hx hy rfl; revert hx; cases bmul z p.x <;> exact fun _ => rfl
      exact (envGen_smul_qBasis (K := K) z (Bas.e i) p).trans
        (qz _ _ _ (by rw [bmul_e_right, if_neg (Ne.symm hi)]))
    · intro h; exact absurd (Finset.mem_univ _) h
  let τ : Bas m → QIdx m 0
    | .e i =>
      if hi : i.1 = 0 then
        ⟨⟨0, hm⟩, 0, .a ⟨0, hm⟩, .b ⟨0, hm⟩, by simp [bTgt], by simp [bSrc]⟩
      else
        ⟨⟨i.1 - 1, by omega⟩, 0, .c ⟨i.1 - 1, by omega⟩, .e ⟨i.1, by omega⟩,
          by simp [bTgt]; omega, by simp [bSrc]; omega⟩
    | .a i =>
      ⟨⟨i.1, i.2⟩, 0, .a i, .c i, by simp [bTgt]; omega, by simp [bSrc]; omega⟩
    | .b i =>
      ⟨⟨i.1, i.2⟩, 0, .c i, .b i, by simp [bTgt]; omega, by simp [bSrc]; omega⟩
    | .c i =>
      ⟨⟨i.1, i.2⟩, 0, .c i, .c i, by simp [bTgt]; omega, by simp [bSrc]; omega⟩
  have heval : ∀ (z z' : Bas m),
      iotaK K m (Pi.single z 1) (τ z') = if z = z' then 1 else 0 := by
    intro z z'
    have heb : iotaK K m (Pi.single z 1) = iotaMap K m (eb K z) :=
      congrArg (iotaMap K m) (funext fun w => by simp [eb, Pi.single_apply])
    rw [heb]
    change (((eb K z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) • casimir K m) (τ z') = _
    unfold casimir
    let u0 : Fin m := ⟨(τ z').u.1, (τ z').u.2⟩
    rw [Finset.smul_sum, Finset.sum_apply, Finset.sum_eq_single u0]
    all_goals simp only [smul_add,
      apply_dite (fun x : QMod K m 0 => (((eb K z ⊗ₜ[K] (1 : (BAlg K m)ᵐᵒᵖ)) : Env K m) • x)),
      smul_zero, stepL, Pi.add_apply]
    · have qapp : ∀ (u : Fin (m - 0)) (ox : Option (Bas m)) (y : Bas m) (hx hy) (t : QIdx m 0),
          qOpt K u 0 ox (some y) hx hy t =
            if t.u = u ∧ ox = some t.x ∧ y = t.y then 1 else 0 := by
        intro u ox y hx hy t
        cases ox with
        | none => simp [qOpt]
        | some wx =>
          simp only [qOpt, qBasis, Pi.single_apply, Option.some.injEq]
          split_ifs with h1 h2 h3
          · rfl
          · subst h1; exact absurd ⟨rfl, rfl, rfl⟩ h2
          · rcases h3 with ⟨hu, hx', hy'⟩
            exact absurd (qidx_ext hu.symm (Fin.ext (by have := t.v.2; omega)) hx' hy').symm h1
          · rfl
      have dite_app : ∀ (P : Prop) [Decidable P] (f : P → QMod K m 0) (t : QIdx m 0),
          (if h : P then f h else 0) t = if h : P then f h t else 0 := by
        intro P _ f t; split_ifs <;> rfl
      have hu0 : ∀ h, ((τ z').u = ⟨u0.1, h⟩) = True :=
        fun _ => propext ⟨fun _ => trivial, fun _ => Fin.ext rfl⟩
      simp only [dite_app, qapp, hu0, true_and]
      have hz4 : (if hu : u0.1 + 1 < m then
          if bmul z (.b ⟨u0.1 + 1, hu⟩) = some (τ z').x ∧
              Bas.a ⟨u0.1 + 1, hu⟩ = (τ z').y then (1 : K) else 0 else 0) = 0 := by
        split_ifs with hu g
        · exfalso; have g2 := g.2
          cases z' <;> dsimp only [τ] at g2 <;> (try split_ifs at g2) <;> cases g2
        · rfl
        · rfl
      rw [hz4, add_zero]
      have eq_iff : ∀ (P : Prop) [Decidable P] (Q : Prop) [Decidable Q],
          (P ↔ Q) → (if P then (1 : K) else 0) = (if Q then 1 else 0) :=
        fun P _ Q _ h => by by_cases hp : P <;> [rw [if_pos hp, if_pos (h.mp hp)];
          rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]]
      cases z' with
      | e j =>
        by_cases hj : j.1 = 0
        · have ht : τ (.e j) = ⟨⟨0, hm⟩, 0, .a ⟨0, hm⟩, .b ⟨0, hm⟩,
              by simp [bTgt], by simp [bSrc]⟩ := dif_pos hj
          have hu0v : u0 = ⟨0, hm⟩ := Fin.ext (by change (τ (.e j)).u.1 = 0; rw [ht])
          simp only [ht, hu0v, reduceCtorEq, and_false, and_true, ↓reduceIte, zero_add]
          exact eq_iff _ _ ⟨(fun h => by
            cases z <;> (try cases h)
            · rw [bmul_e_left] at h; split_ifs at h with he
              exact congrArg Bas.e (Fin.ext (by have := congrArg Fin.val he; dsimp [bSrc] at this; omega))
            · dsimp only [bmul] at h; split_ifs at h; cases h),
            (fun h => by
              subst h; rw [bmul_e_left, if_pos (Fin.ext (by dsimp [bSrc]; omega))])⟩
        · have ht : τ (.e j) = ⟨⟨j.1 - 1, by omega⟩, 0, .c ⟨j.1 - 1, by omega⟩, .e j,
              by simp [bTgt]; omega, by simp [bSrc]; omega⟩ := dif_neg hj
          have hu0v : u0 = ⟨j.1 - 1, by omega⟩ := Fin.ext (by change (τ (.e j)).u.1 = _; rw [ht])
          have hsu : (⟨j.1 - 1, by omega⟩ : Fin m).succ = j := Fin.ext (by dsimp; omega)
          simp only [ht, hu0v, hsu, reduceCtorEq, and_false, and_true, ↓reduceIte, add_zero]
          exact eq_iff _ _ ⟨fun h => by
            cases z <;> (try cases h)
            rw [bmul_e_left] at h; split_ifs at h with he
            exact congrArg Bas.e (Fin.ext (by have := congrArg Fin.val he; dsimp [bSrc] at this; omega)),
            fun h => by
              subst h; rw [bmul_e_left, if_pos (Fin.ext (by dsimp [bSrc]; omega))]⟩
      | a j =>
        have hu0v : u0 = j := Fin.ext rfl
        dsimp only [τ]
        simp only [hu0v, reduceCtorEq, and_false, and_true, ↓reduceIte, zero_add, add_zero,
          bmul_e_right]
        exact eq_iff _ _ ⟨fun h => by split_ifs at h; exact Option.some.inj h,
          fun h => by subst h; exact if_pos rfl⟩
      | b j =>
        have hu0v : u0 = j := Fin.ext rfl
        dsimp only [τ]
        simp only [hu0v, reduceCtorEq, and_false, and_true, ↓reduceIte, zero_add]
        exact eq_iff _ _ ⟨fun h => by
          cases z <;> (try cases h)
          · rw [bmul_e_left] at h; split_ifs at h; cases h
          · dsimp only [bmul] at h; split_ifs at h with he; exact congrArg Bas.b he,
          fun h => by subst h; dsimp only [bmul]; exact if_pos rfl⟩
      | c j =>
        have hu0v : u0 = j := Fin.ext rfl
        dsimp only [τ]
        simp only [hu0v, reduceCtorEq, and_false, and_true, ↓reduceIte, zero_add, add_zero,
          bmul_e_right]
        exact eq_iff _ _ ⟨fun h => by split_ifs at h; exact Option.some.inj h,
          fun h => by subst h; exact if_pos rfl⟩
    · intro u _ hu
      have qz : ∀ (ox : Option (Bas m)) (y : Bas m) (h0 hx hy),
          qOpt K ⟨u.1, h0⟩ 0 ox (some y) hx hy (τ z') = 0 := by
        intro ox y h0 hx hy; cases ox <;> simp only [qOpt, Pi.zero_apply, qBasis, Pi.single_apply]
        rw [if_neg]; intro e; exact hu (Fin.ext (congrArg (fun p => p.u.1) e.symm))
      simp only [qz, zero_add]; by_cases h1 : u.1 + 1 < m
      · rw [dif_pos h1]; exact qz _ _ _ _ _
      · rw [dif_neg h1]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have := finrank_range_ge_of_tri (iotaK K m) Finset.univ τ (fun _ => 0)
    (fun s _ => by rw [heval s s, if_pos rfl]; exact one_ne_zero)
    (fun s _ s' _ hne hnz => by rw [heval s s', if_neg hne] at hnz; exact absurd rfl hnz)
  rwa [Finset.card_univ, card_bas] at this

lemma iotaMap_injective (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (iotaMap K m) := by
  have hr := rank_iota K hm
  have hrr := LinearMap.finrank_range_add_finrank_ker (iotaK K m)
  rw [Module.finrank_pi, card_bas] at hrr
  have hk0 : LinearMap.ker (iotaK K m) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  exact LinearMap.ker_eq_bot.mp (by ext z; exact SetLike.ext_iff.mp hk0 z)

def toKMap (K : Type) [Field K] {m r₁ r₂ : ℕ} (F : QMod K m r₁ →ₗ[Env K m] QMod K m r₂) :
    (QIdx m r₁ → K) →ₗ[K] (QIdx m r₂ → K) where
  toFun := F
  map_add' := F.map_add
  map_smul' := map_smulK F

lemma qOpt_apply {K : Type} [Field K] {m r : ℕ} (u : Fin (m - r)) (v : Fin (r + 1))
    (ox oy : Option (Bas m))
    (hx : ∀ wx, ox = some wx → (bTgt wx).1 = 1 + u.1 + v.1)
    (hy : ∀ wy, oy = some wy → (bSrc wy).1 = 1 + u.1 + r - v.1) (t : QIdx m r) :
    qOpt K u v ox oy hx hy t =
      if u = t.u ∧ v = t.v ∧ ox = some t.x ∧ oy = some t.y then 1 else 0 := by
  cases ox with
  | none => simp [qOpt]
  | some wx =>
    cases oy with
    | none => simp [qOpt]
    | some wy =>
      simp only [qOpt, qBasis, Pi.single_apply, Option.some.injEq]
      by_cases h1 : t = ⟨u, v, wx, wy, hx wx rfl, hy wy rfl⟩
      · subst h1; simp
      · rw [if_neg h1, if_neg]
        rintro ⟨g1, g2, g3, g4⟩; exact h1 (qidx_ext g1 g2 g3 g4).symm

lemma dite_qMod_apply {K : Type} [Field K] {m r : ℕ} (P : Prop) [Decidable P]
    (f : P → QMod K m r) (t : QIdx m r) :
    (if h : P then f h else 0) t = if h : P then f h t else 0 := by
  split_ifs <;> rfl

/-- Rank of the middle differential `dMid`: `4m ≤ finrank K (range dMid)` (diagonal `±1` block). -/
lemma rank_dMid (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    4 * m ≤ Module.finrank K (LinearMap.range (toKMap K (dMid K hm))) := by
  let u0 : Fin (m - (m - 1)) := ⟨0, by omega⟩
  let srcM : Fin m × Fin 4 → QIdx m (m - 1) := fun ⟨v, tag⟩ =>
    let vf : Fin (m - 1 + 1) := ⟨v.1, by omega⟩
    match tag.1 with
    | 0 => ⟨u0, vf, .e ⟨1 + v.1, by omega⟩, .e ⟨m - v.1, by omega⟩,
        by simp [bTgt, u0, vf], by simp [bSrc, u0, vf]; omega⟩
    | 1 => ⟨u0, vf, .e ⟨1 + v.1, by omega⟩, .c ⟨m - 1 - v.1, by omega⟩,
        by simp [bTgt, u0, vf], by simp [bSrc, u0, vf]; omega⟩
    | 2 => ⟨u0, vf, .a v, .e ⟨m - v.1, by omega⟩,
        by simp [bTgt, u0, vf]; omega, by simp [bSrc, u0, vf]; omega⟩
    | _ =>
      if h : v.1 + 1 < m then
        ⟨u0, vf, .b ⟨1 + v.1, by omega⟩, .e ⟨m - v.1, by omega⟩,
          by simp [bTgt, u0, vf], by simp [bSrc, u0, vf]; omega⟩
      else
        ⟨u0, vf, .e ⟨m, by omega⟩, .b ⟨0, hm⟩,
          by simp [bTgt, u0, vf]; omega, by simp [bSrc, u0, vf]; omega⟩
  let tgtM : Fin m × Fin 4 → QIdx m (m - 1) := fun ⟨v, tag⟩ =>
    let vf : Fin (m - 1 + 1) := ⟨v.1, by omega⟩
    match tag.1 with
    | 0 => ⟨u0, vf, .c v, .e ⟨m - v.1, by omega⟩,
        by simp [bTgt, u0, vf]; omega, by simp [bSrc, u0, vf]; omega⟩
    | 1 => ⟨u0, vf, .c v, .c ⟨m - 1 - v.1, by omega⟩,
        by simp [bTgt, u0, vf]; omega, by simp [bSrc, u0, vf]; omega⟩
    | 2 => ⟨u0, vf, .a v, .c ⟨m - 1 - v.1, by omega⟩,
        by simp [bTgt, u0, vf]; omega, by simp [bSrc, u0, vf]; omega⟩
    | _ =>
      if h : v.1 + 1 < m then
        ⟨u0, vf, .b ⟨1 + v.1, by omega⟩, .c ⟨m - 1 - v.1, by omega⟩,
          by simp [bTgt, u0, vf], by simp [bSrc, u0, vf]; omega⟩
      else
        ⟨u0, vf, .c v, .b ⟨0, hm⟩,
          by simp [bTgt, u0, vf]; omega, by simp [bSrc, u0, vf]; omega⟩
  have hInj : Function.Injective srcM := by
    rintro ⟨v₁, t₁⟩ ⟨v₂, t₂⟩ h
    have hv : v₁ = v₂ := Fin.ext (by
      have hv0 := congrArg (fun q : QIdx m (m - 1) => q.v.1) h
      have ht1 : t₁.1 = 0 ∨ t₁.1 = 1 ∨ t₁.1 = 2 ∨ t₁.1 = 3 := by omega
      have ht2 : t₂.1 = 0 ∨ t₂.1 = 1 ∨ t₂.1 = 2 ∨ t₂.1 = 3 := by omega
      rcases ht1 with g1 | g1 | g1 | g1 <;> rcases ht2 with g2 | g2 | g2 | g2 <;>
        dsimp only [srcM] at hv0 <;> simp only [g1, g2] at hv0 <;>
        (try split_ifs at hv0) <;> exact hv0)
    subst hv
    have hx := congrArg QIdx.x h; have hy := congrArg QIdx.y h
    have ht1 : t₁.1 = 0 ∨ t₁.1 = 1 ∨ t₁.1 = 2 ∨ t₁.1 = 3 := by omega
    have ht2 : t₂.1 = 0 ∨ t₂.1 = 1 ∨ t₂.1 = 2 ∨ t₂.1 = 3 := by omega
    rcases ht1 with h1 | h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 | h2
    all_goals try exact Prod.ext rfl (Fin.ext (h1.trans h2.symm))
    all_goals dsimp only [srcM] at hx hy; simp only [h1, h2] at hx hy
    all_goals (try split_ifs at hx hy); (try cases hx); (try cases hy)
  let P : Finset (QIdx m (m - 1)) := Finset.univ.image srcM
  let τ : QIdx m (m - 1) → QIdx m (m - 1) := fun s =>
    if h : ∃ i, srcM i = s then tgtM (Classical.choose h) else s
  have hτ : ∀ i, τ (srcM i) = tgtM i := fun i => by
    have h : ∃ j, srcM j = srcM i := ⟨i, rfl⟩
    simp only [τ, dif_pos h]; exact congrArg tgtM (hInj (Classical.choose_spec h))
  have hcard : P.card = 4 * m := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]; ring
  rw [← hcard]
  refine finrank_range_ge_of_tri (toKMap K (dMid K hm)) P τ (fun _ => 0) ?_ ?_
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨v, t⟩, _, rfl⟩
    rw [hτ (v, t)]; change dMid K hm (qBasis K (srcM (v, t))) (tgtM (v, t)) ≠ 0
    rw [dMid_qBasis]
    simp only [Pi.add_apply, Pi.smul_apply, dite_qMod_apply, qOpt_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    have ht : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
    have hne1 := sgn_ne_zero K (m * v.1)
    have hne2 := sgn_ne_zero K (m * (v.1 + 1))
    have hv2 := v.2
    have z34 : ∀ (s0 t0 : QIdx m (m - 1)), s0.v = t0.v →
        (if h0 : 0 < s0.v.1 then
          if (⟨0, by omega⟩ : Fin (m - (m - 1))) = t0.u ∧
              (⟨s0.v.1 - 1, by have := s0.v.2; omega⟩ : Fin (m - 1 + 1)) = t0.v ∧
              bmul s0.x (.b ⟨s0.v.1, by have := s0.v.2; omega⟩) = some t0.x ∧
              bmul (.b ⟨m - s0.v.1, by have := s0.v.2; omega⟩) s0.y = some t0.y
            then sgn K (m * s0.v.1) else 0 else 0) = 0 ∧
        (if h1 : s0.v.1 + 1 < m then
          if (⟨0, by omega⟩ : Fin (m - (m - 1))) = t0.u ∧
              (⟨s0.v.1 + 1, by omega⟩ : Fin (m - 1 + 1)) = t0.v ∧
              bmul s0.x (.a ⟨1 + s0.v.1, by omega⟩) = some t0.x ∧
              bmul (.a ⟨m - 1 - s0.v.1, by omega⟩) s0.y = some t0.y
            then sgn K (m * (s0.v.1 + 1)) else 0 else 0) = 0 := by
      intro s0 t0 heq; constructor
      · by_cases h0 : 0 < s0.v.1
        · rw [dif_pos h0]; exact if_neg fun g => by
            have := congrArg Fin.val (g.2.1.trans heq.symm); dsimp at this; omega
        · exact dif_neg h0
      · by_cases h1 : s0.v.1 + 1 < m
        · rw [dif_pos h1]; exact if_neg fun g => by
            have := congrArg Fin.val (g.2.1.trans heq.symm); dsimp at this; omega
        · exact dif_neg h1
    have hveq0 : (srcM (v, t)).v = (tgtM (v, t)).v := by
      rcases ht with h | h | h | h <;> dsimp only [srcM, tgtM] <;> simp only [h] ;
        (try split_ifs) <;> rfl
    rw [(z34 _ _ hveq0).1, (z34 _ _ hveq0).2, add_zero, add_zero]
    have hcv : m - 1 - v.1 < m := by omega
    have hmv : m - v.1 < m + 1 := by omega
    have hbc1 : bmul (Bas.e v.succ) (Bas.c ⟨m - 1 - v.1, hcv⟩) = some (Bas.c v) → True :=
      fun _ => trivial
    clear hbc1
    have hL : ∀ h1 hv', bmul (Bas.e ⟨1 + v.1, h1⟩) (Bas.c ⟨v.1, hv'⟩) = some (Bas.c v) :=
      fun h1 hv' => by
        have he : (⟨1 + v.1, h1⟩ : Fin (m + 1)) = bSrc (Bas.c ⟨v.1, hv'⟩) :=
          Fin.ext (show 1 + v.1 = v.1 + 1 by omega)
        rw [bmul_e_left, if_pos he]
    have hR : ∀ hc', bmul (Bas.c ⟨m - 1 - v.1, hc'⟩) (Bas.e ⟨m - v.1, hmv⟩) =
        some (Bas.c ⟨m - 1 - v.1, hcv⟩) := fun hc' => by
      have he : bTgt (Bas.c ⟨m - 1 - v.1, hc'⟩) = ⟨m - v.1, hmv⟩ :=
        Fin.ext (show m - 1 - v.1 + 1 = m - v.1 by omega)
      rw [bmul_e_right, if_pos he]
    have hmul_zero : ∀ {x y : K}, x ≠ 0 → y = 0 → x + y ≠ 0 := fun hx hy => by rwa [hy, add_zero]
    have hzero_mul : ∀ {x y : K}, x = 0 → y ≠ 0 → x + y ≠ 0 := fun hx hy => by rwa [hx, zero_add]
    rcases ht with h | h | h | h
    · dsimp only [srcM, tgtM]; simp only [h]
      exact hmul_zero (by rw [if_pos ⟨rfl, trivial, hL _ _, trivial⟩]; exact hne1)
        (if_neg fun ⟨_, _, _, g4⟩ => by rw [hR _] at g4; cases g4)
    · dsimp only [srcM, tgtM]; simp only [h]
      exact hmul_zero (by rw [if_pos ⟨rfl, trivial, hL _ _, trivial⟩]; exact hne1)
        (if_neg fun ⟨_, _, _, g4⟩ => by cases g4)
    · dsimp only [srcM, tgtM]; simp only [h]
      exact hzero_mul (if_neg fun ⟨_, _, g3, _⟩ => by cases g3)
        (by rw [if_pos ⟨rfl, trivial, trivial, hR _⟩]; exact hne2)
    · dsimp only [srcM, tgtM]; simp only [h]
      split_ifs with hvm
      · exact hzero_mul (if_neg fun ⟨_, _, g3, _⟩ => by cases g3)
          (by rw [if_pos ⟨rfl, rfl, rfl, hR _⟩]; exact hne2)
      · have hL2 : ∀ hv', bmul (Bas.e ⟨m, by omega⟩) (Bas.c ⟨v.1, hv'⟩) = some (Bas.c v) :=
          fun hv' => by
            have he : (⟨m, by omega⟩ : Fin (m + 1)) = bSrc (Bas.c ⟨v.1, hv'⟩) :=
              Fin.ext (show m = v.1 + 1 by omega)
            rw [bmul_e_left, if_pos he]
        exact hmul_zero (by rw [if_pos ⟨rfl, rfl, hL2 _, rfl⟩]; exact hne1)
          (if_neg fun ⟨_, _, _, g4⟩ => by cases g4)
  · intro s hs s' hs' hne hnz
    exfalso
    rcases Finset.mem_image.mp hs with ⟨⟨v, t⟩, _, rfl⟩
    rcases Finset.mem_image.mp hs' with ⟨⟨v', t'⟩, _, rfl⟩
    have hij : (v, t) ≠ (v', t') := fun e => hne (congrArg srcM e)
    rw [hτ (v', t')] at hnz; change dMid K hm (qBasis K (srcM (v, t))) (tgtM (v', t')) ≠ 0 at hnz
    rw [dMid_qBasis] at hnz
    simp only [Pi.add_apply, Pi.smul_apply, dite_qMod_apply, qOpt_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at hnz
    have ht : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
    have ht' : t'.1 = 0 ∨ t'.1 = 1 ∨ t'.1 = 2 ∨ t'.1 = 3 := by omega
    have nepair : ¬ (v = v' ∧ t.1 = t'.1) := fun ⟨e1, e2⟩ => hij (Prod.ext e1 (Fin.ext e2))
    set s0 := srcM (v, t); set t0 := tgtM (v', t')
    have hsv : s0.v.1 = v.1 := by
      rcases ht with h | h | h | h <;> dsimp only [s0, srcM] <;> simp only [h] ;
        (try split_ifs) <;> rfl
    have htv : t0.v.1 = v'.1 := by
      rcases ht' with h | h | h | h <;> dsimp only [t0, tgtM] <;> simp only [h] ;
        (try split_ifs) <;> rfl
    have hkill3 : (if h0 : 0 < s0.v.1 then
        if (⟨0, by omega⟩ : Fin (m - (m - 1))) = t0.u ∧
            (⟨s0.v.1 - 1, by have := s0.v.2; omega⟩ : Fin (m - 1 + 1)) = t0.v ∧
            bmul s0.x (.b ⟨s0.v.1, by have := s0.v.2; omega⟩) = some t0.x ∧
            bmul (.b ⟨m - s0.v.1, by have := s0.v.2; omega⟩) s0.y = some t0.y
          then sgn K (m * s0.v.1) else 0 else 0) = 0 := by
      by_cases h0 : 0 < s0.v.1
      · rw [dif_pos h0]; refine if_neg fun ⟨_, g2, _, g4⟩ => ?_
        have hvv : v.1 - 1 = v'.1 := by
          have := congrArg Fin.val g2; dsimp at this; omega
        have hbe : ∀ {j : Fin m} {y w : Bas m},
            (match y with | .e _ | .b _ | .c _ => True | .a _ => False) →
            bmul (Bas.b j) y = some w → w = Bas.b j := by
          intro j y w hy hg; cases y <;> (try cases hy) <;> (try cases hg)
          rw [bmul_e_right] at hg; split_ifs at hg; exact (Option.some.inj hg).symm
        have hby : ∃ j, t0.y = Bas.b j := ⟨_, hbe (by
          rcases ht with h | h | h | h <;> dsimp only [s0, srcM] <;> simp only [h] ;
            (try split_ifs) <;> trivial) g4⟩
        rcases hby with ⟨j, hj⟩
        rcases ht' with h | h | h | h <;> dsimp only [t0, tgtM] at hj <;> simp only [h] at hj
        all_goals (try split_ifs at hj with hvm); (try cases hj)
        have := v.2; have := v'.2; omega
      · exact dif_neg h0
    have hkill4 : (if h1 : s0.v.1 + 1 < m then
        if (⟨0, by omega⟩ : Fin (m - (m - 1))) = t0.u ∧
            (⟨s0.v.1 + 1, by omega⟩ : Fin (m - 1 + 1)) = t0.v ∧
            bmul s0.x (.a ⟨1 + s0.v.1, by omega⟩) = some t0.x ∧
            bmul (.a ⟨m - 1 - s0.v.1, by omega⟩) s0.y = some t0.y
          then sgn K (m * (s0.v.1 + 1)) else 0 else 0) = 0 := by
      by_cases h1 : s0.v.1 + 1 < m
      · rw [dif_pos h1]; refine if_neg fun ⟨_, _, _, g4⟩ => ?_
        have hae : ∀ {j : Fin m} {y w : Bas m},
            (match y with | .e _ | .c _ => True | _ => False) →
            bmul (Bas.a j) y = some w → w = Bas.a j := by
          intro j y w hy hg; cases y <;> (try cases hy) <;> (try cases hg)
          rw [bmul_e_right] at hg; split_ifs at hg; exact (Option.some.inj hg).symm
        have hyok : match s0.y with | .e _ | .c _ => True | _ => False := by
          rcases ht with h | h | h | h <;> dsimp only [s0, srcM] <;> simp only [h] ;
            (try split_ifs with hvm) <;> first | trivial | omega
        have hj := hae hyok g4
        rcases ht' with h | h | h | h <;> dsimp only [t0, tgtM] at hj <;> simp only [h] at hj
        all_goals (try split_ifs at hj); (try cases hj)
      · exact dif_neg h1
    rw [hkill3, hkill4, add_zero, add_zero] at hnz
    apply hnz
    by_cases hvv : v = v'
    · subst hvv
      have htn : t.1 ≠ t'.1 := fun e => nepair ⟨rfl, e⟩
      refine (congrArg₂ (· + ·) (if_neg fun ⟨_, _, g3, g4⟩ => ?_)
        (if_neg fun ⟨_, _, g3, g4⟩ => ?_)).trans (add_zero 0)
      · have gy : s0.y = t0.y := Option.some.inj g4
        have hxc : ∃ j, t0.x = Bas.c j := by
          cases hx0 : s0.x <;> rw [hx0] at g3 <;> (try cases g3)
          rw [bmul_e_left] at g3; split_ifs at g3; exact ⟨_, (Option.some.inj g3).symm⟩
        rcases hxc with ⟨j, hj⟩
        rcases ht with h1 | h1 | h1 | h1 <;> rcases ht' with h2 | h2 | h2 | h2 <;>
          (try exact htn (h1.trans h2.symm)) <;>
          dsimp only [s0, t0, srcM, tgtM] at g3 gy hj <;> simp only [h1, h2] at g3 gy hj
        all_goals (try split_ifs at gy); (try split_ifs at hj); (try split_ifs at g3)
        all_goals (try cases gy); (try cases hj); (try cases g3)
      · have gx : s0.x = t0.x := Option.some.inj g3
        have hyc : ∃ j, t0.y = Bas.c j := by
          cases hy0 : s0.y <;> rw [hy0] at g4 <;> (try cases g4)
          rw [bmul_e_right] at g4; split_ifs at g4; exact ⟨_, (Option.some.inj g4).symm⟩
        rcases hyc with ⟨j, hj⟩
        rcases ht with h1 | h1 | h1 | h1 <;> rcases ht' with h2 | h2 | h2 | h2 <;>
          (try exact htn (h1.trans h2.symm)) <;>
          dsimp only [s0, t0, srcM, tgtM] at gx g4 hj <;> simp only [h1, h2] at gx g4 hj
        all_goals (try split_ifs at gx); (try split_ifs at g4)
        all_goals cases gx
    · have hvn : s0.v ≠ t0.v := fun e =>
        hvv (Fin.ext (by have := congrArg Fin.val e; omega))
      rw [if_neg fun g => hvn g.2.1, if_neg fun g => hvn g.2.1, add_zero]

/-- Pivot predicate, target map `τ`, and additive rank `ρ` for `dLow k` (`1 ≤ k < m`). -/
def isLowSrc {m k : ℕ} (p : QIdx m k) : Bool :=
  match p.x with
  | .e _ =>
    if 0 < p.v.1 then true
    else
      (match p.y with | .e _ | .b _ => true | .c _ => (if p.u.1 = m - k - 1 then true else false) | .a _ => false)
  | .a _ =>
    if 0 < p.v.1 then true
    else (match p.y with | .e _ | .b _ => true | _ => false)
  | .b _ =>
    (if p.u.1 = m - k - 1 then true else false) &&
      if 0 < p.v.1 then (match p.y with | .e _ | .a _ => true | _ => false)
      else (match p.y with | .e _ => true | _ => false)
  | .c _ =>
    (if p.u.1 = m - k - 1 ∧ 0 < p.v.1 then true else false) &&
      (match p.y with | .e _ | .a _ => true | _ => false)

def lowKind {m : ℕ} : Bas m → ℕ
  | .e _ | .a _ => 0
  | .b _ | .c _ => 1

def lowTgt {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (p : QIdx m k) : QIdx m (k - 1) :=
  have _hpu : p.u.1 < m - k := p.u.2
  have _hpv : p.v.1 < k + 1 := p.v.2
  if hv : 0 < p.v.1 then
    if lowKind p.x = 0 then
      let bx : Bas m := match p.x with
        | .e _ => .b ⟨p.u.1 + p.v.1, by omega⟩
        | _ => .c ⟨p.u.1 + p.v.1 - 1, by omega⟩
      ⟨⟨p.u.1, by omega⟩, ⟨p.v.1 - 1, by omega⟩, bx, p.y,
        by dsimp only [bx]; cases p.x <;> dsimp only [bTgt, Fin.val_castSucc, Fin.val_succ] <;> omega,
        by rw [p.hy]; dsimp only; omega⟩
    else
      let by_ : Bas m := match p.y with
        | .e _ => .b ⟨1 + p.u.1 + k - p.v.1, by omega⟩
        | _ => .c ⟨1 + p.u.1 + k - p.v.1, by omega⟩
      ⟨⟨p.u.1 + 1, by omega⟩, ⟨p.v.1 - 1, by omega⟩, p.x, by_,
        by rw [p.hx]; dsimp only; omega,
        by dsimp only [by_]; cases p.y <;> dsimp only [bSrc, Fin.val_succ] <;> omega⟩
  else
    match p.x, p.y, p.hx, p.hy with
    | .b _, .e _, _, _ =>
      ⟨⟨p.u.1 + 1, by omega⟩, ⟨0, by omega⟩, .c ⟨1 + p.u.1, by omega⟩,
        .e ⟨1 + p.u.1 + k, by omega⟩,
        by dsimp only [bTgt, Fin.val_succ]; omega,
        by dsimp only [bSrc]; omega⟩
    | .e _, .c _, _, _ =>
      ⟨⟨p.u.1 + 1, by omega⟩, ⟨0, by omega⟩, .a ⟨1 + p.u.1, by omega⟩,
        .c ⟨p.u.1 + k, by omega⟩,
        by dsimp only [bTgt, Fin.val_succ]; omega,
        by dsimp only [bSrc, Fin.val_succ]; omega⟩
    | x, y, hx, _ =>
      let ay : Bas m := match y with
        | .e _ => .a ⟨p.u.1 + k - p.v.1, by omega⟩
        | _ => .c ⟨p.u.1 + k - p.v.1 - 1, by omega⟩
      ⟨⟨p.u.1, by omega⟩, ⟨0, by omega⟩, x, ay,
        by rw [hx]; dsimp only; omega,
        by dsimp only [ay]; cases y <;> dsimp only [bSrc, Fin.val_castSucc, Fin.val_succ] <;> omega⟩

def lowRho {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (p : QIdx m k) : ℕ :=
  let S := k + 2
  let t := lowTgt hk1 hkm p
  if lowKind p.x = 1 then
    if 0 < p.v.1 then 1 + t.v.1 else 0
  else
    match p.x, p.y with
    | .e _, .c _ => if 0 < p.v.1 then S + t.u.1 * S + t.v.1 else (m + 2) * S
    | _, _ => S + t.u.1 * S + t.v.1

lemma card_lowSrc {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (Finset.univ.filter (fun p : QIdx m k => isLowSrc p = true)).card =
      4 * ((2 * k + 1) * m - 2 * k ^ 2) := by
  let fiber (u : Fin (m - k)) (v : Fin (k + 1)) : Finset (QIdx m k) :=
    Finset.univ.filter fun p : QIdx m k => p.u = u ∧ p.v = v ∧ isLowSrc p = true
  have hpart : (Finset.univ.filter (fun p : QIdx m k => isLowSrc p = true)).card =
      ∑ u : Fin (m - k), ∑ v : Fin (k + 1), (fiber u v).card := by
    simp_rw [fiber, Finset.card_filter]
    rw [Finset.sum_comm]; conv_rhs => arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p.v]
    · rw [Finset.sum_eq_single p.u]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv; refine Finset.sum_eq_zero fun u _ => by simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpart]
  have hfib : ∀ (u : Fin (m - k)) (v : Fin (k + 1)), (fiber u v).card =
      if v.1 = 0 then (if u.1 = m - k - 1 then 6 else 4)
      else 2 * 4 + (if u.1 = m - k - 1 then (if v.1 = k then 2 else 4) else 0) := by
    intro u v
    let eq : { p : QIdx m k // p ∈ fiber u v } ≃
        { xy : { x : Bas m // (bTgt x).1 = 1 + u.1 + v.1 } ×
               { y : Bas m // (bSrc y).1 = 1 + u.1 + k - v.1 } //
          isLowSrc ⟨u, v, xy.1.1, xy.2.1, xy.1.2, xy.2.2⟩ = true } :=
      { toFun := fun ⟨p, hp⟩ =>
          ⟨(⟨p.x, by rcases (Finset.mem_filter.mp hp).2 with ⟨hu, hv, _⟩; subst hu; subst hv; exact p.hx⟩,
            ⟨p.y, by rcases (Finset.mem_filter.mp hp).2 with ⟨hu, hv, _⟩; subst hu; subst hv; exact p.hy⟩),
           by rcases p with ⟨_, _, _, _, _, _⟩; rcases (Finset.mem_filter.mp hp).2 with ⟨rfl, rfl, hs⟩; exact hs⟩
        invFun := fun ⟨⟨x, y⟩, hs⟩ =>
          ⟨⟨u, v, x.1, y.1, x.2, y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, hs⟩⟩
        left_inv := fun ⟨p, hp⟩ => by
          rcases p with ⟨_, _, _, _, _, _⟩; rcases (Finset.mem_filter.mp hp).2 with ⟨rfl, rfl, _⟩; rfl
        right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr eq]
    let i := 1 + u.1 + v.1
    let j := 1 + u.1 + k - v.1
    let eA : Bas m := .e ⟨i, by omega⟩
    let aA : Bas m := .a ⟨i - 1, by omega⟩
    let cA : Bas m := .c ⟨i - 1, by omega⟩
    let eB : Bas m := .e ⟨j, by omega⟩
    let bB : Bas m := .b ⟨j - 1, by omega⟩
    let cB : Bas m := .c ⟨j - 1, by omega⟩
    have countPair : ∀ (S : Finset (Bas m × Bas m)),
        (∀ x y (hx : (bTgt x).1 = i) (hy : (bSrc y).1 = j),
          isLowSrc (m := m) (k := k) ⟨u, v, x, y, hx, hy⟩ = true ↔ (x, y) ∈ S) →
        (∀ xy ∈ S, (bTgt xy.1).1 = i ∧ (bSrc xy.2).1 = j) →
        Fintype.card { xy : { x : Bas m // (bTgt x).1 = i } ×
          { y : Bas m // (bSrc y).1 = j } //
          isLowSrc ⟨u, v, xy.1.1, xy.2.1, xy.1.2, xy.2.2⟩ = true } = S.card := by
      intro S h1 h2
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨x, y⟩, hs⟩ => ⟨(x.1, y.1), (h1 x.1 y.1 x.2 y.2).mp hs⟩
          invFun := fun ⟨⟨x, y⟩, hs⟩ =>
            ⟨(⟨x, (h2 (x, y) hs).1⟩, ⟨y, (h2 (x, y) hs).2⟩),
             (h1 x y (h2 (x, y) hs).1 (h2 (x, y) hs).2).mpr hs⟩
          left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    by_cases hv0 : v.1 = 0
    · have hvn : ¬ 0 < v.1 := by omega
      by_cases huM : u.1 = m - k - 1
      · simp only [hv0, huM, ↓reduceIte]
        have him : i < m := by omega
        let bA : Bas m := .b ⟨i, him⟩
        refine (countPair {(eA, eB), (eA, bB), (aA, eB), (aA, bB), (bA, eB), (eA, cB)}
          (fun x y hx hy => by
            cases x <;> cases y <;>
              simp [isLowSrc, hvn, huM, eA, aA, bA, eB, bB, cB, bTgt, bSrc, Fin.ext_iff] at hx hy ⊢
            all_goals omega)
          (fun xy hxy => by
            rcases Finset.mem_insert.mp hxy with rfl | hxy
            · simp [eA, eB, bTgt, bSrc]
            rcases Finset.mem_insert.mp hxy with rfl | hxy
            · simp [eA, bB, bTgt, bSrc]; omega
            rcases Finset.mem_insert.mp hxy with rfl | hxy
            · simp [aA, eB, bTgt, bSrc]; omega
            rcases Finset.mem_insert.mp hxy with rfl | hxy
            · simp [aA, bB, bTgt, bSrc]; omega
            rcases Finset.mem_insert.mp hxy with rfl | hxy
            · simp [bA, eB, bTgt, bSrc]
            rcases Finset.mem_singleton.mp hxy with rfl
            simp [eA, cB, bTgt, bSrc]; omega)).trans ?_
        simp [eA, aA, bA, eB, bB, cB]
      · simp only [hv0, huM, ↓reduceIte]
        refine (countPair {(eA, eB), (eA, bB), (aA, eB), (aA, bB)}
          (fun x y hx hy => by
            cases x <;> cases y <;>
              simp [isLowSrc, hvn, huM, eA, aA, eB, bB, bTgt, bSrc, Fin.ext_iff] at hx hy ⊢
            all_goals omega)
          (fun xy hxy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
            rcases hxy with rfl | rfl | rfl | rfl <;> simp [eA, aA, eB, bB, bTgt, bSrc] <;> omega)).trans
          (by simp [eA, aA, eB, bB])
    · have hvp : 0 < v.1 := by omega
      have hjm : j < m := by omega
      let aB : Bas m := .a ⟨j, hjm⟩
      let S0 : Finset (Bas m × Bas m) :=
        ({eA, aA} : Finset (Bas m)) ×ˢ ({eB, bB, cB, aB} : Finset (Bas m))
      have hS0 : S0.card = 8 := by simp [S0, Finset.card_product, eA, aA, eB, bB, cB, aB]
      by_cases huM : u.1 = m - k - 1
      · by_cases hvk : v.1 = k
        · simp only [hv0, huM, ↓reduceIte]
          let S1 : Finset (Bas m × Bas m) := {(cA, eB), (cA, aB)}
          refine (countPair (S0 ∪ S1)
            (fun x y hx hy => by
              cases x <;> cases y <;>
                simp [isLowSrc, hvp, huM, S0, S1, eA, aA, cA, eB, bB, cB, aB, bTgt, bSrc,
                  Fin.ext_iff] at hx hy ⊢ <;> omega)
            (fun xy hxy => by
              rcases xy with ⟨x1, y1⟩
              simp only [S0, S1, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq] at hxy
              rcases hxy with ⟨rfl | rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp [eA, aA, cA, eB, bB, cB, aB, bTgt, bSrc] <;> omega)).trans ?_
          rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 => by
              simp only [S0, S1, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at h1 h2
              rcases h1 with ⟨rfl | rfl, _⟩ <;> rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [eA, aA, cA] at h <;> cases h),
            hS0]
          rw [if_pos hvk]; simp [S1, eB, aB]
        · simp only [hv0, huM, hvk, ↓reduceIte]
          have him : i < m := by omega
          let bA : Bas m := .b ⟨i, him⟩
          let S1 : Finset (Bas m × Bas m) :=
            ({bA, cA} : Finset (Bas m)) ×ˢ ({eB, aB} : Finset (Bas m))
          refine (countPair (S0 ∪ S1)
            (fun x y hx hy => by
              cases x <;> cases y <;>
                simp [isLowSrc, hvp, huM, S0, S1, eA, aA, bA, cA, eB, bB, cB, aB, bTgt, bSrc,
                  Fin.ext_iff] at hx hy ⊢ <;> omega)
            (fun xy hxy => by
              simp only [S0, S1, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
                Finset.mem_singleton] at hxy
              rcases xy with ⟨x1, y1⟩; rcases hxy with ⟨rfl | rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
                simp [eA, aA, bA, cA, eB, bB, cB, aB, bTgt, bSrc] <;> omega)).trans ?_
          rw [Finset.card_union_of_disjoint
              (Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 => by
              simp only [S0, S1, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with ⟨rfl | rfl, _⟩ <;> rcases h2 with ⟨h | h, _⟩ <;> dsimp only [eA, aA, bA, cA] at h <;> cases h), hS0]
          simp [S1, Finset.card_product, bA, cA, eB, aB]
      · simp only [hv0, huM, ↓reduceIte, add_zero]
        refine (countPair S0
          (fun x y hx hy => by
            cases x <;> cases y <;>
              simp [isLowSrc, hvp, huM, S0, eA, aA, eB, bB, cB, aB, bTgt, bSrc,
                Fin.ext_iff] at hx hy ⊢ <;> omega)
          (fun xy hxy => by
            simp only [S0, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
            rcases xy with ⟨x1, y1⟩; rcases hxy with ⟨rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
              simp [eA, aA, eB, bB, cB, aB, bTgt, bSrc] <;> omega)).trans hS0
  simp_rw [hfib]
  have hrow : ∀ u : Fin (m - k),
      (∑ v : Fin (k + 1), if v.1 = 0 then (if u.1 = m - k - 1 then 6 else 4)
        else 8 + if u.1 = m - k - 1 then (if v.1 = k then 2 else 4) else 0) =
      (8 * k + 4) + if u.1 = m - k - 1 then 4 * k else 0 := fun u => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
    by_cases hu : u.1 = m - k - 1
    · simp only [hu, ↓reduceIte]
      have : (∑ x : Fin k, (8 + if x.1 + 1 = k then 2 else 4)) + 2 = ∑ _ : Fin k, 12 := by
        let xm : Fin k := ⟨k - 1, by omega⟩
        have h1 : ∀ x : Fin k, (8 + if x.1 + 1 = k then 2 else 4) + (if x = xm then 2 else 0) = 12 :=
          fun x => by simp only [xm, Fin.ext_iff]; split_ifs <;> omega
        symm
        rw [← Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ xm (fun _ => (2 : ℕ)), if_pos (Finset.mem_univ xm)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
    · simp [hu]; omega
  simp_rw [hrow]
  let um : Fin (m - k) := ⟨m - k - 1, by omega⟩
  have hiff : ∀ u : Fin (m - k), (u.1 = m - k - 1) ↔ u = um := fun u => by simp [um, Fin.ext_iff]
  simp_rw [hiff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsub : 2 * k ^ 2 ≤ (2 * k + 1) * m := by nlinarith
  zify [hsub, show k ≤ m by omega]; ring

lemma bmul_b_inj {m : ℕ} {x₁ x₂ w : Bas m} {i : Fin m}
    (k1 : lowKind x₁ = 0) (k2 : lowKind x₂ = 0)
    (h1 : bmul x₁ (.b i) = some w) (h2 : bmul x₂ (.b i) = some w) : x₁ = x₂ := by
  cases x₁ <;> cases x₂ <;> simp only [lowKind, bmul] at k1 k2 h1 h2
  all_goals (try cases k1); (try cases k2)
  all_goals (try split_ifs at h1); (try split_ifs at h2)
  all_goals (try cases h1); (try cases h2)
  all_goals simp_all [Fin.ext_iff]; try omega

lemma bmul_b_right_inj {m : ℕ} {y₁ y₂ w : Bas m} {j : Fin m}
    (h1 : bmul (.b j) y₁ = some w) (h2 : bmul (.b j) y₂ = some w)
    (s1 : (bSrc y₁).1 = j.1) (s2 : (bSrc y₂).1 = j.1) : y₁ = y₂ := by
  cases y₁ <;> cases y₂ <;> simp only [bmul, bSrc, bTgt] at h1 h2 s1 s2
  all_goals (try split_ifs at h1); (try split_ifs at h2)
  all_goals (try cases h1); (try cases h2)
  all_goals simp_all [Fin.ext_iff]

lemma bmul_a_right_inj {m : ℕ} {y₁ y₂ w : Bas m} {j : Fin m}
    (h1 : bmul (.a j) y₁ = some w) (h2 : bmul (.a j) y₂ = some w)
    (s1 : (bSrc y₁).1 = j.1 + 1) (s2 : (bSrc y₂).1 = j.1 + 1) : y₁ = y₂ := by
  cases y₁ <;> cases y₂ <;> simp only [bmul, bSrc, bTgt] at h1 h2 s1 s2
  all_goals (try split_ifs at h1); (try split_ifs at h2)
  all_goals (try cases h1); (try cases h2)
  all_goals simp_all [Fin.ext_iff]; try omega

lemma lowSrc_char {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (q : QIdx m k)
    (hqs : isLowSrc q = true) :
    have _ := q.u.2; have _ := q.v.2
    (lowRho hk1 hkm q = 0 ∧ q.u.1 = m - k - 1 ∧ q.v.1 = 0 ∧
      (lowTgt hk1 hkm q).u.1 = m - k ∧ (lowTgt hk1 hkm q).v.1 = 0 ∧
      (lowTgt hk1 hkm q).x = .c ⟨m - k, by omega⟩ ∧
      (lowTgt hk1 hkm q).y = .e ⟨m, by omega⟩) ∨
    (lowRho hk1 hkm q = 1 + (lowTgt hk1 hkm q).v.1 ∧ q.u.1 = m - k - 1 ∧ (∃ hqv : 0 < q.v.1,
      (lowTgt hk1 hkm q).u.1 = m - k ∧ (lowTgt hk1 hkm q).v.1 = q.v.1 - 1 ∧
      lowKind q.x = 1 ∧ (lowTgt hk1 hkm q).x = q.x ∧
      bmul (.b ⟨1 + q.u.1 + k - q.v.1, by omega⟩) q.y = some (lowTgt hk1 hkm q).y ∧
      (q.y = .e ⟨1 + q.u.1 + k - q.v.1, by omega⟩ ∨ ∃ j, q.y = .a j))) ∨
    (lowRho hk1 hkm q = (m + 2) * (k + 2) ∧ q.u.1 = m - k - 1 ∧ q.v.1 = 0 ∧
      (lowTgt hk1 hkm q).u.1 = m - k ∧ (lowTgt hk1 hkm q).v.1 = 0 ∧
      (lowTgt hk1 hkm q).x = .a ⟨m - k, by omega⟩ ∧
      (lowTgt hk1 hkm q).y = .c ⟨m - 1, by omega⟩) ∨
    (lowRho hk1 hkm q = (k + 2) + (lowTgt hk1 hkm q).u.1 * (k + 2) + (lowTgt hk1 hkm q).v.1 ∧
      (lowTgt hk1 hkm q).u.1 = q.u.1 ∧ lowKind q.x = 0 ∧
      ((0 < q.v.1 ∧ (lowTgt hk1 hkm q).v.1 = q.v.1 - 1 ∧
          bmul q.x (.b ⟨q.u.1 + q.v.1, by omega⟩) = some (lowTgt hk1 hkm q).x ∧
          (lowTgt hk1 hkm q).y = q.y) ∨
       (q.v.1 = 0 ∧ (lowTgt hk1 hkm q).v.1 = 0 ∧ (lowTgt hk1 hkm q).x = q.x ∧
          bmul (.a ⟨q.u.1 + k - q.v.1, by omega⟩) q.y = some (lowTgt hk1 hkm q).y ∧
          ((∃ j, q.y = .e j) ∨ (∃ j, q.y = .b j))))) := by
  have hqx := q.hx; have hqy := q.hy; have hqu := q.u.2; have hqv2 := q.v.2
  have hl0 : ∀ (hqv : 0 < q.v.1) (hk : lowKind q.x = 0),
      lowRho hk1 hkm q = (k + 2) + q.u.1 * (k + 2) + (q.v.1 - 1) ∧
      (lowTgt hk1 hkm q).u.1 = q.u.1 ∧ (lowTgt hk1 hkm q).v.1 = q.v.1 - 1 ∧
      (lowTgt hk1 hkm q).y = q.y ∧
      bmul q.x (.b ⟨q.u.1 + q.v.1, by omega⟩) = some (lowTgt hk1 hkm q).x := by
    intro hqv hk
    have hlt : lowRho hk1 hkm q = (k + 2) + (lowTgt hk1 hkm q).u.1 * (k + 2) +
        (lowTgt hk1 hkm q).v.1 := by
      dsimp only [lowRho]; rw [if_neg (by omega), if_pos hqv]
      rcases q with ⟨_, _, qx, qy, _, _⟩; cases qx <;> cases qy <;> rfl
    have htu : (lowTgt hk1 hkm q).u.1 = q.u.1 := by
      dsimp only [lowTgt]; rw [dif_pos hqv, if_pos hk]
    have htv : (lowTgt hk1 hkm q).v.1 = q.v.1 - 1 := by
      dsimp only [lowTgt]; rw [dif_pos hqv, if_pos hk]
    have hty : (lowTgt hk1 hkm q).y = q.y := by
      dsimp only [lowTgt]; rw [dif_pos hqv, if_pos hk]
    refine ⟨by rw [hlt, htu, htv], htu, htv, hty, ?_⟩
    dsimp only [lowTgt]; rw [dif_pos hqv, if_pos hk]; dsimp only
    have hi : q.u.1 + q.v.1 < m := by omega
    have hi1 : q.u.1 + q.v.1 - 1 < m := by omega
    rcases q with ⟨qu, qv, qx, qy, qhx, qhy⟩
    dsimp only at hi hi1 hk hqv hqu hqv2 ⊢
    cases qx <;> (try cases hk)
    · rename_i j
      have he : j = bSrc (Bas.b ⟨qu.1 + qv.1, hi⟩) :=
        Fin.ext (show j.1 = qu.1 + qv.1 + 1 by dsimp [bTgt] at qhx; omega)
      rw [bmul_e_left, if_pos he]
    · rename_i j
      have hje : j = ⟨qu.1 + qv.1, hi⟩ := Fin.ext (by dsimp [bTgt] at qhx ⊢; omega)
      dsimp only [bmul]; rw [dif_pos ⟨hje, by dsimp [bTgt] at qhx; omega⟩]
      exact congrArg some (congrArg Bas.c (Fin.ext (show j.1 - 1 = qu.1 + qv.1 - 1 by
        dsimp [bTgt] at qhx; omega)))
  have hl1 : ∀ (hqv : 0 < q.v.1) (hk : lowKind q.x = 1) (hum : q.u.1 = m - k - 1)
      (hy_ok : q.y = .e ⟨1 + q.u.1 + k - q.v.1, by omega⟩ ∨ ∃ j, q.y = .a j),
      lowRho hk1 hkm q = 1 + (lowTgt hk1 hkm q).v.1 ∧
      (lowTgt hk1 hkm q).u.1 = m - k ∧ (lowTgt hk1 hkm q).v.1 = q.v.1 - 1 ∧
      (lowTgt hk1 hkm q).x = q.x ∧
      bmul (.b ⟨1 + q.u.1 + k - q.v.1, by omega⟩) q.y = some (lowTgt hk1 hkm q).y := by
    intro hqv hk hum hy_ok
    have hlt : lowRho hk1 hkm q = 1 + (lowTgt hk1 hkm q).v.1 := by
      dsimp only [lowRho]; rw [if_pos hk, if_pos hqv]
    have htu : (lowTgt hk1 hkm q).u.1 = m - k := by
      dsimp only [lowTgt]; rw [dif_pos hqv, if_neg (by omega)]; dsimp only; omega
    have htv : (lowTgt hk1 hkm q).v.1 = q.v.1 - 1 := by
      dsimp only [lowTgt]; rw [dif_pos hqv, if_neg (by omega)]
    have htx : (lowTgt hk1 hkm q).x = q.x := by
      dsimp only [lowTgt]; rw [dif_pos hqv, if_neg (by omega)]
    refine ⟨hlt, htu, htv, htx, ?_⟩
    dsimp only [lowTgt]; rw [dif_pos hqv, if_neg (by omega)]; dsimp only
    rcases hy_ok with hy1 | ⟨j, hy2⟩
    · rw [hy1, bmul_e_right, if_pos (Fin.ext (by dsimp [bTgt]))]
    · rw [hy2] at hqy ⊢; simp only [bmul]
      exact if_pos (Fin.ext (by dsimp [bSrc] at hqy ⊢; omega))
  by_cases hqv : 0 < q.v.1
  · by_cases hkx : lowKind q.x = 0
    · rcases hl0 hqv hkx with ⟨r1, r2, r3, r4, r5⟩
      exact Or.inr (Or.inr (Or.inr ⟨by rw [r1, r2, r3], r2, hkx, Or.inl ⟨hqv, r3, r5, r4⟩⟩))
    · have hk : lowKind q.x = 1 := by cases gx : q.x <;> simp [lowKind, gx] at hkx ⊢
      have hcond : q.u.1 = m - k - 1 ∧
          (q.y = .e ⟨1 + q.u.1 + k - q.v.1, by omega⟩ ∨ ∃ j, q.y = .a j) := by
        cases gx : q.x <;> rw [gx] at hk <;> (try cases hk) <;>
          cases gy : q.y <;> simp [isLowSrc, hqv, gx, gy] at hqs
        all_goals refine ⟨hqs, ?_⟩
        · exact Or.inl (congrArg Bas.e (Fin.ext (by rw [gy] at hqy; exact hqy)))
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inl (congrArg Bas.e (Fin.ext (by rw [gy] at hqy; exact hqy)))
        · exact Or.inr ⟨_, rfl⟩
      rcases hl1 hqv hk hcond.1 hcond.2 with ⟨r1, r2, r3, r4, r5⟩
      exact Or.inr (Or.inl ⟨r1, hcond.1, ⟨hqv, r2, r3, hk, r4, r5, hcond.2⟩⟩)
  · have hqv0 : q.v.1 = 0 := by omega
    have hlt0 : ∀ (hx0 : lowKind q.x = 0)
        (hy_ok : (∃ j, q.y = .e j) ∨ (∃ j, q.y = .b j)),
        lowRho hk1 hkm q = (k + 2) + (lowTgt hk1 hkm q).u.1 * (k + 2) + (lowTgt hk1 hkm q).v.1 ∧
        (lowTgt hk1 hkm q).u.1 = q.u.1 ∧ (lowTgt hk1 hkm q).v.1 = 0 ∧
        (lowTgt hk1 hkm q).x = q.x ∧
        bmul (.a ⟨q.u.1 + k - q.v.1, by omega⟩) q.y = some (lowTgt hk1 hkm q).y := by
      intro hx0 hy_ok
      rcases q with ⟨qu, qv, qx, qy, qhx, qhy⟩
      dsimp only at hqv hqv0 hx0 hy_ok hqu hqv2 ⊢
      have hk_ind : qu.1 + k - qv.1 < m := by omega
      rcases hy_ok with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        (cases qx <;> (try cases hx0) <;>
          (refine ⟨by dsimp only [lowRho, lowKind]; simp only [Nat.zero_ne_one, ↓reduceIte],
            by dsimp only [lowTgt]; rw [dif_neg hqv],
            by dsimp only [lowTgt]; rw [dif_neg hqv],
            by dsimp only [lowTgt]; rw [dif_neg hqv], ?_⟩
           dsimp only [lowTgt]; rw [dif_neg hqv]; dsimp only))
      · have he : bTgt (Bas.a ⟨qu.1 + k - qv.1, hk_ind⟩) = j :=
          Fin.ext (by dsimp [bTgt, bSrc] at qhy ⊢; omega)
        rw [bmul_e_right, if_pos he]
      · have he : bTgt (Bas.a ⟨qu.1 + k - qv.1, hk_ind⟩) = j :=
          Fin.ext (by dsimp [bTgt, bSrc] at qhy ⊢; omega)
        rw [bmul_e_right, if_pos he]
      · have he : (⟨qu.1 + k - qv.1, hk_ind⟩ : Fin m) = j :=
          Fin.ext (by dsimp [bSrc] at qhy ⊢; omega)
        dsimp only [bmul]; exact dif_pos ⟨he, by omega⟩
      · have he : (⟨qu.1 + k - qv.1, hk_ind⟩ : Fin m) = j :=
          Fin.ext (by dsimp [bSrc] at qhy ⊢; omega)
        dsimp only [bmul]; exact dif_pos ⟨he, by omega⟩
    rcases q with ⟨qu, qv, qx, qy, qhx, qhy⟩
    dsimp only at hqv hqv0 hqx hqy hqu hqv2 ⊢
    cases qx <;> cases qy <;> simp [isLowSrc, hqv] at hqs
    · rcases hlt0 rfl (Or.inl ⟨_, rfl⟩) with ⟨r1, r2, r3, r4, r5⟩
      exact Or.inr (Or.inr (Or.inr ⟨r1, r2, rfl, Or.inr ⟨hqv0, r3, r4, r5, Or.inl ⟨_, rfl⟩⟩⟩))
    · rcases hlt0 rfl (Or.inr ⟨_, rfl⟩) with ⟨r1, r2, r3, r4, r5⟩
      exact Or.inr (Or.inr (Or.inr ⟨r1, r2, rfl, Or.inr ⟨hqv0, r3, r4, r5, Or.inr ⟨_, rfl⟩⟩⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨?_, hqs, hqv0, ?_, ?_, ?_, ?_⟩))
      · dsimp only [lowRho, lowKind]; simp only [Nat.zero_ne_one, hqv, ↓reduceIte]
      · dsimp only [lowTgt]; rw [dif_neg hqv]; dsimp only; omega
      · dsimp only [lowTgt]; rw [dif_neg hqv]
      · dsimp only [lowTgt]; rw [dif_neg hqv]; exact congrArg Bas.a (Fin.ext (by dsimp; omega))
      · dsimp only [lowTgt]; rw [dif_neg hqv]; exact congrArg Bas.c (Fin.ext (by dsimp; omega))
    · rcases hlt0 rfl (Or.inl ⟨_, rfl⟩) with ⟨r1, r2, r3, r4, r5⟩
      exact Or.inr (Or.inr (Or.inr ⟨r1, r2, rfl, Or.inr ⟨hqv0, r3, r4, r5, Or.inl ⟨_, rfl⟩⟩⟩))
    · rcases hlt0 rfl (Or.inr ⟨_, rfl⟩) with ⟨r1, r2, r3, r4, r5⟩
      exact Or.inr (Or.inr (Or.inr ⟨r1, r2, rfl, Or.inr ⟨hqv0, r3, r4, r5, Or.inr ⟨_, rfl⟩⟩⟩))
    · refine Or.inl ⟨?_, hqs, hqv0, ?_, ?_, ?_, ?_⟩
      · dsimp only [lowRho, lowKind]; simp only [hqv, ↓reduceIte]
      · dsimp only [lowTgt]; rw [dif_neg hqv]; dsimp only; omega
      · dsimp only [lowTgt]; rw [dif_neg hqv]
      · dsimp only [lowTgt]; rw [dif_neg hqv]; exact congrArg Bas.c (Fin.ext (by dsimp; omega))
      · dsimp only [lowTgt]; rw [dif_neg hqv]; exact congrArg Bas.e (Fin.ext (by dsimp; omega))

lemma rank_dLow (K : Type) [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    4 * ((2 * k + 1) * m - 2 * k ^ 2) ≤
      Module.finrank K (LinearMap.range (toKMap K (dLow K hk1 hkm))) := by
  let P : Finset (QIdx m k) := Finset.univ.filter fun p => isLowSrc p = true
  rw [← card_lowSrc hk1 hkm]
  refine finrank_range_ge_of_tri (toKMap K (dLow K hk1 hkm)) P
    (lowTgt hk1 hkm) (lowRho hk1 hkm) ?_ ?_
  · intro p hp
    have _pU := p.u.2; have _pV := p.v.2
    have hs : isLowSrc p = true := (Finset.mem_filter.mp hp).2
    change dLow K hk1 hkm (qBasis K p) (lowTgt hk1 hkm p) ≠ 0
    rw [dLow_qBasis]
    simp only [Pi.add_apply, Pi.smul_apply, dite_qMod_apply, qOpt_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    have hx := p.hx; have hy := p.hy; have hu := p.u.2; have hv2 := p.v.2
    have hsnv := sgn_ne_zero K p.v.1
    have hsnk := sgn_ne_zero K k
    by_cases hv : 0 < p.v.1
    · have z2 : ∀ (t : QIdx m (k - 1)), t.v.1 = p.v.1 - 1 →
          (if hvk : p.v.1 < k then
            (if (⟨p.u.1, by omega⟩ : Fin (m - (k - 1))) = t.u ∧
                (⟨p.v.1, by omega⟩ : Fin (k - 1 + 1)) = t.v ∧
                some p.x = some t.x ∧ bmul (.a ⟨p.u.1 + k - p.v.1, by omega⟩) p.y = some t.y
              then sgn K k else 0) +
            (if (⟨p.u.1 + 1, by omega⟩ : Fin (m - (k - 1))) = t.u ∧
                (⟨p.v.1, by omega⟩ : Fin (k - 1 + 1)) = t.v ∧
                bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some t.x ∧ some p.y = some t.y
              then sgn K p.v.1 else 0) else 0) = 0 := fun t htv => by
        split_ifs with hvk g1 g2 g3
        · exfalso; have := congrArg Fin.val g1.2.1; dsimp at this; omega
        · exfalso; have := congrArg Fin.val g1.2.1; dsimp at this; omega
        · exfalso; have := congrArg Fin.val g3.2.1; dsimp at this; omega
        · exact add_zero 0
        · rfl
      have htv : (lowTgt hk1 hkm p).v.1 = p.v.1 - 1 := by
        dsimp only [lowTgt]; rw [dif_pos hv]; split_ifs <;> rfl
      rw [z2 _ htv, add_zero, dif_pos hv]
      have hkl : lowKind p.x = 0 ∨ (lowKind p.x = 1 ∧
          ((∃ j, p.y = .e j) ∨ (∃ j, p.y = .a j))) := by
        cases gx : p.x <;> cases gy : p.y <;> simp [isLowSrc, hv, lowKind, gx, gy] at hs ⊢
      rcases hkl with hk0 | ⟨hk1x, hyc⟩
      · have htu : (lowTgt hk1 hkm p).u.1 = p.u.1 := by
          dsimp only [lowTgt]; rw [dif_pos hv, if_pos hk0]
        have htv' : (lowTgt hk1 hkm p).v.1 = p.v.1 - 1 := by
          dsimp only [lowTgt]; rw [dif_pos hv, if_pos hk0]
        have hty : (lowTgt hk1 hkm p).y = p.y := by
          dsimp only [lowTgt]; rw [dif_pos hv, if_pos hk0]
        have hbm : bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩) = some (lowTgt hk1 hkm p).x := by
          rcases p with ⟨pu, pv, px, py, phx, phy⟩
          dsimp only at hv hk0 hx ⊢
          cases px with
          | e i =>
            dsimp only [lowTgt, lowKind]; rw [dif_pos hv]; simp only [↓reduceIte]
            rw [bmul_e_left, if_pos (Fin.ext (by dsimp [bTgt, bSrc] at hx ⊢; omega))]
          | a i =>
            have hix : i.1 + 1 = 1 + pu.1 + pv.1 := hx
            dsimp only [lowTgt, lowKind]; rw [dif_pos hv]; simp only [↓reduceIte]
            dsimp only [bmul]
            have hcond : i = ⟨pu.1 + pv.1, by omega⟩ ∧ 0 < i.1 :=
              ⟨Fin.ext (by dsimp; omega), by omega⟩
            rw [dif_pos hcond]
            exact congrArg some (congrArg Bas.c (Fin.ext (by dsimp; omega)))
          | b _ => cases hk0
          | c _ => cases hk0
        rw [if_pos ⟨Fin.ext (by dsimp; exact htu.symm), Fin.ext (by dsimp; exact htv'.symm),
            hbm, by rw [hty]⟩,
          if_neg (fun g => by have := congrArg Fin.val g.1; dsimp at this; omega), add_zero]
        exact one_ne_zero
      · have hk0n : ¬ lowKind p.x = 0 := by omega
        have htu : (lowTgt hk1 hkm p).u.1 = p.u.1 + 1 := by
          dsimp only [lowTgt]; rw [dif_pos hv, if_neg hk0n]
        have htv' : (lowTgt hk1 hkm p).v.1 = p.v.1 - 1 := by
          dsimp only [lowTgt]; rw [dif_pos hv, if_neg hk0n]
        have htx : (lowTgt hk1 hkm p).x = p.x := by
          dsimp only [lowTgt]; rw [dif_pos hv, if_neg hk0n]
        have hbm : bmul (.b ⟨1 + p.u.1 + k - p.v.1, by omega⟩) p.y = some (lowTgt hk1 hkm p).y := by
          rcases p with ⟨pu, pv, px, py, phx, phy⟩
          dsimp only at hv hk0n hyc hy ⊢
          rcases hyc with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · dsimp only [lowTgt]; rw [dif_pos hv, if_neg hk0n]; dsimp only
            rw [bmul_e_right, if_pos (Fin.ext (by dsimp [bTgt, bSrc] at hy ⊢; omega))]
          · dsimp only [lowTgt]; rw [dif_pos hv, if_neg hk0n]; dsimp only
            dsimp only [bmul]; exact if_pos (Fin.ext (by dsimp [bSrc] at hy ⊢; omega))
        rw [if_neg (fun g => by have := congrArg Fin.val g.1; dsimp at this; omega), zero_add,
          if_pos ⟨Fin.ext (by dsimp; exact htu.symm), Fin.ext (by dsimp; exact htv'.symm),
            by rw [htx], hbm⟩]
        exact hsnv
    · have hv0 : p.v.1 = 0 := by omega
      have hvk : p.v.1 < k := by omega
      rw [dif_neg hv, zero_add, dif_pos hvk]
      have hneU1 : p.u.1 + 1 ≠ p.u.1 := by omega
      have hneU2 : p.u.1 ≠ p.u.1 + 1 := by omega
      rcases lowSrc_char hk1 hkm p hs with
        ⟨_, hum, _, htu, htv, htx, hty⟩ | ⟨_, _, ⟨hpv, _⟩⟩ |
        ⟨hr, hum, _, htu, htv, htx, hty⟩ |
        ⟨_, htu, _, ⟨hpv, _⟩ | ⟨_, htv, htx, hay, _⟩⟩
      · have hm1 : bmul p.x (Bas.a ⟨1 + p.u.1 + p.v.1, by omega⟩) =
            some (lowTgt hk1 hkm p).x := by
          rcases p with ⟨pu, pv, px, py, phx, phy⟩
          dsimp only at hv hv0 hum htx hx ⊢
          cases px <;> cases py <;> simp [isLowSrc, hv] at hs
          all_goals try (exfalso; dsimp only [lowTgt] at htx; simp only [hv, ↓reduceDIte] at htx; cases htx)
          dsimp only [bTgt, Fin.val_castSucc] at hx; rw [htx]; dsimp only [bmul]
          rw [if_pos (Fin.ext (by dsimp; omega))]
          exact congrArg some (congrArg Bas.c (Fin.ext (by dsimp; omega)))
        have hm2 : some p.y = some (lowTgt hk1 hkm p).y := by
          rcases p with ⟨pu, pv, px, py, phx, phy⟩
          dsimp only at hv hv0 hum htx hty hy ⊢
          cases px <;> cases py <;> simp [isLowSrc, hv] at hs
          all_goals try (exfalso; dsimp only [lowTgt] at htx hty; simp only [hv, ↓reduceDIte] at htx hty; first | cases htx | cases hty)
          rw [hty]; exact congrArg some (congrArg Bas.e (Fin.ext (by dsimp [bSrc] at hy ⊢; omega)))
        rw [if_neg fun g => by have := congrArg Fin.val g.1; dsimp at this; omega, zero_add,
          if_pos ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega), hm1, hm2⟩]; exact hsnv
      · exact absurd hpv hv
      · have hec : (∃ i, p.x = .e i) ∧ (∃ j, p.y = .c j) := by
          rcases p with ⟨pu, pv, px, py, phx, phy⟩
          dsimp only at hv hr ⊢
          cases px <;> cases py <;> simp [isLowSrc, hv] at hs
          all_goals first
            | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
            | (exfalso
               have h1 : pu.1 * (k + 2) ≤ m * (k + 2) := Nat.mul_le_mul_right _ (by have := pu.2; omega)
               have h2 : (m + 2) * (k + 2) = m * (k + 2) + 2 * (k + 2) := Nat.add_mul m 2 (k + 2)
               dsimp only [lowRho, lowKind, lowTgt] at hr
               simp only [Nat.zero_ne_one, hv, ↓reduceIte, ↓reduceDIte] at hr; omega)
        rcases hec with ⟨⟨i, hpx⟩, ⟨j, hpy⟩⟩
        have hm1 : bmul p.x (Bas.a ⟨1 + p.u.1 + p.v.1, by omega⟩) =
            some (lowTgt hk1 hkm p).x := by
          rw [hpx] at hx ⊢; rw [htx, bmul_e_left, if_pos (Fin.ext (by dsimp [bTgt, bSrc] at hx ⊢; omega))]
          exact congrArg some (congrArg Bas.a (Fin.ext (by dsimp; omega)))
        have hm2 : some p.y = some (lowTgt hk1 hkm p).y := by
          rw [hpy] at hy ⊢; rw [hty]
          exact congrArg some (congrArg Bas.c (Fin.ext (by dsimp [bSrc] at hy ⊢; omega)))
        rw [if_neg fun g => by have := congrArg Fin.val g.1; dsimp at this; omega, zero_add,
          if_pos ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega), hm1, hm2⟩]; exact hsnv
      · exact absurd hpv hv
      · have h1p : (if (⟨p.u.1, by omega⟩ : Fin (m - (k - 1))) = (lowTgt hk1 hkm p).u ∧
            (⟨p.v.1, by omega⟩ : Fin (k - 1 + 1)) = (lowTgt hk1 hkm p).v ∧
            some p.x = some (lowTgt hk1 hkm p).x ∧
            bmul (Bas.a ⟨p.u.1 + k - p.v.1, by omega⟩) p.y = some (lowTgt hk1 hkm p).y
            then sgn K k else 0) = sgn K k :=
          if_pos ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega), by rw [htx], hay⟩
        have h2n : (if (⟨p.u.1 + 1, by omega⟩ : Fin (m - (k - 1))) = (lowTgt hk1 hkm p).u ∧
            (⟨p.v.1, by omega⟩ : Fin (k - 1 + 1)) = (lowTgt hk1 hkm p).v ∧
            bmul p.x (Bas.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some (lowTgt hk1 hkm p).x ∧
            some p.y = some (lowTgt hk1 hkm p).y
            then sgn K p.v.1 else 0) = 0 :=
          if_neg fun g => by have := congrArg Fin.val g.1; dsimp at this; omega
        rw [h1p, h2n, add_zero]; exact hsnk
  · intro p hp q hq hne hnz
    have _pU := p.u.2; have _pV := p.v.2; have _qU := q.u.2; have _qV := q.v.2
    have hps : isLowSrc p = true := (Finset.mem_filter.mp hp).2
    have hqs : isLowSrc q = true := (Finset.mem_filter.mp hq).2
    change dLow K hk1 hkm (qBasis K p) (lowTgt hk1 hkm q) ≠ 0 at hnz
    rw [dLow_qBasis] at hnz
    simp only [Pi.add_apply, Pi.smul_apply, dite_qMod_apply, qOpt_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at hnz
    let t := lowTgt hk1 hkm q
    -- One of the 4 terms of `dLow(p)` must hit `t = lowTgt q`!
    have hhit :
        (∃ hv : 0 < p.v.1, t.u.1 = p.u.1 ∧ t.v.1 = p.v.1 - 1 ∧
          bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩) = some t.x ∧ p.y = t.y) ∨
        (∃ hv : 0 < p.v.1, t.u.1 = p.u.1 + 1 ∧ t.v.1 = p.v.1 - 1 ∧
          p.x = t.x ∧ bmul (.b ⟨1 + p.u.1 + k - p.v.1, by omega⟩) p.y = some t.y) ∨
        (∃ hvk : p.v.1 < k, t.u.1 = p.u.1 ∧ t.v.1 = p.v.1 ∧
          p.x = t.x ∧ bmul (.a ⟨p.u.1 + k - p.v.1, by omega⟩) p.y = some t.y) ∨
        (∃ hvk : p.v.1 < k, t.u.1 = p.u.1 + 1 ∧ t.v.1 = p.v.1 ∧
          bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some t.x ∧ p.y = t.y) := by
      by_contra hall; push Not at hall
      rcases hall with ⟨h1, h2, h3, h4⟩
      apply hnz
      have z1 : (if hv : 0 < p.v.1 then
          (if (⟨p.u.1, by omega⟩ : Fin (m - (k - 1))) = t.u ∧
              (⟨p.v.1 - 1, by omega⟩ : Fin (k - 1 + 1)) = t.v ∧
              bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩) = some t.x ∧ some p.y = some t.y
            then (1 : K) else 0) +
          (if (⟨p.u.1 + 1, by omega⟩ : Fin (m - (k - 1))) = t.u ∧
              (⟨p.v.1 - 1, by omega⟩ : Fin (k - 1 + 1)) = t.v ∧
              some p.x = some t.x ∧ bmul (.b ⟨1 + p.u.1 + k - p.v.1, by omega⟩) p.y = some t.y
            then sgn K p.v.1 else 0) else 0) = 0 := by
        by_cases hv : 0 < p.v.1
        · rw [dif_pos hv]
          refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
          · exact if_neg fun g => h1 hv (congrArg Fin.val g.1).symm
              (congrArg Fin.val g.2.1).symm g.2.2.1 (Option.some.inj g.2.2.2)
          · exact if_neg fun g => h2 hv (congrArg Fin.val g.1).symm
              (congrArg Fin.val g.2.1).symm (Option.some.inj g.2.2.1) g.2.2.2
        · exact dif_neg hv
      have z2 : (if hvk : p.v.1 < k then
          (if (⟨p.u.1, by omega⟩ : Fin (m - (k - 1))) = t.u ∧
              (⟨p.v.1, by omega⟩ : Fin (k - 1 + 1)) = t.v ∧
              some p.x = some t.x ∧ bmul (.a ⟨p.u.1 + k - p.v.1, by omega⟩) p.y = some t.y
            then sgn K k else 0) +
          (if (⟨p.u.1 + 1, by omega⟩ : Fin (m - (k - 1))) = t.u ∧
              (⟨p.v.1, by omega⟩ : Fin (k - 1 + 1)) = t.v ∧
              bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some t.x ∧ some p.y = some t.y
            then sgn K p.v.1 else 0) else 0) = 0 := by
        by_cases hvk : p.v.1 < k
        · rw [dif_pos hvk]
          refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
          · exact if_neg fun g => h3 hvk (congrArg Fin.val g.1).symm
              (congrArg Fin.val g.2.1).symm (Option.some.inj g.2.2.1) g.2.2.2
          · exact if_neg fun g => h4 hvk (congrArg Fin.val g.1).symm
              (congrArg Fin.val g.2.1).symm g.2.2.1 (Option.some.inj g.2.2.2)
        · exact dif_neg hvk
      exact (congrArg₂ (· + ·) z1 z2).trans (add_zero 0)
    -- Structural characterization of `(lowRho q, t.u, t.v)` for every `q ∈ P`:
    let S := k + 2
    have qChar :
        (lowRho hk1 hkm q = 0 ∧ q.u.1 = m - k - 1 ∧ q.v.1 = 0 ∧
          t.u.1 = m - k ∧ t.v.1 = 0 ∧ t.x = .c ⟨m - k, by omega⟩ ∧
          t.y = .e ⟨m, by omega⟩) ∨
        (lowRho hk1 hkm q = 1 + t.v.1 ∧ q.u.1 = m - k - 1 ∧ (∃ hqv : 0 < q.v.1,
          t.u.1 = m - k ∧ t.v.1 = q.v.1 - 1 ∧ lowKind q.x = 1 ∧ t.x = q.x ∧
          bmul (.b ⟨1 + q.u.1 + k - q.v.1, by omega⟩) q.y = some t.y ∧
          (q.y = .e ⟨1 + q.u.1 + k - q.v.1, by omega⟩ ∨ ∃ j, q.y = .a j))) ∨
        (lowRho hk1 hkm q = (m + 2) * S ∧ q.u.1 = m - k - 1 ∧ q.v.1 = 0 ∧
          t.u.1 = m - k ∧ t.v.1 = 0 ∧ t.x = .a ⟨m - k, by omega⟩ ∧
          t.y = .c ⟨m - 1, by omega⟩) ∨
        (lowRho hk1 hkm q = S + t.u.1 * S + t.v.1 ∧ t.u.1 = q.u.1 ∧ lowKind q.x = 0 ∧
          ((0 < q.v.1 ∧ t.v.1 = q.v.1 - 1 ∧
              bmul q.x (.b ⟨q.u.1 + q.v.1, by omega⟩) = some t.x ∧ t.y = q.y) ∨
           (q.v.1 = 0 ∧ t.v.1 = 0 ∧ t.x = q.x ∧
              bmul (.a ⟨q.u.1 + k - q.v.1, by omega⟩) q.y = some t.y ∧
              ((∃ j, q.y = .e j) ∨ (∃ j, q.y = .b j))))) := lowSrc_char hk1 hkm q hqs
    have pU := p.u.2; have pV := p.v.2; have qU := q.u.2; have qV := q.v.2
    -- Distinguish `p`'s 4 classes (from `qChar` applied to `p`):
    have pRho :
        (lowRho hk1 hkm p = 0 ∧ p.u.1 = m - k - 1 ∧ p.v.1 = 0 ∧
          (∃ i, p.x = .b i) ∧ p.y = .e ⟨m, by omega⟩) ∨
        (lowRho hk1 hkm p = 1 + (p.v.1 - 1) ∧ p.u.1 = m - k - 1 ∧ 0 < p.v.1 ∧
          lowKind p.x = 1) ∨
        (lowRho hk1 hkm p = (m + 2) * S ∧ p.u.1 = m - k - 1 ∧ p.v.1 = 0 ∧
          p.x = .e ⟨m - k, by omega⟩ ∧ p.y = .c ⟨m - 1, by omega⟩) ∨
        (lowRho hk1 hkm p = S + p.u.1 * S + (p.v.1 - 1) ∧ lowKind p.x = 0 ∧
          (0 < p.v.1 ∨ p.v.1 = 0)) := by
      rcases lowSrc_char hk1 hkm p hps with
        ⟨r1, r2, r3, _, _, rtx, rty⟩ | ⟨r1, r2, ⟨r3, _, r5, r6, _⟩⟩ |
        ⟨r1, r2, r3, _, _, rtx, rty⟩ |
        ⟨r1, r2, r3, ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩⟩
      · have hxy : (∃ i, p.x = Bas.b i) ∧ p.y = Bas.e ⟨m, by omega⟩ := by
          have hn : ¬ 0 < p.v.1 := by omega
          rcases p with ⟨pu, pv, px, py, phx, phy⟩
          have hpy : (bSrc py).1 = 1 + pu.1 + k - pv.1 := phy
          dsimp only at r1 r2 r3 hn ⊢
          have hmul : 0 < (m + 2) * (k + 2) := Nat.mul_pos (by omega) (by omega)
          cases px <;> cases py <;> simp [isLowSrc, hn] at hps
          all_goals try (exfalso; dsimp only [lowRho, lowKind] at r1; simp only [Nat.zero_ne_one, hn, ↓reduceIte] at r1; omega)
          exact ⟨⟨_, rfl⟩, congrArg Bas.e (Fin.ext (by dsimp [bSrc] at hpy ⊢; omega))⟩
        exact Or.inl ⟨r1, r2, r3, hxy.1, hxy.2⟩
      · exact Or.inr (Or.inl ⟨by rw [r1, r5], r2, r3, r6⟩)
      · have hxy : p.x = Bas.e ⟨m - k, by omega⟩ ∧ p.y = Bas.c ⟨m - 1, by omega⟩ := by
          have hn : ¬ 0 < p.v.1 := by omega
          rcases p with ⟨pu, pv, px, py, phx, phy⟩
          have hpx : (bTgt px).1 = 1 + pu.1 + pv.1 := phx
          have hpy : (bSrc py).1 = 1 + pu.1 + k - pv.1 := phy
          dsimp only at r1 r2 r3 hn ⊢
          cases px <;> cases py <;> simp [isLowSrc, hn] at hps
          all_goals first
            | exact ⟨congrArg Bas.e (Fin.ext (by dsimp [bTgt] at hpx ⊢; omega)),
                congrArg Bas.c (Fin.ext (by dsimp [bSrc] at hpy ⊢; omega))⟩
            | (exfalso
               have h1 : pu.1 * (k + 2) ≤ m * (k + 2) := Nat.mul_le_mul_right _ (by have := pu.2; omega)
               have h2 : (m + 2) * (k + 2) = m * (k + 2) + 2 * (k + 2) := Nat.add_mul m 2 (k + 2)
               dsimp only [lowRho, lowKind, lowTgt] at r1
               simp only [Nat.zero_ne_one, hn, ↓reduceIte, ↓reduceDIte] at r1
               omega)
        exact Or.inr (Or.inr (Or.inl ⟨r1, r2, r3, hxy.1, hxy.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [r1, r2, h2], r3, Or.inl h1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [r1, r2, h2, h1], r3, Or.inr h1⟩))
    rcases pRho with ⟨rp, hpu, hpv, ⟨i, hpx⟩, hpy⟩ |
        ⟨rp, hpu, hpv, hpk⟩ | ⟨rp, hpu, hpv, hpx, hpy⟩ | ⟨rp, hpk, hpv_c⟩
    · -- p has lowRho = 0!
      rcases qChar with ⟨rq, hqu, hqv, _, _, _, _⟩ | ⟨rq, _⟩ | ⟨rq, _⟩ | ⟨rq, _⟩
      · exfalso; apply hne
        have hqn : ¬ 0 < q.v.1 := by omega
        have hqxy : (∃ j, q.x = Bas.b j) ∧ (∃ l, q.y = Bas.e l) := by
          cases gx : q.x <;> cases gy : q.y <;> simp [isLowSrc, hqn, gx, gy] at hqs
          all_goals first
            | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
            | (exfalso; rcases q with ⟨qu, qv, qx, qy, qhx, qhy⟩
               dsimp only at gx gy hqn rq; subst gx; subst gy
               dsimp only [lowRho, lowKind] at rq
               simp only [Nat.zero_ne_one, hqn, ↓reduceIte] at rq
               have : 0 < (m + 2) * (k + 2) := Nat.mul_pos (by omega) (by omega); omega)
        rcases hqxy with ⟨⟨j, hj⟩, ⟨l, hl⟩⟩
        have hxe : p.x = q.x := by
          have h1 := p.hx; have h2 := q.hx; rw [hpx] at h1; rw [hj] at h2
          rw [hpx, hj]; exact congrArg Bas.b (Fin.ext (by dsimp [bTgt] at h1 h2; omega))
        have hye : p.y = q.y := by
          have h2 := q.hy; rw [hl] at h2; rw [hpy, hl]
          exact congrArg Bas.e (Fin.ext (by dsimp [bSrc] at h2 ⊢; omega))
        exact qidx_ext (Fin.ext (by omega)) (Fin.ext (by omega)) hxe hye
      · omega
      · rw [rp, rq]; exact Nat.mul_pos (by omega) (by omega)
      · rw [rp, rq]; omega
    · -- p is CD(v >= 1): rho = 1 + (p.v - 1)
      rcases qChar with ⟨rq, _, _, htu', htv', htx, hty⟩ |
          ⟨rq, hqu, ⟨hqv, htu', htv', _, htx, hqb, _⟩⟩ | ⟨rq, _⟩ | ⟨rq, htu', hqk, _⟩
      · -- Can p hit CD0's t = (m-k, 0, c_{m-k}, e_m)?
        exfalso
        rcases hhit with ⟨_, e1, _⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, e1, _⟩ | ⟨_, _, e2, _, _⟩
        · omega
        · have hno : ∀ {j : Fin m} {y : Bas m} {l : Fin (m + 1)}, bmul (Bas.b j) y ≠ some (Bas.e l) := by
              intro j y l h; cases y <;> try cases h
              · rw [bmul_e_right] at h; split_ifs at h; cases h
              · dsimp only [bmul] at h; split_ifs at h; cases h
          exact hno (hty ▸ hb)
        · omega
        · omega
      · -- Both p and q in CD(v >= 1): t.u = m - k = p.u + 1
        rcases hhit with ⟨_, e1, _⟩ | ⟨_, _, e2, hx', hb⟩ | ⟨_, e1, _⟩ | ⟨_, _, e2, _, _⟩
        · omega
        · exfalso; apply hne
          have hve : p.v = q.v := Fin.ext (by omega)
          have hue : p.u = q.u := Fin.ext (by omega)
          have hxe : p.x = q.x := hx'.trans htx
          have hidx : (⟨1 + p.u.1 + k - p.v.1, by omega⟩ : Fin m) =
              ⟨1 + q.u.1 + k - q.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hb
          have hye : p.y = q.y := bmul_b_right_inj hb hqb (by rw [p.hy]; dsimp; omega) q.hy
          exact qidx_ext hue hve hxe hye
        · omega
        · omega
      · rw [rp, rq]; dsimp only [S]
        have : 1 * (k + 2) ≤ (m + 2) * (k + 2) := Nat.mul_le_mul_right _ (by omega)
        omega
      · rw [rp, rq]; omega
    · -- p is D0: hits ONLY its own target (m-k, 0, a_{m-k}, c_{m-1})!
      exfalso
      rcases hhit with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, e1, e2, ha, hy'⟩
      · omega
      · omega
      · rw [hpy] at hb; simp [bmul] at hb
      · rcases qChar with ⟨_, _, _, _, _, htx, _⟩ | ⟨_, _, ⟨_, _, _, hqk, htx, _, _⟩⟩ |
            ⟨rq, hqu, hqv, _, _, _, _⟩ | ⟨_, htu', _, _⟩
        · rw [hpx, bmul_e_left] at ha; split_ifs at ha; rw [htx] at ha; cases ha
        · rw [hpx, bmul_e_left] at ha; split_ifs at ha
          rw [Option.some.injEq] at ha; rw [← htx, ← ha] at hqk; simp [lowKind] at hqk
        · apply hne
          have hqn : ¬ 0 < q.v.1 := by omega
          have hqec : (∃ i, q.x = .e i) ∧ (∃ j, q.y = .c j) := by
            rcases q with ⟨qu, qv, qx, qy, qhx, qhy⟩
            dsimp only at hqn rq ⊢
            cases qx <;> cases qy <;> simp [isLowSrc, hqn] at hqs
            all_goals first
              | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
              | (exfalso
                 dsimp only [S] at rq
                 have h1 : qu.1 * (k + 2) ≤ m * (k + 2) := Nat.mul_le_mul_right _ (by have := qu.2; omega)
                 have h2 : (m + 2) * (k + 2) = m * (k + 2) + 2 * (k + 2) := Nat.add_mul m 2 (k + 2)
                 dsimp only [lowRho, lowKind, lowTgt] at rq
                 simp only [Nat.zero_ne_one, hqn, ↓reduceIte, ↓reduceDIte] at rq; omega)
          rcases hqec with ⟨⟨i, gx⟩, ⟨j, gy⟩⟩
          have hi : i.1 = 1 + q.u.1 + q.v.1 := by have h := q.hx; rw [gx] at h; exact h
          have hj : j.1 + 1 = 1 + q.u.1 + k - q.v.1 := by have h := q.hy; rw [gy] at h; exact h
          have hqx : p.x = q.x :=
            hpx.trans ((congrArg Bas.e (Fin.ext (by dsimp; omega))).trans gx.symm)
          have hqy : p.y = q.y :=
            hpy.trans ((congrArg Bas.c (Fin.ext (by dsimp; omega))).trans gy.symm)
          exact qidx_ext (Fin.ext (by omega)) (Fin.ext (by omega)) hqx hqy
        · omega
    · -- p is AB (lowKind p.x = 0): rho = S + p.u * S + (p.v - 1), and t.u >= p.u!
      rcases qChar with ⟨_, _, _, htu', htv', htx, hty⟩ |
          ⟨_, _, ⟨_, htu', _, hqk, htx, _, _⟩⟩ | ⟨rq, _⟩ | ⟨rq, htu', hqk, hqcases⟩
      · -- Can AB hit CD0's t = (m-k, 0, c_{m-k}, e_m)?
        exfalso
        rcases hhit with ⟨_, e1, _⟩ | ⟨_, _, _, hx', hb⟩ | ⟨_, e1, _⟩ | ⟨_, _, _, ha, _⟩
        · omega
        · have hno : ∀ {j : Fin m} {y : Bas m} {l : Fin (m + 1)}, bmul (Bas.b j) y ≠ some (Bas.e l) := by
              intro j y l h; cases y <;> try cases h
              · rw [bmul_e_right] at h; split_ifs at h; cases h
              · dsimp only [bmul] at h; split_ifs at h; cases h
          exact hno (hty ▸ hb)
        · omega
        · have hax : ∃ l, t.x = Bas.a l := by
            cases gx : p.x <;> rw [gx] at hpk ha <;> try cases hpk
            · rw [bmul_e_left] at ha; split_ifs at ha; exact ⟨_, (Option.some.inj ha).symm⟩
            · cases ha
          rcases hax with ⟨l, hl⟩; cases htx.symm.trans hl
      · -- Can AB hit CD(v>=1)'s t (with t.u = m-k, lowKind t.x = 1)?
        exfalso
        rcases hhit with ⟨_, e1, _⟩ | ⟨_, _, _, hx', _⟩ | ⟨_, e1, _⟩ | ⟨_, _, _, ha, _⟩
        · omega
        · have : lowKind q.x = 0 := by rw [← htx, ← hx']; exact hpk
          omega
        · omega
        · have hax : lowKind t.x = 0 := by
            cases gx : p.x <;> rw [gx] at hpk ha <;> try cases hpk
            · rw [bmul_e_left] at ha; split_ifs at ha; rw [← Option.some.inj ha]; rfl
            · cases ha
          have : lowKind q.x = 0 := htx ▸ hax; omega
      · rw [rp, rq]; dsimp only [S]
        have h1 : (p.u.1 + 1) * (k + 2) ≤ (m + 1) * (k + 2) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 : (m + 2) * (k + 2) = (m + 1) * (k + 2) + (k + 2) := Nat.succ_mul (m + 1) (k + 2)
        omega
      · -- Both p and q in AB:
        rcases hhit with ⟨hpv, e1, e2, hb, hy'⟩ | ⟨hpv, e1, e2, _, _⟩ |
            ⟨hpvk, e1, e2, hx', ha⟩ | ⟨hpvk, e1, e2, _, _⟩
        · -- term 1: t.u = p.u, t.v = p.v - 1 -> if q had v>0 then p = q! if q had v=0 then p.v=1, same rho, check!
          exfalso
          rcases hqcases with ⟨hqv, eqv, hqb, hty⟩ | ⟨hqv, eqv, htx, hqa, _⟩
          · apply hne
            have hue : p.u = q.u := Fin.ext (by omega)
            have hve : p.v = q.v := Fin.ext (by omega)
            have hidx : (⟨p.u.1 + p.v.1, by omega⟩ : Fin m) = ⟨q.u.1 + q.v.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hb
            exact qidx_ext hue hve (bmul_b_inj hpk hqk hb hqb) (hy'.trans hty)
          · -- t.x = q.x has lowKind 0, whereas bmul p.x (.b _) is .b or .c (lowKind 1)!
            have h1 : lowKind t.x = 1 := by
              cases gx : p.x <;> rw [gx] at hpk hb <;> try cases hpk
              · rw [bmul_e_left] at hb; split_ifs at hb; rw [← Option.some.inj hb]; rfl
              · dsimp only [bmul] at hb; split_ifs at hb; rw [← Option.some.inj hb]; rfl
            have : lowKind q.x = 1 := htx ▸ h1; omega
        · rw [rp, rq, e1, e2]; dsimp only [S]; rw [Nat.add_mul, Nat.one_mul]; omega
        · -- term 3: t.u = p.u, t.v = p.v
          by_cases hpv : 0 < p.v.1
          · rw [rp, rq, e1, e2]; omega
          · exfalso
            rcases hqcases with ⟨hqv, eqv, hqb, _⟩ | ⟨hqv, eqv, htx, hqa, _⟩
            · -- p.x = t.x has lowKind 0, whereas bmul q.x (.b _) has lowKind 1!
              have h1 : lowKind t.x = 1 := by
                cases gx : q.x <;> rw [gx] at hqk hqb <;> try cases hqk
                · rw [bmul_e_left] at hqb; split_ifs at hqb; rw [← Option.some.inj hqb]; rfl
                · dsimp only [bmul] at hqb; split_ifs at hqb; rw [← Option.some.inj hqb]; rfl
              have : lowKind p.x = 1 := hx'.symm ▸ h1; omega
            · apply hne
              have hue : p.u = q.u := Fin.ext (by omega)
              have hve : p.v = q.v := Fin.ext (by omega)
              have hidx : (⟨p.u.1 + k - p.v.1, by omega⟩ : Fin m) =
                  ⟨q.u.1 + k - q.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at ha
              exact qidx_ext hue hve (hx'.trans htx)
                (bmul_a_right_inj ha hqa (by rw [p.hy]; dsimp; try omega) (by rw [q.hy]; dsimp; try omega))
        · rw [rp, rq, e1, e2]; dsimp only [S]; rw [Nat.add_mul, Nat.one_mul]; omega

/-- Pivot predicate, target map `τ`, and additive rank `ρ` for `dHigh k` (`1 ≤ k < m`). -/
def isHighSrc {m k : ℕ} (p : QIdx m (k - 1)) : Bool :=
  if 0 < p.u.1 then
    match p.x with
    | .e _ | .a _ => true
    | .b _ | .c _ =>
      (if p.v.1 = k - 1 then true else false) && (match p.y with | .e _ | .b _ => true | _ => false)
  else
    match p.x, p.y with
    | .e _, .e _ | .e _, .a _ | .a _, .e _ | .a _, .a _ => true
    | .e _, .b _ | .e _, .c _ | .b _, .e _ | .b _, .b _ => (if p.v.1 = k - 1 then true else false)
    | _, _ => false

def highTgt' {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (p : QIdx m (k - 1)) : QIdx m k :=
  have _hpu : p.u.1 < m - (k - 1) := p.u.2
  have _hpv : p.v.1 < k - 1 + 1 := p.v.2
  if hu : 0 < p.u.1 then
    if lowKind p.x = 0 then
      let bx : Bas m := match p.x with
        | .e _ => .b ⟨p.u.1 + p.v.1, by omega⟩
        | _ => .c ⟨p.u.1 + p.v.1 - 1, by omega⟩
      ⟨⟨p.u.1 - 1, by omega⟩, ⟨p.v.1, by omega⟩, bx, p.y,
        by dsimp only [bx]; cases p.x <;> dsimp only [bTgt, Fin.val_castSucc, Fin.val_succ] <;> omega,
        by rw [p.hy]; dsimp only; omega⟩
    else
      if hp : 0 < p.u.1 + (k - 1) - p.v.1 then
        let ay : Bas m := match p.y with
          | .e _ => .a ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩
          | _ => .c ⟨p.u.1 + (k - 1) - p.v.1 - 1, by omega⟩
        ⟨⟨p.u.1 - 1, by omega⟩, ⟨p.v.1 + 1, by omega⟩, p.x, ay,
          by rw [p.hx]; dsimp only; omega,
          by dsimp only [ay]; cases p.y <;> dsimp only [bSrc, Fin.val_castSucc, Fin.val_succ] <;> omega⟩
      else qTopIdx hkm ⟨0, by omega⟩ ⟨0, by omega⟩
  else
    let by_ : Bas m := match p.y with
      | .e _ => .b ⟨1 + (k - 1) - p.v.1, by omega⟩
      | _ => .c ⟨1 + (k - 1) - p.v.1, by omega⟩
    let ax : Bas m := match p.x with
      | .e _ => .a ⟨k, hkm⟩
      | _ => .c ⟨k, hkm⟩
    if (match p.y with | .e _ | .a _ => lowKind p.x == 0 | _ => false) = true then
      ⟨⟨0, by omega⟩, ⟨p.v.1, by omega⟩, p.x, by_,
        by rw [p.hx]; dsimp only; omega,
        by dsimp only [by_]; cases p.y <;> dsimp only [bSrc, Fin.val_succ] <;> omega⟩
    else if hvk : p.v.1 = k - 1 then
      ⟨⟨0, by omega⟩, ⟨k, by omega⟩, ax, p.y,
        by dsimp only [ax]; cases p.x <;> dsimp only [bTgt, Fin.val_succ] <;> omega,
        by rw [p.hy]; dsimp only; omega⟩
    else qTopIdx hkm ⟨0, by omega⟩ ⟨0, by omega⟩

def highRho {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (p : QIdx m (k - 1)) : ℕ :=
  let t := highTgt' hk1 hkm p
  if p.u.1 = 0 ∧ (match p.x, p.y with | .b _, .e _ => true | _, _ => false) = true then 0
  else 1 + t.u.1 * (k + 2) + t.v.1

lemma card_highSrc {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (Finset.univ.filter (fun p : QIdx m (k - 1) => isHighSrc p = true)).card =
      4 * ((2 * k + 1) * m - 2 * k ^ 2) := by
  let fiber (u : Fin (m - (k - 1))) (v : Fin (k - 1 + 1)) : Finset (QIdx m (k - 1)) :=
    Finset.univ.filter fun p : QIdx m (k - 1) => p.u = u ∧ p.v = v ∧ isHighSrc p = true
  have hpart : (Finset.univ.filter (fun p : QIdx m (k - 1) => isHighSrc p = true)).card =
      ∑ u : Fin (m - (k - 1)), ∑ v : Fin (k - 1 + 1), (fiber u v).card := by
    simp_rw [fiber, Finset.card_filter]
    rw [Finset.sum_comm]; conv_rhs => arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p.v]
    · rw [Finset.sum_eq_single p.u]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv; refine Finset.sum_eq_zero fun u _ => by simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpart]
  have hfib : ∀ (u : Fin (m - (k - 1))) (v : Fin (k - 1 + 1)), (fiber u v).card =
      if u.1 = 0 then 4 + (if v.1 = k - 1 then 4 else 0)
      else (if u.1 = m - k ∧ v.1 = 0 then 6 else 8) +
        (if v.1 = k - 1 then (if u.1 = m - k then 2 else 4) else 0) := by
    intro u v
    let i := 1 + u.1 + v.1
    let j := 1 + u.1 + (k - 1) - v.1
    let eq : { p : QIdx m (k - 1) // p ∈ fiber u v } ≃
        { xy : { x : Bas m // (bTgt x).1 = i } × { y : Bas m // (bSrc y).1 = j } //
          isHighSrc ⟨u, v, xy.1.1, xy.2.1, xy.1.2, xy.2.2⟩ = true } :=
      { toFun := fun ⟨p, hp⟩ =>
          ⟨(⟨p.x, by rcases (Finset.mem_filter.mp hp).2 with ⟨hu, hv, _⟩; subst hu; subst hv; exact p.hx⟩,
            ⟨p.y, by rcases (Finset.mem_filter.mp hp).2 with ⟨hu, hv, _⟩; subst hu; subst hv; exact p.hy⟩),
           by rcases p with ⟨_, _, _, _, _, _⟩; rcases (Finset.mem_filter.mp hp).2 with ⟨rfl, rfl, hs⟩; exact hs⟩
        invFun := fun ⟨⟨x, y⟩, hs⟩ =>
          ⟨⟨u, v, x.1, y.1, x.2, y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, hs⟩⟩
        left_inv := fun ⟨p, hp⟩ => by
          rcases p with ⟨_, _, _, _, _, _⟩; rcases (Finset.mem_filter.mp hp).2 with ⟨rfl, rfl, _⟩; rfl
        right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr eq]
    have countPair : ∀ (S : Finset (Bas m × Bas m)),
        (∀ x y (hx : (bTgt x).1 = i) (hy : (bSrc y).1 = j),
          isHighSrc (m := m) (k := k) ⟨u, v, x, y, hx, hy⟩ = true ↔ (x, y) ∈ S) →
        (∀ xy ∈ S, (bTgt xy.1).1 = i ∧ (bSrc xy.2).1 = j) →
        Fintype.card { xy : { x : Bas m // (bTgt x).1 = i } ×
          { y : Bas m // (bSrc y).1 = j } //
          isHighSrc ⟨u, v, xy.1.1, xy.2.1, xy.1.2, xy.2.2⟩ = true } = S.card := fun S h1 h2 => by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨x, y⟩, hs⟩ => ⟨(x.1, y.1), (h1 x.1 y.1 x.2 y.2).mp hs⟩
          invFun := fun ⟨⟨x, y⟩, hs⟩ =>
            ⟨(⟨x, (h2 (x, y) hs).1⟩, ⟨y, (h2 (x, y) hs).2⟩),
             (h1 x y (h2 (x, y) hs).1 (h2 (x, y) hs).2).mpr hs⟩
          left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let eA : Bas m := .e ⟨i, by omega⟩
    let aA : Bas m := .a ⟨i - 1, by omega⟩
    let cA : Bas m := .c ⟨i - 1, by omega⟩
    let eB : Bas m := .e ⟨j, by omega⟩
    let bB : Bas m := .b ⟨j - 1, by omega⟩
    let cB : Bas m := .c ⟨j - 1, by omega⟩
    by_cases hu0 : u.1 = 0
    · have hun : ¬ 0 < u.1 := by omega
      have hjm : j < m := by omega
      let aB : Bas m := .a ⟨j, hjm⟩
      let S0 : Finset (Bas m × Bas m) := ({eA, aA} : Finset _) ×ˢ ({eB, aB} : Finset _)
      by_cases hvk : v.1 = k - 1
      · simp only [hu0, hvk, ↓reduceIte]
        have him : i < m := by omega
        let bA : Bas m := .b ⟨i, him⟩
        let S1 : Finset (Bas m × Bas m) := {(eA, bB), (eA, cB), (bA, eB), (bA, bB)}
        refine (countPair (S0 ∪ S1)
          (fun x y hx hy => by
            cases x <;> cases y <;>
              simp [isHighSrc, hun, hvk, S0, S1, eA, aA, bA, eB, bB, cB, aB, bTgt, bSrc,
                Fin.ext_iff] at hx hy ⊢ <;> omega)
          (fun xy hxy => by
            simp only [S0, S1, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
              Finset.mem_singleton] at hxy
            rcases xy with ⟨x1, y1⟩; simp only [Prod.mk.injEq] at hxy; rcases hxy with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [eA, aA, bA, eB, bB, cB, aB, bTgt, bSrc] <;> omega)).trans ?_
        rw [Finset.card_union_of_disjoint
            (Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 => by
            simp only [S0, S1, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
              Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨rfl | rfl, rfl | rfl⟩ <;>
              rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              dsimp only [eA, aA, bA, eB, aB, bB, cB] at h <;> cases h)]
        simp [S0, S1, Finset.card_product, eA, aA, bA, eB, bB, cB, aB]
      · simp only [hu0, hvk, ↓reduceIte, add_zero]
        refine (countPair S0
          (fun x y hx hy => by
            cases x <;> cases y <;>
              simp [isHighSrc, hun, hvk, S0, eA, aA, eB, aB, bTgt, bSrc,
                Fin.ext_iff] at hx hy ⊢ <;> omega)
          (fun xy hxy => by
            simp only [S0, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
            rcases xy with ⟨x1, y1⟩; rcases hxy with ⟨rfl | rfl, rfl | rfl⟩ <;>
              simp [eA, aA, eB, aB, bTgt, bSrc] <;> omega)).trans
          (by simp [S0, Finset.card_product, eA, aA, eB, aB])
    · have hup : 0 < u.1 := by omega
      let RB : Finset (Bas m) := if h : j < m then {eB, bB, cB, .a ⟨j, h⟩} else {eB, bB, cB}
      have hRB_mem : ∀ y : Bas m, y ∈ RB ↔ (bSrc y).1 = j := fun y => by
        dsimp only [RB]; split_ifs with h <;> cases y <;>
          simp [eB, bB, cB, bSrc, Fin.ext_iff] <;> omega
      have hRB_card : RB.card = if u.1 = m - k ∧ v.1 = 0 then 3 else 4 := by
        have hiff : j < m ↔ ¬ (u.1 = m - k ∧ v.1 = 0) := by omega
        dsimp only [RB]; split_ifs with h1 h2 h3
        · exact absurd h2 (hiff.mp h1)
        · simp [eB, bB, cB]
        · simp [eB, bB, cB]
        · exact absurd (hiff.mpr h3) h1
      let S0 : Finset (Bas m × Bas m) := ({eA, aA} : Finset _) ×ˢ RB
      have hS0 : S0.card = if u.1 = m - k ∧ v.1 = 0 then 6 else 8 := by
        rw [Finset.card_product, hRB_card]
        have h2 : ({eA, aA} : Finset (Bas m)).card = 2 := by simp [eA, aA]
        rw [h2]; split_ifs <;> rfl
      by_cases hvk : v.1 = k - 1
      · by_cases hum : u.1 = m - k
        · simp only [hum, true_and, hvk, ↓reduceIte]
          let S1 : Finset (Bas m × Bas m) := {(cA, eB), (cA, bB)}
          refine (countPair (S0 ∪ S1)
            (fun x y hx hy => by
              simp only [S0, S1, Finset.mem_union, Finset.mem_product, hRB_mem]
              cases x <;> cases y <;>
                simp [isHighSrc, hup, hvk, eA, aA, cA, eB, bB, bTgt, bSrc,
                  Fin.ext_iff] at hx hy ⊢ <;> omega)
            (fun xy hxy => by
              rcases xy with ⟨x1, y1⟩
              simp only [S0, S1, Finset.mem_union, Finset.mem_product, hRB_mem, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq] at hxy
              rcases hxy with ⟨rfl | rfl, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by simp [eA, bTgt], h2⟩
              · exact ⟨by simp [aA, bTgt]; omega, h2⟩
              · exact ⟨by simp [cA, bTgt]; omega, by simp [eB, bSrc]⟩
              · exact ⟨by simp [cA, bTgt]; omega, by simp [bB, bSrc]; omega⟩)).trans ?_
          rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 => by
              simp only [S0, S1, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at h1 h2
              rcases h1 with ⟨rfl | rfl, _⟩ <;> rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [eA, aA, cA] at h <;> cases h),
            hS0]
          have h2 : S1.card = 2 := by simp [S1, eB, bB]
          rw [h2]; simp only [hum, hvk, true_and, show m - k ≠ 0 by omega, ↓reduceIte]
        · simp only [hu0, hvk, hum, false_and, ↓reduceIte]
          have him : i < m := by omega
          let bA : Bas m := .b ⟨i, him⟩
          let S1 : Finset (Bas m × Bas m) := ({bA, cA} : Finset _) ×ˢ ({eB, bB} : Finset _)
          refine (countPair (S0 ∪ S1)
            (fun x y hx hy => by
              simp only [S0, S1, Finset.mem_union, Finset.mem_product, hRB_mem]
              cases x <;> cases y <;>
                simp [isHighSrc, hup, hvk, eA, aA, bA, cA, eB, bB, bTgt, bSrc,
                  Fin.ext_iff] at hx hy ⊢ <;> omega)
            (fun xy hxy => by
              simp only [S0, S1, Finset.mem_union, Finset.mem_product, hRB_mem, Finset.mem_insert,
                Finset.mem_singleton] at hxy
              rcases xy with ⟨x1, y1⟩
              rcases hxy with ⟨rfl | rfl, h2⟩ | ⟨rfl | rfl, rfl | rfl⟩
              · exact ⟨by simp [eA, bTgt], h2⟩
              · exact ⟨by simp [aA, bTgt]; omega, h2⟩
              all_goals exact ⟨by simp [bA, cA, bTgt]; try omega, by simp [eB, bB, bSrc]; try omega⟩)).trans ?_
          rw [Finset.card_union_of_disjoint
              (Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 => by
              simp only [S0, S1, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with ⟨rfl | rfl, _⟩ <;> rcases h2 with ⟨h | h, _⟩ <;> dsimp only [eA, aA, bA, cA] at h <;> cases h), hS0]
          simp [hum, S1, Finset.card_product, bA, cA, eB, bB]
      · simp only [hu0, hvk, ↓reduceIte, add_zero]
        refine (countPair S0
          (fun x y hx hy => by
            simp only [S0, Finset.mem_product, hRB_mem]
            cases x <;> cases y <;>
              simp [isHighSrc, hup, hvk, eA, aA, bTgt, bSrc, Fin.ext_iff] at hx hy ⊢ <;> omega)
          (fun xy hxy => by
            simp only [S0, Finset.mem_product, hRB_mem, Finset.mem_insert,
              Finset.mem_singleton] at hxy
            rcases xy with ⟨x1, y1⟩; rcases hxy with ⟨rfl | rfl, h2⟩ <;> simp [eA, aA, bTgt, h2] ; omega)).trans hS0
  simp_rw [hfib]
  have hrow : ∀ u : Fin (m - (k - 1)),
      (∑ v : Fin (k - 1 + 1), if u.1 = 0 then 4 + (if v.1 = k - 1 then 4 else 0)
        else (if u.1 = m - k ∧ v.1 = 0 then 6 else 8) +
          (if v.1 = k - 1 then (if u.1 = m - k then 2 else 4) else 0)) =
      if u.1 = 0 then 4 * k + 4
      else if u.1 = m - k then 8 * k else 8 * k + 4 := fun u => by
    let vm : Fin (k - 1 + 1) := ⟨k - 1, by omega⟩
    let v0 : Fin (k - 1 + 1) := ⟨0, by omega⟩
    have hvm : ∀ v : Fin (k - 1 + 1), (v.1 = k - 1) ↔ v = vm :=
      fun v => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hv0 : ∀ v : Fin (k - 1 + 1), (v.1 = 0) ↔ v = v0 :=
      fun v => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hkk : k - 1 + 1 = k := by omega
    simp_rw [hvm, hv0]
    by_cases hu0 : u.1 = 0
    · simp only [hu0, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, hkk]; omega
    · by_cases hum : u.1 = m - k
      · simp only [hu0, ↓reduceIte]; simp only [hum, true_and, ↓reduceIte, Finset.sum_add_distrib]
        have h1 : ∀ x : Fin (k - 1 + 1),
            (if x = v0 then 6 else 8) + (if x = v0 then 2 else 0) = 8 :=
          fun x => by split_ifs <;> rfl
        have hs : (∑ x : Fin (k - 1 + 1), ((if x = v0 then 6 else 8) +
            (if x = v0 then 2 else 0))) = ∑ _ : Fin (k - 1 + 1), 8 :=
          Finset.sum_congr rfl fun x _ => h1 x
        rw [Finset.sum_add_distrib] at hs
        have hvm' : (∑ v : Fin (k - 1 + 1), if v = vm then 2 else 0) = 2 := by simp
        have hv0' : (∑ x : Fin (k - 1 + 1), if x = v0 then 2 else 0) = 2 := by simp
        have hsum8 : (∑ _ : Fin (k - 1 + 1), 8) = 8 * k := by simp; omega
        rw [hv0', hsum8] at hs; rw [hvm']; omega
      · simp only [hu0, hum, false_and, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
          hkk]; omega
  simp_rw [hrow]
  have hadd : ∀ u : Fin (m - (k - 1)),
      (if u.1 = 0 then 4 * k + 4 else if u.1 = m - k then 8 * k else 8 * k + 4) +
      ((if u = ⟨0, by omega⟩ then 4 * k else 0) +
        (if u = ⟨m - k, by omega⟩ then 4 else 0)) = 8 * k + 4 := fun u => by
    simp only [Fin.ext_iff]; split_ifs <;> omega
  have hs : (∑ u : Fin (m - (k - 1)),
      ((if u.1 = 0 then 4 * k + 4 else if u.1 = m - k then 8 * k else 8 * k + 4) +
       ((if u = ⟨0, by omega⟩ then 4 * k else 0) +
        (if u = ⟨m - k, by omega⟩ then 4 else 0)))) =
      ∑ _ : Fin (m - (k - 1)), (8 * k + 4) :=
    Finset.sum_congr rfl fun u _ => hadd u
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hs
  have hsub : 2 * k ^ 2 ≤ (2 * k + 1) * m := by nlinarith
  have hlen : m - (k - 1) = m + 1 - k := by omega
  rw [hlen] at hs ⊢
  have htot : ∀ (tot : ℕ), tot + (4 * k + 4) = (m + 1 - k) * (8 * k + 4) →
      tot = 4 * ((2 * k + 1) * m - 2 * k ^ 2) := fun tot ht => by
    zify [hsub, show k ≤ m + 1 by omega] at ht ⊢
    linarith [show ((m : ℤ) + 1 - k) * (8 * k + 4) =
      4 * ((2 * k + 1) * m - 2 * k ^ 2) + (4 * k + 4) by ring]
  exact htot _ hs

lemma highSrc_char {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (q : QIdx m (k - 1)) (hqs : isHighSrc q = true)
    (_hqu : q.u.1 < m - (k - 1) := q.u.2) (_hqv : q.v.1 < k - 1 + 1 := q.v.2) :
      (highRho hk1 hkm q = 0 ∧ q.u.1 = 0 ∧ q.v.1 = k - 1 ∧
        q.x = .b ⟨k, hkm⟩ ∧ q.y = .e ⟨1, by omega⟩ ∧
        (highTgt' hk1 hkm q).u.1 = 0 ∧ (highTgt' hk1 hkm q).v.1 = k ∧ (highTgt' hk1 hkm q).x = .c ⟨k, hkm⟩ ∧ (highTgt' hk1 hkm q).y = .e ⟨1, by omega⟩) ∨
      (highRho hk1 hkm q = 1 + (highTgt' hk1 hkm q).u.1 * (k + 2) + (highTgt' hk1 hkm q).v.1 ∧
        ((∃ _ : 0 < q.u.1, lowKind q.x = 0 ∧ (highTgt' hk1 hkm q).u.1 = q.u.1 - 1 ∧ (highTgt' hk1 hkm q).v.1 = q.v.1 ∧
            bmul q.x (.b ⟨q.u.1 + q.v.1, by omega⟩) = some (highTgt' hk1 hkm q).x ∧ (highTgt' hk1 hkm q).y = q.y) ∨
         (∃ _ : 0 < q.u.1, lowKind q.x = 1 ∧ q.v.1 = k - 1 ∧ (highTgt' hk1 hkm q).u.1 = q.u.1 - 1 ∧ (highTgt' hk1 hkm q).v.1 = k ∧
            (highTgt' hk1 hkm q).x = q.x ∧ bmul (.a ⟨q.u.1 + (k - 1) - q.v.1, by omega⟩) q.y = some (highTgt' hk1 hkm q).y) ∨
         (∃ _ : q.u.1 = 0, lowKind q.x = 0 ∧ (highTgt' hk1 hkm q).u.1 = 0 ∧ (highTgt' hk1 hkm q).v.1 = q.v.1 ∧ (highTgt' hk1 hkm q).x = q.x ∧
            bmul (.b ⟨1 + q.u.1 + (k - 1) - q.v.1, by omega⟩) q.y = some (highTgt' hk1 hkm q).y) ∨
         (∃ _ : q.u.1 = 0, ∃ _ : q.v.1 = k - 1, (highTgt' hk1 hkm q).u.1 = 0 ∧ (highTgt' hk1 hkm q).v.1 = k ∧
            bmul q.x (.a ⟨1 + q.u.1 + q.v.1, by omega⟩) = some (highTgt' hk1 hkm q).x ∧ (highTgt' hk1 hkm q).y = q.y ∧
            ((q.x = .e ⟨k, by omega⟩ ∧ (q.y = .b ⟨0, by omega⟩ ∨ q.y = .c ⟨0, by omega⟩)) ∨
             (q.x = .b ⟨k, hkm⟩ ∧ q.y = .b ⟨0, by omega⟩))))) := by
  have hqx := q.hx; have hqy := q.hy; have hqu := q.u.2; have hqv := q.v.2
  set t := highTgt' hk1 hkm q with ht_def
  by_cases hu : 0 < q.u.1
  · have hr : highRho hk1 hkm q = 1 + t.u.1 * (k + 2) + t.v.1 := by
      dsimp only [highRho, t]; rw [if_neg fun g => by omega]
    by_cases hk0 : lowKind q.x = 0
    · have htu : t.u.1 = q.u.1 - 1 := by dsimp only [t, highTgt']; rw [dif_pos hu, if_pos hk0]
      have htv : t.v.1 = q.v.1 := by dsimp only [t, highTgt']; rw [dif_pos hu, if_pos hk0]
      have hty : t.y = q.y := by dsimp only [t, highTgt']; rw [dif_pos hu, if_pos hk0]
      have hbm : bmul q.x (.b ⟨q.u.1 + q.v.1, by omega⟩) = some (highTgt' hk1 hkm q).x := by
        clear hr htu htv hty ht_def t
        rcases q with ⟨qu, qv, qx, qy, qhx, qhy⟩
        dsimp only at hu hk0 hqx ⊢
        cases qx with
        | e i =>
          dsimp only [highTgt', lowKind]; rw [dif_pos hu]; simp only [↓reduceIte]
          rw [bmul_e_left, if_pos (Fin.ext (by dsimp [bTgt, bSrc] at hqx ⊢; omega))]
        | a i =>
          have hix : i.1 + 1 = 1 + qu.1 + qv.1 := hqx
          dsimp only [highTgt', lowKind]; rw [dif_pos hu]; simp only [↓reduceIte, bmul]
          have hc : i = ⟨qu.1 + qv.1, by omega⟩ ∧ 0 < i.1 :=
            ⟨Fin.ext (by dsimp; omega), by omega⟩
          rw [dif_pos hc]; exact congrArg some (congrArg Bas.c (Fin.ext (by dsimp; omega)))
        | b _ => cases hk0
        | c _ => cases hk0
      exact Or.inr ⟨hr, Or.inl ⟨hu, hk0, htu, htv, hbm, hty⟩⟩
    · have hinfo : lowKind q.x = 1 ∧ q.v.1 = k - 1 ∧
          ((∃ j, q.y = .e j) ∨ (∃ j, q.y = .b j)) := by
        cases gx : q.x <;> cases gy : q.y <;>
          simp [isHighSrc, hu, lowKind, gx, gy] at hk0 hqs ⊢ <;> exact hqs
      rcases hinfo with ⟨hk1x, hvk, hyc⟩
      have hp0 : 0 < q.u.1 + (k - 1) - q.v.1 := by omega
      have htu : t.u.1 = q.u.1 - 1 := by
        dsimp only [t, highTgt']; rw [dif_pos hu, if_neg hk0, dif_pos hp0]
      have htv : t.v.1 = k := by
        dsimp only [t, highTgt']; rw [dif_pos hu, if_neg hk0, dif_pos hp0]; dsimp only; omega
      have htx : t.x = q.x := by
        dsimp only [t, highTgt']; rw [dif_pos hu, if_neg hk0, dif_pos hp0]
      have hi_lt : q.u.1 + (k - 1) - q.v.1 < m := by clear htu htv htx; omega
      have hbm : bmul (.a ⟨q.u.1 + (k - 1) - q.v.1, hi_lt⟩) q.y =
          some (highTgt' hk1 hkm q).y := by
        clear hr htu htv htx ht_def t
        rcases q with ⟨qu, qv, qx, qy, qhx, qhy⟩
        dsimp only at hu hk0 hvk hp0 hyc hqy ⊢
        rcases hyc with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · dsimp only [highTgt']; rw [dif_pos hu, if_neg hk0, dif_pos hp0]; dsimp only
          rw [bmul_e_right, if_pos (Fin.ext (by dsimp [bTgt, bSrc] at hqy ⊢; omega))]
        · have hjy : j.1 + 1 = 1 + qu.1 + (k - 1) - qv.1 := hqy
          dsimp only [highTgt']; rw [dif_pos hu, if_neg hk0, dif_pos hp0]; dsimp only [bmul]
          have hp : 0 < qu.1 + (k - 1) - qv.1 := by omega
          have hc : (⟨qu.1 + (k - 1) - qv.1, by omega⟩ : Fin m) = j ∧
              0 < (⟨qu.1 + (k - 1) - qv.1, by omega⟩ : Fin m).1 :=
            ⟨Fin.ext (by dsimp; omega), hp⟩
          rw [dif_pos hc]
      exact Or.inr ⟨hr, Or.inr (Or.inl ⟨hu, hk1x, hvk, htu, htv, htx, hbm⟩)⟩
  · have hu0 : q.u.1 = 0 := by omega
    rw [ht_def]; clear ht_def t
    rcases q with ⟨qu, qv, qx, qy, qhx, qhy⟩
    dsimp only at hu hu0 hqx hqy hqu hqv ⊢
    let t := highTgt' hk1 hkm ⟨qu, qv, qx, qy, qhx, qhy⟩
    let m0 : Bas m → Bas m → Bool := fun x y =>
      match y with | .e _ | .a _ => lowKind x == 0 | _ => false
    let r0 : Bas m → Bas m → Bool := fun x y =>
      match x, y with | .b _, .e _ => true | _, _ => false
    let by0 : Bas m → Bas m := fun y =>
      match y with
      | .e _ => .b ⟨1 + (k - 1) - qv.1, by omega⟩
      | _ => .c ⟨1 + (k - 1) - qv.1, by omega⟩
    have hC : m0 qx qy = true → lowKind qx = 0 → r0 qx qy = false →
        bmul (.b ⟨1 + qu.1 + (k - 1) - qv.1, by omega⟩) qy = some (by0 qy) →
        highRho hk1 hkm ⟨qu, qv, qx, qy, qhx, qhy⟩ = 1 + t.u.1 * (k + 2) + t.v.1 ∧
          (∃ _ : qu.1 = 0, lowKind qx = 0 ∧ t.u.1 = 0 ∧ t.v.1 = qv.1 ∧ t.x = qx ∧
            bmul (.b ⟨1 + qu.1 + (k - 1) - qv.1, by omega⟩) qy = some t.y) := by
      intro hm0 hk0 hr0 hbm
      refine ⟨by dsimp only [highRho, t]; rw [if_neg fun ⟨_, g⟩ =>
          Bool.false_ne_true (hr0.symm.trans g)],
        hu0, hk0,
        by have he : t = _ := (dif_neg hu).trans (if_pos hm0); rw [he],
        by have he : t = _ := (dif_neg hu).trans (if_pos hm0); rw [he],
        by have he : t = _ := (dif_neg hu).trans (if_pos hm0); rw [he],
        by have he : t = _ := (dif_neg hu).trans (if_pos hm0); rw [he]; exact hbm⟩
    have hbe : ∀ j : Fin (m + 1), j.1 = 1 + qu.1 + (k - 1) - qv.1 →
        bmul (.b ⟨1 + qu.1 + (k - 1) - qv.1, by omega⟩) (.e j) =
          some (.b ⟨1 + (k - 1) - qv.1, by omega⟩) := fun j hj => by
      rw [bmul_e_right, if_pos (Fin.ext (by dsimp [bTgt]; omega))]
      exact congrArg some (congrArg Bas.b (Fin.ext (by dsimp; omega)))
    have hba : ∀ j : Fin m, j.1 = 1 + qu.1 + (k - 1) - qv.1 →
        bmul (.b ⟨1 + qu.1 + (k - 1) - qv.1, by omega⟩) (.a j) =
          some (.c ⟨1 + (k - 1) - qv.1, by omega⟩) := fun j hj => by
      dsimp only [bmul]; rw [if_pos (Fin.ext (by dsimp; omega))]
      exact congrArg some (congrArg Bas.c (Fin.ext (by dsimp; omega)))
    cases qx <;> cases qy <;> simp [isHighSrc, hu] at hqs
    · rcases hC rfl rfl rfl (hbe _ hqy) with ⟨r1, r2⟩; exact Or.inr ⟨r1, Or.inr (Or.inr (Or.inl r2))⟩
    · rcases hC rfl rfl rfl (hba _ hqy) with ⟨r1, r2⟩; exact Or.inr ⟨r1, Or.inr (Or.inr (Or.inl r2))⟩
    · refine Or.inr ⟨by dsimp only [highRho, t]; rw [if_neg (by simp)],
        Or.inr (Or.inr (Or.inr ⟨hu0, hqs,
          by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [hqs],
          by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [hqs],
          by dsimp only [t, highTgt']; rw [dif_neg hu, if_neg (by simp), dif_pos hqs, bmul_e_left,
               if_pos (Fin.ext (by dsimp [bTgt, bSrc] at hqx ⊢; omega))]
             exact congrArg some (congrArg Bas.a (Fin.ext (by dsimp; omega))),
          by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [hqs],
          Or.inl ⟨congrArg Bas.e (Fin.ext (by dsimp [bTgt, Fin.val_castSucc] at hqx ⊢; omega)),
            Or.inl (congrArg Bas.b (Fin.ext (by dsimp [bSrc] at hqy ⊢; omega)))⟩⟩))⟩
    · refine Or.inr ⟨by dsimp only [highRho, t]; rw [if_neg (by simp)],
        Or.inr (Or.inr (Or.inr ⟨hu0, hqs,
          by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [hqs],
          by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [hqs],
          by dsimp only [t, highTgt']; rw [dif_neg hu, if_neg (by simp), dif_pos hqs, bmul_e_left,
               if_pos (Fin.ext (by dsimp [bTgt, bSrc] at hqx ⊢; omega))]
             exact congrArg some (congrArg Bas.a (Fin.ext (by dsimp; omega))),
          by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [hqs],
          Or.inl ⟨congrArg Bas.e (Fin.ext (by dsimp [bTgt, Fin.val_castSucc] at hqx ⊢; omega)),
            Or.inr (congrArg Bas.c (Fin.ext (by dsimp [bSrc] at hqy ⊢; omega)))⟩⟩))⟩
    · rcases hC rfl rfl rfl (hbe _ hqy) with ⟨r1, r2⟩; exact Or.inr ⟨r1, Or.inr (Or.inr (Or.inl r2))⟩
    · rcases hC rfl rfl rfl (hba _ hqy) with ⟨r1, r2⟩; exact Or.inr ⟨r1, Or.inr (Or.inr (Or.inl r2))⟩
    · have htx : t.x = .c ⟨k, hkm⟩ := by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [lowKind, hqs]
      have hty : t.y = .e ⟨1, by omega⟩ := by
        dsimp only [t, highTgt']; rw [dif_neg hu]; rw [if_neg (by simp [lowKind]), dif_pos hqs]
        exact congrArg Bas.e (Fin.ext (by dsimp [bSrc] at hqy ⊢; omega))
      exact Or.inl ⟨by dsimp only [highRho]; rw [if_pos ⟨hu0, rfl⟩], hu0, hqs,
        congrArg Bas.b (Fin.ext (by dsimp [bTgt, Fin.val_castSucc] at hqx ⊢; omega)),
        congrArg Bas.e (Fin.ext (by dsimp [bSrc] at hqy ⊢; omega)),
        by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [lowKind, hqs],
        by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [lowKind, hqs], htx, hty⟩
    · refine Or.inr ⟨by dsimp only [highRho, t]; rw [if_neg (by simp)],
        Or.inr (Or.inr (Or.inr ⟨hu0, hqs,
          by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [hqs],
          by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [hqs],
          by have hix : _ = 1 + qu.1 + qv.1 := qhx
             dsimp only [bTgt, Fin.val_castSucc] at hix
             dsimp only [t, highTgt']; rw [dif_neg hu, if_neg (by simp), dif_pos hqs]; dsimp only [bmul]
             rw [if_pos (Fin.ext (by dsimp; omega))]
             exact congrArg some (congrArg Bas.c (Fin.ext (by dsimp; omega))),
          by dsimp only [t, highTgt']; rw [dif_neg hu]; simp [hqs],
          Or.inr ⟨congrArg Bas.b (Fin.ext (by dsimp [bTgt, Fin.val_castSucc] at hqx ⊢; omega)),
            congrArg Bas.b (Fin.ext (by dsimp [bSrc] at hqy ⊢; omega))⟩⟩))⟩
lemma rank_dHigh (K : Type) [Field K] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    4 * ((2 * k + 1) * m - 2 * k ^ 2) ≤
      Module.finrank K (LinearMap.range (toKMap K (dHigh K hk1 hkm))) := by
  let P : Finset (QIdx m (k - 1)) := Finset.univ.filter fun p => isHighSrc p = true
  rw [← card_highSrc hk1 hkm]
  let S := k + 2
  refine finrank_range_ge_of_tri (toKMap K (dHigh K hk1 hkm)) P
    (highTgt' hk1 hkm) (highRho hk1 hkm) ?_ ?_
  · intro p hp
    have _pU := p.u.2; have _pV := p.v.2
    have hps := (Finset.mem_filter.mp hp).2
    have hpC := highSrc_char hk1 hkm p hps
    set t := highTgt' hk1 hkm p
    change dHigh K hk1 hkm (qBasis K p) t ≠ 0
    rw [dHigh_qBasis]
    simp only [Pi.add_apply, Pi.smul_apply, dite_qMod_apply, qOpt_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    have hsnk := sgn_ne_zero K k
    have hsnv := sgn_ne_zero K p.v.1
    rcases hpC with ⟨_, hu0, hvk, hpx, hpy, htu, htv, htx, hty⟩ |
        ⟨_, ⟨hu, _, htu, htv, hb, hty⟩ | ⟨hu, _, hvk, htu, htv, htx, ha⟩ |
            ⟨hu0, _, htu, htv, htx, hb⟩ | ⟨hu0, hvk, htu, htv, ha, hty, _⟩⟩
    · have h1 : p.u.1 < m - k := by omega
      have h2 : ¬ 0 < p.u.1 := by omega
      have hba : bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some t.x := by
        rw [hpx, htx]; dsimp only [bmul]; rw [if_pos (Fin.ext (by dsimp; omega))]
      rw [dif_pos h1, dif_neg h2, add_zero,
        if_pos ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega), hba, by rw [hpy, hty]⟩,
        if_neg (fun g => by have := congrArg Fin.val g.2.1; dsimp at this; omega), add_zero]
      exact one_ne_zero
    · have z1 : (if hu1 : p.u.1 < m - k then
          (if (⟨p.u.1, hu1⟩ : Fin (m - k)) = t.u ∧
              (⟨p.v.1 + 1, by omega⟩ : Fin (k + 1)) = t.v ∧
              bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some t.x ∧ some p.y = some t.y
            then (1 : K) else 0) +
          (if (⟨p.u.1, hu1⟩ : Fin (m - k)) = t.u ∧
              (⟨p.v.1, by omega⟩ : Fin (k + 1)) = t.v ∧
              some p.x = some t.x ∧
              bmul (.b ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y = some t.y
            then sgn K k else 0) else 0) = 0 := by
        by_cases hu1 : p.u.1 < m - k
        · rw [dif_pos hu1, if_neg (fun g => by have := congrArg Fin.val g.1; dsimp at this; omega),
            if_neg (fun g => by have := congrArg Fin.val g.1; dsimp at this; omega), add_zero]
        · exact dif_neg hu1
      rw [z1, zero_add, dif_pos hu,
        if_pos ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega), hb, by rw [hty]⟩,
        if_neg (fun g => by have := congrArg Fin.val g.2.1; dsimp at this; omega), add_zero]
      exact hsnv
    · have z1 : (if hu1 : p.u.1 < m - k then
          (if (⟨p.u.1, hu1⟩ : Fin (m - k)) = t.u ∧
              (⟨p.v.1 + 1, by omega⟩ : Fin (k + 1)) = t.v ∧
              bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some t.x ∧ some p.y = some t.y
            then (1 : K) else 0) +
          (if (⟨p.u.1, hu1⟩ : Fin (m - k)) = t.u ∧
              (⟨p.v.1, by omega⟩ : Fin (k + 1)) = t.v ∧
              some p.x = some t.x ∧
              bmul (.b ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y = some t.y
            then sgn K k else 0) else 0) = 0 := by
        by_cases hu1 : p.u.1 < m - k
        · rw [dif_pos hu1, if_neg (fun g => by have := congrArg Fin.val g.1; dsimp at this; omega),
            if_neg (fun g => by have := congrArg Fin.val g.1; dsimp at this; omega), add_zero]
        · exact dif_neg hu1
      rw [z1, zero_add, dif_pos hu,
        if_neg (fun g => by have := congrArg Fin.val g.2.1; dsimp at this; omega), zero_add,
        if_pos ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega), by rw [htx], ha⟩]
      exact neg_ne_zero.mpr hsnv
    · have h1 : p.u.1 < m - k := by omega
      have h2 : ¬ 0 < p.u.1 := by omega
      rw [dif_pos h1, dif_neg h2, add_zero,
        if_neg (fun g => by have := congrArg Fin.val g.2.1; dsimp at this; omega), zero_add,
        if_pos ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega), by rw [htx], hb⟩]
      exact hsnk
    · have h1 : p.u.1 < m - k := by omega
      have h2 : ¬ 0 < p.u.1 := by omega
      rw [dif_pos h1, dif_neg h2, add_zero,
        if_pos ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega), ha, by rw [hty]⟩,
        if_neg (fun g => by have := congrArg Fin.val g.2.1; dsimp at this; omega), add_zero]
      exact one_ne_zero
  · intro p hp q hq hne hnz
    have _pU := p.u.2; have _pV := p.v.2; have _qU := q.u.2; have _qV := q.v.2
    have hps := (Finset.mem_filter.mp hp).2
    have hqs := (Finset.mem_filter.mp hq).2
    have hpC := highSrc_char hk1 hkm p hps; have hqC := highSrc_char hk1 hkm q hqs
    set t := highTgt' hk1 hkm q
    change dHigh K hk1 hkm (qBasis K p) t ≠ 0 at hnz
    rw [dHigh_qBasis] at hnz
    simp only [Pi.add_apply, Pi.smul_apply, dite_qMod_apply, qOpt_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at hnz
    have hhit :
        (∃ _ : p.u.1 < m - k, t.u.1 = p.u.1 ∧ t.v.1 = p.v.1 + 1 ∧
          bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some t.x ∧ p.y = t.y) ∨
        (∃ _ : p.u.1 < m - k, t.u.1 = p.u.1 ∧ t.v.1 = p.v.1 ∧
          p.x = t.x ∧ bmul (.b ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y = some t.y) ∨
        (∃ _ : 0 < p.u.1, t.u.1 = p.u.1 - 1 ∧ t.v.1 = p.v.1 ∧
          bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩) = some t.x ∧ p.y = t.y) ∨
        (∃ _ : 0 < p.u.1, t.u.1 = p.u.1 - 1 ∧ t.v.1 = p.v.1 + 1 ∧
          p.x = t.x ∧ bmul (.a ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y = some t.y) := by
      by_contra hall; push Not at hall
      rcases hall with ⟨h1, h2, h3, h4⟩
      apply hnz
      have z1 : (if hu : p.u.1 < m - k then
          (if (⟨p.u.1, hu⟩ : Fin (m - k)) = t.u ∧
              (⟨p.v.1 + 1, by omega⟩ : Fin (k + 1)) = t.v ∧
              bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some t.x ∧ some p.y = some t.y
            then (1 : K) else 0) +
          (if (⟨p.u.1, hu⟩ : Fin (m - k)) = t.u ∧
              (⟨p.v.1, by omega⟩ : Fin (k + 1)) = t.v ∧
              some p.x = some t.x ∧
              bmul (.b ⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y = some t.y
            then sgn K k else 0) else 0) = 0 := by
        split_ifs with hu g1 g2 g3 <;> simp only [Fin.ext_iff, Option.some.injEq] at *
        · exact absurd g1.2.2.2 (h1 hu g1.1.symm g1.2.1.symm g1.2.2.1)
        · exact absurd g1.2.2.2 (h1 hu g1.1.symm g1.2.1.symm g1.2.2.1)
        · exact absurd g3.2.2.2 (h2 hu g3.1.symm g3.2.1.symm g3.2.2.1)
        · exact add_zero 0
      have z2 : (if hu0 : 0 < p.u.1 then
          (if (⟨p.u.1 - 1, by omega⟩ : Fin (m - k)) = t.u ∧
              (⟨p.v.1, by omega⟩ : Fin (k + 1)) = t.v ∧
              bmul p.x (.b ⟨p.u.1 + p.v.1, by omega⟩) = some t.x ∧ some p.y = some t.y
            then sgn K p.v.1 else 0) +
          (if (⟨p.u.1 - 1, by omega⟩ : Fin (m - k)) = t.u ∧
              (⟨p.v.1 + 1, by omega⟩ : Fin (k + 1)) = t.v ∧
              some p.x = some t.x ∧
              bmul (.a ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y = some t.y
            then -sgn K p.v.1 else 0) else 0) = 0 := by
        split_ifs with hu0 g3 g4 g5 <;> simp only [Fin.ext_iff, Option.some.injEq] at *
        · exact absurd g3.2.2.2 (h3 hu0 g3.1.symm g3.2.1.symm g3.2.2.1)
        · exact absurd g3.2.2.2 (h3 hu0 g3.1.symm g3.2.1.symm g3.2.2.1)
        · exact absurd g5.2.2.2 (h4 hu0 g5.1.symm g5.2.1.symm g5.2.2.1)
        · exact add_zero 0
      exact (congrArg₂ (· + ·) z1 z2).trans (add_zero 0)
    set tp := highTgt' hk1 hkm p
    have htv : t.v.1 ≤ k := by have := t.v.2; omega
    have htpv : tp.v.1 ≤ k := by have := tp.v.2; omega
    have pV := p.v.2; have qV := q.v.2
    have hS : S = k + 2 := rfl
    rcases hpC with ⟨rp, hpu, hpv, hpx, hpy, _⟩ | ⟨rp, hpcases⟩
    · rcases hqC with ⟨_, hqu, hqv, hqx, hqy, _⟩ | ⟨rq, _⟩
      · exact absurd (qidx_ext (Fin.ext (by omega)) (Fin.ext (by omega))
          (hpx.trans hqx.symm) (hpy.trans hqy.symm)) hne
      · omega
    · rcases hqC with ⟨_, hqu, hqv, hqx, hqy, htu, htv', htx, hty⟩ | ⟨rq, hqcases⟩
      · -- Can p (non-D3) hit D3's t = (0, k, c_k, e_1)?
        exfalso
        rcases hhit with ⟨_, e1, e2, ha, hy'⟩ | ⟨_, _, e2, _, _⟩ | ⟨_, _, e2, _, _⟩ |
            ⟨_, _, _, _, ha⟩
        · have h1 : p.u = q.u := Fin.ext (by omega)
          have h2 : p.v = q.v := Fin.ext (by omega)
          have h3 : p.y = q.y := hy'.trans (hty.trans hqy.symm)
          have ha' : bmul p.x (.a ⟨1 + p.u.1 + p.v.1, by omega⟩) = some (.c ⟨k, hkm⟩) :=
            ha.trans (congrArg some htx)
          have h4 : p.x = .b ⟨k, hkm⟩ := by
            cases gx : p.x <;> rw [gx] at ha' <;> try cases ha'
            · rw [bmul_e_left] at ha'; split_ifs at ha'; cases ha'
            · dsimp only [bmul] at ha'; split_ifs at ha' with he
              have hval : 1 + p.u.1 + p.v.1 = k := by omega
              exact congrArg Bas.b (Fin.ext ((congrArg Fin.val he).trans hval))
          exact hne (qidx_ext h1 h2 (h4.trans hqx.symm) h3)
        · omega
        · omega
        · have ha' : bmul (.a ⟨p.u.1 + (k - 1) - p.v.1, by omega⟩) p.y =
              some (.e ⟨1, by omega⟩) := ha.trans (congrArg some hty)
          have hne' : ∀ {i : Fin m} {y : Bas m} {l : Fin (m + 1)},
              bmul (Bas.a i) y ≠ some (Bas.e l) := by
            intro i y l h; cases y <;> try cases h
            · rw [bmul_e_right] at h; split_ifs at h; cases h
            · dsimp only [bmul] at h; split_ifs at h; cases h
          exact hne' ha'
      · rw [rp, rq]; dsimp only [S] at *
        -- Whenever `t.u > tp.u`, or `t.u = tp.u ∧ t.v > tp.v`, `1 + tp.u*S + tp.v < 1 + t.u*S + t.v`!
        suffices hlt : tp.u.1 < t.u.1 ∨ (tp.u.1 = t.u.1 ∧ tp.v.1 < t.v.1) by
          rcases hlt with g | ⟨g1, g2⟩
          · have h1 : (tp.u.1 + 1) * (k + 2) ≤ t.u.1 * (k + 2) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          · rw [g1]; omega
        by_contra hge; push Not at hge
        -- Check each of the 4 cases of p against the 4 steps of `dHigh`:
        rcases hpcases with ⟨hpu, hpk, htpu, htpv', hpb, _⟩ |
            ⟨hpu, hpk, hpv, htpu, htpv', _, hpa⟩ |
            ⟨hpu, hpk, htpu, htpv', _, hpb⟩ |
            ⟨hpu, hpv, htpu, htpv', hpa, _, hpd⟩
        · -- A': tp = (p.u - 1, p.v)
          rcases hhit with ⟨_, e1, _⟩ | ⟨_, e1, _⟩ | ⟨_, e1, e2, hb, hy'⟩ | ⟨_, e1, e2, _, _⟩
          · omega
          · omega
          · -- t = (p.u - 1, p.v), so t.v < k; check q's 4 cases:
            apply hne
            rcases hqcases with ⟨hqu, hqk, htu, htv', hqb, hty⟩ | ⟨_, _, _, _, htv', _⟩ |
                ⟨hqu, hqk, htu, htv', htx, _⟩ | ⟨_, _, _, htv', _⟩
            · have i1 : (⟨p.u.1 + p.v.1, by omega⟩ : Fin m) = ⟨q.u.1 + q.v.1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [i1] at hb
              exact qidx_ext (Fin.ext (by omega)) (Fin.ext (by omega))
                (bmul_b_inj hpk hqk hb hqb) (hy'.trans hty)
            · omega
            · -- bmul p.x (.b _) has lowKind 1, contradicts lowKind q.x = 0!
              exfalso
              have h1 : lowKind t.x = 1 := by
                cases gx : p.x <;> rw [gx] at hpk hb <;> try cases hpk
                · rw [bmul_e_left] at hb; split_ifs at hb; rw [← Option.some.inj hb]; rfl
                · dsimp only [bmul] at hb; split_ifs at hb; rw [← Option.some.inj hb]; rfl
              have : lowKind q.x = 1 := htx ▸ h1; omega
            · omega
          · have := hge.2 (by omega); omega
        · -- B': tp = (p.u - 1, k), p.v = k - 1
          rcases hhit with ⟨_, e1, _⟩ | ⟨_, e1, _⟩ | ⟨_, e1, e2, hb, _⟩ | ⟨_, e1, e2, hx', ha⟩
          · omega
          · omega
          · -- bmul p.x (.b _) with lowKind p.x = 1 is ALWAYS none!
            cases gx : p.x <;> rw [gx] at hpk hb <;> (try cases hpk) <;> cases hb
          · apply hne
            rcases hqcases with ⟨_, _, _, htv', _⟩ | ⟨hqu, hqk, hqv, htu, htv', htx, hqa⟩ |
                ⟨_, _, _, htv', _⟩ | ⟨hqu, hqv, htu, htv', hqa, hty, hqd⟩
            · omega
            · have i1 : (⟨p.u.1 + (k - 1) - p.v.1, by omega⟩ : Fin m) =
                  ⟨q.u.1 + (k - 1) - q.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [i1] at ha
              exact qidx_ext (Fin.ext (by omega)) (Fin.ext (by omega)) (hx'.trans htx)
                (bmul_a_right_inj ha hqa (by rw [p.hy]; dsimp; try omega) (by rw [q.hy]; dsimp; try omega))
            · omega
            · -- t.u = 0, so p.u = 1, a_0 * p.y = some t.y has t.y ∈ {a_0, ∅} since a_0 * b_0 = 0!
              -- Whereas D0..2 has t.y = q.y ∈ {b_0, c_0}!
              exfalso
              have hnb : ∀ {i j : Fin m} {y : Bas m}, bmul (Bas.a i) y ≠ some (Bas.b j) := by
                intro i j y h; cases y <;> try cases h
                · rw [bmul_e_right] at h; split_ifs at h; cases h
                · dsimp only [bmul] at h; split_ifs at h; cases h
              rcases hqd with ⟨gx, gy | _⟩ | ⟨_, gy⟩
              · exact hnb (ha.trans (congrArg some (hty.trans gy)))
              · rw [gx, bmul_e_left] at hqa; split_ifs at hqa
                have h0 : lowKind t.x = 0 := by rw [← Option.some.inj hqa]; rfl
                rw [← hx'] at h0; omega
              · exact hnb (ha.trans (congrArg some (hty.trans gy)))
        · -- C': p.u = 0, lowKind p.x = 0, tp = (0, p.v)
          rcases hhit with ⟨_, e1, e2, _, _⟩ | ⟨_, e1, e2, hx', hb⟩ | ⟨e, _⟩ | ⟨e, _⟩
          · have := hge.2 (by omega); omega
          · apply hne
            rcases hqcases with ⟨hqu, hqk, htu, htv', hqb, _⟩ | ⟨_, _, _, _, htv', _⟩ |
                ⟨hqu, hqk, htu, htv', htx, hqb⟩ | ⟨_, _, _, htv', _⟩
            · exfalso
              have h1 : lowKind t.x = 1 := by
                cases gx : q.x <;> rw [gx] at hqk hqb <;> try cases hqk
                · rw [bmul_e_left] at hqb; split_ifs at hqb; rw [← Option.some.inj hqb]; rfl
                · dsimp only [bmul] at hqb; split_ifs at hqb; rw [← Option.some.inj hqb]; rfl
              have : lowKind p.x = 1 := hx'.symm ▸ h1; omega
            · omega
            · have i1 : (⟨1 + p.u.1 + (k - 1) - p.v.1, by omega⟩ : Fin m) =
                  ⟨1 + q.u.1 + (k - 1) - q.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [i1] at hb
              exact qidx_ext (Fin.ext (by omega)) (Fin.ext (by omega)) (hx'.trans htx)
                (bmul_b_right_inj hb hqb (by rw [p.hy]; dsimp; omega) q.hy)
            · omega
          · omega
          · omega
        · -- D0..2: p.u = 0, p.v = k - 1, tp = (0, k), p.y ∈ {b_0, c_0}
          rcases hhit with ⟨_, e1, e2, ha, hy'⟩ | ⟨_, e1, e2, _, hb⟩ | ⟨e, _⟩ | ⟨e, _⟩
          · apply hne
            rcases hqcases with ⟨_, _, _, htv', _⟩ | ⟨hqu, hqk, hqv, htu, htv', htx, hqa⟩ |
                ⟨_, _, _, htv', _⟩ | ⟨hqu, hqv, htu, htv', hqa, hty, hqd⟩
            · omega
            · -- q in B' with t.u = 0 => q.u = 1, a_0 * q.y = t.y = p.y ∈ {b_0, c_0}, impossible!
              exfalso
              have hnb : ∀ {i j : Fin m} {y : Bas m}, bmul (Bas.a i) y ≠ some (Bas.b j) := by
                intro i j y h; cases y <;> try cases h
                · rw [bmul_e_right] at h; split_ifs at h; cases h
                · dsimp only [bmul] at h; split_ifs at h; cases h
              rcases hpd with ⟨gx, gy | _⟩ | ⟨_, gy⟩
              · exact hnb (hqa.trans (congrArg some (hy'.symm.trans gy)))
              · rw [gx, bmul_e_left] at ha; split_ifs at ha
                have h0 : lowKind t.x = 0 := by rw [← Option.some.inj ha]; rfl
                rw [htx] at h0; omega
              · exact hnb (hqa.trans (congrArg some (hy'.symm.trans gy)))
            · omega
            · have hye : p.y = q.y := hy'.trans hty
              have i1 : (⟨1 + p.u.1 + p.v.1, by omega⟩ : Fin m) =
                  ⟨1 + q.u.1 + q.v.1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [i1] at ha
              have hxe : p.x = q.x := by
                rcases hpd with ⟨gx1, _⟩ | ⟨gx1, _⟩ <;> rcases hqd with ⟨gx2, _⟩ | ⟨gx2, _⟩
                · exact gx1.trans gx2.symm
                · exfalso
                  have eA : ∃ l, t.x = Bas.a l := by
                    rw [gx1, bmul_e_left] at ha; split_ifs at ha; exact ⟨_, (Option.some.inj ha).symm⟩
                  have eC : ∃ l, t.x = Bas.c l := by
                    rw [gx2] at hqa; dsimp only [bmul] at hqa; split_ifs at hqa
                    exact ⟨_, (Option.some.inj hqa).symm⟩
                  rcases eA with ⟨_, hA⟩; rcases eC with ⟨_, hC⟩; cases hA.symm.trans hC
                · exfalso
                  have eC : ∃ l, t.x = Bas.c l := by
                    rw [gx1] at ha; dsimp only [bmul] at ha; split_ifs at ha
                    exact ⟨_, (Option.some.inj ha).symm⟩
                  have eA : ∃ l, t.x = Bas.a l := by
                    rw [gx2, bmul_e_left] at hqa; split_ifs at hqa; exact ⟨_, (Option.some.inj hqa).symm⟩
                  rcases eA with ⟨_, hA⟩; rcases eC with ⟨_, hC⟩; cases hA.symm.trans hC
                · exact gx1.trans gx2.symm
              exact qidx_ext (Fin.ext (by omega)) (Fin.ext (by omega)) hxe hye
          · -- b_1 * p.y with p.y ∈ {b_0, c_0} is ALWAYS none!
            rcases hpd with ⟨_, gy | gy⟩ | ⟨_, gy⟩ <;> rw [gy] at hb <;> cases hb
          · omega
          · omega

/-! ### Section 6: Splicing the exact minimal resolution of length `2m = 2n - 2` -/

def resIdx (m s : ℕ) : ℕ := if s < m then s else 2 * m - 1 - s

lemma resIdx_lt {m s : ℕ} (hs : s < 2 * m) : resIdx m s < m := by
  dsimp [resIdx]; split_ifs <;> omega

def resRank (m s : ℕ) : ℕ :=
  if s = 0 ∨ s = 2 * m then 4 * m + 1
  else if s < m then 4 * ((2 * s + 1) * m - 2 * s ^ 2)
  else if s = m then 4 * m
  else 4 * ((2 * (2 * m - s) + 1) * m - 2 * (2 * m - s) ^ 2)

lemma resRank_add {m s : ℕ} (hm : 1 ≤ m) (hs : s < 2 * m) :
    Fintype.card (QIdx m (resIdx m s)) = resRank m s + resRank m (s + 1) := by
  rw [card_qidx (resIdx_lt hs)]
  have sub_ok : ∀ k : ℕ, k < m → 2 * k ^ 2 ≤ (2 * k + 1) * m := fun k hk => by nlinarith
  dsimp only [resIdx, resRank]
  by_cases h0 : s = 0
  · subst h0
    by_cases hm1 : m = 1
    · subst hm1; simp
    · simp only [show 0 < m by omega, show 1 < m by omega, show (1 : ℕ) ≠ 0 by omega,
        show 1 ≠ 2 * m by omega, true_or, or_self, ↓reduceIte]; omega
  · by_cases hlast : s = 2 * m - 1
    · subst hlast
      by_cases hm1 : m = 1
      · subst hm1; simp
      · simp only [show ¬ 2 * m - 1 < m by omega, show 2 * m - 1 - (2 * m - 1) = 0 by omega,
          show 2 * m - 1 ≠ 0 by omega, show 2 * m - 1 ≠ 2 * m by omega,
          show 2 * m - 1 ≠ m by omega, show 2 * m - (2 * m - 1) = 1 by omega,
          show 2 * m - 1 + 1 = 2 * m by omega, or_self, or_true, ↓reduceIte]
        omega
    · by_cases hsm1 : s + 1 < m
      · have rne : s ≠ 0 := h0
        simp only [show s < m by omega, hsm1, rne, show s ≠ 2 * m by omega,
          show s + 1 ≠ 0 by omega, show s + 1 ≠ 2 * m by omega, or_self, ↓reduceIte]
        have h1 := sub_ok s (by omega); have h2 := sub_ok (s + 1) (by omega)
        have h3 : 8 ≤ 16 * (m - s) * (s + 1) := by
          rw [Nat.mul_assoc]
          exact le_trans (by omega : 8 ≤ 16 * 1)
            (Nat.mul_le_mul_left 16 (Nat.mul_pos (by omega) (by omega)))
        zify [h1, h2, h3, show s ≤ m by omega]; ring
      · by_cases hsm : s + 1 = m
        · have hs' : s = m - 1 := by omega
          subst hs'
          have hm2 : 2 ≤ m := by omega
          simp only [show m - 1 < m by omega, show m - 1 ≠ 0 by omega,
            show m - 1 ≠ 2 * m by omega, show m - 1 + 1 = m by omega,
            show m ≠ 0 by omega, show m ≠ 2 * m by omega, lt_self_iff_false, or_self, ↓reduceIte]
          rw [show m - (m - 1) = 1 by omega, show 16 * 1 * m = 16 * m by ring]
          have h1 := sub_ok (m - 1) (by omega)
          have h3 : 8 ≤ 16 * m := by omega
          zify [h1, h3, hm]; ring
        · by_cases hmeq : s = m
          · subst s
            have hm2 : 2 ≤ m := by omega
            simp only [lt_self_iff_false, show 2 * m - 1 - m = m - 1 by omega,
              show m - 1 ≠ 0 by omega, show m ≠ 0 by omega, show m ≠ 2 * m by omega,
              show m + 1 ≠ 0 by omega, show m + 1 ≠ 2 * m by omega, show ¬ m + 1 < m by omega,
              show m + 1 ≠ m by omega, show 2 * m - (m + 1) = m - 1 by omega, or_self, ↓reduceIte]
            rw [show m - (m - 1) = 1 by omega, show m - 1 + 1 = m by omega,
              show 16 * 1 * m = 16 * m by ring]
            have h1 := sub_ok (m - 1) (by omega)
            have h3 : 8 ≤ 16 * m := by omega
            zify [h1, h3, hm]; ring
          · set k := 2 * m - 1 - s with hk_def
            have hk1 : 1 ≤ k := by omega
            have hkm : k + 1 < m := by omega
            simp only [show ¬ s < m by omega, show ¬ s + 1 < m by omega, ← hk_def,
              show k ≠ 0 by omega, h0, show s ≠ 2 * m by omega, show s ≠ m by omega,
              show s + 1 ≠ 0 by omega, show s + 1 ≠ 2 * m by omega, show s + 1 ≠ m by omega,
              show 2 * m - s = k + 1 by omega, show 2 * m - (s + 1) = k by omega,
              or_self, ↓reduceIte]
            have h1 := sub_ok (k + 1) hkm; have h2 := sub_ok k (by omega)
            have h3 : 8 ≤ 16 * (m - k) * (k + 1) := by
              rw [Nat.mul_assoc]
              exact le_trans (by omega : 8 ≤ 16 * 1)
                (Nat.mul_le_mul_left 16 (Nat.mul_pos (by omega) (by omega)))
            zify [h1, h2, h3, show k ≤ m by omega]; ring

def qModCast (K : Type) [Field K] {m r₁ r₂ : ℕ} (h : r₁ = r₂) :
    QMod K m r₁ ≃ₗ[Env K m] QMod K m r₂ :=
  h ▸ LinearEquiv.refl (Env K m) (QMod K m r₁)

lemma qModCast_range_rank (K : Type) [Field K] {m r₁ r₂ r₃ r₄ : ℕ}
    (h1 : r₁ = r₂) (h2 : r₃ = r₄) (F : QMod K m r₂ →ₗ[Env K m] QMod K m r₃) :
    Module.finrank K (LinearMap.range
      (toKMap K ((qModCast K h2).toLinearMap.comp (F.comp (qModCast K h1).toLinearMap)))) =
    Module.finrank K (LinearMap.range (toKMap K F)) := by
  subst h1; subst h2; rfl

def resDiff (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (hs : s + 1 < 2 * m) :
    QMod K m (resIdx m (s + 1)) →ₗ[Env K m] QMod K m (resIdx m s) :=
  if h1 : s + 1 < m then
    (qModCast K (show s + 1 - 1 = resIdx m s by dsimp [resIdx]; rw [if_pos (by omega)])).toLinearMap.comp
      ((dLow K (by omega) h1).comp
        (qModCast K (show resIdx m (s + 1) = s + 1 by dsimp [resIdx]; rw [if_pos h1])).toLinearMap)
  else if h2 : s + 1 = m then
    (qModCast K (show m - 1 = resIdx m s by dsimp [resIdx]; rw [if_pos (by omega)]; omega)).toLinearMap.comp
      ((dMid K hm).comp
        (qModCast K (show resIdx m (s + 1) = m - 1 by dsimp [resIdx]; rw [if_neg (by omega)]; omega)).toLinearMap)
  else
    let k := 2 * m - (s + 1)
    (qModCast K (show k = resIdx m s by dsimp [resIdx, k]; rw [if_neg (by omega)]; omega)).toLinearMap.comp
      ((dHigh K (by omega : 1 ≤ k) (by omega : k < m)).comp
        (qModCast K (show resIdx m (s + 1) = k - 1 by dsimp [resIdx, k]; rw [if_neg (by omega)]; omega)).toLinearMap)

lemma range_comp_cast_le_rad {K : Type} [Field K] {m r₁ r₂ r₃ r₄ : ℕ}
    (h1 : r₁ = r₂) (h2 : r₃ = r₄) (F : QMod K m r₂ →ₗ[Env K m] QMod K m r₃)
    (hF : LinearMap.range F ≤ envRad K m • ⊤) :
    LinearMap.range ((qModCast K h2).toLinearMap.comp (F.comp (qModCast K h1).toLinearMap)) ≤
      envRad K m • ⊤ := by
  subst h1; subst h2; exact hF

lemma resDiff_range_le_rad (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m)
    (s : ℕ) (hs : s + 1 < 2 * m) :
    LinearMap.range (resDiff K hm s hs) ≤ envRad K m • ⊤ := by
  unfold resDiff; split_ifs with h1 h2
  · exact range_comp_cast_le_rad _ _ _ (dLow_range_le_rad K (by omega) h1)
  · exact range_comp_cast_le_rad _ _ _ (dMid_range_le_rad K hm)
  · exact range_comp_cast_le_rad _ _ _ (dHigh_range_le_rad K (by omega) (by omega))

lemma rank_resDiff (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (hs : s + 1 < 2 * m) :
    resRank m (s + 1) ≤ Module.finrank K (LinearMap.range (toKMap K (resDiff K hm s hs))) := by
  by_cases h1 : s + 1 < m
  · have hd : resDiff K hm s hs = _ := dif_pos h1
    rw [hd, qModCast_range_rank]
    simpa [resRank, h1, show s + 1 ≠ 0 by omega, show s + 1 ≠ 2 * m by omega] using
      rank_dLow K (by omega) h1
  · by_cases h2 : s + 1 = m
    · have hd : resDiff K hm s hs = _ := (dif_neg h1).trans (dif_pos h2)
      rw [hd, qModCast_range_rank]
      simpa [resRank, h2, show m ≠ 0 by omega, show m ≠ 2 * m by omega] using rank_dMid K hm
    · have hd : resDiff K hm s hs = _ := (dif_neg h1).trans (dif_neg h2)
      rw [hd, qModCast_range_rank]
      simpa [resRank, h1, h2, show s + 1 ≠ 0 by omega, show s + 1 ≠ 2 * m by omega] using
        rank_dHigh K (k := 2 * m - (s + 1)) (by omega) (by omega)

lemma resDiff_comp_zero (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (hs : s + 2 < 2 * m)
    (x : QMod K m (resIdx m (s + 2))) :
    resDiff K hm s (Nat.lt_of_succ_lt hs) (resDiff K hm (s + 1) hs x) = 0 := by
  by_cases c1 : s + 1 + 1 < m
  · have c0 : s + 1 < m := by omega
    have d1 : resDiff K hm (s + 1) hs = _ := dif_pos c1
    have d0 : resDiff K hm s (Nat.lt_of_succ_lt hs) = _ := dif_pos c0
    rw [d1, d0]; simp only [LinearMap.comp_apply]
    have hcast : ∀ (ra rb rc : ℕ) (e1 : ra = s + 1 + 1) (e2 : s + 1 + 1 - 1 = rb)
        (e3 : rb = s + 1) (e4 : s + 1 - 1 = rc) (h0 : 1 ≤ s + 1) (h1 : 1 ≤ s + 1 + 1)
        (y : QMod K m ra),
        qModCast K e4 (dLow K h0 c0 (qModCast K e3 (qModCast K e2
          (dLow K h1 c1 (qModCast K e1 y))))) = 0 := by
      intro ra rb rc e1 e2 e3 e4 h0 h1 y; subst e1; subst e3; subst e4
      exact dLow_comp_dLow (K := K) (k := s + 1) h0 c1 y
    exact hcast _ _ _ _ _ _ _ _ _ x
  · by_cases c2 : s + 1 + 1 = m
    · have c0 : s + 1 < m := by omega
      have d1 : resDiff K hm (s + 1) hs = _ := (dif_neg c1).trans (dif_pos c2)
      have d0 : resDiff K hm s (Nat.lt_of_succ_lt hs) = _ := dif_pos c0
      rw [d1, d0]; simp only [LinearMap.comp_apply]
      have hcast : ∀ (k : ℕ) (hk : k = m - 1) (hk1 : 1 ≤ k) (hkm : k < m)
          (ra rb rc : ℕ) (e1 : ra = m - 1) (e2 : m - 1 = rb) (e3 : rb = k) (e4 : k - 1 = rc)
          (y : QMod K m ra),
          qModCast K e4 (dLow K hk1 hkm (qModCast K e3 (qModCast K e2
            (dMid K hm (qModCast K e1 y))))) = 0 := by
        rintro _ rfl hk1 hkm ra rb rc e1 e2 e3 e4 y; subst e1; subst e2; subst e4
        exact dLow_comp_dMid (by omega) y
      exact hcast (s + 1) (by omega) (by omega) c0 _ _ _ _ _ _ _ x
    · by_cases c3 : s + 1 = m
      · have nc0 : ¬ s + 1 < m := by omega
        have d1 : resDiff K hm (s + 1) hs = _ := (dif_neg c1).trans (dif_neg c2)
        have d0 : resDiff K hm s (Nat.lt_of_succ_lt hs) = _ := (dif_neg nc0).trans (dif_pos c3)
        rw [d1, d0]; simp only [LinearMap.comp_apply]
        have hcast : ∀ (k : ℕ) (hk : k = m - 1) (hk1 : 1 ≤ k) (hkm : k < m)
            (ra rb rc : ℕ) (e1 : ra = k - 1) (e2 : k = rb) (e3 : rb = m - 1) (e4 : m - 1 = rc)
            (y : QMod K m ra),
            qModCast K e4 (dMid K hm (qModCast K e3
              (qModCast K e2 (dHigh K hk1 hkm (qModCast K e1 y))))) = 0 := by
          rintro _ rfl hk1 hkm ra rb rc e1 e2 e3 e4 y; subst e1; subst e2; subst e4
          exact dMid_comp_dHigh (by omega) y
        exact hcast (2 * m - (s + 1 + 1)) (by omega) (by omega) (by omega) _ _ _ _ _ _ _ x
      · have nc0 : ¬ s + 1 < m := by omega
        have d1 : resDiff K hm (s + 1) hs = _ := (dif_neg c1).trans (dif_neg c2)
        have d0 : resDiff K hm s (Nat.lt_of_succ_lt hs) = _ := (dif_neg nc0).trans (dif_neg c3)
        rw [d1, d0]; simp only [LinearMap.comp_apply]
        set k := 2 * m - (s + 1 + 1) with hk_def
        have hk1 : 1 ≤ k := by omega
        have hkm : k + 1 < m := by omega
        have hcast : ∀ (k2 : ℕ) (hk2 : k2 = k + 1) (h2a : 1 ≤ k2) (h2b : k2 < m)
            (ra rb rc : ℕ) (e1 : ra = k - 1) (e2 : k = rb) (e3 : rb = k2 - 1) (e4 : k2 = rc)
            (x : QMod K m ra),
            qModCast K e4 (dHigh K h2a h2b (qModCast K e3
              (qModCast K e2 (dHigh K hk1 (by omega) (qModCast K e1 x))))) = 0 := by
          rintro _ rfl h2a h2b _ _ _ rfl rfl e3 rfl x
          exact dHigh_comp_dHigh hk1 hkm x
        exact hcast (2 * m - (s + 1)) (by omega) (by omega) (by omega) _ _ _ _ _ _ _ x

theorem bimodule_syzygy_balg (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    IsMinimalSyzygy (Env K m) (2 * m) (DualBimodule K (BAlg K m))
      (RegularBimodule (BAlg K m)) := by
  let P : ℕ → Type := fun s => QMod K m (resIdx m s)
  have h0idx : resIdx m 0 = 0 := by simp [resIdx, show 0 < m by omega]
  have hLidx : ∀ s, s + 2 = 2 * m → resIdx m (s + 1) = 0 := fun s hs => by
    dsimp [resIdx]; rw [if_neg (by omega)]; omega
  let ε : P 0 →ₗ[Env K m] DualBimodule K (BAlg K m) :=
    (epsMap K m).comp (qModCast K h0idx).toLinearMap
  let ι : ∀ s, s + 2 = 2 * m → RegularBimodule (BAlg K m) →ₗ[Env K m] P (s + 1) :=
    fun s hs => (qModCast K (hLidx s hs).symm).toLinearMap.comp (iotaMap K m)
  refine isMinimalSyzygy_of_resolution (envRad K m) (envRad_prod_five K m) hm P
    (fun s hs => projective_qMod K (resIdx_lt hs))
    ε ((epsMap_surjective K hm).comp (qModCast K h0idx).surjective)
    (fun s hs => resDiff K hm s hs)
    (fun s hs => resDiff_range_le_rad K hm s hs)
    ?_ (fun s hs => ?_) ι
    (fun s hs => (qModCast K (hLidx s hs).symm).injective.comp (iotaMap_injective K hm))
    (fun s hs => by
      have hc : ∀ (r : ℕ) (e : 0 = r),
          LinearMap.range ((qModCast K e).toLinearMap.comp (iotaMap K m)) ≤ envRad K m • ⊤ := by
        rintro _ rfl; exact iotaMap_range_le_rad K hm
      exact hc _ (hLidx s hs).symm)
    (fun s hs => ?_)
  · let : Module K (DualBimodule K (BAlg K m)) :=
      inferInstanceAs (Module K (Module.Dual K (BAlg K m)))
    let eD : DualBimodule K (BAlg K m) ≃ₗ[K] (Bas m → K) :=
      { toFun := fun φ z => dualTo φ (eb K z)
        invFun := fun v =>
          ({ toFun := fun p => ∑ z : Bas m, p z * v z
             map_add' := fun p q => by
               simp only [balg_add_apply, add_mul, Finset.sum_add_distrib]
             map_smul' := fun c p => by
               change (∑ z : Bas m, (c * p z) * v z) = c * ∑ z : Bas m, p z * v z
               simp only [Finset.mul_sum, mul_assoc] } :
            Module.Dual K (BAlg K m))
        left_inv := fun φ => LinearMap.ext fun p => by
          change (∑ z : Bas m, p z * dualTo φ (eb K z)) = dualTo φ p
          conv_rhs => rw [balg_eq_sum p]
          rw [map_sum]
          exact Finset.sum_congr rfl fun z _ => (map_smul (dualTo φ) (p z) (eb K z)).symm
        right_inv := fun v => funext fun z => by
          change (∑ w : Bas m, eb K z w * v w) = v z
          rw [Finset.sum_eq_single z]
          · simp [eb]
          · intro w _ hw; simp [eb, hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have : FiniteDimensional K (DualBimodule K (BAlg K m)) := Module.Finite.equiv eD.symm
    let εK : P 0 →ₗ[K] DualBimodule K (BAlg K m) :=
      eD.symm.toLinearMap.comp ((epsK K m).comp (toKMap K (qModCast K h0idx).toLinearMap))
    have hεK : ∀ x, εK x = ε x := fun x =>
      eD.injective ((LinearEquiv.apply_symm_apply eD _).trans rfl)
    have hrε : resRank m 0 ≤ Module.finrank K (LinearMap.range εK) := by
      have h1 : Module.finrank K (LinearMap.range εK) =
          Module.finrank K (LinearMap.range (epsK K m)) := by
        dsimp only [εK, P]
        have hsub : LinearMap.range ((epsK K m).comp (toKMap K (qModCast K h0idx).toLinearMap)) =
            LinearMap.range (epsK K m) := by
          have hc : ∀ (r : ℕ) (e : r = 0),
              LinearMap.range ((epsK K m).comp (toKMap K (qModCast K e).toLinearMap)) =
                LinearMap.range (epsK K m) := by rintro _ rfl; rfl
          exact hc _ h0idx
        rw [LinearMap.range_comp, hsub]; exact LinearEquiv.finrank_map_eq eD.symm _
      rw [h1]; simpa [resRank] using rank_eps K hm
    have h1 : 0 + 1 < 2 * m := by omega
    have hcomp0 : ∀ x, ε (resDiff K hm 0 h1 x) = 0 := fun x => by
      dsimp only [ε, resDiff, LinearMap.comp_apply]
      by_cases hm1 : 1 < m
      · simp only [hm1, ↓reduceDIte, LinearMap.comp_apply]
        have : ∀ {r} (e1 : 0 = r) (e2 : r = 0) (y : QMod K m 0),
            (qModCast K e2).toLinearMap ((qModCast K e1).toLinearMap y) = y := by
          intro r e1 e2 y; subst e1; rfl
        rw [this]; exact epsMap_comp_dLow hm1 _
      · have hme : m = 1 := by omega
        subst hme; simp only [lt_self_iff_false, ↓reduceDIte, LinearMap.comp_apply]
        exact epsMap_comp_dMid_one x
    refine exact_of_comp_zero_and_ranks (K := K) (resDiff K hm 0 h1) ε
      (toKMap K (resDiff K hm 0 h1)) εK (fun _ => rfl) hεK hcomp0 ?_
      (rank_resDiff K hm 0 h1) hrε
    rw [Module.finrank_pi, resRank_add hm (by omega), add_comm]
  · refine exact_of_comp_zero_and_ranks (K := K) (resDiff K hm (s + 1) hs)
      (resDiff K hm s (by omega))
      (toKMap K (resDiff K hm (s + 1) hs))
      (toKMap K (resDiff K hm s (by omega)))
      (fun _ => rfl) (fun _ => rfl) (resDiff_comp_zero K hm s hs) ?_
      (rank_resDiff K hm (s + 1) hs) (rank_resDiff K hm s (by omega))
    rw [Module.finrank_pi, resRank_add hm (by omega), add_comm]
  · let : Module K (RegularBimodule (BAlg K m)) := inferInstanceAs (Module K (Bas m → K))
    have : FiniteDimensional K (RegularBimodule (BAlg K m)) :=
      inferInstanceAs (FiniteDimensional K (Bas m → K))
    let ιK' : RegularBimodule (BAlg K m) →ₗ[K] P (s + 1) :=
      (toKMap K (qModCast K (hLidx s hs).symm).toLinearMap).comp (iotaK K m)
    have hrι : resRank m (2 * m) ≤ Module.finrank K (LinearMap.range ιK') := by
      have : Module.finrank K (LinearMap.range ιK') =
          Module.finrank K (LinearMap.range (iotaK K m)) := by
        have hc : ∀ (r : ℕ) (e : 0 = r),
            Module.finrank K (LinearMap.range
              ((toKMap K (qModCast K e).toLinearMap).comp (iotaK K m))) =
            Module.finrank K (LinearMap.range (iotaK K m)) := by rintro _ rfl; rfl
        exact hc _ (hLidx s hs).symm
      rw [this]; simpa [resRank] using rank_iota K hm
    have hs1 : s + 1 < 2 * m := by omega
    have hcompL : ∀ z, resDiff K hm s hs1 (ι s hs z) = 0 := fun z => by
      dsimp only [ι, resDiff, LinearMap.comp_apply]
      by_cases hm1 : m = 1
      · subst hm1; have hs0 : s = 0 := by omega
        subst hs0; simp only [lt_self_iff_false, ↓reduceDIte, LinearMap.comp_apply]
        exact dMid_comp_iota_one z
      · have n1 : ¬ s + 1 < m := by omega
        have n2 : s + 1 ≠ m := by omega
        simp only [n1, n2, ↓reduceDIte, LinearMap.comp_apply]
        have hcast : ∀ (k : ℕ) (hk : k = 1) (ha : 1 ≤ k) (hb : k < m)
            (r1 r2 : ℕ) (e1 : 0 = r1) (e2 : r1 = k - 1) (e3 : k = r2),
            qModCast K e3 (dHigh K ha hb (qModCast K e2 (qModCast K e1 (iotaMap K m z)))) = 0 := by
          rintro _ rfl ha hb r1 r2 e1 e2 e3; subst e1; subst e3; exact dHigh_comp_iota (by omega) z
        exact hcast (2 * m - (s + 1)) (by omega) (by omega) (by omega) _ _ _ _ _
    refine exact_of_comp_zero_and_ranks (K := K) (ι s hs) (resDiff K hm s hs1)
      ιK' (toKMap K (resDiff K hm s hs1)) (fun _ => rfl) (fun _ => rfl) hcompL ?_
      hrι (rank_resDiff K hm s hs1)
    rw [Module.finrank_pi, resRank_add hm hs1, show s + 1 + 1 = 2 * m by omega, add_comm]

theorem main_proof :
    ∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n →
      IsMinimalSyzygy (EnvelopingAlgebra K (SchurBlockAlgebra K n)) (2 * n - 2)
        (DualBimodule K (SchurBlockAlgebra K n))
        (RegularBimodule (SchurBlockAlgebra K n)) := by
  intro K _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [show 2 * (m + 1) - 2 = 2 * m by omega]
  exact isMinimalSyzygy_of_algEquiv (schurBlockAlgEquiv K m hm) (2 * m)
    (bimodule_syzygy_balg K m hm)

end M359872

end

theorem OMA.solution : type_of% @OMA.S_mo_359872.main := M359872.main_proof
