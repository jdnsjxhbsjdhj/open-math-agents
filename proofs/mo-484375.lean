import OMAStatements.S_mo_484375
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_484375 Polynomial CommRing TensorProduct

noncomputable def pull {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (N : Submodule A (ℕ →₀ A)) : Submodule B (ℕ →₀ B) :=
  Submodule.span B ((fun v => v.mapRange f (map_zero _)) '' (N : Set (ℕ →₀ A)))

lemma pull_comp {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B)
    (g : B →+* D) (N : Submodule A (ℕ →₀ A)) : pull g (pull f N) = pull (g.comp f) N := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    change v ∈ Submodule.span B _ at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      refine Submodule.subset_span ⟨w, hw, ?_⟩
      ext i; simp
    | zero => simp
    | add x y _ _ hx hy =>
      have : (x + y).mapRange g (map_zero _) = x.mapRange g (map_zero _) + y.mapRange g (map_zero _) := by
        ext i; simp
      simp only [this]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : (a • x).mapRange g (map_zero _) = g a • x.mapRange g (map_zero _) := by
        ext i; simp
      simp only [this]
      exact Submodule.smul_mem _ _ hx
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    refine Submodule.subset_span ⟨v.mapRange f (map_zero _), Submodule.subset_span ⟨v, hv, rfl⟩, ?_⟩
    ext i; simp

lemma pull_id {A : Type} [CommRing A] (N : Submodule A (ℕ →₀ A)) : pull (RingHom.id A) N = N := by
  have : (fun v : ℕ →₀ A => v.mapRange (RingHom.id A) (map_zero _)) = id := by
    funext v; ext i; simp
  rw [pull, this, Set.image_id, Submodule.span_eq]

section
variable {A : Type} [CommRing A] {L : Type} [AddCommMonoid L] [Module A L] [Module.Invertible A L]

lemma inj_of {φ : L →ₗ[A] (ℕ →₀ A)} {ρ : (ℕ →₀ A) →ₗ[A] L} (h : ∀ l, ρ (φ l) = l) :
    Function.Injective φ := Function.LeftInverse.injective h

lemma range_line {φ : L →ₗ[A] (ℕ →₀ A)} {ρ : (ℕ →₀ A) →ₗ[A] L} (h : ∀ l, ρ (φ l) = l) :
    IsLine (LinearMap.range φ) := by
  refine ⟨⟨LinearMap.ker (φ.rangeRestrict ∘ₗ ρ), LinearMap.isCompl_of_proj ?_⟩,
    Module.Invertible.congr (LinearEquiv.ofInjective φ (inj_of h))⟩
  rintro ⟨_, l, rfl⟩
  ext1
  simp [h]

lemma cls_eq (N : PInf A) (e : L ≃ₗ[A] N.1) : cls N = Pic.mk A L := by
  haveI := N.2.2
  exact Pic.mk_eq_mk_iff.2 ⟨e.symm⟩

lemma exists_retr (N : PInf A) : ∃ ρ : (ℕ →₀ A) →ₗ[A] N.1, ∀ l, ρ (N.1.subtype l) = l := by
  obtain ⟨Q, hQ⟩ := N.2.1
  exact ⟨N.1.linearProjOfIsCompl Q hQ, fun l => Submodule.linearProjOfIsCompl_apply_left hQ l⟩

variable (B : Type) [CommRing B] [Algebra A B]

noncomputable def bc (φ : L →ₗ[A] (ℕ →₀ A)) : B ⊗[A] L →ₗ[B] (ℕ →₀ B) :=
  (finsuppScalarRight A B B ℕ).toLinearMap ∘ₗ φ.baseChange B

noncomputable def bcr (ρ : (ℕ →₀ A) →ₗ[A] L) : (ℕ →₀ B) →ₗ[B] B ⊗[A] L :=
  ρ.baseChange B ∘ₗ (finsuppScalarRight A B B ℕ).symm.toLinearMap

omit [Module.Invertible A L] in
lemma bc_tmul (φ : L →ₗ[A] (ℕ →₀ A)) (b : B) (l : L) :
    bc B φ (b ⊗ₜ l) = b • (φ l).mapRange (algebraMap A B) (map_zero _) := by
  ext i
  simp [bc, Algebra.smul_def, mul_comm]

omit [Module.Invertible A L] in
lemma bcr_bc {φ : L →ₗ[A] (ℕ →₀ A)} {ρ : (ℕ →₀ A) →ₗ[A] L} (h : ∀ l, ρ (φ l) = l)
    (z : B ⊗[A] L) : bcr B ρ (bc B φ z) = z := by
  have h' : ρ ∘ₗ φ = LinearMap.id := LinearMap.ext h
  simp only [bcr, bc, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h']
  simp

omit [Module.Invertible A L] in
lemma range_bc (φ : L →ₗ[A] (ℕ →₀ A)) :
    LinearMap.range (bc B φ) = pull (algebraMap A B) (LinearMap.range φ) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z with
    | zero => simp
    | tmul b l =>
      rw [bc_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ l, ⟨l, rfl⟩, rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ l, by rw [bc_tmul, one_smul]⟩
end

lemma pull_line {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (N : PInf A) :
    ∃ h : IsLine (pull f N.1), cls ⟨pull f N.1, h⟩ = Pic.mapRingHom f (cls N) := by
  letI := f.toAlgebra
  haveI := N.2.2
  obtain ⟨ρ, hρ⟩ := exists_retr N
  have hr : LinearMap.range (bc B N.1.subtype) = pull f N.1 := by
    rw [range_bc, Submodule.range_subtype]; rfl
  have hl := range_line (bcr_bc B hρ)
  rw [hr] at hl
  refine ⟨hl, ?_⟩
  rw [cls_eq (L := B ⊗[A] N.1) ⟨pull f N.1, hl⟩
    ((LinearEquiv.ofInjective _ (inj_of (bcr_bc B hρ))).trans (LinearEquiv.ofEq _ _ hr))]
  change _ = Pic.mk B (B ⊗[A] (Pic.mk A N.1))
  exact Pic.mk_eq_mk_iff.2 ⟨((Pic.mk.linearEquiv A N.1).symm.baseChange A B _ _)⟩

section
variable {R : Type} [CommRing R] {L : Type} [AddCommMonoid L] [Module R L] [Module.Invertible R L]

noncomputable def hom (φ0 φ1 : L →ₗ[R] (ℕ →₀ R)) : R[X] ⊗[R] L →ₗ[R[X]] (ℕ →₀ R[X]) :=
  (1 - X : R[X]) • bc R[X] φ0 + (X : R[X]) • bc R[X] φ1

omit [Module.Invertible R L] in
lemma spec_hom (φ0 φ1 : L →ₗ[R] (ℕ →₀ R)) (a : R) :
    specialize a (LinearMap.range (hom φ0 φ1)) = LinearMap.range ((1 - a) • φ0 + a • φ1) := by
  have key : ∀ (p : R[X]) (l : L), (hom φ0 φ1 (p ⊗ₜ l)).mapRange (evalRingHom a) (map_zero _)
      = ((1 - a) • φ0 + a • φ1) (p.eval a • l) := by
    intro p l
    ext i
    simp [hom, bc_tmul]
    ring
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z with
    | zero => simp
    | tmul b l => exact ⟨_, (key b l).symm⟩
    | add x y hx hy =>
      have : (hom φ0 φ1 (x + y)).mapRange (evalRingHom a) (map_zero _) =
        (hom φ0 φ1 x).mapRange (evalRingHom a) (map_zero _) +
        (hom φ0 φ1 y).mapRange (evalRingHom a) (map_zero _) := by
        ext i; simp
      simp only [this]
      exact Submodule.add_mem _ hx hy
  · rintro _ ⟨l, rfl⟩
    refine Submodule.subset_span ⟨_, ⟨1 ⊗ₜ l, rfl⟩, ?_⟩
    simp only [key, eval_one, one_smul]

lemma homotopic_of {φ0 φ1 : L →ₗ[R] (ℕ →₀ R)} {r : (ℕ →₀ R) →ₗ[R] L}
    (h0 : ∀ l, r (φ0 l) = l) (h1 : ∀ l, r (φ1 l) = l) (N0 N1 : PInf R)
    (e0 : N0.1 = LinearMap.range φ0) (e1 : N1.1 = LinearMap.range φ1) : Homotopic N0 N1 := by
  have h : ∀ z, bcr R[X] r (hom φ0 φ1 z) = z := by
    intro z
    simp only [hom, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      bcr_bc R[X] h0, bcr_bc R[X] h1]
    rw [← add_smul]; simp
  refine ⟨⟨_, range_line h⟩, ?_, ?_⟩
  · rw [spec_hom, e0]; simp
  · rw [spec_hom, e1]; simp

lemma bounded (φ : L →ₗ[R] (ℕ →₀ R)) : ∃ n, ∀ l i, n ≤ i → φ l i = 0 := by
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := L)
  refine ⟨Finset.univ.sup (fun j => (φ (s j)).support.sup id + 1), fun l i hi => ?_⟩
  have hl : l ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_contra hne
    have h1 : i ≤ (φ (s j)).support.sup id :=
      Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
    have h2 := Finset.le_sup (f := fun j => (φ (s j)).support.sup id + 1) (Finset.mem_univ j)
    omega
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

lemma quot_eq {φ0 φ1 : L →ₗ[R] (ℕ →₀ R)} {r0 r1 : (ℕ →₀ R) →ₗ[R] L}
    (h0 : ∀ l, r0 (φ0 l) = l) (h1 : ∀ l, r1 (φ1 l) = l) (N0 N1 : PInf R)
    (e0 : N0.1 = LinearMap.range φ0) (e1 : N1.1 = LinearMap.range φ1) :
    Quot.mk Homotopic N0 = Quot.mk Homotopic N1 := by
  obtain ⟨n0, hn0⟩ := bounded φ0
  obtain ⟨n1, hn1⟩ := bounded φ1
  let n := n0 + n1
  have hinj : Function.Injective (fun i : ℕ => i + n) := add_left_injective n
  let S : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := Finsupp.lmapDomain R R (fun i => i + n)
  let T : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := Finsupp.lcomapDomain (fun i => i + n) hinj
  have hTS : ∀ v, T (S v) = v := by
    intro v; ext i
    exact Finsupp.mapDomain_apply hinj v i
  have hT0 : ∀ l, T (φ0 l) = 0 := by
    intro l; ext i
    exact hn0 l (i + n) (by omega)
  have hT1 : ∀ l, T (φ1 l) = 0 := by
    intro l; ext i
    exact hn1 l (i + n) (by omega)
  have hS : ∀ l, (r1 ∘ₗ T) ((S ∘ₗ φ1) l) = l := by
    intro l; simp [hTS, h1]
  let N' : PInf R := ⟨LinearMap.range (S ∘ₗ φ1), range_line hS⟩
  have a0 : Homotopic N0 N' := by
    refine homotopic_of (r := r0 ∘ₗ (LinearMap.id - S ∘ₗ T) + r1 ∘ₗ T) (φ1 := S ∘ₗ φ1) ?_ ?_ N0 N' e0 rfl
    · intro l; simp [hT0, h0]
    · intro l; simp [hTS, h1]
  have a1 : Homotopic N1 N' := by
    refine homotopic_of (r := r1 ∘ₗ (LinearMap.id - S ∘ₗ T) + r1 ∘ₗ T) (φ1 := S ∘ₗ φ1) ?_ ?_ N1 N' e1 rfl
    · intro l; simp [hT1, h1]
    · intro l; simp [hTS, h1]
  exact (Quot.sound a0).trans (Quot.sound a1).symm
end

lemma cls_surj {R : Type} [CommRing R] (x : Pic R) : ∃ N : PInf R, cls N = x := by
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := x)
  let f : (ℕ →₀ R) →ₗ[R] x :=
    Finsupp.linearCombination R (fun i => if h : i < m then s ⟨i, h⟩ else 0)
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff, ← hs]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨j.1, by simp⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hg' : ∀ l, f (g l) = l := fun l => LinearMap.congr_fun hg l
  exact ⟨⟨_, range_line hg'⟩,
    (cls_eq ⟨_, range_line hg'⟩ (LinearEquiv.ofInjective g (inj_of hg'))).trans Pic.mk_eq_self⟩

lemma cls_spec {R : Type} [CommRing R] (hR : PicInvariant R) {N0 N1 : PInf R}
    (h : Homotopic N0 N1) : cls N0 = cls N1 := by
  obtain ⟨M, h0, h1⟩ := h
  obtain ⟨x, hx⟩ := hR (cls M)
  have key : ∀ (a : R) (N : PInf R), specialize a M.1 = N.1 → cls N = x := by
    intro a N hN
    obtain ⟨hl, hc⟩ := pull_line (evalRingHom a) M
    have : N = ⟨pull (evalRingHom a) M.1, hl⟩ := Subtype.ext hN.symm
    rw [this, hc, ← hx, ← Pic.mapRingHom_algebraMap, Pic.mapRingHom_mapRingHom]
    have h2 : (evalRingHom a).comp (algebraMap R R[X]) = RingHom.id R := by
      ext r; simp
    rw [h2, Pic.mapRingHom_id_apply]
  rw [key 0 N0 h0, key 1 N1 h1]

end OMA_Helpers

open OMA.S_mo_484375 Polynomial CommRing OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_484375.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ hR
    refine ⟨Equiv.ofBijective (Quot.lift cls fun _ _ h => cls_spec hR h) ⟨?_, ?_⟩, fun N => rfl⟩
    · rintro ⟨N0⟩ ⟨N1⟩ h
      change cls N0 = cls N1 at h
      haveI := N0.2.2
      haveI := N1.2.2
      obtain ⟨e⟩ := Pic.mk_eq_mk_iff.1 h
      obtain ⟨r0, h0⟩ := exists_retr N0
      obtain ⟨r1, h1⟩ := exists_retr N1
      refine quot_eq (φ0 := N0.1.subtype) (φ1 := N1.1.subtype ∘ₗ e.toLinearMap) (r0 := r0)
        (r1 := e.symm.toLinearMap ∘ₗ r1) h0 ?_ N0 N1 (Submodule.range_subtype _).symm ?_
      · intro l
        have := h1 (e l)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [this]; simp
      · rw [LinearEquiv.range_comp]; exact (Submodule.range_subtype _).symm
    · intro x
      obtain ⟨N, hN⟩ := cls_surj x
      exact ⟨Quot.mk _ N, hN⟩
  · intro R _ H x
    obtain ⟨N, rfl⟩ := cls_surj x
    let σ : R[X] →+* R[X][X] := eval₂RingHom (C.comp C) (X * C X)
    obtain ⟨hM, -⟩ := pull_line σ N
    obtain ⟨h0, hc⟩ := pull_line ((C : R →+* R[X]).comp (evalRingHom 0)) N
    have hh : Homotopic ⟨_, h0⟩ N := by
      refine ⟨⟨_, hM⟩, ?_, ?_⟩
      · change pull (evalRingHom 0) (pull σ N.1) = pull _ N.1
        rw [pull_comp]
        congr 1
        ext <;> simp [σ]
      · change pull (evalRingHom 1) (pull σ N.1) = N.1
        rw [pull_comp]
        conv_rhs => rw [← pull_id N.1]
        congr 1
        ext <;> simp [σ]
    refine ⟨Pic.mapRingHom (evalRingHom 0) (cls N), Eq.trans ?_ (hc.symm.trans (H _ _ hh))⟩
    rw [← Pic.mapRingHom_algebraMap, Pic.mapRingHom_mapRingHom]
    rfl
  · intro k _ x
    haveI : Subsingleton (Pic k[X]) := Pic.subsingleton_iff.2 fun M _ _ _ => inferInstance
    exact ⟨1, Subsingleton.elim _ _⟩
