import OMAStatements.S_mo_432638
import Mathlib

open TensorProduct OMA.S_mo_432638

namespace Aux432638

variable {A E O : Type} [CommRing A] [AddCommGroup E] [Module A E] [AddCommGroup O] [Module A O]

/-- a linear functional which kills 1 and the generators of an exact free algebra is zero -/
lemma kill {W : Type} [AddCommGroup W] [Module A W] (h : Exact A E O) (l : Free A E O →ₗ[A] W) (h1 : l (1 ⊗ₜ 1) = 0)
    (hE : ∀ e, l (SymmetricAlgebra.ι A E e ⊗ₜ 1) = 0) (hO : ∀ o, l (1 ⊗ₜ ExteriorAlgebra.ι A o) = 0) : l = 0 := by
  apply LinearMap.ext_on_range (v := fun x : ({1 ⊗ₜ[A] 1} ∪ Set.range (fun e : E => SymmetricAlgebra.ι A E e ⊗ₜ[A] 1) ∪
    Set.range (fun o : O => 1 ⊗ₜ[A] ExteriorAlgebra.ι A o) : Set (Free A E O)) => (x : Free A E O))
  · rw [Subtype.range_coe]; exact h
  · rintro ⟨x, (rfl | ⟨e, rfl⟩) | ⟨o, rfl⟩⟩
    exacts [h1, hE e, hO o]

lemma even_zero [Module.Finite A E] (h : Exact A E O) : Subsingleton E := by
  by_contra hn
  rw [not_subsingleton_iff_nontrivial] at hn
  obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (Submodule A E)
  have hs : IsSimpleModule A (E ⧸ N) := isSimpleModule_iff_isCoatom.2 hN
  obtain ⟨I, hI, ⟨f⟩⟩ := isSimpleModule_iff_quot_maximal.1 hs
  let g : E →ₗ[A] A ⧸ I := f.toLinearMap ∘ₗ N.mkQ
  have hg : Function.Surjective g := f.surjective.comp N.mkQ_surjective
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI.ne_top
  let F : SymmetricAlgebra A E →ₐ[A] Polynomial (A ⧸ I) :=
    SymmetricAlgebra.lift ((Polynomial.monomial (R := A ⧸ I) 1).restrictScalars A ∘ₗ g)
  have hF : ∀ e, F (SymmetricAlgebra.ι A E e) = Polynomial.monomial 1 (g e) := fun e => by
    simp only [F, SymmetricAlgebra.lift_ι_apply]; rfl
  let l : Free A E O →ₗ[A] A ⧸ I := ((Polynomial.lcoeff (A ⧸ I) 2).restrictScalars A) ∘ₗ F.toLinearMap ∘ₗ
    (TensorProduct.rid A _).toLinearMap ∘ₗ (LinearMap.lTensor _ (ExteriorAlgebra.algebraMapInv (R := A) (M := O)).toLinearMap)
  have hl : ∀ s, l (s ⊗ₜ 1) = (F s).coeff 2 := fun s => by simp [l]
  have h0 : l = 0 := by
    apply kill h
    · rw [hl, map_one]; simp [Polynomial.coeff_one]
    · intro e; rw [hl, hF]; simp [Polynomial.coeff_monomial]
    · intro o; simp [l, ExteriorAlgebra.algebraMapInv]
  obtain ⟨e, he⟩ := hg 1
  have := hl (SymmetricAlgebra.ι A E e ^ 2)
  rw [h0, map_pow, hF, he, Polynomial.monomial_pow] at this
  simp at this

lemma odd_le {K O E : Type} [Field K] [AddCommGroup O] [Module K O] [Module.Finite K O] [AddCommGroup E] [Module K E]
    (h : Exact K E O) : Module.finrank K O ≤ 1 := by
  by_contra hn
  push Not at hn
  obtain ⟨g, hg⟩ : ∃ g : O →ₗ[K] (Fin 2 → K), Function.Surjective g := by
    have b := Module.finBasis K O
    let c : Fin 2 → Fin (Module.finrank K O) := fun i => ⟨i, by omega⟩
    have hc : Function.Injective c := fun i j hij => by simpa [c, Fin.ext_iff] using hij
    refine ⟨(LinearMap.funLeft K K c) ∘ₗ b.equivFun.toLinearMap, ?_⟩
    exact (LinearMap.funLeft_surjective_of_injective K K c hc).comp b.equivFun.surjective
  let d : O [⋀^Fin 2]→ₗ[K] K := (Matrix.detRowAlternating (R := K) (n := Fin 2)).compLinearMap g
  let fam : ∀ i, O [⋀^Fin i]→ₗ[K] K := Function.update 0 2 d
  let l₀ : ExteriorAlgebra K O →ₗ[K] K := ExteriorAlgebra.liftAlternating fam
  let l : Free K E O →ₗ[K] K := l₀ ∘ₗ (TensorProduct.lid K _).toLinearMap ∘ₗ
    (LinearMap.rTensor _ (SymmetricAlgebra.algebraMapInv (R := K) (M := E)).toLinearMap)
  have hl : ∀ s, l (1 ⊗ₜ s) = l₀ s := fun s => by simp [l]
  have h0 : l = 0 := by
    apply kill h
    · rw [hl]; simp [l₀, fam]
    · intro e; simp [l, SymmetricAlgebra.algebraMapInv]
    · intro o; rw [hl]; simp [l₀, fam]
  obtain ⟨x, hx⟩ := hg ![1, 0]
  obtain ⟨y, hy⟩ := hg ![0, 1]
  have := hl (ExteriorAlgebra.ιMulti K 2 ![x, y])
  rw [h0, ExteriorAlgebra.liftAlternating_apply_ιMulti] at this
  have e : fam 2 ![x, y] = Matrix.det ![g x, g y] := by
    simp only [fam, Function.update_self, d, AlternatingMap.compLinearMap_apply]
    show Matrix.det _ = _
    congr 1
    ext i j; fin_cases i <;> rfl
  have e2 : Matrix.det ![g x, g y] = 1 := by
    rw [hx, hy]
    show Matrix.det !![(1 : K), 0; 0, 1] = 1
    simp [Matrix.det_fin_two]
  rw [e, e2] at this
  exact zero_ne_one this

lemma exact_of (hE : Subsingleton E) (v : O) (hv : ∀ o : O, ∃ a : A, a • v = o) : Exact A E O := by
  have hS : ∀ s : SymmetricAlgebra A E, ∃ a : A, s = algebraMap A _ a := by
    intro s
    induction s using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι x => exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    | mul a b ha hb => obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a * b, by rw [map_mul]⟩
    | add a b ha hb => obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a + b, by rw [map_add]⟩
  have hX : ∀ s : ExteriorAlgebra A O, ∃ (a : A) (b : A), s = algebraMap A _ a + b • ExteriorAlgebra.ι A v := by
    intro s
    induction s using ExteriorAlgebra.induction with
    | algebraMap r => exact ⟨r, 0, by simp⟩
    | ι x => obtain ⟨b, rfl⟩ := hv x; exact ⟨0, b, by simp⟩
    | mul s t hs ht =>
      obtain ⟨a, b, rfl⟩ := hs; obtain ⟨c, d, rfl⟩ := ht
      refine ⟨a * c, a * d + c * b, ?_⟩
      have h0 : ExteriorAlgebra.ι A v * ExteriorAlgebra.ι A v = 0 := ExteriorAlgebra.ι_sq_zero v
      simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, h0, smul_zero, add_zero, add_smul, add_assoc]
      rw [mul_comm b c, add_comm ((c * b) • ExteriorAlgebra.ι A v)]
    | add s t hs ht =>
      obtain ⟨a, b, rfl⟩ := hs; obtain ⟨c, d, rfl⟩ := ht
      exact ⟨a + c, b + d, by rw [map_add, add_smul]; abel⟩
  rw [Exact, eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul s t =>
    obtain ⟨a, rfl⟩ := hS s
    obtain ⟨b, c, rfl⟩ := hX t
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, tmul_add]
    simp only [tmul_smul, ← smul_tmul']
    refine add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨v, rfl⟩

lemma two [Module.Finite A E] [Module.Finite A O] {n : ℕ} (h : Stage A E O n) (h' : Stage A E O (n + 1)) : Subsingleton E ∧ Subsingleton O := by
  unfold Stage at h h'
  by_cases hn : Even n
  · rw [if_pos hn] at h
    rw [if_neg (by rw [Nat.even_add_one]; exact not_not.2 hn)] at h'
    exact ⟨even_zero h, even_zero h'⟩
  · rw [if_neg hn] at h
    rw [if_pos (Nat.even_add_one.2 hn)] at h'
    exact ⟨even_zero h', even_zero h⟩

lemma all (h : Subsingleton E ∧ Subsingleton O) (n : ℕ) : Stage A E O n := by
  obtain ⟨h1, h2⟩ := h
  unfold Stage
  split_ifs
  · exact exact_of h1 0 fun o => ⟨0, Subsingleton.elim _ _⟩
  · exact exact_of h2 0 fun o => ⟨0, Subsingleton.elim _ _⟩

lemma stab [Module.Finite A E] [Module.Finite A O] : (∃ N, ∀ n ≥ N, Stage A E O n) ↔ Subsingleton E ∧ Subsingleton O :=
  ⟨fun ⟨N, h⟩ => two (h N le_rfl) (h (N + 1) (Nat.le_succ N)), fun h => ⟨0, fun n _ => all h n⟩⟩

end Aux432638

theorem OMA.solution : type_of% @OMA.S_mo_432638.main := by
  refine ⟨?_, fun A E O _ _ _ _ _ _ _ _ => ⟨Aux432638.stab, ⟨fun ⟨n, h, h'⟩ => Aux432638.two h h', fun h => ⟨0, Aux432638.all h 0, Aux432638.all h 1⟩⟩, Aux432638.all⟩, ?_, ?_, ?_⟩
  · intro K E O _ _ _ _ _ _ _ _ n
    have key : ∀ (E O : Type) [AddCommGroup E] [Module K E] [Module.Finite K E] [AddCommGroup O] [Module K O] [Module.Finite K O],
        Exact K E O ↔ Subsingleton E ∧ Module.finrank K O ≤ 1 := by
      intro E O _ _ _ _ _ _
      refine ⟨fun h => ⟨Aux432638.even_zero h, Aux432638.odd_le h⟩, fun ⟨h1, h2⟩ => ?_⟩
      obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h2
      exact Aux432638.exact_of h1 v hv
    unfold Stage
    by_cases hn : Even n
    · rw [if_pos hn, key]
      simp [hn, Nat.not_odd_iff_even.2 hn]
    · rw [if_neg hn, key]
      simp [hn, Nat.not_even_iff_odd.1 hn]
  · intro k A _ _ _ _ _
    rw [Aux432638.stab]
    constructor
    · rintro ⟨h, -⟩
      haveI : Algebra.FormallyUnramified k A := ⟨h⟩
      haveI : Algebra.FormallyEtale k A := Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.2 ⟨inferInstance, inferInstance⟩
      exact {}
    · intro h
      exact ⟨inferInstance, inferInstance⟩
  · intro k _ _ n
    have nt : ¬ Subsingleton (Ω[(Polynomial k)⁄k]) := by
      intro h
      have := (KaehlerDifferential.polynomialEquiv k).symm.injective.subsingleton
      exact one_ne_zero (Subsingleton.elim (1 : Polynomial k) 0)
    unfold Stage
    by_cases hn : Even n
    · rw [if_pos hn]
      exact ⟨fun h => absurd (Aux432638.even_zero h) nt, fun h => absurd hn (Nat.not_even_iff_odd.2 h)⟩
    · rw [if_neg hn]
      refine ⟨fun _ => Nat.not_even_iff_odd.1 hn, fun _ => ?_⟩
      refine Aux432638.exact_of inferInstance ((KaehlerDifferential.polynomialEquiv k).symm 1) fun o => ⟨KaehlerDifferential.polynomialEquiv k o, ?_⟩
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  · intro A _ _ _ n
    unfold Stage
    by_cases hn : Even n
    · rw [if_pos hn]
      exact ⟨fun _ => hn, fun _ => Aux432638.exact_of inferInstance 1 fun o => ⟨o, by simp⟩⟩
    · rw [if_neg hn]
      exact ⟨fun h => absurd (Aux432638.even_zero h) (not_subsingleton A), fun h => absurd h hn⟩
