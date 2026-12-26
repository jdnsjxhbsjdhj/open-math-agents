import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# A module from the limiting matrix action

Scalar matrices lift individually. This gives coordinate generators over B
and transports regularity by an additive equivalence. The lifts need no
compatibility with addition or multiplication.
-/

namespace MatrixModule

open IsLocalRing RingTheory.Sequence

section Coordinates

variable {A B : Type} [CommRing A] [CommRing B] {d : ℕ} [Module B (Fin d → A)]

private lemma coordinates_mem (P : Submodule B (Fin d → A)) (v : Fin d → A)
    (h : ∀ i, v i • Pi.basisFun A (Fin d) i ∈ P) : v ∈ P := by
  rw [← (Pi.basisFun A (Fin d)).sum_repr v]
  refine P.sum_mem fun i _ => ?_
  rw [Pi.basisFun_repr]
  exact h i

private lemma finite_vectors (f : A → B) (hf : ∀ a (v : Fin d → A), f a • v = a • v) :
    Module.Finite B (Fin d → A) := by
  refine Module.Finite.of_fg_top (Submodule.fg_iff_exists_fin_generating_family.mpr
    ⟨d, Pi.basisFun A (Fin d), ?_⟩)
  apply top_unique
  intro v _
  refine coordinates_mem _ v fun i => ?_
  rw [← hf]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private lemma lift_regularity (f : A → B) (hf : ∀ a (v : Fin d → A), f a • v = a • v)
    (ys : List A) (hreg : RingTheory.Sequence.IsRegular A ys) :
    IsWeaklyRegular (Fin d → A) (ys.map f) := by
  have h : IsWeaklyRegular (Fin d → A) ys :=
    ((TensorProduct.lid A (Fin d → A)).isWeaklyRegular_congr ys).mp
      (hreg.toIsWeaklyRegular.isWeaklyRegular_rTensor (M₂ := Fin d → A))
  refine ((AddEquiv.refl (Fin d → A)).isWeaklyRegular_congr (as := ys)
    (bs := ys.map f) ?_).mp h
  exact List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun a _ v => (hf a v).symm)

private lemma maximal_lift [IsLocalRing A] [IsLocalRing B] (hd : 0 < d)
    {a : A} {b : B} (h : ∀ v : Fin d → A, b • v = a • v) (ha : a ∈ maximalIdeal A) :
    b ∈ maximalIdeal B := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hb
  obtain ⟨c, hc⟩ := isUnit_iff_dvd_one.mp hb
  have e : a • (c • (1 : Fin d → A)) = 1 := by
    rw [← h, ← mul_smul, ← hc, one_smul]
  exact ha (isUnit_iff_dvd_one.mpr
    ⟨(c • (1 : Fin d → A)) ⟨0, hd⟩, (congrFun e ⟨0, hd⟩).symm⟩)

private lemma finite_cut [IsLocalRing A] [Finite (ResidueField A)]
    (f : A → B) (hf : ∀ a (v : Fin d → A), f a • v = a • v)
    (ys : List A) (hspan : Ideal.ofList ys = maximalIdeal A) :
    Finite ((Fin d → A) ⧸ (Ideal.ofList (ys.map f) • ⊤ : Submodule B (Fin d → A))) := by
  let P : Submodule B (Fin d → A) := Ideal.ofList (ys.map f) • ⊤
  have kill (a : A) (ha : a ∈ maximalIdeal A) (v : Fin d → A) : a • v ∈ P := by
    rw [← hspan] at ha
    change a ∈ Submodule.span A {r | r ∈ ys} at ha
    induction ha using Submodule.span_induction with
    | mem r hr =>
      rw [← hf]
      have hr' : f r ∈ Ideal.ofList (ys.map f) :=
        Ideal.subset_span (List.mem_map.mpr ⟨r, hr, rfl⟩)
      exact Submodule.smul_mem_smul hr' Submodule.mem_top
    | zero => rw [zero_smul]; exact P.zero_mem
    | add a b _ _ ha hb => rw [add_smul]; exact P.add_mem ha hb
    | smul c a _ ha =>
      rw [smul_eq_mul, mul_smul, ← hf c]
      exact P.smul_mem _ ha
  choose g hg using (residue_surjective (R := A))
  let lift : (Fin d → ResidueField A) → (Fin d → A) ⧸ P :=
    fun w => P.mkQ (fun i => g (w i))
  refine Finite.of_surjective lift ?_
  intro q
  obtain ⟨v, rfl⟩ := P.mkQ_surjective q
  refine ⟨fun i => residue A (v i), ?_⟩
  change P.mkQ (fun i => g (residue A (v i))) = P.mkQ v
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine coordinates_mem P _ fun i => kill _ ?_ _
  rw [← residue_eq_zero_iff, Pi.sub_apply, map_sub, hg, sub_self]

end Coordinates

open scoped Matrix.Module in
theorem construct (A B : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Finite (ResidueField A)] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (d : ℕ) (hd : 0 < d) (ys : List A) (hreg : RingTheory.Sequence.IsRegular A ys)
    (hspan : Ideal.ofList ys = maximalIdeal A) (K J : Ideal B)
    (ρ : B →+* Matrix (Fin d) (Fin d) A)
    (hs : ∀ a : A, ∃ b : B, ρ b = Matrix.scalar (Fin d) a)
    (hk : ∀ b ∈ K, ∀ i j, ∃ z ∈ J, ρ z = Matrix.scalar (Fin d) (ρ b i j)) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module B U) (_ : Module.Finite B U)
      (_ : Nontrivial U) (s : List B), s.length = ys.length ∧
      (∀ x ∈ s, x ∈ maximalIdeal B) ∧ IsWeaklyRegular U s ∧
      IsFiniteLength B (U ⧸ (Ideal.ofList s • ⊤ : Submodule B U)) ∧
      K • (⊤ : Submodule B U) ≤ J • ⊤ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Module B (Fin d → A) := Module.compHom (Fin d → A) ρ
  have act (b : B) (a : A) (he : ρ b = Matrix.scalar (Fin d) a) (v : Fin d → A) :
      b • v = a • v := by
    change ρ b • v = a • v
    rw [he, Matrix.Module.scalar_smul]
  choose f hρ using hs
  have hf (a : A) (v : Fin d → A) : f a • v = a • v := act _ _ (hρ a) v
  haveI hfin : Module.Finite B (Fin d → A) := finite_vectors f hf
  refine ⟨Fin d → A, inferInstance, inferInstance, hfin, inferInstance, ys.map f,
    by simp only [List.length_map], ?_, lift_regularity f hf ys hreg, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    apply maximal_lift hd (hf a)
    rw [← hspan]
    exact Ideal.subset_span ha
  · haveI := finite_cut f hf ys hspan
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, isArtinian_of_finite⟩
  · refine Submodule.smul_le.mpr fun b hb v _ => coordinates_mem _ _ fun i => ?_
    change (∑ j, ρ b i j • v j) • Pi.basisFun A (Fin d) i ∈
      J • (⊤ : Submodule B (Fin d → A))
    rw [Finset.sum_smul]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨z, hz, he⟩ := hk b hb i j
    rw [smul_eq_mul, mul_smul, ← act z _ he]
    exact Submodule.smul_mem_smul hz Submodule.mem_top

end MatrixModule

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 :=
  MatrixModule.construct
