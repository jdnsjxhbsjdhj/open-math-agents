import OMAStatements.S_mo_247370
import Mathlib

namespace OMA_H_S
open MvPolynomial OMA.S_mo_247370 TrivSqZeroExt DualNumber
variable (k : Type) [Field k]

noncomputable def psi (c : k) : R3 k →ₐ[k] DualNumber (Polynomial k) :=
  aeval ![ε, inl (Polynomial.C c) * ε, inl Polynomial.X]

lemma ker_fst (c : k) : linePrime k = RingHom.ker ((fstHom k _ _).comp (psi k c)) := by
  refine le_antisymm (Ideal.span_le.2 (by simp [psi, Set.insert_subset_iff])) fun p hp => ?_
  have h : Ideal.Quotient.mkₐ k (linePrime k) = (Polynomial.aeval (Ideal.Quotient.mkₐ k _ (X 2))).comp ((fstHom k _ _).comp (psi k c)) :=
    algHom_ext fun i => by
      fin_cases i <;> simp [psi, Ideal.Quotient.eq_zero_iff_mem] <;> exact Ideal.subset_span (by simp)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, h, AlgHom.comp_apply, RingHom.mem_ker.1 hp, map_zero]

lemma ker_psi (c : k) : doubleLine k c = RingHom.ker (psi k c) := by
  refine le_antisymm (Ideal.span_le.2 (by simp [psi, algebraMap_eq_inl', Set.insert_subset_iff])) fun p hp => ?_
  let q := Ideal.Quotient.mkₐ k (doubleLine k c)
  have hy : q (X 1) = q (C c * X 0) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (Ideal.subset_span (by simp))
  have h : q = (DualNumber.lift (R := k) ⟨(Polynomial.aeval (q (X 2)), q (X 0)), by
      rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp [sq])),
      fun _ => Commute.all _ _⟩).comp (psi k c) :=
    algHom_ext fun i => by fin_cases i <;> simp [psi, hy]
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((DFunLike.congr_fun h p).trans (by simp [RingHom.mem_ker.1 hp]))

lemma mem_I (c : k) (p : R3 k) : p ∈ doubleLine k c ↔ psi k c p = 0 := by
  rw [ker_psi]; rfl

lemma mem_P (c : k) (p : R3 k) : p ∈ linePrime k ↔ (psi k c p).fst = 0 := by
  rw [ker_fst k c]; rfl

lemma surj (c : k) : Function.Surjective (psi k c) := fun w =>
  ⟨Polynomial.aeval (X 2) w.fst + Polynomial.aeval (X 2) w.snd * X 0, by
    have h (a) : psi k c (Polynomial.aeval (X 2) a) = inl a :=
      DFunLike.congr_fun (Polynomial.algHom_ext (by simp [psi]) :
        (psi k c).comp (Polynomial.aeval (X 2)) = inlAlgHom k _ _) a
    rw [map_add, map_mul, h, h]
    ext1 <;> simp [psi]⟩

end OMA_H_S

open OMA_H_S OMA.S_mo_247370 MvPolynomial TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_247370.main := by
  have hP : ∀ (k : Type) [Field k], (linePrime k).IsPrime := fun k _ => ker_fst k 0 ▸ RingHom.ker_isPrime _
  refine ⟨hP, fun k _ c => ?_, fun k _ c1 c2 => ⟨fun h => ?_, fun h => h ▸ rfl⟩, fun k _ c => ?_,
    fun R _ I _ hr h => h.radical ▸ hr⟩
  · have h2 : linePrime k ^ 2 ≤ doubleLine k c := (pow_two _).trans_le (Ideal.mul_le.2 fun a ha b hb => by
      simp_all [mem_I, mem_P k c, TrivSqZeroExt.ext_iff])
    have hle : doubleLine k c ≤ linePrime k := fun p hp => by simp_all [mem_I, mem_P k c]
    have hx : X 0 ∉ doubleLine k c := by simp [mem_I, psi, TrivSqZeroExt.ext_iff]
    have hx2 : X 0 ^ 2 ∈ doubleLine k c := Ideal.subset_span (by simp)
    have hrad : (doubleLine k c).radical = linePrime k :=
      le_antisymm ((hP k).radical_le_iff.2 hle) fun p hp => ⟨2, h2 (Ideal.pow_mem_pow hp 2)⟩
    refine ⟨h2, hle.lt_of_ne fun h => hx (h ▸ Ideal.subset_span (by simp)), hrad,
      Ideal.isPrimary_iff.2 ⟨fun h => hx (h ▸ Submodule.mem_top), fun {a b} hab => ?_⟩,
      fun h => hx (h.mem_of_pow_mem 2 hx2), fun h => hx (h ⟨2, hx2⟩)⟩
    by_cases ha : (psi k c a).fst = 0 <;> simp_all [mem_I, mem_P k c, TrivSqZeroExt.ext_iff]
  · have : X 1 - C c2 * X 0 ∈ doubleLine k c1 := h ▸ Ideal.subset_span (by simp)
    simpa [mem_I, psi, TrivSqZeroExt.ext_iff, algebraMap_eq_inl', sub_eq_zero] using this
  · let e := (Ideal.quotientEquivAlgOfEq k (ker_psi k c)).trans (Ideal.quotientKerAlgEquivOfSurjective (surj k c))
    have hz : e (Ideal.Quotient.mk _ (X 2)) = psi k c (X 2) := rfl
    have key (u) : e (Ideal.Quotient.mk _ (X 2) * u) = (Polynomial.X * (e u).fst, Polynomial.X * (e u).snd) := by
      rw [map_mul, hz]
      ext1 <;> simp [psi]
    refine ⟨e.toLinearEquiv, key, fun u hu => ?_⟩
    obtain ⟨w, rfl⟩ := e.symm.surjective u
    simpa [hz, psi, TrivSqZeroExt.ext_iff] using congrArg e hu
