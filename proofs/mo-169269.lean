import OMAStatements.S_mo_169269
import Mathlib

namespace OMA.P_mo_169269

open OMA.S_mo_169269

lemma finIndex_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : V →ₗ[K] W) :
    finIndex f = (Module.finrank K V : ℤ) - (Module.finrank K W : ℤ) := by
  unfold finIndex
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  omega

end OMA.P_mo_169269

open OMA.P_mo_169269 OMA.S_mo_169269 in
theorem OMA.solution : type_of% @OMA.S_mo_169269.main := by
  intro R A _ _ _ τ d a b c D n e g V W U _ _ _ _ _ _ _ _ _ S T s
  refine ⟨?_, by noncomm_ring, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro htr hleib hcl
    have hcyc : ∀ x y : A, τ (y * d x) = -τ (x * d y) := fun x y => by
      have h0 : τ (d (y * x)) = 0 := hcl (y * x)
      rw [hleib y x, map_add, htr (d y) x] at h0
      exact eq_neg_of_add_eq_zero_right h0
    refine ⟨hcyc a b, ?_⟩
    unfold hochschildB1
    dsimp only
    rw [hleib b c, mul_add, map_add, mul_assoc a b (d c), ← mul_assoc a (d b) c,
      htr (a * d b) c, ← mul_assoc c a (d b)]
    ring
  · intro hidem
    have hproj : ∀ v ∈ LinearMap.range e.mulVecLin, e.mulVecLin v = v := by
      rintro _ ⟨w, rfl⟩
      change e.mulVec (e.mulVec w) = e.mulVec w
      rw [Matrix.mulVec_mulVec, hidem]
    have hker : ∀ v ∈ LinearMap.ker e.mulVecLin, e.mulVecLin v = 0 := fun v hv => hv
    have hcompl : IsCompl (LinearMap.range e.mulVecLin) (LinearMap.ker e.mulVecLin) := by
      constructor
      · rw [Submodule.disjoint_def]
        intro x hx1 hx2
        rw [← hproj x hx1, hker x hx2]
      · rw [codisjoint_iff_le_sup]
        intro x _
        have hdecomp : x = e.mulVecLin x + (x - e.mulVecLin x) := by abel
        rw [hdecomp]
        refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
        show e.mulVecLin (x - e.mulVecLin x) = 0
        rw [map_sub, hproj (e.mulVecLin x) ⟨x, rfl⟩, sub_self]
    have htr_lin : LinearMap.trace ℚ (Fin n → ℚ) e.mulVecLin = e.trace :=
      Matrix.trace_toLin'_eq e
    rw [← htr_lin]
    let br := Module.finBasis ℚ (LinearMap.range e.mulVecLin)
    let bk := Module.finBasis ℚ (LinearMap.ker e.mulVecLin)
    let bsum : Module.Basis
        (Fin (Module.finrank ℚ (LinearMap.range e.mulVecLin)) ⊕
         Fin (Module.finrank ℚ (LinearMap.ker e.mulVecLin))) ℚ (Fin n → ℚ) :=
      Module.Basis.mk
        (v := Sum.elim (fun i => (br i : Fin n → ℚ)) (fun j => (bk j : Fin n → ℚ)))
      (by
        refine (Fintype.linearIndependent_iff).mpr fun f hf => ?_
        rw [Fintype.sum_sum_type] at hf
        simp only [Sum.elim_inl, Sum.elim_inr] at hf
        have h1 : (∑ i, f (Sum.inl i) • (br i : Fin n → ℚ)) ∈ LinearMap.range e.mulVecLin :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (br i).2
        have h2 : (∑ j, f (Sum.inr j) • (bk j : Fin n → ℚ)) ∈ LinearMap.ker e.mulVecLin :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bk j).2
        have heq : (∑ i, f (Sum.inl i) • (br i : Fin n → ℚ)) =
            -(∑ j, f (Sum.inr j) • (bk j : Fin n → ℚ)) := eq_neg_of_add_eq_zero_left hf
        have h01 : (∑ i, f (Sum.inl i) • (br i : Fin n → ℚ)) = 0 :=
          (Submodule.disjoint_def.mp hcompl.disjoint) _ h1 (heq ▸ Submodule.neg_mem _ h2)
        have h02 : (∑ j, f (Sum.inr j) • (bk j : Fin n → ℚ)) = 0 := by
          rw [h01, zero_add] at hf; exact hf
        intro x
        cases x with
        | inl i =>
          have : ∑ i, f (Sum.inl i) • br i = 0 := Subtype.ext (by simpa using h01)
          exact (Fintype.linearIndependent_iff.mp br.linearIndependent) _ this i
        | inr j =>
          have : ∑ j, f (Sum.inr j) • bk j = 0 := Subtype.ext (by simpa using h02)
          exact (Fintype.linearIndependent_iff.mp bk.linearIndependent) _ this j)
      (by
        intro x _
        have hx : x ∈ LinearMap.range e.mulVecLin ⊔ LinearMap.ker e.mulVecLin := by
          rw [hcompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
        have hu' : u ∈ Submodule.span ℚ (Set.range fun i => (br i : Fin n → ℚ)) := by
          change ((⟨u, hu⟩ : LinearMap.range e.mulVecLin) : Fin n → ℚ) ∈ _
          rw [← br.sum_repr ⟨u, hu⟩]
          push_cast
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hu_mem : u ∈ Submodule.span ℚ (Set.range (Sum.elim (fun i => (br i : Fin n → ℚ)) (fun j => (bk j : Fin n → ℚ)))) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) hu'
        have hw' : w ∈ Submodule.span ℚ (Set.range fun j => (bk j : Fin n → ℚ)) := by
          change ((⟨w, hw⟩ : LinearMap.ker e.mulVecLin) : Fin n → ℚ) ∈ _
          rw [← bk.sum_repr ⟨w, hw⟩]
          push_cast
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hw_mem : w ∈ Submodule.span ℚ (Set.range (Sum.elim (fun i => (br i : Fin n → ℚ)) (fun j => (bk j : Fin n → ℚ)))) :=
          Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩) hw'
        exact Submodule.add_mem _ hu_mem hw_mem)
    rw [LinearMap.trace_eq_matrix_trace ℚ bsum e.mulVecLin, Matrix.trace, Fintype.sum_sum_type]
    have hdiag1 : ∀ i, LinearMap.toMatrix bsum bsum e.mulVecLin (Sum.inl i) (Sum.inl i) = 1 := fun i => by
      simp only [LinearMap.toMatrix_apply, bsum, Module.Basis.mk_apply, Sum.elim_inl]
      rw [hproj _ (br i).2]
      have : (br i : Fin n → ℚ) = bsum (Sum.inl i) := by simp [bsum]
      rw [this, Module.Basis.repr_self, Finsupp.single_eq_same]
    have hdiag2 : ∀ j, LinearMap.toMatrix bsum bsum e.mulVecLin (Sum.inr j) (Sum.inr j) = 0 := fun j => by
      simp only [LinearMap.toMatrix_apply, bsum, Module.Basis.mk_apply, Sum.elim_inr]
      rw [hker _ (bk j).2, map_zero, Finsupp.zero_apply]
    simp [Matrix.diag, hdiag1, hdiag2, Finset.sum_const, nsmul_eq_mul]
  · rw [Matrix.trace_mul_comm, ← mul_assoc, show g.inv * g.val = 1 from g.inv_mul, one_mul]
  · exact ⟨finIndex_eq S, by rw [finIndex_eq, finIndex_eq, finIndex_eq]; ring⟩
  · have heq : (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ s) =
        (fun k : ℕ => 1 / |(k : ℝ) + 1| ^ s) := funext fun k => by
      rw [abs_of_pos (by positivity)]; push_cast; rfl
    rw [heq]
    exact Real.summable_one_div_nat_add_rpow 1 s
