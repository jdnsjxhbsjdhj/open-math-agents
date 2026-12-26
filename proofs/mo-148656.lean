import OMAStatements.S_mo_148656
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_148656

noncomputable def tdiag (K : Type) [Field K] : Index → K :=
  fun i => if i = Sum.inl 0 ∨ i = Sum.inr 0 then -1 else 1

lemma tdiag_mem (K : Type) [Field K] :
    Matrix.diagonal (tdiag K) ∈ Matrix.symplecticGroup (Fin 3) K := by
  rw [SymplecticGroup.mem_iff]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [tdiag, Matrix.J, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.fromBlocks]

lemma highest_mem (K : Type) [Field K] : highest K ∈ weyl K :=
  Submodule.subset_span ⟨1, by simp [cong]⟩

lemma cong_mem (K : Type) [Field K] (g : Matrix.symplecticGroup (Fin 3) K) :
    cong g (highest K) ∈ weyl K :=
  Submodule.subset_span ⟨g, rfl⟩

lemma cong_t (K : Type) [Field K] :
    cong ⟨Matrix.diagonal (tdiag K), tdiag_mem K⟩ (highest K) = - highest K := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [cong, tdiag, highest, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single]

theorem part1 (K : Type) [Field K] : Function.Injective (brauerAction (K := K)) := by
  intro d e h
  have h2 := congrFun h (Matrix.single (Sum.inl 0) (Sum.inl 1) 1)
  have h3 := congrFun h (Matrix.single (Sum.inl 0) (Sum.inr 0) 1)
  have a := congrFun (congrFun h2 (Sum.inl 0)) (Sum.inl 1)
  have b := congrFun (congrFun h2 (Sum.inl 1)) (Sum.inl 0)
  have c := congrFun (congrFun h3 (Sum.inr 0)) (Sum.inl 0)
  simp [brauerAction, form, Matrix.J, Matrix.single, Fintype.sum_sum_type,
    Fin.sum_univ_three, Matrix.fromBlocks] at a b c
  funext k
  fin_cases k
  · simpa using a
  · simpa using b
  · simp at c ⊢
    linear_combination c + b

theorem part3 (K : Type) [Field K] [CharP K 3] (f : weyl K →ₗ[K] K)
    (hf : ∀ (g : Matrix.symplecticGroup (Fin 3) K) (x y : weyl K),
      y.val = cong g x.val → f y = f x) : f = 0 := by
  have h0 : f ⟨highest K, highest_mem K⟩ = 0 := by
    have := hf ⟨Matrix.diagonal (tdiag K), tdiag_mem K⟩ ⟨highest K, highest_mem K⟩
      (-⟨highest K, highest_mem K⟩) (by simp [cong_t])
    rw [map_neg] at this
    have h2 : (2 : K) ≠ 0 := by
      intro h2
      have := (CharP.cast_eq_zero_iff K 3 2).1 (by exact_mod_cast h2)
      omega
    have : (2 : K) * f ⟨highest K, highest_mem K⟩ = 0 := by linear_combination -this
    simpa [h2] using this
  have hg : ∀ g, f ⟨cong g (highest K), cong_mem K g⟩ = 0 := by
    intro g
    rw [hf g ⟨highest K, highest_mem K⟩ _ rfl, h0]
  ext ⟨v, hv⟩
  simp only [LinearMap.zero_apply]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact hg g
  | zero => exact f.map_zero
  | add x y hx hy ihx ihy =>
    exact (f.map_add ⟨x, hx⟩ ⟨y, hy⟩).trans (by rw [ihx, ihy, add_zero])
  | smul a x hx ih =>
    exact (f.map_smul a ⟨x, hx⟩).trans (by rw [ih, smul_zero])

theorem OMA.solution : type_of% @OMA.S_mo_148656.main := by
  intro K _ _ _
  refine ⟨part1 K, ⟨LinearMap.id, ?_, ?_⟩, part3 K⟩
  · intro h
    have := LinearMap.congr_fun h 1
    simp at this
  · intro d x
    have h6 : (6 : K) = 0 := by
      have := (CharP.cast_eq_zero_iff K 3 6).2 (by norm_num)
      exact_mod_cast this
    simp [columnCell, emptyCell, h6]
