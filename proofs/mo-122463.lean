import OMAStatements.S_mo_122463

/-!
# Proof of `mo-122463`: Semicontinuity for complexes

We prove `OMA.solution : type_of% @OMA.S_mo_122463.main` completely inside
`namespace OMA.S_mo_122463` with all helper lemmas marked `private`.
-/

namespace OMA.S_mo_122463

open scoped BigOperators Matrix

universe u v

/-- Any `k + 1` linearly independent columns of a matrix `M` over a field `K`
can be selected when `k < M.rank`. -/
private lemma exists_linIndep_cols {K : Type u} [Field K] {m n : Type*} [Fintype n]
    (M : Matrix m n K) {k : ℕ} (hk : k < M.rank) :
    ∃ g : Fin (k + 1) → n, LinearIndependent K (fun j => M.col (g j)) := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' K M.col
  have := Fintype.ofInjective a ha
  rw [M.rank_eq_finrank_span_cols, ← hs, finrank_span_eq_card hl] at hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (k + 1)) (β := κ)
    (by simpa using hk)
  exact ⟨a ∘ e, hl.comp e e.injective⟩

/-- Over any field `K`, a matrix `M` has rank `≤ k` iff all `(k + 1) × (k + 1)` minors vanish. -/
private lemma rank_le_iff_minors_zero {K : Type u} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] (M : Matrix m n K) (k : ℕ) :
    M.rank ≤ k ↔ ∀ (f : Fin (k + 1) → m) (g : Fin (k + 1) → n), (M.submatrix f g).det = 0 := by
  refine ⟨fun h f g => ?_, fun h => not_lt.1 fun hk => ?_⟩
  · by_contra hne
    have := M.rank_submatrix_le f g
    rw [Matrix.rank_of_det_ne_zero hne, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg⟩ := exists_linIndep_cols M hk
  obtain ⟨f, hf⟩ := exists_linIndep_cols (k := k) (M.submatrix id g)ᵀ
    (by rw [LinearIndependent.rank_matrix (M := (M.submatrix id g)ᵀ) hg]; simp)
  exact ((M.submatrix f g).isUnit_iff_isUnit_det.1
    ((Matrix.linearIndependent_rows_iff_isUnit (A := M.submatrix f g)).1 hf)).ne_zero (h f g)

/-- Determinantal identification of rank-drop loci on `PrimeSpectrum A`, and their closedness. -/
private lemma rank_le_eq_zeroLocus {A : Type u} [CommRing A] {m n : Type*}
    [Fintype m] [Fintype n] (M : Matrix m n A) (k : ℕ) :
    {p : PrimeSpectrum A | (fiberMatrix M p).rank ≤ k} =
      PrimeSpectrum.zeroLocus (minorIdeal M (k + 1) : Set A) ∧
    IsClosed {p : PrimeSpectrum A | (fiberMatrix M p).rank ≤ k} := by
  refine (fun h => ⟨h, h ▸ PrimeSpectrum.isClosed_zeroLocus _⟩) ?_
  ext p
  simp only [Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    rank_le_iff_minors_zero, minorIdeal, Ideal.span_le, fiberMatrix, Matrix.submatrix_map,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, Ideal.algebraMap_residueField_eq_zero]
  exact ⟨fun h _ ⟨f, g, e⟩ => e ▸ h f g, fun h f g => h ⟨f, g, rfl⟩⟩

/-- Exact fiber cohomology rank formula for a `FiniteFreeComplex` at `p ∈ PrimeSpectrum A`. -/
private lemma fiberCohomDim_add_ranks_eq {A : Type u} [CommRing A]
    (K : FiniteFreeComplex A) (i : ℤ) (p : PrimeSpectrum A) :
    fiberCohomDim K i p +
      (fiberMatrix (K.d (i - 1)) p).rank +
      (fiberMatrix (K.d i) p).rank = K.rank i := by
  have h0 : ∀ j j' (h : j + 1 = j'),
      K.d j' * (K.d j).reindex (Equiv.cast (by rw [h])) (Equiv.refl _) = (0 : Matrix _ _ A) := by
    rintro j _ rfl
    simpa using K.d_sq j
  have hle : LinearMap.range (fiberDiffPrev K i p) ≤ LinearMap.ker (fiberDiff K i p) := by
    rw [LinearMap.range_le_ker_iff, fiberDiff, fiberDiffPrev, fiberMatrix, fiberMatrix,
      ← Matrix.mulVecLin_mul, ← Matrix.map_mul, h0 (i - 1) i (by omega)]
    simp
  have h1 : fiberCohomDim K i p + _ = _ := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (fiberDiffPrev K i p)).comap (LinearMap.ker (fiberDiff K i p)).subtype)
  have h2 : (fiberMatrix (K.d i) p).rank + _ = _ :=
    (fiberDiff K i p).finrank_range_add_finrank_ker.trans (Module.finrank_fin_fun _)
  have h3 : Module.finrank p.asIdeal.ResidueField (LinearMap.range (fiberDiffPrev K i p)) =
      (fiberMatrix (K.d (i - 1)) p).rank :=
    Matrix.rank_reindex (Equiv.cast (by rw [sub_add_cancel])) (Equiv.refl _)
      (fiberMatrix (K.d (i - 1)) p)
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h1
  omega

/-- Upper semicontinuity of `p ↦ fiberCohomDim K i p` on `PrimeSpectrum A`. -/
private lemma isClosed_fiberCohomDim_ge {A : Type u} [CommRing A]
    (K : FiniteFreeComplex A) (i : ℤ) (n : ℕ) :
    IsClosed {p : PrimeSpectrum A | n ≤ fiberCohomDim K i p} := by
  convert isClosed_biUnion_finset fun a (_ : a ∈ Finset.range (K.rank i + 1 - n)) =>
    (rank_le_eq_zeroLocus (K.d (i - 1)) a).2.inter
      (rank_le_eq_zeroLocus (K.d i) (K.rank i - n - a)).2
  ext p
  have := fiberCohomDim_add_ranks_eq K i p
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, exists_prop]
  exact ⟨fun h => ⟨_, by omega, le_rfl, by omega⟩, fun ⟨a, h1, h2, h3⟩ => by omega⟩

/-- Constancy of the alternating Euler characteristic for bounded finite free complexes. -/
private lemma euler_char_const {A : Type u} [CommRing A]
    (K : FiniteFreeComplex A) (a b : ℤ) (hb : IsBoundedIn K a b) (p : PrimeSpectrum A) :
    ∑ i ∈ Finset.Icc a b, (-1 : ℤ) ^ (i - a).toNat * (fiberCohomDim K i p : ℤ) =
      ∑ i ∈ Finset.Icc a b, (-1 : ℤ) ^ (i - a).toNat * (K.rank i : ℤ) := by
  have h0 := (fiberMatrix (K.d (a - 1)) p).rank_le_width.trans_eq (hb _ (.inl (by omega)))
  have key : ∀ c, a ≤ c → ∑ i ∈ Finset.Icc a c, (-1 : ℤ) ^ (i - a).toNat * (K.rank i : ℤ) =
      ∑ i ∈ Finset.Icc a c, (-1 : ℤ) ^ (i - a).toNat * (fiberCohomDim K i p : ℤ) +
        (-1) ^ (c - a).toNat * (fiberMatrix (K.d c) p).rank := by
    intro c hc
    induction c, hc using Int.leInduction with
    | base =>
      have := fiberCohomDim_add_ranks_eq K a p
      simp
      omega
    | succ c hc ih =>
      have := fiberCohomDim_add_ranks_eq K (c + 1) p
      rw [add_sub_cancel_right] at this
      rw [show Finset.Icc a (c + 1) = insert (c + 1) (Finset.Icc a c) by ext; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
        show (c + 1 - a).toNat = (c - a).toNat + 1 by omega, pow_succ]
      push_cast [← this]
      ring
  obtain hab | hab := lt_or_ge b a
  · simp [Finset.Icc_eq_empty_of_lt hab]
  rw [key b hab, Nat.le_zero.1 ((fiberMatrix (K.d b) p).rank_le_height.trans_eq
    (hb _ (.inr (by omega))))]
  simp

end OMA.S_mo_122463

theorem OMA.solution : type_of% @OMA.S_mo_122463.main :=
  ⟨fun _ _ _ _ _ _ _ _ => OMA.S_mo_122463.rank_le_eq_zeroLocus,
   fun _ _ => OMA.S_mo_122463.fiberCohomDim_add_ranks_eq,
   fun _ _ => OMA.S_mo_122463.isClosed_fiberCohomDim_ge,
   fun _ _ => OMA.S_mo_122463.euler_char_const,
   fun _ _ _ _ hopen hcov _ hclosed n =>
     (TopologicalSpace.IsOpenCover.of_sets hopen hcov).isClosed_iff_coe_preimage.2
       fun α => hclosed α n⟩
