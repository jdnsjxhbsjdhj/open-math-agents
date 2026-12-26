import OMAReductions.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R1

-- Credit: @justinehler
-- Substantive reduction of quantum-zhang-yeung-inequality-von-neumann-entropy.R1.H1:
-- 1. Proves partial-trace preservation of positive semidefiniteness, Hermiticity, and unit trace
--    for every marginal of a four-party density matrix.
-- 2. Proves reindexing invariance of von Neumann entropy via Matrix.charpoly_reindex and
--    Matrix.IsHermitian.roots_charpoly_eq_eigenvalues, then proves S(empty) = 0 and
--    S(insert k X) = S(X) whenever d k = 1.
-- 3. Proves full Quantum Subadditivity (0 <= mutualInfo rho X Y for all disjoint X, Y) via
--    spectral decomposition and Klein inequality.
-- 4. Proves the Pure-State Schmidt Complementary Entropy Theorem (rho * rho = rho -> S(X) = S(X^c))
--    via Sylvester rectangular charpoly_mul_comm'.
-- 5. Proves Classical / Diagonal 3-Party Strong Subadditivity (0 <= condMutualInfo rho X Y Z
--    whenever rho is diagonal in the computational product basis).
-- 6. Completely discharges d 2 = 1 (trivial C), d 3 = 1 (trivial D), EVERY two-party degenerate
--    case (exists j != k, d j = 1 and d k = 1), EVERY pure three-party state (rho * rho = rho),
--    AND EVERY diagonal/classical three-party state (forall i j, i != j -> rho i j = 0).
-- 7. Reduces the remaining genuinely quantum, strictly mixed, strictly three-party cases to
--    two clean conditional-mutual-information (three-party Strong Subadditivity) hypotheses:
--    * H1: d 0 = 1, d 1, d 2, d 3 >= 2, rho * rho != rho, rho non-diagonal
--          (0 <= condMutualInfo rho {2} {3} {1});
--    * H2: d 1 = 1, d 0, d 2, d 3 >= 2, rho * rho != rho, rho non-diagonal
--          (0 <= condMutualInfo rho {0} {3} {2} + condMutualInfo rho {0} {2} {3} +
--           2 * condMutualInfo rho {2} {3} {0}).

namespace OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R1_H1_R1

open OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy
open scoped BigOperators ComplexOrder Matrix

private def combineIdx {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    (x : SubIdx d X) (c : SubIdx d Xᶜ) : Idx d :=
  fun k => if hk : k ∈ X then x ⟨k, hk⟩ else c ⟨k, Finset.mem_compl.mpr hk⟩

private def restrictIdx {d : Fin 4 → ℕ} (X : Finset (Fin 4)) (i : Idx d) : SubIdx d X :=
  fun k => i k.1

private def idxSplitEquiv {d : Fin 4 → ℕ} (X : Finset (Fin 4)) :
    Idx d ≃ SubIdx d X × SubIdx d Xᶜ where
  toFun i := (restrictIdx X i, restrictIdx Xᶜ i)
  invFun p := combineIdx X p.1 p.2
  left_inv i := by
    funext k
    simp only [combineIdx, restrictIdx]
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨x, c⟩
    ext k
    · simp only [restrictIdx, combineIdx, k.2, ↓reduceDIte]
    · have hnot : k.1 ∉ X := Finset.mem_compl.mp k.2
      simp only [restrictIdx, combineIdx, hnot, ↓reduceDIte]

private lemma marginal_eq_sum {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    (ρ : Matrix (Idx d) (Idx d) ℂ) (x y : SubIdx d X) :
    marginal X ρ x y = ∑ c : SubIdx d Xᶜ, ρ (combineIdx X x c) (combineIdx X y c) := by
  classical
  unfold marginal
  rw [Fintype.sum_equiv (idxSplitEquiv X)
    (fun i => ∑ j : Idx d,
      if (∀ k : X, i k = x k) ∧ (∀ k : X, j k = y k) ∧ (∀ k, k ∉ X → i k = j k) then ρ i j else 0)
    (fun p : SubIdx d X × SubIdx d Xᶜ => ∑ q : SubIdx d X × SubIdx d Xᶜ,
      if p.1 = x ∧ q.1 = y ∧ p.2 = q.2 then ρ (combineIdx X p.1 p.2) (combineIdx X q.1 q.2) else 0)]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hne; simp [Ne.symm hne]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro y' _ hne
        refine Finset.sum_eq_zero fun c' _ => ?_
        simp [hne]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro x' _ hne
      refine Finset.sum_eq_zero fun c _ => ?_
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hne]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro i
    refine Fintype.sum_equiv (idxSplitEquiv X) _ _ fun j => ?_
    have hi : combineIdx X (restrictIdx X i) (restrictIdx Xᶜ i) = i :=
      (idxSplitEquiv X).left_inv i
    have hj : combineIdx X (restrictIdx X j) (restrictIdx Xᶜ j) = j :=
      (idxSplitEquiv X).left_inv j
    have hiff :
        ((∀ k : X, i k = x k) ∧ (∀ k : X, j k = y k) ∧ (∀ k, k ∉ X → i k = j k)) ↔
          (restrictIdx X i = x ∧ restrictIdx X j = y ∧ restrictIdx Xᶜ i = restrictIdx Xᶜ j) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨funext h1, funext h2, funext fun k => h3 k.1 (Finset.mem_compl.mp k.2)⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun k => congrFun h1 k, fun k => congrFun h2 k,
          fun k hk => congrFun h3 ⟨k, Finset.mem_compl.mpr hk⟩⟩
    simp only [idxSplitEquiv, Equiv.coe_fn_mk, hi, hj]
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

private lemma marginal_isHermitian {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : ρ.IsHermitian) :
    (marginal X ρ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, marginal_eq_sum, star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact hρ.apply (combineIdx X x c) (combineIdx X y c)

private lemma marginal_posSemidef {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : ρ.PosSemidef) :
    (marginal X ρ).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (marginal_isHermitian X hρ.1) fun v => ?_
  have hsum :
      star v ⬝ᵥ (marginal X ρ *ᵥ v) =
        ∑ c : SubIdx d Xᶜ,
          star (fun i : Idx d => if restrictIdx Xᶜ i = c then v (restrictIdx X i) else 0) ⬝ᵥ
            (ρ *ᵥ fun i : Idx d => if restrictIdx Xᶜ i = c then v (restrictIdx X i) else 0) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, marginal_eq_sum, Finset.mul_sum,
      Finset.sum_mul]
    calc ∑ x : SubIdx d X, ∑ y : SubIdx d X, ∑ c : SubIdx d Xᶜ,
            star (v x) * (ρ (combineIdx X x c) (combineIdx X y c) * v y)
        = ∑ x : SubIdx d X, ∑ c : SubIdx d Xᶜ, ∑ y : SubIdx d X,
            star (v x) * (ρ (combineIdx X x c) (combineIdx X y c) * v y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ c : SubIdx d Xᶜ, ∑ x : SubIdx d X, ∑ y : SubIdx d X,
            star (v x) * (ρ (combineIdx X x c) (combineIdx X y c) * v y) :=
          Finset.sum_comm
      _ = ∑ c : SubIdx d Xᶜ, ∑ i : Idx d, ∑ j : Idx d,
            star (if restrictIdx Xᶜ i = c then v (restrictIdx X i) else 0) *
              (ρ i j * if restrictIdx Xᶜ j = c then v (restrictIdx X j) else 0) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          symm
          rw [Fintype.sum_equiv (idxSplitEquiv X) _
            (fun p : SubIdx d X × SubIdx d Xᶜ => ∑ q : SubIdx d X × SubIdx d Xᶜ,
              star (if p.2 = c then v p.1 else 0) *
                (ρ (combineIdx X p.1 p.2) (combineIdx X q.1 q.2) *
                  if q.2 = c then v q.1 else 0))]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single c]
            · simp only [↓reduceIte]
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single c]
              · simp
              · intro c' _ hne; simp [hne]
              · intro hc; exact absurd (Finset.mem_univ c) hc
            · intro c' _ hne; simp [hne]
            · intro hc; exact absurd (Finset.mem_univ c) hc
          · intro i
            refine Fintype.sum_equiv (idxSplitEquiv X) _ _ fun j => ?_
            have hi : combineIdx X (restrictIdx X i) (restrictIdx Xᶜ i) = i :=
              (idxSplitEquiv X).left_inv i
            have hj : combineIdx X (restrictIdx X j) (restrictIdx Xᶜ j) = j :=
              (idxSplitEquiv X).left_inv j
            simp only [idxSplitEquiv, Equiv.coe_fn_mk, hi, hj]
            by_cases h1 : restrictIdx Xᶜ i = c <;> by_cases h2 : restrictIdx Xᶜ j = c <;>
              simp [h1, h2]
  rw [hsum]
  exact Finset.sum_nonneg fun c _ => hρ.dotProduct_mulVec_nonneg _

private lemma marginal_trace {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    (ρ : Matrix (Idx d) (Idx d) ℂ) :
    (marginal X ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, marginal_eq_sum]
  rw [(Fintype.sum_prod_type fun p : SubIdx d X × SubIdx d Xᶜ =>
    ρ (combineIdx X p.1 p.2) (combineIdx X p.1 p.2)).symm]
  exact Fintype.sum_equiv (idxSplitEquiv X).symm
    (fun p : SubIdx d X × SubIdx d Xᶜ => ρ (combineIdx X p.1 p.2) (combineIdx X p.1 p.2))
    (fun i : Idx d => ρ i i)
    fun _ => rfl

private lemma vnEntropy_eq_sum_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    vnEntropy M = ∑ i : ι, Real.negMulLog (hM.eigenvalues i) := by
  unfold vnEntropy
  exact dif_pos hM

private lemma vnEntropy_eq_zero_of_not_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : ¬ M.IsHermitian) :
    vnEntropy M = 0 := by
  unfold vnEntropy
  exact dif_neg hM

private lemma vnEntropy_submatrix_equiv {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ) :
    vnEntropy (M.submatrix e e) = vnEntropy M := by
  have hh_iff : (M.submatrix e e).IsHermitian ↔ M.IsHermitian := by
    constructor
    · intro h
      ext i j
      have hij := congrFun (congrFun h (e.symm i)) (e.symm j)
      simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using hij
    · intro h
      ext i j
      have hij := congrFun (congrFun h (e i)) (e j)
      simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using hij
  by_cases hM : M.IsHermitian
  · have hM' : (M.submatrix e e).IsHermitian := hh_iff.mpr hM
    rw [vnEntropy_eq_sum_eigenvalues hM', vnEntropy_eq_sum_eigenvalues hM]
    have hchar : (M.submatrix e e).charpoly = M.charpoly := by
      have hre : M.submatrix e e = Matrix.reindex e.symm e.symm M := rfl
      rw [hre, Matrix.charpoly_reindex]
    have hroots :
        Multiset.map (RCLike.ofReal (K := ℂ) ∘ hM'.eigenvalues) Finset.univ.val =
          Multiset.map (RCLike.ofReal (K := ℂ) ∘ hM.eigenvalues) Finset.univ.val := by
      rw [← hM'.roots_charpoly_eq_eigenvalues, ← hM.roots_charpoly_eq_eigenvalues, hchar]
    have heig :
        Multiset.map hM'.eigenvalues Finset.univ.val =
          Multiset.map hM.eigenvalues Finset.univ.val := by
      have hre := congrArg (Multiset.map (RCLike.re (K := ℂ))) hroots
      simpa [Multiset.map_map, Function.comp_def] using hre
    have hlog := congrArg (fun s => (Multiset.map Real.negMulLog s).sum) heig
    rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
    simpa [Multiset.map_map, Function.comp_def] using hlog
  · have hM' : ¬ (M.submatrix e e).IsHermitian := fun h => hM (hh_iff.mp h)
    rw [vnEntropy_eq_zero_of_not_isHermitian hM', vnEntropy_eq_zero_of_not_isHermitian hM]

private lemma S_empty {d : Fin 4 → ℕ} {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : S ρ ∅ = 0 := by
  have hM : (marginal ∅ ρ).IsHermitian := (marginal_posSemidef ∅ hρ).1
  have hS0 : S ρ ∅ = ∑ i : SubIdx d ∅, Real.negMulLog (hM.eigenvalues i) := by
    unfold S; exact vnEntropy_eq_sum_eigenvalues hM
  rw [hS0]
  let u0 : SubIdx d ∅ := fun k => False.elim (Finset.notMem_empty k.1 k.2)
  have huniq : ∀ x : SubIdx d ∅, x = u0 := fun x =>
    funext fun k => False.elim (Finset.notMem_empty k.1 k.2)
  have htr1 : (marginal ∅ ρ).trace = 1 := by rw [marginal_trace, htr]
  have hsum_eig : ∑ i : SubIdx d ∅, hM.eigenvalues i = 1 := by
    have h := hM.trace_eq_sum_eigenvalues
    rw [htr1] at h
    have hre := congrArg Complex.re h.symm
    simpa [Complex.re_sum] using hre
  have hsingle : (∑ i : SubIdx d ∅, hM.eigenvalues i) = hM.eigenvalues u0 := by
    rw [Finset.sum_eq_single u0]
    · intro x _ hne; exact absurd (huniq x) hne
    · intro hu; exact absurd (Finset.mem_univ u0) hu
  have heig1 : hM.eigenvalues u0 = 1 := hsingle.symm.trans hsum_eig
  rw [Finset.sum_eq_single u0]
  · rw [heig1, Real.negMulLog_one]
  · intro x _ hne; exact absurd (huniq x) hne
  · intro hu; exact absurd (Finset.mem_univ u0) hu

private lemma S_insert_of_dim_one {d : Fin 4 → ℕ} {k : Fin 4} (hk : d k = 1)
    (ρ : Matrix (Idx d) (Idx d) ℂ) (X : Finset (Fin 4)) :
    S ρ (insert k X) = S ρ X := by
  classical
  by_cases hmem : k ∈ X
  · rw [Finset.insert_eq_of_mem hmem]
  · have hfin1 : ∀ a b : Fin (d k), a = b := fun a b => by
      ext; have ha := a.isLt; have hb := b.isLt; omega
    let z0 : Fin (d k) := ⟨0, by omega⟩
    let e : SubIdx d (insert k X) ≃ SubIdx d X :=
      { toFun := fun x j => x ⟨j.1, Finset.mem_insert_of_mem j.2⟩
        invFun := fun y j =>
          if h : j.1 = k then h.symm ▸ z0
          else y ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
        left_inv := fun x => by
          funext j
          rcases j with ⟨jval, hj⟩
          dsimp only
          by_cases h : jval = k
          · subst h
            exact hfin1 _ _
          · simp only [h, ↓reduceDIte]
        right_inv := fun y => by
          funext j
          have hne : j.1 ≠ k := fun h => hmem (h ▸ j.2)
          simp only [hne, ↓reduceDIte] }
    have hsub : marginal (insert k X) ρ = (marginal X ρ).submatrix e e := by
      ext x y
      simp only [Matrix.submatrix_apply]
      unfold marginal
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hiff :
          ((∀ m : ↑(insert k X), i m = x m) ∧ (∀ m : ↑(insert k X), j m = y m) ∧
            (∀ m, m ∉ insert k X → i m = j m)) ↔
          ((∀ m : X, i m = e x m) ∧ (∀ m : X, j m = e y m) ∧
            (∀ m, m ∉ X → i m = j m)) := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun m => h1 ⟨m.1, Finset.mem_insert_of_mem m.2⟩,
            fun m => h2 ⟨m.1, Finset.mem_insert_of_mem m.2⟩, fun m hm => ?_⟩
          by_cases hmk : m = k
          · subst hmk; exact hfin1 _ _
          · exact h3 m (by simp [Finset.mem_insert, hmk, hm])
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun m => ?_, fun m => ?_, fun m hm => h3 m fun h => hm (Finset.mem_insert_of_mem h)⟩
          · rcases m with ⟨mval, hm⟩
            by_cases hmk : mval = k
            · subst hmk; exact hfin1 _ _
            · exact h1 ⟨mval, (Finset.mem_insert.mp hm).resolve_left hmk⟩
          · rcases m with ⟨mval, hm⟩
            by_cases hmk : mval = k
            · subst hmk; exact hfin1 _ _
            · exact h2 ⟨mval, (Finset.mem_insert.mp hm).resolve_left hmk⟩
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    unfold S
    rw [hsub]
    exact vnEntropy_submatrix_equiv e (marginal X ρ)

private def subUnionEquiv {d : Fin 4 → ℕ} {X Y : Finset (Fin 4)} (hXY : Disjoint X Y) :
    SubIdx d (X ∪ Y) ≃ SubIdx d X × SubIdx d Y where
  toFun xy :=
    (fun k => xy ⟨k.1, Finset.mem_union_left Y k.2⟩,
     fun k => xy ⟨k.1, Finset.mem_union_right X k.2⟩)
  invFun p k :=
    if hk : k.1 ∈ X then p.1 ⟨k.1, hk⟩
    else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
  left_inv xy := by
    funext k
    dsimp only
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext k
    · simp [k.2]
    · have hnot : k.1 ∉ X := Finset.disjoint_right.mp hXY k.2
      simp [hnot]

private lemma subUnionEquiv_symm_apply {d : Fin 4 → ℕ} {X Y : Finset (Fin 4)}
    (hXY : Disjoint X Y) (x : SubIdx d X) (y : SubIdx d Y) (k : ↑(X ∪ Y)) :
    (subUnionEquiv hXY).symm (x, y) k =
      if hk : k.1 ∈ X then x ⟨k.1, hk⟩
      else y ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩ := rfl

private lemma marginal_union_trace_right {d : Fin 4 → ℕ} {X Y : Finset (Fin 4)}
    (hXY : Disjoint X Y) (ρ : Matrix (Idx d) (Idx d) ℂ) (x1 x2 : SubIdx d X) :
    (∑ y : SubIdx d Y,
      marginal (X ∪ Y) ρ ((subUnionEquiv hXY).symm (x1, y)) ((subUnionEquiv hXY).symm (x2, y))) =
      marginal X ρ x1 x2 := by
  classical
  simp only [marginal_eq_sum]
  rw [(Fintype.sum_prod_type fun p : SubIdx d Y × SubIdx d (X ∪ Y)ᶜ =>
    ρ (combineIdx (X ∪ Y) ((subUnionEquiv hXY).symm (x1, p.1)) p.2)
      (combineIdx (X ∪ Y) ((subUnionEquiv hXY).symm (x2, p.1)) p.2)).symm]
  let e : SubIdx d Y × SubIdx d (X ∪ Y)ᶜ ≃ SubIdx d Xᶜ :=
    { toFun := fun p k =>
        if hk : k.1 ∈ Y then p.1 ⟨k.1, hk⟩
        else p.2 ⟨k.1, Finset.mem_compl.mpr (by
          have hx : k.1 ∉ X := Finset.mem_compl.mp k.2
          simp [Finset.mem_union, hx, hk])⟩
      invFun := fun c =>
        (fun k => c ⟨k.1, Finset.mem_compl.mpr (Finset.disjoint_right.mp hXY k.2)⟩,
         fun k => c ⟨k.1, Finset.mem_compl.mpr fun hx =>
           (Finset.mem_compl.mp k.2) (Finset.mem_union_left Y hx)⟩)
      left_inv := fun p => by
        rcases p with ⟨y, c⟩
        ext k
        · simp [k.2]
        · have hny : k.1 ∉ Y := fun hy => (Finset.mem_compl.mp k.2) (Finset.mem_union_right X hy)
          simp [hny]
      right_inv := fun c => by
        funext k
        dsimp only
        split_ifs <;> rfl }
  refine Fintype.sum_equiv e _ _ fun p => ?_
  rcases p with ⟨y, c⟩
  have h1 : combineIdx (X ∪ Y) ((subUnionEquiv hXY).symm (x1, y)) c = combineIdx X x1 (e (y, c)) := by
    funext k
    simp only [combineIdx, subUnionEquiv, Equiv.coe_fn_symm_mk, e, Equiv.coe_fn_mk]
    by_cases hx : k ∈ X
    · simp [hx, Finset.mem_union_left Y hx]
    · by_cases hy : k ∈ Y
      · simp [hx, hy, Finset.mem_union_right X hy]
      · simp [hx, hy, Finset.mem_union]
  have h2 : combineIdx (X ∪ Y) ((subUnionEquiv hXY).symm (x2, y)) c = combineIdx X x2 (e (y, c)) := by
    funext k
    simp only [combineIdx, subUnionEquiv, Equiv.coe_fn_symm_mk, e, Equiv.coe_fn_mk]
    by_cases hx : k ∈ X
    · simp [hx, Finset.mem_union_left Y hx]
    · by_cases hy : k ∈ Y
      · simp [hx, hy, Finset.mem_union_right X hy]
      · simp [hx, hy, Finset.mem_union]
  rw [h1, h2]

private lemma marginal_union_trace_left {d : Fin 4 → ℕ} {X Y : Finset (Fin 4)}
    (hXY : Disjoint X Y) (ρ : Matrix (Idx d) (Idx d) ℂ) (y1 y2 : SubIdx d Y) :
    (∑ x : SubIdx d X,
      marginal (X ∪ Y) ρ ((subUnionEquiv hXY).symm (x, y1)) ((subUnionEquiv hXY).symm (x, y2))) =
      marginal Y ρ y1 y2 := by
  classical
  simp only [marginal_eq_sum]
  rw [(Fintype.sum_prod_type fun p : SubIdx d X × SubIdx d (X ∪ Y)ᶜ =>
    ρ (combineIdx (X ∪ Y) ((subUnionEquiv hXY).symm (p.1, y1)) p.2)
      (combineIdx (X ∪ Y) ((subUnionEquiv hXY).symm (p.1, y2)) p.2)).symm]
  let e : SubIdx d X × SubIdx d (X ∪ Y)ᶜ ≃ SubIdx d Yᶜ :=
    { toFun := fun p k =>
        if hk : k.1 ∈ X then p.1 ⟨k.1, hk⟩
        else p.2 ⟨k.1, Finset.mem_compl.mpr (by
          have hy : k.1 ∉ Y := Finset.mem_compl.mp k.2
          simp [Finset.mem_union, hk, hy])⟩
      invFun := fun c =>
        (fun k => c ⟨k.1, Finset.mem_compl.mpr (Finset.disjoint_left.mp hXY k.2)⟩,
         fun k => c ⟨k.1, Finset.mem_compl.mpr fun hy =>
           (Finset.mem_compl.mp k.2) (Finset.mem_union_right X hy)⟩)
      left_inv := fun p => by
        rcases p with ⟨x, c⟩
        ext k
        · simp [k.2]
        · have hnx : k.1 ∉ X := fun hx => (Finset.mem_compl.mp k.2) (Finset.mem_union_left Y hx)
          simp [hnx]
      right_inv := fun c => by
        funext k
        dsimp only
        split_ifs <;> rfl }
  refine Fintype.sum_equiv e _ _ fun p => ?_
  rcases p with ⟨x, c⟩
  have h1 : combineIdx (X ∪ Y) ((subUnionEquiv hXY).symm (x, y1)) c = combineIdx Y y1 (e (x, c)) := by
    funext k
    simp only [combineIdx, subUnionEquiv, Equiv.coe_fn_symm_mk, e, Equiv.coe_fn_mk]
    by_cases hy : k ∈ Y
    · have hnx : k ∉ X := Finset.disjoint_right.mp hXY hy
      simp [hy, hnx, Finset.mem_union_right X hy]
    · by_cases hx : k ∈ X
      · simp [hx, hy, Finset.mem_union_left Y hx]
      · simp [hx, hy, Finset.mem_union]
  have h2 : combineIdx (X ∪ Y) ((subUnionEquiv hXY).symm (x, y2)) c = combineIdx Y y2 (e (x, c)) := by
    funext k
    simp only [combineIdx, subUnionEquiv, Equiv.coe_fn_symm_mk, e, Equiv.coe_fn_mk]
    by_cases hy : k ∈ Y
    · have hnx : k ∉ X := Finset.disjoint_right.mp hXY hy
      simp [hy, hnx, Finset.mem_union_right X hy]
    · by_cases hx : k ∈ X
      · simp [hx, hy, Finset.mem_union_left Y hx]
      · simp [hx, hy, Finset.mem_union]
  rw [h1, h2]

/-- Theorem: Quantum Subadditivity `0 ≤ mutualInfo ρ X Y` for all disjoint subsystems `X, Y`. -/
private lemma mutualInfo_nonneg {d : Fin 4 → ℕ} {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {X Y : Finset (Fin 4)} (hXY : Disjoint X Y) :
    0 ≤ mutualInfo ρ X Y := by
  let ρXY := marginal (X ∪ Y) ρ
  let ρX := marginal X ρ
  let ρY := marginal Y ρ
  have hpsdXY : ρXY.PosSemidef := marginal_posSemidef (X ∪ Y) hρ
  have hpsdX : ρX.PosSemidef := marginal_posSemidef X hρ
  have hpsdY : ρY.PosSemidef := marginal_posSemidef Y hρ
  have hHXY : ρXY.IsHermitian := hpsdXY.1
  have hHX : ρX.IsHermitian := hpsdX.1
  have hHY : ρY.IsHermitian := hpsdY.1
  let lam : SubIdx d (X ∪ Y) → ℝ := hHXY.eigenvalues
  let α : SubIdx d X → ℝ := hHX.eigenvalues
  let β : SubIdx d Y → ℝ := hHY.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hpsdXY.eigenvalues_nonneg
  have hα_nn : ∀ r, 0 ≤ α r := hpsdX.eigenvalues_nonneg
  have hβ_nn : ∀ s, 0 ≤ β s := hpsdY.eigenvalues_nonneg
  have hlam_sum : ∑ i, lam i = 1 := by
    have h := hHXY.trace_eq_sum_eigenvalues
    rw [marginal_trace, htr] at h
    have hre := congrArg Complex.re h.symm
    simpa [lam, Complex.re_sum] using hre
  have hα_sum : ∑ r, α r = 1 := by
    have h := hHX.trace_eq_sum_eigenvalues
    rw [marginal_trace, htr] at h
    have hre := congrArg Complex.re h.symm
    simpa [α, Complex.re_sum] using hre
  have hβ_sum : ∑ s, β s = 1 := by
    have h := hHY.trace_eq_sum_eigenvalues
    rw [marginal_trace, htr] at h
    have hre := congrArg Complex.re h.symm
    simpa [β, Complex.re_sum] using hre
  let U : Matrix (SubIdx d (X ∪ Y)) (SubIdx d (X ∪ Y)) ℂ := hHXY.eigenvectorUnitary
  let VA : Matrix (SubIdx d X) (SubIdx d X) ℂ := hHX.eigenvectorUnitary
  let VB : Matrix (SubIdx d Y) (SubIdx d Y) ℂ := hHY.eigenvectorUnitary
  have hU_mul_star : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hHXY.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
    exact h
  have hU_star_mul : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hHXY.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose] at h
    exact h
  have hVA_mul_star : VA * VAᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hHX.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
    exact h
  have hVA_star_mul : VAᴴ * VA = 1 := by
    have h := Unitary.coe_star_mul_self hHX.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose] at h
    exact h
  have hVB_mul_star : VB * VBᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hHY.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
    exact h
  have hVB_star_mul : VBᴴ * VB = 1 := by
    have h := Unitary.coe_star_mul_self hHY.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose] at h
    exact h
  let e := subUnionEquiv (d := d) hXY
  let V : Matrix (SubIdx d (X ∪ Y)) (SubIdx d X × SubIdx d Y) ℂ :=
    fun xy rs => VA (e xy).1 rs.1 * VB (e xy).2 rs.2
  have hV_star_mul : Vᴴ * V = 1 := by
    ext rs1 rs2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    simp only [V, star_mul]
    rw [Fintype.sum_equiv e
      (fun xy => star (VB (e xy).2 rs1.2) * star (VA (e xy).1 rs1.1) *
        (VA (e xy).1 rs2.1 * VB (e xy).2 rs2.2))
      (fun xy => (star (VA xy.1 rs1.1) * VA xy.1 rs2.1) *
        (star (VB xy.2 rs1.2) * VB xy.2 rs2.2))
      fun _ => by ring]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hA : (∑ x : SubIdx d X, star (VA x rs1.1) * VA x rs2.1) =
        if rs1.1 = rs2.1 then 1 else 0 := by
      have h := congrFun (congrFun hVA_star_mul rs1.1) rs2.1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hB : (∑ y : SubIdx d Y, star (VB y rs1.2) * VB y rs2.2) =
        if rs1.2 = rs2.2 then 1 else 0 := by
      have h := congrFun (congrFun hVB_star_mul rs1.2) rs2.2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [hA, hB]
    rcases rs1 with ⟨r1, s1⟩; rcases rs2 with ⟨r2, s2⟩
    by_cases h1 : r1 = r2 <;> by_cases h2 : s1 = s2 <;> simp [h1, h2]
  have hV_mul_star : V * Vᴴ = 1 := by
    ext xy1 xy2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    simp only [V, star_mul]
    rw [Fintype.sum_prod_type]
    have hrew :
        (∑ r : SubIdx d X, ∑ s : SubIdx d Y,
            VA (e xy1).1 r * VB (e xy1).2 s * (star (VB (e xy2).2 s) * star (VA (e xy2).1 r))) =
          (∑ r : SubIdx d X, VA (e xy1).1 r * star (VA (e xy2).1 r)) *
            (∑ s : SubIdx d Y, VB (e xy1).2 s * star (VB (e xy2).2 s)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hrew]
    have hA : (∑ r : SubIdx d X, VA (e xy1).1 r * star (VA (e xy2).1 r)) =
        if (e xy1).1 = (e xy2).1 then 1 else 0 := by
      have h := congrFun (congrFun hVA_mul_star (e xy1).1) (e xy2).1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hB : (∑ s : SubIdx d Y, VB (e xy1).2 s * star (VB (e xy2).2 s)) =
        if (e xy1).2 = (e xy2).2 then 1 else 0 := by
      have h := congrFun (congrFun hVB_mul_star (e xy1).2) (e xy2).2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [hA, hB]
    by_cases h1 : xy1 = xy2
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      have hne : (e xy1).1 ≠ (e xy2).1 ∨ (e xy1).2 ≠ (e xy2).2 := by
        by_contra h
        push Not at h
        apply h1
        exact e.injective (Prod.ext h.1 h.2)
      rcases hne with ha | hb
      · simp [ha]
      · simp [hb]
  let W : Matrix (SubIdx d X × SubIdx d Y) (SubIdx d (X ∪ Y)) ℂ := Vᴴ * U
  let p : (SubIdx d X × SubIdx d Y) → SubIdx d (X ∪ Y) → ℝ := fun rs i => ‖W rs i‖ ^ 2
  have hp_nn : ∀ rs i, 0 ≤ p rs i := fun _ _ => sq_nonneg _
  have hnorm_sq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hp_sum_i : ∀ rs, ∑ i, p rs i = 1 := by
    intro rs
    apply Complex.ofReal_injective
    simp only [p]
    push_cast
    have hmul : W * Wᴴ = 1 := by
      calc (Vᴴ * U) * (Vᴴ * U)ᴴ
          = Vᴴ * (U * Uᴴ) * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hU_mul_star, Matrix.mul_one, hV_star_mul]
    have hdiag := congrFun (congrFun hmul rs) rs
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hcast : ∀ i, ((‖W rs i‖ : ℝ) : ℂ) ^ 2 = W rs i * star (W rs i) := fun i => by
      rw [← Complex.ofReal_pow, hnorm_sq]
    simp_rw [hcast]
    exact hdiag
  have hp_sum_rs : ∀ i, ∑ rs, p rs i = 1 := by
    intro i
    apply Complex.ofReal_injective
    simp only [p]
    push_cast
    have hmul : Wᴴ * W = 1 := by
      calc (Vᴴ * U)ᴴ * (Vᴴ * U)
          = Uᴴ * (V * Vᴴ) * U := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hV_mul_star, Matrix.mul_one, hU_star_mul]
    have hdiag := congrFun (congrFun hmul i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hcast : ∀ rs, ((‖W rs i‖ : ℝ) : ℂ) ^ 2 = star (W rs i) * W rs i := fun rs => by
      rw [← Complex.ofReal_pow, hnorm_sq, mul_comm]
    simp_rw [hcast]
    exact hdiag
  have hdiag_XY : ∀ rs, ((∑ i, p rs i * lam i : ℝ) : ℂ) = (Vᴴ * ρXY * V) rs rs := by
    intro rs
    have hspec : ρXY = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
      have h := hHXY.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
      exact h
    have hcalc : (Vᴴ * ρXY * V) rs rs = (W * Matrix.diagonal (fun i => (lam i : ℂ)) * Wᴴ) rs rs := by
      rw [hspec]
      have h1 : Vᴴ * (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) * V =
          W * Matrix.diagonal (fun i => (lam i : ℂ)) * Wᴴ := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1]
    rw [hcalc, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, p]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ((‖W rs i‖ : ℝ) : ℂ) ^ 2 = W rs i * star (W rs i) := by
      rw [← Complex.ofReal_pow, hnorm_sq]
    rw [hcast]
    ring
  have hsum_s : ∀ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i, p (r, s) i * lam i = α r := by
    intro r
    apply Complex.ofReal_injective
    have hstep :
        (((∑ s : SubIdx d Y, ∑ i, p (r, s) i * lam i : ℝ)) : ℂ) =
          ∑ s : SubIdx d Y, (Vᴴ * ρXY * V) (r, s) (r, s) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ => hdiag_XY (r, s)
    rw [hstep]
    have hspecX : VAᴴ * ρX * VA = Matrix.diagonal (fun r => (α r : ℂ)) := by
      have h := hHX.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
      exact h
    have hXdiag : (VAᴴ * ρX * VA) r r = (α r : ℂ) := by
      rw [hspecX]; simp
    rw [← hXdiag]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [V]
    have hrew1 :
        (∑ s : SubIdx d Y, ∑ xy2 : SubIdx d (X ∪ Y),
            (∑ xy1 : SubIdx d (X ∪ Y),
              star (VA (e xy1).1 r * VB (e xy1).2 s) * ρXY xy1 xy2) *
            (VA (e xy2).1 r * VB (e xy2).2 s)) =
          ∑ xy1 : SubIdx d (X ∪ Y), ∑ xy2 : SubIdx d (X ∪ Y),
            star (VA (e xy1).1 r) * ρXY xy1 xy2 * VA (e xy2).1 r *
              (∑ s : SubIdx d Y, VB (e xy2).2 s * star (VB (e xy1).2 s)) := by
      calc (∑ s : SubIdx d Y, ∑ xy2 : SubIdx d (X ∪ Y),
              (∑ xy1 : SubIdx d (X ∪ Y),
                star (VA (e xy1).1 r * VB (e xy1).2 s) * ρXY xy1 xy2) *
              (VA (e xy2).1 r * VB (e xy2).2 s))
          = ∑ s : SubIdx d Y, ∑ xy2 : SubIdx d (X ∪ Y), ∑ xy1 : SubIdx d (X ∪ Y),
              star (VA (e xy1).1 r) * ρXY xy1 xy2 * VA (e xy2).1 r *
                (VB (e xy2).2 s * star (VB (e xy1).2 s)) := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun xy2 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun xy1 _ => by rw [star_mul]; ring
        _ = ∑ xy2 : SubIdx d (X ∪ Y), ∑ s : SubIdx d Y, ∑ xy1 : SubIdx d (X ∪ Y),
              star (VA (e xy1).1 r) * ρXY xy1 xy2 * VA (e xy2).1 r *
                (VB (e xy2).2 s * star (VB (e xy1).2 s)) := Finset.sum_comm
        _ = ∑ xy2 : SubIdx d (X ∪ Y), ∑ xy1 : SubIdx d (X ∪ Y), ∑ s : SubIdx d Y,
              star (VA (e xy1).1 r) * ρXY xy1 xy2 * VA (e xy2).1 r *
                (VB (e xy2).2 s * star (VB (e xy1).2 s)) := by
            refine Finset.sum_congr rfl fun xy2 _ => Finset.sum_comm
        _ = ∑ xy1 : SubIdx d (X ∪ Y), ∑ xy2 : SubIdx d (X ∪ Y),
              star (VA (e xy1).1 r) * ρXY xy1 xy2 * VA (e xy2).1 r *
                (∑ s : SubIdx d Y, VB (e xy2).2 s * star (VB (e xy1).2 s)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun xy1 _ => Finset.sum_congr rfl fun xy2 _ => ?_
            rw [← Finset.mul_sum]
    rw [hrew1]
    have hB : ∀ y1 y2 : SubIdx d Y,
        (∑ s : SubIdx d Y, VB y2 s * star (VB y1 s)) = if y2 = y1 then 1 else 0 := fun y1 y2 => by
      have h := congrFun (congrFun hVB_mul_star y2) y1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    simp_rw [hB]
    rw [Fintype.sum_equiv e _
      (fun p1 : SubIdx d X × SubIdx d Y => ∑ p2 : SubIdx d X × SubIdx d Y,
        star (VA p1.1 r) * ρXY (e.symm p1) (e.symm p2) * VA p2.1 r *
          if p2.2 = p1.2 then 1 else 0)]
    · rw [Fintype.sum_prod_type]
      have hcollapse :
          (∑ x1 : SubIdx d X, ∑ y1 : SubIdx d Y, ∑ p2 : SubIdx d X × SubIdx d Y,
              star (VA x1 r) * ρXY (e.symm (x1, y1)) (e.symm p2) * VA p2.1 r *
                if p2.2 = y1 then 1 else 0) =
            ∑ x2 : SubIdx d X, (∑ x1 : SubIdx d X, star (VA x1 r) * ρX x1 x2) * VA x2 r := by
        calc (∑ x1 : SubIdx d X, ∑ y1 : SubIdx d Y, ∑ p2 : SubIdx d X × SubIdx d Y,
                star (VA x1 r) * ρXY (e.symm (x1, y1)) (e.symm p2) * VA p2.1 r *
                  if p2.2 = y1 then 1 else 0)
            = ∑ x1 : SubIdx d X, ∑ y1 : SubIdx d Y, ∑ x2 : SubIdx d X,
                star (VA x1 r) * ρXY (e.symm (x1, y1)) (e.symm (x2, y1)) * VA x2 r := by
              refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => ?_
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x2 _ => ?_
              rw [Finset.sum_eq_single y1]
              · simp
              · intro y2 _ hne; simp [hne]
              · intro hy; exact absurd (Finset.mem_univ y1) hy
          _ = ∑ x1 : SubIdx d X, ∑ x2 : SubIdx d X, ∑ y1 : SubIdx d Y,
                star (VA x1 r) * ρXY (e.symm (x1, y1)) (e.symm (x2, y1)) * VA x2 r := by
              refine Finset.sum_congr rfl fun x1 _ => Finset.sum_comm
          _ = ∑ x2 : SubIdx d X, ∑ x1 : SubIdx d X,
                star (VA x1 r) * (∑ y1 : SubIdx d Y, ρXY (e.symm (x1, y1)) (e.symm (x2, y1))) *
                  VA x2 r := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x1 _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ x2 : SubIdx d X, (∑ x1 : SubIdx d X, star (VA x1 r) * ρX x1 x2) * VA x2 r := by
              refine Finset.sum_congr rfl fun x2 _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [marginal_union_trace_right hXY ρ x1 x2]
      exact hcollapse
    · intro xy1
      refine Fintype.sum_equiv e _ _ fun xy2 => ?_
      simp only [Equiv.symm_apply_apply]
  have hsum_r : ∀ s : SubIdx d Y, ∑ r : SubIdx d X, ∑ i, p (r, s) i * lam i = β s := by
    intro s
    apply Complex.ofReal_injective
    have hstep :
        (((∑ r : SubIdx d X, ∑ i, p (r, s) i * lam i : ℝ)) : ℂ) =
          ∑ r : SubIdx d X, (Vᴴ * ρXY * V) (r, s) (r, s) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => hdiag_XY (r, s)
    rw [hstep]
    have hspecY : VBᴴ * ρY * VB = Matrix.diagonal (fun s => (β s : ℂ)) := by
      have h := hHY.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
      exact h
    have hYdiag : (VBᴴ * ρY * VB) s s = (β s : ℂ) := by
      rw [hspecY]; simp
    rw [← hYdiag]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [V]
    have hrew1 :
        (∑ r : SubIdx d X, ∑ xy2 : SubIdx d (X ∪ Y),
            (∑ xy1 : SubIdx d (X ∪ Y),
              star (VA (e xy1).1 r * VB (e xy1).2 s) * ρXY xy1 xy2) *
            (VA (e xy2).1 r * VB (e xy2).2 s)) =
          ∑ xy1 : SubIdx d (X ∪ Y), ∑ xy2 : SubIdx d (X ∪ Y),
            star (VB (e xy1).2 s) * ρXY xy1 xy2 * VB (e xy2).2 s *
              (∑ r : SubIdx d X, VA (e xy2).1 r * star (VA (e xy1).1 r)) := by
      calc (∑ r : SubIdx d X, ∑ xy2 : SubIdx d (X ∪ Y),
              (∑ xy1 : SubIdx d (X ∪ Y),
                star (VA (e xy1).1 r * VB (e xy1).2 s) * ρXY xy1 xy2) *
              (VA (e xy2).1 r * VB (e xy2).2 s))
          = ∑ r : SubIdx d X, ∑ xy2 : SubIdx d (X ∪ Y), ∑ xy1 : SubIdx d (X ∪ Y),
              star (VB (e xy1).2 s) * ρXY xy1 xy2 * VB (e xy2).2 s *
                (VA (e xy2).1 r * star (VA (e xy1).1 r)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun xy2 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun xy1 _ => by rw [star_mul]; ring
        _ = ∑ xy2 : SubIdx d (X ∪ Y), ∑ r : SubIdx d X, ∑ xy1 : SubIdx d (X ∪ Y),
              star (VB (e xy1).2 s) * ρXY xy1 xy2 * VB (e xy2).2 s *
                (VA (e xy2).1 r * star (VA (e xy1).1 r)) := Finset.sum_comm
        _ = ∑ xy2 : SubIdx d (X ∪ Y), ∑ xy1 : SubIdx d (X ∪ Y), ∑ r : SubIdx d X,
              star (VB (e xy1).2 s) * ρXY xy1 xy2 * VB (e xy2).2 s *
                (VA (e xy2).1 r * star (VA (e xy1).1 r)) := by
            refine Finset.sum_congr rfl fun xy2 _ => Finset.sum_comm
        _ = ∑ xy1 : SubIdx d (X ∪ Y), ∑ xy2 : SubIdx d (X ∪ Y),
              star (VB (e xy1).2 s) * ρXY xy1 xy2 * VB (e xy2).2 s *
                (∑ r : SubIdx d X, VA (e xy2).1 r * star (VA (e xy1).1 r)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun xy1 _ => Finset.sum_congr rfl fun xy2 _ => ?_
            rw [← Finset.mul_sum]
    rw [hrew1]
    have hA : ∀ x1 x2 : SubIdx d X,
        (∑ r : SubIdx d X, VA x2 r * star (VA x1 r)) = if x2 = x1 then 1 else 0 := fun x1 x2 => by
      have h := congrFun (congrFun hVA_mul_star x2) x1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    simp_rw [hA]
    rw [Fintype.sum_equiv e _
      (fun p1 : SubIdx d X × SubIdx d Y => ∑ p2 : SubIdx d X × SubIdx d Y,
        star (VB p1.2 s) * ρXY (e.symm p1) (e.symm p2) * VB p2.2 s *
          if p2.1 = p1.1 then 1 else 0)]
    · rw [Fintype.sum_prod_type]
      have hcollapse :
          (∑ x1 : SubIdx d X, ∑ y1 : SubIdx d Y, ∑ p2 : SubIdx d X × SubIdx d Y,
              star (VB y1 s) * ρXY (e.symm (x1, y1)) (e.symm p2) * VB p2.2 s *
                if p2.1 = x1 then 1 else 0) =
            ∑ y2 : SubIdx d Y, (∑ y1 : SubIdx d Y, star (VB y1 s) * ρY y1 y2) * VB y2 s := by
        calc (∑ x1 : SubIdx d X, ∑ y1 : SubIdx d Y, ∑ p2 : SubIdx d X × SubIdx d Y,
                star (VB y1 s) * ρXY (e.symm (x1, y1)) (e.symm p2) * VB p2.2 s *
                  if p2.1 = x1 then 1 else 0)
            = ∑ x1 : SubIdx d X, ∑ y1 : SubIdx d Y, ∑ y2 : SubIdx d Y,
                star (VB y1 s) * ρXY (e.symm (x1, y1)) (e.symm (x1, y2)) * VB y2 s := by
              refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_eq_single x1]
              · simp
              · intro x2 _ hne
                refine Finset.sum_eq_zero fun y2 _ => by simp [hne]
              · intro hx; exact absurd (Finset.mem_univ x1) hx
          _ = ∑ y1 : SubIdx d Y, ∑ x1 : SubIdx d X, ∑ y2 : SubIdx d Y,
                star (VB y1 s) * ρXY (e.symm (x1, y1)) (e.symm (x1, y2)) * VB y2 s :=
              Finset.sum_comm
          _ = ∑ y1 : SubIdx d Y, ∑ y2 : SubIdx d Y, ∑ x1 : SubIdx d X,
                star (VB y1 s) * ρXY (e.symm (x1, y1)) (e.symm (x1, y2)) * VB y2 s := by
              refine Finset.sum_congr rfl fun y1 _ => Finset.sum_comm
          _ = ∑ y2 : SubIdx d Y, ∑ y1 : SubIdx d Y,
                star (VB y1 s) * (∑ x1 : SubIdx d X, ρXY (e.symm (x1, y1)) (e.symm (x1, y2))) *
                  VB y2 s := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun y1 _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ y2 : SubIdx d Y, (∑ y1 : SubIdx d Y, star (VB y1 s) * ρY y1 y2) * VB y2 s := by
              refine Finset.sum_congr rfl fun y2 _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y1 _ => ?_
              rw [marginal_union_trace_left hXY ρ y1 y2]
      exact hcollapse
    · intro xy1
      refine Fintype.sum_equiv e _ _ fun xy2 => ?_
      simp only [Equiv.symm_apply_apply]
  -- Pointwise Klein inequality on every (r, s, i)
  have hklein : ∀ (r : SubIdx d X) (s : SubIdx d Y) (i : SubIdx d (X ∪ Y)),
      p (r, s) i * (Real.negMulLog (lam i) + lam i * Real.log (α r) + lam i * Real.log (β s)) ≤
        p (r, s) i * (α r * β s - lam i) := by
    intro r s i
    by_cases hp0 : p (r, s) i = 0
    · rw [hp0]; simp
    by_cases hl0 : lam i = 0
    · rw [hl0, Real.negMulLog_zero]
      simp only [zero_mul, add_zero, mul_zero, sub_zero]
      exact mul_nonneg (hp_nn (r, s) i) (mul_nonneg (hα_nn r) (hβ_nn s))
    have hp_pos : 0 < p (r, s) i := lt_of_le_of_ne (hp_nn (r, s) i) (Ne.symm hp0)
    have hl_pos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hl0)
    have hterm_pos : 0 < p (r, s) i * lam i := mul_pos hp_pos hl_pos
    have hα_pos : 0 < α r := by
      have h1 : p (r, s) i * lam i ≤ ∑ j, p (r, s) j * lam j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hp_nn (r, s) j) (hlam_nn j)) (Finset.mem_univ i)
      have h2 : (∑ j, p (r, s) j * lam j) ≤ ∑ s', ∑ j, p (r, s') j * lam j :=
        Finset.single_le_sum
          (fun s' _ => Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn (r, s') j) (hlam_nn j))
          (Finset.mem_univ s)
      rw [hsum_s r] at h2
      linarith
    have hβ_pos : 0 < β s := by
      have h1 : p (r, s) i * lam i ≤ ∑ j, p (r, s) j * lam j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hp_nn (r, s) j) (hlam_nn j)) (Finset.mem_univ i)
      have h2 : (∑ j, p (r, s) j * lam j) ≤ ∑ r', ∑ j, p (r', s) j * lam j :=
        Finset.single_le_sum
          (fun r' _ => Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn (r', s) j) (hlam_nn j))
          (Finset.mem_univ r)
      rw [hsum_r s] at h2
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hα_pos hβ_pos) hl_pos)
    rw [Real.log_div (ne_of_gt (mul_pos hα_pos hβ_pos)) (ne_of_gt hl_pos),
      Real.log_mul (ne_of_gt hα_pos) (ne_of_gt hβ_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hterm_pos)
    have hdiv : p (r, s) i * lam i * (α r * β s / lam i - 1) = p (r, s) i * (α r * β s - lam i) := by
      field_simp [ne_of_gt hl_pos]
    have hlhs :
        p (r, s) i * lam i * (Real.log (α r) + Real.log (β s) - Real.log (lam i)) =
          p (r, s) i * (Real.negMulLog (lam i) + lam i * Real.log (α r) + lam i * Real.log (β s)) := by
      simp only [Real.negMulLog]; ring
    linarith
  -- Sum Klein inequality over all (r, s, i)
  have hsum_klein :
      (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
          p (r, s) i * (Real.negMulLog (lam i) + lam i * Real.log (α r) + lam i * Real.log (β s))) ≤
        ∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
          p (r, s) i * (α r * β s - lam i) :=
    Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ =>
      hklein r s i
  have hrhs_zero :
      (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
          p (r, s) i * (α r * β s - lam i)) = 0 := by
    have h1 :
        (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
            p (r, s) i * (α r * β s - lam i)) =
          (∑ r : SubIdx d X, ∑ s : SubIdx d Y, (∑ i : SubIdx d (X ∪ Y), p (r, s) i) * (α r * β s)) -
            (∑ i : SubIdx d (X ∪ Y), (∑ rs : SubIdx d X × SubIdx d Y, p rs i) * lam i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      rw [(Fintype.sum_prod_type fun rs : SubIdx d X × SubIdx d Y =>
        ∑ i : SubIdx d (X ∪ Y), p rs i * lam i).symm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    rw [h1]
    simp_rw [hp_sum_i, hp_sum_rs, one_mul]
    have hprod : (∑ r : SubIdx d X, ∑ s : SubIdx d Y, α r * β s) =
        (∑ r : SubIdx d X, α r) * (∑ s : SubIdx d Y, β s) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod, hα_sum, hβ_sum, hlam_sum]
    ring
  have hlhs_eq :
      (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
          p (r, s) i * (Real.negMulLog (lam i) + lam i * Real.log (α r) + lam i * Real.log (β s))) =
        S ρ (X ∪ Y) - S ρ X - S ρ Y := by
    have hSXY : S ρ (X ∪ Y) = ∑ i, Real.negMulLog (lam i) := by
      unfold S; exact vnEntropy_eq_sum_eigenvalues hHXY
    have hSX : S ρ X = ∑ r, Real.negMulLog (α r) := by
      unfold S; exact vnEntropy_eq_sum_eigenvalues hHX
    have hSY : S ρ Y = ∑ s, Real.negMulLog (β s) := by
      unfold S; exact vnEntropy_eq_sum_eigenvalues hHY
    have hsplit :
        (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
            p (r, s) i * (Real.negMulLog (lam i) + lam i * Real.log (α r) + lam i * Real.log (β s))) =
          (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
              p (r, s) i * Real.negMulLog (lam i)) +
          (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
              p (r, s) i * (lam i * Real.log (α r))) +
          (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
              p (r, s) i * (lam i * Real.log (β s))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hSXY, hSX, hSY]
    have ht1 :
        (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
            p (r, s) i * Real.negMulLog (lam i)) = ∑ i, Real.negMulLog (lam i) := by
      rw [(Fintype.sum_prod_type fun rs : SubIdx d X × SubIdx d Y =>
        ∑ i : SubIdx d (X ∪ Y), p rs i * Real.negMulLog (lam i)).symm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hp_sum_rs, one_mul]
    have ht2 :
        (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
            p (r, s) i * (lam i * Real.log (α r))) = - ∑ r, Real.negMulLog (α r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hfactor :
          (∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y), p (r, s) i * (lam i * Real.log (α r))) =
            (∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y), p (r, s) i * lam i) * Real.log (α r) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor, hsum_s r]
      simp only [Real.negMulLog]
      ring
    have ht3 :
        (∑ r : SubIdx d X, ∑ s : SubIdx d Y, ∑ i : SubIdx d (X ∪ Y),
            p (r, s) i * (lam i * Real.log (β s))) = - ∑ s, Real.negMulLog (β s) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hfactor :
          (∑ r : SubIdx d X, ∑ i : SubIdx d (X ∪ Y), p (r, s) i * (lam i * Real.log (β s))) =
            (∑ r : SubIdx d X, ∑ i : SubIdx d (X ∪ Y), p (r, s) i * lam i) * Real.log (β s) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor, hsum_r s]
      simp only [Real.negMulLog]
      ring
    rw [ht1, ht2, ht3]
    ring
  unfold mutualInfo
  linarith

/-- Theorem: Pure-State Schmidt Complementary Entropy (`ρ * ρ = ρ → S ρ X = S ρ Xᶜ`). -/
private lemma S_compl_of_pure {d : Fin 4 → ℕ} {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hpure : ρ * ρ = ρ) (X : Finset (Fin 4)) :
    S ρ X = S ρ Xᶜ := by
  have hH : ρ.IsHermitian := hρ.1
  let lam : Idx d → ℝ := hH.eigenvalues
  let U : Matrix (Idx d) (Idx d) ℂ := hH.eigenvectorUnitary
  have hU_mul_star : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
    exact h
  have hspec_diag : Uᴴ * ρ * U = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hspec : ρ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hlam_idem : ∀ i : Idx d, lam i = 0 ∨ lam i = 1 := by
    intro i
    have hD2 : Matrix.diagonal (fun j => (lam j : ℂ)) * Matrix.diagonal (fun j => (lam j : ℂ)) =
        Matrix.diagonal (fun j => (lam j : ℂ)) := by
      rw [← hspec_diag]
      calc (Uᴴ * ρ * U) * (Uᴴ * ρ * U)
          = Uᴴ * ρ * (U * Uᴴ) * ρ * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (ρ * ρ) * U := by rw [hU_mul_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * ρ * U := by rw [hpure]
    have hi := congrFun (congrFun hD2 i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
    have hreal : lam i * lam i = lam i := by exact_mod_cast hi
    have hfac : lam i * (lam i - 1) = 0 := by linear_combination hreal
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hlam_sum : ∑ i : Idx d, lam i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    have hre := congrArg Complex.re h.symm
    simpa [lam, Complex.re_sum] using hre
  have hlam_nn : ∀ i, 0 ≤ lam i := hρ.eigenvalues_nonneg
  have hex : ∃ i0 : Idx d, lam i0 = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ i : Idx d, lam i = 0 := fun i => (hlam_idem i).resolve_right (hall i)
    simp [hzero] at hlam_sum
  obtain ⟨i0, hi0⟩ := hex
  have hother : ∀ i : Idx d, i ≠ i0 → lam i = 0 := by
    intro i hne
    rcases hlam_idem i with h0 | h1
    · exact h0
    · exfalso
      have hpair : lam i0 + lam i ≤ ∑ j : Idx d, lam j := by
        have hsub : ({i0, i} : Finset (Idx d)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hlam_nn j
        rw [Finset.sum_pair (Ne.symm hne)] at hle
        exact hle
      linarith
  let u : Idx d → ℂ := fun i => U i i0
  have hρ_rank1 : ∀ i j : Idx d, ρ i j = u i * star (u j) := by
    intro i j
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single i0]
    · simp only [hi0, Complex.ofReal_one, mul_one, u]
    · intro k _ hne; simp [hother k hne]
    · intro h; exact absurd (Finset.mem_univ i0) h
  let M : Matrix (SubIdx d X) (SubIdx d Xᶜ) ℂ := fun x c => u (combineIdx X x c)
  have hMX : marginal X ρ = M * Mᴴ := by
    ext x y
    rw [marginal_eq_sum, Matrix.mul_apply]
    simp only [hρ_rank1, Matrix.conjTranspose_apply]
    rfl
  have hMXc : marginal Xᶜ ρ = (Mᴴ * M)ᵀ := by
    ext c1 c2
    rw [marginal_eq_sum, Matrix.transpose_apply, Matrix.mul_apply]
    simp only [hρ_rank1, Matrix.conjTranspose_apply]
    simp only [M]
    let eC : SubIdx d Xᶜᶜ ≃ SubIdx d X :=
      { toFun := fun x k => x ⟨k.1, by simp [k.2]⟩
        invFun := fun x k => x ⟨k.1, by have := k.2; simp at this; exact this⟩
        left_inv := fun x => by funext k; rfl
        right_inv := fun x => by funext k; rfl }
    refine Fintype.sum_equiv eC _ _ fun x => ?_
    have hc1 : combineIdx Xᶜ c1 x = combineIdx X (eC x) c1 := by
      funext k
      simp only [combineIdx, eC, Equiv.coe_fn_mk]
      by_cases hk : k ∈ X
      · have hnc : k ∉ Xᶜ := by simp [hk]
        simp [hk, hnc]
      · have hc : k ∈ Xᶜ := Finset.mem_compl.mpr hk
        simp [hk, hc]
    have hc2 : combineIdx Xᶜ c2 x = combineIdx X (eC x) c2 := by
      funext k
      simp only [combineIdx, eC, Equiv.coe_fn_mk]
      by_cases hk : k ∈ X
      · have hnc : k ∉ Xᶜ := by simp [hk]
        simp [hk, hnc]
      · have hc : k ∈ Xᶜ := Finset.mem_compl.mpr hk
        simp [hk, hc]
    rw [hc1, hc2, mul_comm]
  have hHX : (marginal X ρ).IsHermitian := (marginal_posSemidef X hρ).1
  have hHXc : (marginal Xᶜ ρ).IsHermitian := (marginal_posSemidef Xᶜ hρ).1
  have hchar :
      Polynomial.X ^ Fintype.card (SubIdx d Xᶜ) * (marginal X ρ).charpoly =
        Polynomial.X ^ Fintype.card (SubIdx d X) * (marginal Xᶜ ρ).charpoly := by
    rw [hMX, hMXc, Matrix.charpoly_transpose]
    exact Matrix.charpoly_mul_comm' M Mᴴ
  have hneL : Polynomial.X ^ Fintype.card (SubIdx d Xᶜ) * (marginal X ρ).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hneR : Polynomial.X ^ Fintype.card (SubIdx d X) * (marginal Xᶜ ρ).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hroots := congrArg Polynomial.roots hchar
  rw [Polynomial.roots_mul hneL, Polynomial.roots_mul hneR,
    Polynomial.roots_X_pow, Polynomial.roots_X_pow,
    hHX.roots_charpoly_eq_eigenvalues, hHXc.roots_charpoly_eq_eigenvalues] at hroots
  have hnsmul_zero : ∀ n : ℕ,
      (Multiset.map (fun z : ℂ => Real.negMulLog (RCLike.re z)) (n • ({0} : Multiset ℂ))).sum = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_singleton,
        Multiset.sum_singleton, map_zero, Real.negMulLog_zero, add_zero]
  have hre := congrArg (fun s => (Multiset.map (fun z : ℂ => Real.negMulLog (RCLike.re z)) s).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, hnsmul_zero, zero_add, Multiset.map_map,
    Function.comp_def, RCLike.ofReal_re] at hre
  have hSX : S ρ X = ∑ i, Real.negMulLog (hHX.eigenvalues i) := by
    unfold S; exact vnEntropy_eq_sum_eigenvalues hHX
  have hSXc : S ρ Xᶜ = ∑ i, Real.negMulLog (hHXc.eigenvalues i) := by
    unfold S; exact vnEntropy_eq_sum_eigenvalues hHXc
  rw [hSX, hSXc, Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact hre

/-- Abstract classical 3-variable conditional mutual information nonnegativity. -/
private lemma classical_cmi_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (pXYZ : α → β → γ → ℝ) (pXZ : α → γ → ℝ) (pYZ : β → γ → ℝ) (pZ : γ → ℝ)
    (hp_nn : ∀ x y z, 0 ≤ pXYZ x y z)
    (hpXZ_nn : ∀ x z, 0 ≤ pXZ x z) (hpYZ_nn : ∀ y z, 0 ≤ pYZ y z) (hpZ_nn : ∀ z, 0 ≤ pZ z)
    (hsum_y : ∀ x z, ∑ y, pXYZ x y z = pXZ x z)
    (hsum_x : ∀ y z, ∑ x, pXYZ x y z = pYZ y z)
    (hsum_xz_z : ∀ z, ∑ x, pXZ x z = pZ z)
    (hsum_yz_z : ∀ z, ∑ y, pYZ y z = pZ z) :
    0 ≤ (∑ x, ∑ z, Real.negMulLog (pXZ x z)) + (∑ y, ∑ z, Real.negMulLog (pYZ y z)) -
      (∑ x, ∑ y, ∑ z, Real.negMulLog (pXYZ x y z)) - ∑ z, Real.negMulLog (pZ z) := by
  have hpt : ∀ (x : α) (y : β) (z : γ),
      pXYZ x y z * (Real.log (pXZ x z) + Real.log (pYZ y z) - Real.log (pXYZ x y z) - Real.log (pZ z)) ≤
        pXZ x z * pYZ y z / pZ z - pXYZ x y z := by
    intro x y z
    by_cases h0 : pXYZ x y z = 0
    · rw [h0, zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg (hpXZ_nn x z) (hpYZ_nn y z)) (hpZ_nn z)
    have hxyz_pos : 0 < pXYZ x y z := lt_of_le_of_ne (hp_nn x y z) (Ne.symm h0)
    have hxz_pos : 0 < pXZ x z := by
      have hle : pXYZ x y z ≤ ∑ y', pXYZ x y' z :=
        Finset.single_le_sum (fun y' _ => hp_nn x y' z) (Finset.mem_univ y)
      rw [hsum_y] at hle
      exact lt_of_lt_of_le hxyz_pos hle
    have hyz_pos : 0 < pYZ y z := by
      have hle : pXYZ x y z ≤ ∑ x', pXYZ x' y z :=
        Finset.single_le_sum (fun x' _ => hp_nn x' y z) (Finset.mem_univ x)
      rw [hsum_x] at hle
      exact lt_of_lt_of_le hxyz_pos hle
    have hz_pos : 0 < pZ z := by
      have hle : pXZ x z ≤ ∑ x', pXZ x' z :=
        Finset.single_le_sum (fun x' _ => hpXZ_nn x' z) (Finset.mem_univ x)
      rw [hsum_xz_z] at hle
      exact lt_of_lt_of_le hxz_pos hle
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos hxz_pos hyz_pos) (mul_pos hxyz_pos hz_pos))
    rw [Real.log_div (ne_of_gt (mul_pos hxz_pos hyz_pos)) (ne_of_gt (mul_pos hxyz_pos hz_pos)),
      Real.log_mul (ne_of_gt hxz_pos) (ne_of_gt hyz_pos),
      Real.log_mul (ne_of_gt hxyz_pos) (ne_of_gt hz_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hxyz_pos)
    have hrhs_eq :
        pXYZ x y z * (pXZ x z * pYZ y z / (pXYZ x y z * pZ z) - 1) =
          pXZ x z * pYZ y z / pZ z - pXYZ x y z := by
      field_simp [ne_of_gt hxyz_pos, ne_of_gt hz_pos]
    linarith
  have hsum_le :
      (∑ x : α, ∑ y : β, ∑ z : γ,
          pXYZ x y z * (Real.log (pXZ x z) + Real.log (pYZ y z) - Real.log (pXYZ x y z) - Real.log (pZ z))) ≤
        ∑ x : α, ∑ y : β, ∑ z : γ, (pXZ x z * pYZ y z / pZ z - pXYZ x y z) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hpt x y z
  have hrhs0 :
      (∑ x : α, ∑ y : β, ∑ z : γ, (pXZ x z * pYZ y z / pZ z - pXYZ x y z)) = 0 := by
    have hsplit :
        (∑ x : α, ∑ y : β, ∑ z : γ, (pXZ x z * pYZ y z / pZ z - pXYZ x y z)) =
          (∑ z : γ, (∑ x : α, pXZ x z) * (∑ y : β, pYZ y z) / pZ z) -
            (∑ z : γ, ∑ x : α, ∑ y : β, pXYZ x y z) := by
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      · calc (∑ x : α, ∑ y : β, ∑ z : γ, pXZ x z * pYZ y z / pZ z)
            = ∑ x : α, ∑ z : γ, ∑ y : β, pXZ x z * pYZ y z / pZ z := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ z : γ, ∑ x : α, ∑ y : β, pXZ x z * pYZ y z / pZ z := Finset.sum_comm
          _ = ∑ z : γ, (∑ x : α, pXZ x z) * (∑ y : β, pYZ y z) / pZ z := by
              refine Finset.sum_congr rfl fun z _ => ?_
              simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
      · calc (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z)
            = ∑ x : α, ∑ z : γ, ∑ y : β, pXYZ x y z := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ z : γ, ∑ x : α, ∑ y : β, pXYZ x y z := Finset.sum_comm
    rw [hsplit]
    simp_rw [hsum_y, hsum_xz_z, hsum_yz_z]
    have hcancel : ∀ z : γ, pZ z * pZ z / pZ z = pZ z := fun z => by
      by_cases h0 : pZ z = 0
      · simp [h0]
      · field_simp [h0]
    simp_rw [hcancel]
    ring
  have hlhs_eq :
      (∑ x : α, ∑ y : β, ∑ z : γ,
          pXYZ x y z * (Real.log (pXZ x z) + Real.log (pYZ y z) - Real.log (pXYZ x y z) - Real.log (pZ z))) =
        -((∑ x, ∑ z, Real.negMulLog (pXZ x z)) + (∑ y, ∑ z, Real.negMulLog (pYZ y z)) -
          (∑ x, ∑ y, ∑ z, Real.negMulLog (pXYZ x y z)) - ∑ z, Real.negMulLog (pZ z)) := by
    have h1 :
        (∑ x : α, ∑ y : β, ∑ z : γ,
            pXYZ x y z * (Real.log (pXZ x z) + Real.log (pYZ y z) - Real.log (pXYZ x y z) - Real.log (pZ z))) =
          (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z * Real.log (pXZ x z)) +
          (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z * Real.log (pYZ y z)) -
          (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z * Real.log (pXYZ x y z)) -
          (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z * Real.log (pZ z)) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1]
    have ht1 :
        (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z * Real.log (pXZ x z)) =
          - ∑ x : α, ∑ z : γ, Real.negMulLog (pXZ x z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_mul, hsum_y]
      simp only [Real.negMulLog]
      ring
    have ht2 :
        (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z * Real.log (pYZ y z)) =
          - ∑ y : β, ∑ z : γ, Real.negMulLog (pYZ y z) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_mul, hsum_x]
      simp only [Real.negMulLog]
      ring
    have ht3 :
        (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z * Real.log (pXYZ x y z)) =
          - ∑ x : α, ∑ y : β, ∑ z : γ, Real.negMulLog (pXYZ x y z) := by
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => by simp only [Real.negMulLog]; ring
    have ht4 :
        (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z * Real.log (pZ z)) =
          - ∑ z : γ, Real.negMulLog (pZ z) := by
      rw [← Finset.sum_neg_distrib]
      calc (∑ x : α, ∑ y : β, ∑ z : γ, pXYZ x y z * Real.log (pZ z))
          = ∑ x : α, ∑ z : γ, ∑ y : β, pXYZ x y z * Real.log (pZ z) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ z : γ, ∑ x : α, ∑ y : β, pXYZ x y z * Real.log (pZ z) := Finset.sum_comm
        _ = ∑ z : γ, -Real.negMulLog (pZ z) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            simp_rw [← Finset.sum_mul, hsum_y, hsum_xz_z]
            simp only [Real.negMulLog]
            ring
    rw [ht1, ht2, ht3, ht4]
    ring
  linarith

/-- Theorem: Classical / Diagonal 3-Party Strong Subadditivity. -/
private lemma condMutualInfo_nonneg_of_diag {d : Fin 4 → ℕ} {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) (hdiag : ∀ i j : Idx d, i ≠ j → ρ i j = 0)
    {X Y Z : Finset (Fin 4)} (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    0 ≤ condMutualInfo ρ X Y Z := by
  have hdiag_re : ∀ i : Idx d, 0 ≤ (ρ i i).re ∧ ρ i i = ((ρ i i).re : ℂ) := fun i => by
    have h0 : (0 : ℂ) ≤ ρ i i := hρ.diag_nonneg
    have hle := Complex.le_def.mp h0
    refine ⟨by simpa using hle.1, ?_⟩
    apply Complex.ext
    · simp
    · simpa using hle.2.symm
  let pW : ∀ W : Finset (Fin 4), SubIdx d W → ℝ :=
    fun W w => ∑ c : SubIdx d Wᶜ, (ρ (combineIdx W w c) (combineIdx W w c)).re
  have hpW_nn : ∀ W w, 0 ≤ pW W w := fun W w =>
    Finset.sum_nonneg fun c _ => (hdiag_re _).1
  have hS_diag : ∀ W : Finset (Fin 4), S ρ W = ∑ w : SubIdx d W, Real.negMulLog (pW W w) := by
    intro W
    have hMW : marginal W ρ = Matrix.diagonal (fun w => (pW W w : ℂ)) := by
      ext x y
      simp only [marginal_eq_sum, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, pW, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun c _ => (hdiag_re _).2
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => ?_
        apply hdiag
        intro heq
        apply hxy
        funext k
        have hk := congrFun heq k.1
        simpa [combineIdx, k.2] using hk
    have hHW : (marginal W ρ).IsHermitian := (marginal_posSemidef W hρ).1
    have hchar : (marginal W ρ).charpoly =
        (Finset.univ.val.map fun w : SubIdx d W => Polynomial.X - Polynomial.C (pW W w : ℂ)).prod := by
      rw [hMW, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
    have hroots :
        Multiset.map (RCLike.ofReal ∘ hHW.eigenvalues) Finset.univ.val =
          Multiset.map (fun w : SubIdx d W => (pW W w : ℂ)) Finset.univ.val := by
      rw [← hHW.roots_charpoly_eq_eigenvalues, hchar]
      have hmap :
          (Finset.univ.val.map fun w : SubIdx d W => Polynomial.X - Polynomial.C (pW W w : ℂ)) =
            (Finset.univ.val.map fun w : SubIdx d W => (pW W w : ℂ)).map
              fun a => Polynomial.X - Polynomial.C a := by
        rw [Multiset.map_map]; rfl
      rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
    have hre_ofReal : ∀ x : ℝ, RCLike.re (x : ℂ) = x := fun x => Complex.ofReal_re x
    have hre := congrArg (fun s => (Multiset.map (fun z : ℂ => Real.negMulLog (RCLike.re z)) s).sum) hroots
    simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re, hre_ofReal] at hre
    have hSW : S ρ W = ∑ w, Real.negMulLog (hHW.eigenvalues w) := by
      unfold S; exact vnEntropy_eq_sum_eigenvalues hHW
    rw [hSW, Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
    exact hre
  have hXY_Z : Disjoint (X ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨hXZ, hYZ⟩
  let eXZ := subUnionEquiv (d := d) hXZ
  let eYZ := subUnionEquiv (d := d) hYZ
  let eXYZ : SubIdx d (X ∪ Y ∪ Z) ≃ (SubIdx d X × SubIdx d Y) × SubIdx d Z :=
    (subUnionEquiv hXY_Z).trans (Equiv.prodCongr (subUnionEquiv hXY) (Equiv.refl _))
  let pXYZ : SubIdx d X → SubIdx d Y → SubIdx d Z → ℝ :=
    fun x y z => pW (X ∪ Y ∪ Z) (eXYZ.symm ((x, y), z))
  let pXZ : SubIdx d X → SubIdx d Z → ℝ := fun x z => pW (X ∪ Z) (eXZ.symm (x, z))
  let pYZ : SubIdx d Y → SubIdx d Z → ℝ := fun y z => pW (Y ∪ Z) (eYZ.symm (y, z))
  let pZ : SubIdx d Z → ℝ := pW Z
  have hp_re_sum : ∀ {A B : Finset (Fin 4)} (hAB : Disjoint A B) (a : SubIdx d A),
      (∑ b : SubIdx d B, pW (A ∪ B) ((subUnionEquiv hAB).symm (a, b))) = pW A a := by
    intro A B hAB a
    have htr := marginal_union_trace_right hAB ρ a a
    have hre := congrArg Complex.re htr
    simp only [marginal_eq_sum, Complex.re_sum] at hre
    exact hre
  have hp_re_sumL : ∀ {A B : Finset (Fin 4)} (hAB : Disjoint A B) (b : SubIdx d B),
      (∑ a : SubIdx d A, pW (A ∪ B) ((subUnionEquiv hAB).symm (a, b))) = pW B b := by
    intro A B hAB b
    have htr := marginal_union_trace_left hAB ρ b b
    have hre := congrArg Complex.re htr
    simp only [marginal_eq_sum, Complex.re_sum] at hre
    exact hre
  have hsum_y : ∀ x z, ∑ y : SubIdx d Y, pXYZ x y z = pXZ x z := by
    intro x z
    have hU : X ∪ Y ∪ Z = (X ∪ Z) ∪ Y := by
      ext k; simp only [Finset.mem_union]; tauto
    have hdisj : Disjoint (X ∪ Z) Y := Finset.disjoint_union_left.mpr ⟨hXY, hYZ.symm⟩
    have hstep := hp_re_sum hdisj (eXZ.symm (x, z))
    dsimp only [pXYZ, pXZ]
    rw [← hstep]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : marginal (X ∪ Y ∪ Z) ρ (eXYZ.symm ((x, y), z)) (eXYZ.symm ((x, y), z)) =
        marginal ((X ∪ Z) ∪ Y) ρ ((subUnionEquiv hdisj).symm (eXZ.symm (x, z), y))
          ((subUnionEquiv hdisj).symm (eXZ.symm (x, z), y)) := by
      unfold marginal
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hiff :
          ((∀ k : ↑(X ∪ Y ∪ Z), i k = eXYZ.symm ((x, y), z) k) ∧
            (∀ k : ↑(X ∪ Y ∪ Z), j k = eXYZ.symm ((x, y), z) k) ∧
            (∀ k, k ∉ X ∪ Y ∪ Z → i k = j k)) ↔
          ((∀ k : ↑((X ∪ Z) ∪ Y), i k = (subUnionEquiv hdisj).symm (eXZ.symm (x, z), y) k) ∧
            (∀ k : ↑((X ∪ Z) ∪ Y), j k = (subUnionEquiv hdisj).symm (eXZ.symm (x, z), y) k) ∧
            (∀ k, k ∉ (X ∪ Z) ∪ Y → i k = j k)) := by
        have hval : ∀ (k : Fin 4) (hk1 : k ∈ X ∪ Y ∪ Z) (hk2 : k ∈ (X ∪ Z) ∪ Y),
            eXYZ.symm ((x, y), z) ⟨k, hk1⟩ = (subUnionEquiv hdisj).symm (eXZ.symm (x, z), y) ⟨k, hk2⟩ := by
          intro k hk1 hk2
          by_cases hx : k ∈ X
          · simp [eXYZ, eXZ, subUnionEquiv_symm_apply, hx]
          · by_cases hy : k ∈ Y
            · have hnz : k ∉ Z := Finset.disjoint_left.mp hYZ hy
              simp [eXYZ, eXZ, subUnionEquiv_symm_apply, hx, hy, hnz]
            · have hnxy : k ∉ X ∪ Y := by simp [Finset.mem_union, hx, hy]
              have hz : k ∈ Z := (Finset.mem_union.mp hk1).resolve_left hnxy
              simp [eXYZ, eXZ, subUnionEquiv_symm_apply, hx, hy, hz]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun k => ?_, fun k => ?_, fun k hk => h3 k (by rw [hU]; exact hk)⟩
          · rw [← hval k.1 (hU.symm ▸ k.2) k.2]; exact h1 ⟨k.1, hU.symm ▸ k.2⟩
          · rw [← hval k.1 (hU.symm ▸ k.2) k.2]; exact h2 ⟨k.1, hU.symm ▸ k.2⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun k => ?_, fun k => ?_, fun k hk => h3 k (by rw [← hU]; exact hk)⟩
          · rw [hval k.1 k.2 (hU ▸ k.2)]; exact h1 ⟨k.1, hU ▸ k.2⟩
          · rw [hval k.1 k.2 (hU ▸ k.2)]; exact h2 ⟨k.1, hU ▸ k.2⟩
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    have hre := congrArg Complex.re h1
    simp only [marginal_eq_sum, Complex.re_sum] at hre
    exact hre
  have hsum_x : ∀ y z, ∑ x : SubIdx d X, pXYZ x y z = pYZ y z := by
    intro y z
    have hU : X ∪ Y ∪ Z = X ∪ (Y ∪ Z) := by
      ext k; simp only [Finset.mem_union]; tauto
    have hdisj : Disjoint X (Y ∪ Z) := Finset.disjoint_union_right.mpr ⟨hXY, hXZ⟩
    have hstep := hp_re_sumL hdisj (eYZ.symm (y, z))
    dsimp only [pXYZ, pYZ]
    rw [← hstep]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : marginal (X ∪ Y ∪ Z) ρ (eXYZ.symm ((x, y), z)) (eXYZ.symm ((x, y), z)) =
        marginal (X ∪ (Y ∪ Z)) ρ ((subUnionEquiv hdisj).symm (x, eYZ.symm (y, z)))
          ((subUnionEquiv hdisj).symm (x, eYZ.symm (y, z))) := by
      unfold marginal
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hiff :
          ((∀ k : ↑(X ∪ Y ∪ Z), i k = eXYZ.symm ((x, y), z) k) ∧
            (∀ k : ↑(X ∪ Y ∪ Z), j k = eXYZ.symm ((x, y), z) k) ∧
            (∀ k, k ∉ X ∪ Y ∪ Z → i k = j k)) ↔
          ((∀ k : ↑(X ∪ (Y ∪ Z)), i k = (subUnionEquiv hdisj).symm (x, eYZ.symm (y, z)) k) ∧
            (∀ k : ↑(X ∪ (Y ∪ Z)), j k = (subUnionEquiv hdisj).symm (x, eYZ.symm (y, z)) k) ∧
            (∀ k, k ∉ X ∪ (Y ∪ Z) → i k = j k)) := by
        have hval : ∀ (k : Fin 4) (hk1 : k ∈ X ∪ Y ∪ Z) (hk2 : k ∈ X ∪ (Y ∪ Z)),
            eXYZ.symm ((x, y), z) ⟨k, hk1⟩ = (subUnionEquiv hdisj).symm (x, eYZ.symm (y, z)) ⟨k, hk2⟩ := by
          intro k hk1 hk2
          by_cases hx : k ∈ X
          · simp [eXYZ, eYZ, subUnionEquiv_symm_apply, hx]
          · by_cases hy : k ∈ Y
            · simp [eXYZ, eYZ, subUnionEquiv_symm_apply, hx, hy]
            · simp [eXYZ, eYZ, subUnionEquiv_symm_apply, hx, hy]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun k => ?_, fun k => ?_, fun k hk => h3 k (by rw [hU]; exact hk)⟩
          · rw [← hval k.1 (hU.symm ▸ k.2) k.2]; exact h1 ⟨k.1, hU.symm ▸ k.2⟩
          · rw [← hval k.1 (hU.symm ▸ k.2) k.2]; exact h2 ⟨k.1, hU.symm ▸ k.2⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun k => ?_, fun k => ?_, fun k hk => h3 k (by rw [← hU]; exact hk)⟩
          · rw [hval k.1 k.2 (hU ▸ k.2)]; exact h1 ⟨k.1, hU ▸ k.2⟩
          · rw [hval k.1 k.2 (hU ▸ k.2)]; exact h2 ⟨k.1, hU ▸ k.2⟩
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    have hre := congrArg Complex.re h1
    simp only [marginal_eq_sum, Complex.re_sum] at hre
    exact hre
  have hsum_xz_z : ∀ z, ∑ x : SubIdx d X, pXZ x z = pZ z := fun z => hp_re_sumL hXZ z
  have hsum_yz_z : ∀ z, ∑ y : SubIdx d Y, pYZ y z = pZ z := fun z => hp_re_sumL hYZ z
  have hSXZ : S ρ (X ∪ Z) = ∑ x : SubIdx d X, ∑ z : SubIdx d Z, Real.negMulLog (pXZ x z) := by
    rw [hS_diag (X ∪ Z), Fintype.sum_equiv eXZ _
      (fun p : SubIdx d X × SubIdx d Z => Real.negMulLog (pXZ p.1 p.2))
      (fun w => by simp [pXZ]), Fintype.sum_prod_type]
  have hSYZ : S ρ (Y ∪ Z) = ∑ y : SubIdx d Y, ∑ z : SubIdx d Z, Real.negMulLog (pYZ y z) := by
    rw [hS_diag (Y ∪ Z), Fintype.sum_equiv eYZ _
      (fun p : SubIdx d Y × SubIdx d Z => Real.negMulLog (pYZ p.1 p.2))
      (fun w => by simp [pYZ]), Fintype.sum_prod_type]
  have hSXYZ : S ρ (X ∪ Y ∪ Z) =
      ∑ x : SubIdx d X, ∑ y : SubIdx d Y, ∑ z : SubIdx d Z, Real.negMulLog (pXYZ x y z) := by
    rw [hS_diag (X ∪ Y ∪ Z), Fintype.sum_equiv eXYZ _
      (fun p : (SubIdx d X × SubIdx d Y) × SubIdx d Z => Real.negMulLog (pXYZ p.1.1 p.1.2 p.2))
      (fun w => by simp [pXYZ]), Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hSZ : S ρ Z = ∑ z : SubIdx d Z, Real.negMulLog (pZ z) := hS_diag Z
  unfold condMutualInfo
  rw [hSXZ, hSYZ, hSXYZ, hSZ]
  exact classical_cmi_nonneg pXYZ pXZ pYZ pZ
    (fun x y z => hpW_nn _ _) (fun x z => hpW_nn _ _) (fun y z => hpW_nn _ _) (fun z => hpW_nn _ _)
    hsum_y hsum_x hsum_xz_z hsum_yz_z

/-- Strictly mixed, non-diagonal, non-degenerate 3-party SSA case with trivial A (`d 0 = 1`). -/
def H1 : Prop :=
  ∀ (d : Fin 4 → ℕ), d 0 = 1 → 2 ≤ d 1 → 2 ≤ d 2 → 2 ≤ d 3 →
    ∀ ρ : Matrix (Idx d) (Idx d) ℂ, ρ.PosSemidef → ρ.trace = 1 → ρ * ρ ≠ ρ →
      ¬ (∀ i j : Idx d, i ≠ j → ρ i j = 0) →
      0 ≤ condMutualInfo ρ {2} {3} {1}

/-- Strictly mixed, non-diagonal, non-degenerate 3-party SSA case with trivial B (`d 1 = 1`). -/
def H2 : Prop :=
  ∀ (d : Fin 4 → ℕ), 2 ≤ d 0 → d 1 = 1 → 2 ≤ d 2 → 2 ≤ d 3 →
    ∀ ρ : Matrix (Idx d) (Idx d) ℂ, ρ.PosSemidef → ρ.trace = 1 → ρ * ρ ≠ ρ →
      ¬ (∀ i j : Idx d, i ≠ j → ρ i j = 0) →
      0 ≤ condMutualInfo ρ {0} {3} {2} + condMutualInfo ρ {0} {2} {3} +
        2 * condMutualInfo ρ {2} {3} {0}

theorem main : H1 → H2 → OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R1.H1 := by
  intro h1 h2 d hpos hdeg ρ hpsd htr
  have hS0 : S ρ ∅ = 0 := S_empty hpsd htr
  -- First discharge d 2 = 1 (trivial C)
  by_cases hd2 : d 2 = 1
  · have h2e : S ρ {2} = 0 := by
      have := S_insert_of_dim_one hd2 ρ ∅
      simpa [hS0] using this
    have h23 : S ρ ({2} ∪ {3}) = S ρ {3} := by
      have : ({2} ∪ {3} : Finset (Fin 4)) = insert 2 {3} := by decide
      rw [this, S_insert_of_dim_one hd2]
    have h20 : S ρ ({2} ∪ {0}) = S ρ {0} := by
      have : ({2} ∪ {0} : Finset (Fin 4)) = insert 2 {0} := by decide
      rw [this, S_insert_of_dim_one hd2]
    have h21 : S ρ ({2} ∪ {1}) = S ρ {1} := by
      have : ({2} ∪ {1} : Finset (Fin 4)) = insert 2 {1} := by decide
      rw [this, S_insert_of_dim_one hd2]
    have h230 : S ρ ({2} ∪ {3} ∪ {0}) = S ρ ({3} ∪ {0}) := by
      have : ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = insert 2 ({3} ∪ {0}) := by decide
      rw [this, S_insert_of_dim_one hd2]
    have h231 : S ρ ({2} ∪ {3} ∪ {1}) = S ρ ({3} ∪ {1}) := by
      have : ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = insert 2 ({3} ∪ {1}) := by decide
      rw [this, S_insert_of_dim_one hd2]
    have h023 : S ρ ({0} ∪ {2, 3}) = S ρ ({0} ∪ {3}) := by
      have : ({0} ∪ {2, 3} : Finset (Fin 4)) = insert 2 ({0} ∪ {3}) := by decide
      rw [this, S_insert_of_dim_one hd2]
    have h23' : S ρ {2, 3} = S ρ {3} := by
      have : ({2, 3} : Finset (Fin 4)) = insert 2 {3} := by decide
      rw [this, S_insert_of_dim_one hd2]
    have hI01 : 0 ≤ mutualInfo ρ {0} {1} := mutualInfo_nonneg hpsd htr (by decide)
    have hI03 : 0 ≤ mutualInfo ρ {0} {3} := mutualInfo_nonneg hpsd htr (by decide)
    simp only [mutualInfo, condMutualInfo] at hI01 hI03 ⊢
    rw [h2e, h23, h20, h21, h230, h231, h023, h23']
    linarith
  -- Second discharge d 3 = 1 (trivial D)
  by_cases hd3 : d 3 = 1
  · have h3e : S ρ {3} = 0 := by
      have := S_insert_of_dim_one hd3 ρ ∅
      simpa [hS0] using this
    have h23 : S ρ ({2} ∪ {3}) = S ρ {2} := by
      have : ({2} ∪ {3} : Finset (Fin 4)) = insert 3 {2} := by decide
      rw [this, S_insert_of_dim_one hd3]
    have h30 : S ρ ({3} ∪ {0}) = S ρ {0} := by
      have : ({3} ∪ {0} : Finset (Fin 4)) = insert 3 {0} := by decide
      rw [this, S_insert_of_dim_one hd3]
    have h31 : S ρ ({3} ∪ {1}) = S ρ {1} := by
      have : ({3} ∪ {1} : Finset (Fin 4)) = insert 3 {1} := by decide
      rw [this, S_insert_of_dim_one hd3]
    have h230 : S ρ ({2} ∪ {3} ∪ {0}) = S ρ ({2} ∪ {0}) := by
      have : ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = insert 3 ({2} ∪ {0}) := by decide
      rw [this, S_insert_of_dim_one hd3]
    have h231 : S ρ ({2} ∪ {3} ∪ {1}) = S ρ ({2} ∪ {1}) := by
      have : ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = insert 3 ({2} ∪ {1}) := by decide
      rw [this, S_insert_of_dim_one hd3]
    have h023 : S ρ ({0} ∪ {2, 3}) = S ρ ({0} ∪ {2}) := by
      have : ({0} ∪ {2, 3} : Finset (Fin 4)) = insert 3 ({0} ∪ {2}) := by decide
      rw [this, S_insert_of_dim_one hd3]
    have h23' : S ρ {2, 3} = S ρ {2} := by
      have : ({2, 3} : Finset (Fin 4)) = insert 3 {2} := by decide
      rw [this, S_insert_of_dim_one hd3]
    have hI01 : 0 ≤ mutualInfo ρ {0} {1} := mutualInfo_nonneg hpsd htr (by decide)
    have hI02 : 0 ≤ mutualInfo ρ {0} {2} := mutualInfo_nonneg hpsd htr (by decide)
    simp only [mutualInfo, condMutualInfo] at hI01 hI02 ⊢
    rw [h3e, h23, h30, h31, h230, h231, h023, h23']
    linarith
  have hd2_ge2 : 2 ≤ d 2 := by have := hpos 2; omega
  have hd3_ge2 : 2 ≤ d 3 := by have := hpos 3; omega
  -- Remaining cases: d 0 = 1 or d 1 = 1
  have hd01 : d 0 = 1 ∨ d 1 = 1 := by
    obtain ⟨k, hk⟩ := hdeg
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
    · exact absurd hk hd2
    · exact absurd hk hd3
  rcases hd01 with hd0 | hd1
  · -- Case d 0 = 1 (trivial A)
    have h0e : S ρ {0} = 0 := by
      have := S_insert_of_dim_one hd0 ρ ∅
      simpa [hS0] using this
    have h01 : S ρ ({0} ∪ {1}) = S ρ {1} := by
      have : ({0} ∪ {1} : Finset (Fin 4)) = insert 0 {1} := by decide
      rw [this, S_insert_of_dim_one hd0]
    have h023 : S ρ ({0} ∪ {2, 3}) = S ρ {2, 3} := by
      have : ({0} ∪ {2, 3} : Finset (Fin 4)) = insert 0 {2, 3} := by decide
      rw [this, S_insert_of_dim_one hd0]
    have h20 : S ρ ({2} ∪ {0}) = S ρ {2} := by
      have : ({2} ∪ {0} : Finset (Fin 4)) = insert 0 {2} := by decide
      rw [this, S_insert_of_dim_one hd0]
    have h30 : S ρ ({3} ∪ {0}) = S ρ {3} := by
      have : ({3} ∪ {0} : Finset (Fin 4)) = insert 0 {3} := by decide
      rw [this, S_insert_of_dim_one hd0]
    have h230 : S ρ ({2} ∪ {3} ∪ {0}) = S ρ ({2} ∪ {3}) := by
      have : ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = insert 0 ({2} ∪ {3}) := by decide
      rw [this, S_insert_of_dim_one hd0]
    have hI23 : 0 ≤ mutualInfo ρ {2} {3} := mutualInfo_nonneg hpsd htr (by decide)
    have hCMI : 0 ≤ condMutualInfo ρ {2} {3} {1} := by
      by_cases hd1 : d 1 = 1
      · -- Two-party subcase d 0 = 1 and d 1 = 1: also discharged by Quantum Subadditivity!
        have h1e : S ρ {1} = 0 := by
          have := S_insert_of_dim_one hd1 ρ ∅
          simpa [hS0] using this
        have h21 : S ρ ({2} ∪ {1}) = S ρ {2} := by
          have : ({2} ∪ {1} : Finset (Fin 4)) = insert 1 {2} := by decide
          rw [this, S_insert_of_dim_one hd1]
        have h31 : S ρ ({3} ∪ {1}) = S ρ {3} := by
          have : ({3} ∪ {1} : Finset (Fin 4)) = insert 1 {3} := by decide
          rw [this, S_insert_of_dim_one hd1]
        have h231 : S ρ ({2} ∪ {3} ∪ {1}) = S ρ ({2} ∪ {3}) := by
          have : ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = insert 1 ({2} ∪ {3}) := by decide
          rw [this, S_insert_of_dim_one hd1]
        unfold condMutualInfo
        rw [h1e, h21, h31, h231]
        unfold mutualInfo at hI23
        linarith
      · by_cases hpure : ρ * ρ = ρ
        · -- Pure 3-party case: discharged via Schmidt complementary entropy + Quantum Subadditivity!
          have hBC : S ρ ({2} ∪ {1}) = S ρ {3} := by
            rw [S_compl_of_pure hpsd htr hpure ({2} ∪ {1})]
            have : (({2} ∪ {1} : Finset (Fin 4))ᶜ) = insert 0 {3} := by decide
            rw [this, S_insert_of_dim_one hd0]
          have hBD : S ρ ({3} ∪ {1}) = S ρ {2} := by
            rw [S_compl_of_pure hpsd htr hpure ({3} ∪ {1})]
            have : (({3} ∪ {1} : Finset (Fin 4))ᶜ) = insert 0 {2} := by decide
            rw [this, S_insert_of_dim_one hd0]
          have hBCD : S ρ ({2} ∪ {3} ∪ {1}) = 0 := by
            rw [S_compl_of_pure hpsd htr hpure ({2} ∪ {3} ∪ {1})]
            have : (({2} ∪ {3} ∪ {1} : Finset (Fin 4))ᶜ) = {0} := by decide
            rw [this, h0e]
          have hB : S ρ {1} = S ρ ({2} ∪ {3}) := by
            rw [S_compl_of_pure hpsd htr hpure {1}]
            have : (({1} : Finset (Fin 4))ᶜ) = insert 0 ({2} ∪ {3}) := by decide
            rw [this, S_insert_of_dim_one hd0]
          unfold condMutualInfo
          rw [hBC, hBD, hBCD, hB]
          unfold mutualInfo at hI23
          linarith
        · by_cases hdiag : ∀ i j : Idx d, i ≠ j → ρ i j = 0
          · exact condMutualInfo_nonneg_of_diag hpsd hdiag (by decide) (by decide) (by decide)
          · exact h1 d hd0 (by have := hpos 1; omega) hd2_ge2 hd3_ge2 ρ hpsd htr hpure hdiag
    simp only [mutualInfo, condMutualInfo] at hI23 hCMI ⊢
    rw [h0e, h01, h023, h20, h30, h230]
    linarith
  · -- Case d 1 = 1 (trivial B)
    by_cases hd0 : d 0 = 1
    · -- Two-party subcase d 0 = 1 and d 1 = 1: discharged directly!
      have h0e : S ρ {0} = 0 := by
        have := S_insert_of_dim_one hd0 ρ ∅
        simpa [hS0] using this
      have h1e : S ρ {1} = 0 := by
        have := S_insert_of_dim_one hd1 ρ ∅
        simpa [hS0] using this
      have h01 : S ρ ({0} ∪ {1}) = 0 := by
        have : ({0} ∪ {1} : Finset (Fin 4)) = insert 0 {1} := by decide
        rw [this, S_insert_of_dim_one hd0, h1e]
      have h023 : S ρ ({0} ∪ {2, 3}) = S ρ {2, 3} := by
        have : ({0} ∪ {2, 3} : Finset (Fin 4)) = insert 0 {2, 3} := by decide
        rw [this, S_insert_of_dim_one hd0]
      have h20 : S ρ ({2} ∪ {0}) = S ρ {2} := by
        have : ({2} ∪ {0} : Finset (Fin 4)) = insert 0 {2} := by decide
        rw [this, S_insert_of_dim_one hd0]
      have h30 : S ρ ({3} ∪ {0}) = S ρ {3} := by
        have : ({3} ∪ {0} : Finset (Fin 4)) = insert 0 {3} := by decide
        rw [this, S_insert_of_dim_one hd0]
      have h230 : S ρ ({2} ∪ {3} ∪ {0}) = S ρ ({2} ∪ {3}) := by
        have : ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = insert 0 ({2} ∪ {3}) := by decide
        rw [this, S_insert_of_dim_one hd0]
      have h21 : S ρ ({2} ∪ {1}) = S ρ {2} := by
        have : ({2} ∪ {1} : Finset (Fin 4)) = insert 1 {2} := by decide
        rw [this, S_insert_of_dim_one hd1]
      have h31 : S ρ ({3} ∪ {1}) = S ρ {3} := by
        have : ({3} ∪ {1} : Finset (Fin 4)) = insert 1 {3} := by decide
        rw [this, S_insert_of_dim_one hd1]
      have h231 : S ρ ({2} ∪ {3} ∪ {1}) = S ρ ({2} ∪ {3}) := by
        have : ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = insert 1 ({2} ∪ {3}) := by decide
        rw [this, S_insert_of_dim_one hd1]
      have hI23 : 0 ≤ mutualInfo ρ {2} {3} := mutualInfo_nonneg hpsd htr (by decide)
      simp only [mutualInfo, condMutualInfo] at hI23 ⊢
      rw [h0e, h1e, h01, h023, h20, h30, h230, h21, h31, h231]
      linarith
    · -- Genuine 3-party case d 1 = 1 with d 0, d 2, d 3 >= 2
      have h1e : S ρ {1} = 0 := by
        have := S_insert_of_dim_one hd1 ρ ∅
        simpa [hS0] using this
      have h01 : S ρ ({0} ∪ {1}) = S ρ {0} := by
        have : ({0} ∪ {1} : Finset (Fin 4)) = insert 1 {0} := by decide
        rw [this, S_insert_of_dim_one hd1]
      have h21 : S ρ ({2} ∪ {1}) = S ρ {2} := by
        have : ({2} ∪ {1} : Finset (Fin 4)) = insert 1 {2} := by decide
        rw [this, S_insert_of_dim_one hd1]
      have h31 : S ρ ({3} ∪ {1}) = S ρ {3} := by
        have : ({3} ∪ {1} : Finset (Fin 4)) = insert 1 {3} := by decide
        rw [this, S_insert_of_dim_one hd1]
      have h231 : S ρ ({2} ∪ {3} ∪ {1}) = S ρ ({2} ∪ {3}) := by
        have : ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = insert 1 ({2} ∪ {3}) := by decide
        rw [this, S_insert_of_dim_one hd1]
      have hssa :
          0 ≤ condMutualInfo ρ {0} {3} {2} + condMutualInfo ρ {0} {2} {3} +
            2 * condMutualInfo ρ {2} {3} {0} := by
        by_cases hpure : ρ * ρ = ρ
        · -- Pure 3-party case: discharged via Schmidt complementary entropy + Quantum Subadditivity!
          have hAC : S ρ ({0} ∪ {2}) = S ρ {3} := by
            rw [S_compl_of_pure hpsd htr hpure ({0} ∪ {2})]
            have : (({0} ∪ {2} : Finset (Fin 4))ᶜ) = insert 1 {3} := by decide
            rw [this, S_insert_of_dim_one hd1]
          have hAD : S ρ ({0} ∪ {3}) = S ρ {2} := by
            rw [S_compl_of_pure hpsd htr hpure ({0} ∪ {3})]
            have : (({0} ∪ {3} : Finset (Fin 4))ᶜ) = insert 1 {2} := by decide
            rw [this, S_insert_of_dim_one hd1]
          have hCD : S ρ ({2} ∪ {3}) = S ρ {0} := by
            rw [S_compl_of_pure hpsd htr hpure ({2} ∪ {3})]
            have : (({2} ∪ {3} : Finset (Fin 4))ᶜ) = insert 1 {0} := by decide
            rw [this, S_insert_of_dim_one hd1]
          have hACD : S ρ ({2} ∪ {3} ∪ {0}) = 0 := by
            rw [S_compl_of_pure hpsd htr hpure ({2} ∪ {3} ∪ {0})]
            have : (({2} ∪ {3} ∪ {0} : Finset (Fin 4))ᶜ) = {1} := by decide
            rw [this, h1e]
          have hI03 : 0 ≤ mutualInfo ρ {0} {3} := mutualInfo_nonneg hpsd htr (by decide)
          have hI02 : 0 ≤ mutualInfo ρ {0} {2} := mutualInfo_nonneg hpsd htr (by decide)
          have hI23 : 0 ≤ mutualInfo ρ {2} {3} := mutualInfo_nonneg hpsd htr (by decide)
          have he2 : ({0} ∪ {3} ∪ {2} : Finset (Fin 4)) = {2} ∪ {3} ∪ {0} := by decide
          have he3 : ({0} ∪ {2} ∪ {3} : Finset (Fin 4)) = {2} ∪ {3} ∪ {0} := by decide
          have he4 : ({2} ∪ {0} : Finset (Fin 4)) = {0} ∪ {2} := by decide
          have he5 : ({3} ∪ {0} : Finset (Fin 4)) = {0} ∪ {3} := by decide
          have he6 : ({3} ∪ {2} : Finset (Fin 4)) = {2} ∪ {3} := by decide
          simp only [condMutualInfo, mutualInfo] at hI03 hI02 hI23 ⊢
          rw [hAD] at hI03
          rw [hAC] at hI02
          rw [hCD] at hI23
          rw [he2, he3, he4, he5, he6, hAC, hAD, hCD, hACD]
          linarith
        · by_cases hdiag : ∀ i j : Idx d, i ≠ j → ρ i j = 0
          · have h1' : 0 ≤ condMutualInfo ρ {0} {3} {2} :=
              condMutualInfo_nonneg_of_diag hpsd hdiag (by decide) (by decide) (by decide)
            have h2' : 0 ≤ condMutualInfo ρ {0} {2} {3} :=
              condMutualInfo_nonneg_of_diag hpsd hdiag (by decide) (by decide) (by decide)
            have h3' : 0 ≤ condMutualInfo ρ {2} {3} {0} :=
              condMutualInfo_nonneg_of_diag hpsd hdiag (by decide) (by decide) (by decide)
            linarith
          · exact h2 d (by have := hpos 0; omega) hd1 hd2_ge2 hd3_ge2 ρ hpsd htr hpure hdiag
      have heq1 : ({0} ∪ {2, 3} : Finset (Fin 4)) = {2} ∪ {3} ∪ {0} := by decide
      have heq2 : ({0} ∪ {3} ∪ {2} : Finset (Fin 4)) = {2} ∪ {3} ∪ {0} := by decide
      have heq3 : ({0} ∪ {2} ∪ {3} : Finset (Fin 4)) = {2} ∪ {3} ∪ {0} := by decide
      have heq4 : ({0} ∪ {2} : Finset (Fin 4)) = {2} ∪ {0} := by decide
      have heq5 : ({0} ∪ {3} : Finset (Fin 4)) = {3} ∪ {0} := by decide
      have heq6 : ({3} ∪ {2} : Finset (Fin 4)) = {2} ∪ {3} := by decide
      have heq7 : ({2, 3} : Finset (Fin 4)) = {2} ∪ {3} := by decide
      simp only [mutualInfo, condMutualInfo] at hssa ⊢
      rw [h1e, h01, h21, h31, h231, heq1, heq7]
      rw [heq2, heq3, heq4, heq5, heq6] at hssa
      linarith

end OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R1_H1_R1
