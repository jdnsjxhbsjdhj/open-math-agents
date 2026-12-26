import OMAStatements.S_mo_360304
import Mathlib

open OMA.S_mo_360304
open CategoryTheory

namespace OMA360304

lemma simplex_ext {R : Type u} [CommRing R] {S : Type*} [CommRing S] {n : ℕ}
    {f g : AlgSimplex R n →+* S}
    (hC : ∀ r : R, f (constMap R n r) = g (constMap R n r))
    (hX : ∀ j : Fin (n + 1), f (coord R n j) = g (coord R n j)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r; exact hC r
  · intro j; exact hX j

lemma simplexMap_coord {R : Type u} [CommRing R] {m n : ℕ}
    (φ : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    simplexMap R φ (coord R n j) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => φ i = j), coord R m i := by
  change (MvPolynomial.eval₂Hom _ _) (MvPolynomial.X j) = _
  exact MvPolynomial.eval₂Hom_X' _ _ j

lemma simplexMap_const {R : Type u} [CommRing R] {m n : ℕ}
    (φ : Fin (m + 1) → Fin (n + 1)) (r : R) :
    simplexMap R φ (constMap R n r) = constMap R m r := by
  change (MvPolynomial.eval₂Hom _ _) (MvPolynomial.C r) = _
  exact MvPolynomial.eval₂Hom_C _ _ r

lemma simplexMap_id (R : Type u) [CommRing R] (n : ℕ) :
    simplexMap R (id : Fin (n + 1) → Fin (n + 1)) = RingHom.id (AlgSimplex R n) := by
  apply simplex_ext
  · intro r; exact simplexMap_const id r
  · intro j
    rw [simplexMap_coord, RingHom.id_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq, not_true_eq_false] at h

lemma simplexMap_comp (R : Type u) [CommRing R] {l m n : ℕ}
    (φ : Fin (l + 1) → Fin (m + 1)) (ψ : Fin (m + 1) → Fin (n + 1)) :
    simplexMap R (ψ ∘ φ) = (simplexMap R φ).comp (simplexMap R ψ) := by
  apply simplex_ext
  · intro r
    rw [simplexMap_const, RingHom.comp_apply, simplexMap_const, simplexMap_const]
  · intro j
    rw [simplexMap_coord, RingHom.comp_apply, simplexMap_coord, map_sum]
    have hlhs : ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) => ψ (φ i) = j), coord R l i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ψ k = j),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) => φ i = k), coord R l i := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp [Finset.mem_biUnion, Finset.mem_filter]
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    change ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) => ψ (φ i) = j), coord R l i = _
    rw [hlhs]
    apply Finset.sum_congr rfl; intro k _
    exact (simplexMap_coord φ k).symm

lemma simplicial_ids (R : Type u) [CommRing R] {n : ℕ} (k : Fin (n + 1)) :
    (faceMap R k.castSucc).comp (degenMap R k) = RingHom.id (AlgSimplex R n) ∧
    (faceMap R k.succ).comp (degenMap R k) = RingHom.id (AlgSimplex R n) := by
  constructor
  · unfold faceMap degenMap
    rw [← simplexMap_comp]
    have hid' : k.predAbove ∘ k.castSucc.succAbove = id := by
      funext i; apply Fin.ext
      dsimp only [Function.comp_def, id]
      by_cases h : i.val < k.val
      · have h1 : i.castSucc < k.castSucc := h
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.predAbove_of_le_castSucc _ _ (le_of_lt h1)]
        rfl
      · have h1 : k.castSucc ≤ i.castSucc := not_lt.mp h
        have h2 : k.castSucc < i.succ := by show k.val < i.val + 1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.predAbove_of_castSucc_lt _ _ h2]
        simp [Fin.pred_succ]
    rw [hid', simplexMap_id]
  · unfold faceMap degenMap
    rw [← simplexMap_comp]
    have hid' : k.predAbove ∘ k.succ.succAbove = id := by
      funext i; apply Fin.ext
      dsimp only [Function.comp_def, id]
      by_cases h : i.val ≤ k.val
      · have h1 : i.castSucc < k.succ := by show i.val < k.val + 1; omega
        have h2 : i.castSucc ≤ k.castSucc := h
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.predAbove_of_le_castSucc _ _ h2]
        rfl
      · have h1 : k.succ ≤ i.castSucc := by show k.val + 1 ≤ i.val; omega
        have h2 : k.castSucc < i.succ := by show k.val < i.val + 1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.predAbove_of_castSucc_lt _ _ h2]
        simp [Fin.pred_succ]
    rw [hid', simplexMap_id]

lemma low_dim (R : Type u) [CommRing R] :
    ∃ (e0 : AlgSimplex R 0 ≃+* R) (e1 : AlgSimplex R 1 ≃+* Polynomial R),
      e0 (coord R 0 0) = 1 ∧ e1 (coord R 1 0) = 1 - Polynomial.X ∧ e1 (coord R 1 1) = Polynomial.X ∧
      (∀ x : AlgSimplex R 1, e0 (faceMap R 0 x) = (e1 x).eval 1) ∧
      (∀ x : AlgSimplex R 1, e0 (faceMap R 1 x) = (e1 x).eval 0) := by
  let f0 : AlgSimplex R 0 →+* R := vertex0 R 0
  let g0 : R →+* AlgSimplex R 0 := constMap R 0
  have hf0_c : f0 (coord R 0 0) = 1 := by
    change MvPolynomial.eval₂ (RingHom.id R) _ (MvPolynomial.X 0) = 1
    simp
  have hg0_f0 : g0.comp f0 = RingHom.id (AlgSimplex R 0) := by
    apply simplex_ext
    · intro r
      change constMap R 0 (MvPolynomial.eval₂ (RingHom.id R) _ (MvPolynomial.C r)) = constMap R 0 r
      simp
    · intro j
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      rw [RingHom.comp_apply, hf0_c, map_one, RingHom.id_apply]
      have hc : ∑ i : Fin 1, coord R 0 i = 1 := by
        change ∑ i : Fin 1, Ideal.Quotient.mk (simplexIdeal R 0) (MvPolynomial.X i) = 1
        rw [← map_sum, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (simplexIdeal R 0)), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      simpa using hc.symm
  have hf0_g0 : f0.comp g0 = RingHom.id R := by
    apply RingHom.ext; intro r
    change MvPolynomial.eval₂ (RingHom.id R) _ (MvPolynomial.C r) = r
    simp
  let e0 : AlgSimplex R 0 ≃+* R :=
    RingEquiv.ofBijective f0 ⟨Function.LeftInverse.injective (g := g0) (fun x => DFunLike.congr_fun hg0_f0 x),
      Function.RightInverse.surjective (g := g0) (fun x => DFunLike.congr_fun hf0_g0 x)⟩
  let f1 : AlgSimplex R 1 →+* Polynomial R :=
    Ideal.Quotient.lift (simplexIdeal R 1)
      (MvPolynomial.eval₂Hom Polynomial.C (fun j : Fin 2 => if j = 0 then 1 - Polynomial.X else Polynomial.X))
      (by
        intro p hp
        unfold simplexIdeal at hp
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        rw [map_mul, map_sub, map_sum, map_one]
        simp [Fin.sum_univ_two])
  let g1 : Polynomial R →+* AlgSimplex R 1 :=
    Polynomial.eval₂RingHom (constMap R 1) (coord R 1 1)
  have hf1_0 : f1 (coord R 1 0) = 1 - Polynomial.X := by
    change MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.X 0) = _
    simp
  have hf1_1 : f1 (coord R 1 1) = Polynomial.X := by
    change MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.X 1) = _
    simp
  have hsum1 : coord R 1 0 + coord R 1 1 = 1 := by
    have hc : ∑ i : Fin 2, coord R 1 i = 1 := by
      change ∑ i : Fin 2, Ideal.Quotient.mk (simplexIdeal R 1) (MvPolynomial.X i) = 1
      rw [← map_sum, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (simplexIdeal R 1)), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa [Fin.sum_univ_two] using hc
  have hg1_f1 : g1.comp f1 = RingHom.id (AlgSimplex R 1) := by
    apply simplex_ext
    · intro r
      change g1 (f1 (constMap R 1 r)) = constMap R 1 r
      have hf1C : f1 (constMap R 1 r) = Polynomial.C r := by
        change MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.C r) = _; simp
      rw [hf1C]
      exact Polynomial.eval₂_C _ _
    · intro j
      fin_cases j
      · dsimp only [Fin.zero_eta]
        rw [RingHom.comp_apply, hf1_0, map_sub, map_one,
          show g1 Polynomial.X = coord R 1 1 from Polynomial.eval₂_X _ _, RingHom.id_apply]
        exact sub_eq_of_eq_add hsum1.symm
      · dsimp only [Fin.mk_one]
        rw [RingHom.comp_apply, hf1_1,
          show g1 Polynomial.X = coord R 1 1 from Polynomial.eval₂_X _ _, RingHom.id_apply]
  have hf1_g1 : f1.comp g1 = RingHom.id (Polynomial R) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, show g1 (Polynomial.C r) = constMap R 1 r from Polynomial.eval₂_C _ _]
      change MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.C r) = _
      simp
    · rw [RingHom.comp_apply, show g1 Polynomial.X = coord R 1 1 from Polynomial.eval₂_X _ _,
        hf1_1, RingHom.id_apply]
  let e1 : AlgSimplex R 1 ≃+* Polynomial R :=
    RingEquiv.ofBijective f1 ⟨Function.LeftInverse.injective (g := g1) (fun x => DFunLike.congr_fun hg1_f1 x),
      Function.RightInverse.surjective (g := g1) (fun x => DFunLike.congr_fun hf1_g1 x)⟩
  refine ⟨e0, e1, hf0_c, hf1_0, hf1_1, ?_, ?_⟩
  · have hcomp : e0.toRingHom.comp (faceMap R 0) = (Polynomial.evalRingHom 1).comp e1.toRingHom := by
      apply simplex_ext
      · intro r
        rw [RingHom.comp_apply, RingHom.comp_apply, faceMap, simplexMap_const]
        change f0 (constMap R 0 r) = Polynomial.eval 1 (f1 (constMap R 1 r))
        have h1 : f0 (constMap R 0 r) = r := by
          change MvPolynomial.eval₂ (RingHom.id R) _ (MvPolynomial.C r) = r; simp
        have h2 : f1 (constMap R 1 r) = Polynomial.C r := by
          change MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.C r) = _; simp
        rw [h1, h2, Polynomial.eval_C]
      · intro j
        fin_cases j
        · dsimp only [Fin.zero_eta]
          rw [RingHom.comp_apply, RingHom.comp_apply, faceMap, simplexMap_coord]
          have hf0 : Finset.univ.filter (fun i : Fin 1 => (0 : Fin 2).succAbove i = 0) = ∅ := by decide
          rw [hf0, Finset.sum_empty, map_zero]
          change 0 = Polynomial.eval 1 (f1 (coord R 1 0))
          rw [hf1_0]; simp
        · dsimp only [Fin.mk_one]
          rw [RingHom.comp_apply, RingHom.comp_apply, faceMap, simplexMap_coord]
          have hf1 : Finset.univ.filter (fun i : Fin 1 => (0 : Fin 2).succAbove i = 1) = {0} := by decide
          rw [hf1, Finset.sum_singleton]
          change f0 (coord R 0 0) = Polynomial.eval 1 (f1 (coord R 1 1))
          rw [hf0_c, hf1_1]; simp
    intro x; exact DFunLike.congr_fun hcomp x
  · have hcomp : e0.toRingHom.comp (faceMap R 1) = (Polynomial.evalRingHom 0).comp e1.toRingHom := by
      apply simplex_ext
      · intro r
        rw [RingHom.comp_apply, RingHom.comp_apply, faceMap, simplexMap_const]
        change f0 (constMap R 0 r) = Polynomial.eval 0 (f1 (constMap R 1 r))
        have h1 : f0 (constMap R 0 r) = r := by
          change MvPolynomial.eval₂ (RingHom.id R) _ (MvPolynomial.C r) = r; simp
        have h2 : f1 (constMap R 1 r) = Polynomial.C r := by
          change MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.C r) = _; simp
        rw [h1, h2, Polynomial.eval_C]
      · intro j
        fin_cases j
        · dsimp only [Fin.zero_eta]
          rw [RingHom.comp_apply, RingHom.comp_apply, faceMap, simplexMap_coord]
          have hf0 : Finset.univ.filter (fun i : Fin 1 => (1 : Fin 2).succAbove i = 0) = {0} := by decide
          rw [hf0, Finset.sum_singleton]
          change f0 (coord R 0 0) = Polynomial.eval 0 (f1 (coord R 1 0))
          rw [hf0_c, hf1_0]; simp
        · dsimp only [Fin.mk_one]
          rw [RingHom.comp_apply, RingHom.comp_apply, faceMap, simplexMap_coord]
          have hf1 : Finset.univ.filter (fun i : Fin 1 => (1 : Fin 2).succAbove i = 1) = ∅ := by decide
          rw [hf1, Finset.sum_empty, map_zero]
          change 0 = Polynomial.eval 0 (f1 (coord R 1 1))
          rw [hf1_1]; simp
    intro x; exact DFunLike.congr_fun hcomp x

lemma contract_props (R : Type u) [CommRing R] (n : ℕ) :
    (Polynomial.evalRingHom 0).comp (contractH R n) = (constMap R n).comp (vertex0 R n) ∧
    (Polynomial.evalRingHom 1).comp (contractH R n) = RingHom.id (AlgSimplex R n) ∧
    (vertex0 R n).comp (constMap R n) = RingHom.id R := by
  refine ⟨?_, ?_, ?_⟩
  · apply simplex_ext
    · intro r
      rw [RingHom.comp_apply, RingHom.comp_apply]
      have hH : contractH R n (constMap R n r) = Polynomial.C (constMap R n r) := by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.C r) = _; simp
      have hv : vertex0 R n (constMap R n r) = r := by
        change MvPolynomial.eval₂ (RingHom.id R) _ (MvPolynomial.C r) = r; simp
      rw [hH, hv]; exact Polynomial.eval_C
    · intro j
      rw [RingHom.comp_apply, RingHom.comp_apply]
      have hH : contractH R n (coord R n j) =
          if j = 0 then (1 - Polynomial.X) + Polynomial.X * Polynomial.C (coord R n 0)
          else Polynomial.X * Polynomial.C (coord R n j) := by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.X j) = _
        exact MvPolynomial.eval₂_X _ _ _
      have hv : vertex0 R n (coord R n j) = if j = 0 then 1 else 0 := by
        change MvPolynomial.eval₂ (RingHom.id R) _ (MvPolynomial.X j) = _
        exact MvPolynomial.eval₂_X _ _ _
      rw [hH, hv]
      split_ifs <;> simp
  · apply simplex_ext
    · intro r
      rw [RingHom.comp_apply, RingHom.id_apply]
      have hH : contractH R n (constMap R n r) = Polynomial.C (constMap R n r) := by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.C r) = _; simp
      rw [hH]; exact Polynomial.eval_C
    · intro j
      rw [RingHom.comp_apply, RingHom.id_apply]
      have hH : contractH R n (coord R n j) =
          if j = 0 then (1 - Polynomial.X) + Polynomial.X * Polynomial.C (coord R n 0)
          else Polynomial.X * Polynomial.C (coord R n j) := by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.X j) = _
        exact MvPolynomial.eval₂_X _ _ _
      rw [hH]
      split_ifs with hj
      · subst hj; simp
      · simp
  · apply RingHom.ext; intro r
    change MvPolynomial.eval₂ (RingHom.id R) _ (MvPolynomial.C r) = r; simp

lemma a1_invariance (R : Type u) [CommRing R] (n : ℕ) (E : CommRingCat.{u} ⥤ Type v)
    (hA1 : ∀ (S : CommRingCat.{u}),
      E.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : S))) =
        E.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : S)))) :
    E.map (CommRingCat.ofHom (constMap R n)) ≫ E.map (CommRingCat.ofHom (vertex0 R n)) =
      𝟙 (E.obj (CommRingCat.of R)) ∧
    E.map (CommRingCat.ofHom (vertex0 R n)) ≫ E.map (CommRingCat.ofHom (constMap R n)) =
      𝟙 (E.obj (CommRingCat.of (AlgSimplex R n))) := by
  obtain ⟨h0, h1, hvc⟩ := contract_props R n
  constructor
  · rw [← E.map_comp]
    have hcomp : CommRingCat.ofHom (constMap R n) ≫ CommRingCat.ofHom (vertex0 R n) =
        𝟙 (CommRingCat.of R) := by
      apply CommRingCat.hom_ext; exact hvc
    rw [hcomp, E.map_id]
  · rw [← E.map_comp]
    let evHom (s : AlgSimplex R n) :
        CommRingCat.of (Polynomial (AlgSimplex R n)) ⟶ CommRingCat.of (AlgSimplex R n) :=
      CommRingCat.ofHom
        { toFun := Polynomial.eval s
          map_one' := Polynomial.eval_one
          map_mul' := fun _ _ => Polynomial.eval_mul
          map_zero' := Polynomial.eval_zero
          map_add' := fun _ _ => Polynomial.eval_add }
    have hcomp0 : CommRingCat.ofHom (vertex0 R n) ≫ CommRingCat.ofHom (constMap R n) =
        CommRingCat.ofHom (contractH R n) ≫ evHom 0 := by
      apply CommRingCat.hom_ext; exact h0.symm
    have hcomp1 : CommRingCat.ofHom (contractH R n) ≫ evHom 1 =
        𝟙 (CommRingCat.of (AlgSimplex R n)) := by
      apply CommRingCat.hom_ext; exact h1
    have hA1' : E.map (evHom 0) = E.map (evHom 1) := by
      have h0e : evHom 0 = CommRingCat.ofHom (Polynomial.evalRingHom (0 : CommRingCat.of (AlgSimplex R n))) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro _; rfl
      have h1e : evHom 1 = CommRingCat.ofHom (Polynomial.evalRingHom (1 : CommRingCat.of (AlgSimplex R n))) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro _; rfl
      exact h0e ▸ h1e ▸ hA1 (CommRingCat.of (AlgSimplex R n))
    rw [hcomp0, E.map_comp, hA1', ← E.map_comp, hcomp1, E.map_id]

end OMA360304

theorem OMA.solution : type_of% @OMA.S_mo_360304.main :=
  ⟨OMA360304.simplexMap_id, OMA360304.simplexMap_comp, OMA360304.simplicial_ids,
   OMA360304.low_dim, OMA360304.contract_props, OMA360304.a1_invariance⟩
