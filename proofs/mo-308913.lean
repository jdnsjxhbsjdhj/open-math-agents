import OMAStatements.S_mo_308913
import Mathlib

open scoped DirectSum TensorProduct
open OMA.S_mo_308913

namespace OMAMo308913Proof


private lemma hm_d1_d2 {k ι : Type} [Field k] [DecidableEq ι] (C : LinCat k ι) :
    (hmD1 C).comp (hmD2 C) = 0 := by
  apply DirectSum.linearMap_ext; intro p
  apply TensorProduct.ext'; intro fg h
  induction fg using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢
    rw [hx, hy]
  | tmul f g =>
    simp only [LinearMap.comp_apply, hmD2, DirectSum.toModule_lof,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, hmD1,
      LinearMap.zero_apply, C.comp_assoc]
    abel

private lemma indisc_hh0 {k A : Type} [Field k] [Ring A] [Algebra k A] (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (HH0 (indiscCat k A n) ≃ₗ[k] algHH0 k A) := by
  let C := indiscCat k A n
  let i0 : Fin n := ⟨0, hn⟩
  let comm : Submodule k A := Submodule.span k {x : A | ∃ a b : A, x = a * b - b * a}
  let qA : A →ₗ[k] algHH0 k A := comm.mkQ
  let sumQ : HM0 C →ₗ[k] algHH0 k A :=
    DirectSum.toModule k (Fin n) (algHH0 k A) fun _ =>
      { toFun := qA, map_add' := qA.map_add, map_smul' := qA.map_smul }
  have hsum_kill : LinearMap.range (hmD1 C) ≤ LinearMap.ker sumQ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv, add_zero]
      | tmul f g =>
        have hd : hmD1 C (DirectSum.of (fun q : Fin n × Fin n => C.Hom q.2 q.1 ⊗[k] C.Hom q.1 q.2) p (f ⊗ₜ[k] g)) =
            DirectSum.lof k (Fin n) (fun i => C.Hom i i) p.1 (C.comp f g) -
            DirectSum.lof k (Fin n) (fun i => C.Hom i i) p.2 (C.comp g f) := by
          change DirectSum.toModule k (Fin n × Fin n) (HM0 C) _
            (DirectSum.lof k (Fin n × Fin n) (fun q => C.Hom q.2 q.1 ⊗[k] C.Hom q.1 q.2) p (f ⊗ₜ[k] g)) = _
          rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]; rfl
        rw [hd, map_sub]
        change sumQ (DirectSum.lof k (Fin n) (fun i => C.Hom i i) p.1 (C.comp f g)) -
          sumQ (DirectSum.lof k (Fin n) (fun i => C.Hom i i) p.2 (C.comp g f)) = 0
        rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
        let f' : A := f; let g' : A := g
        change qA (f' * g') - qA (g' * f') = 0
        rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨f', g', rfl⟩
    | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv, add_zero]
  let toFun : HH0 C →ₗ[k] algHH0 k A :=
    (LinearMap.range (hmD1 C)).liftQ sumQ hsum_kill
  let inc : A →ₗ[k] HM0 C :=
    DirectSum.lof k (Fin n) (fun i => C.Hom i i) i0
  have hinc_kill : comm ≤ LinearMap.ker ((LinearMap.range (hmD1 C)).mkQ.comp inc) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨a, b, rfl⟩
    change (LinearMap.range (hmD1 C)).mkQ (inc (a * b - b * a)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let a' : C.Hom (i0, i0).2 (i0, i0).1 := a
    let b' : C.Hom (i0, i0).1 (i0, i0).2 := b
    refine ⟨DirectSum.lof k (Fin n × Fin n) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) (i0, i0) (a' ⊗ₜ[k] b'), ?_⟩
    rw [hmD1, DirectSum.toModule_lof, TensorProduct.lift.tmul]
    change DirectSum.lof k (Fin n) (fun i => C.Hom i i) i0 (a * b) -
        DirectSum.lof k (Fin n) (fun i => C.Hom i i) i0 (b * a) =
      DirectSum.lof k (Fin n) (fun i => C.Hom i i) i0 (a * b - b * a)
    exact (map_sub _ _ _).symm
  let invFun : algHH0 k A →ₗ[k] HH0 C :=
    comm.liftQ ((LinearMap.range (hmD1 C)).mkQ.comp inc) hinc_kill
  have hdiff_obj : ∀ (i : Fin n) (a : A),
      (LinearMap.range (hmD1 C)).mkQ (DirectSum.lof k (Fin n) (fun j => C.Hom j j) i a) =
      (LinearMap.range (hmD1 C)).mkQ (inc a) := by
    intro i a
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let a' : C.Hom (i, i0).2 (i, i0).1 := a
    let o' : C.Hom (i, i0).1 (i, i0).2 := (1 : A)
    refine ⟨DirectSum.lof k (Fin n × Fin n) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) (i, i0) (a' ⊗ₜ[k] o'), ?_⟩
    rw [hmD1, DirectSum.toModule_lof, TensorProduct.lift.tmul]
    change DirectSum.lof k (Fin n) (fun j => C.Hom j j) i (a * (1 : A)) -
        DirectSum.lof k (Fin n) (fun j => C.Hom j j) i0 ((1 : A) * a) =
      DirectSum.lof k (Fin n) (fun j => C.Hom j j) i a -
        DirectSum.lof k (Fin n) (fun j => C.Hom j j) i0 a
    rw [mul_one, one_mul]
  refine ⟨LinearEquiv.ofLinearMap toFun invFun ?_ ?_⟩
  · apply LinearMap.ext; intro y
    induction y using Submodule.Quotient.induction_on with
    | H a =>
      change toFun (invFun (comm.mkQ a)) = comm.mkQ a
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.liftQ_apply]
      change sumQ (inc a) = qA a
      exact DirectSum.toModule_lof _ _ _
  · apply LinearMap.ext; intro y
    induction y using Submodule.Quotient.induction_on with
    | H x =>
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i a =>
        change invFun (toFun ((LinearMap.range (hmD1 C)).mkQ (DirectSum.lof k (Fin n) (fun j => C.Hom j j) i a))) =
          (LinearMap.range (hmD1 C)).mkQ (DirectSum.lof k (Fin n) (fun j => C.Hom j j) i a)
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply, DirectSum.toModule_lof]
        let a' : A := a
        change (comm.liftQ ((LinearMap.range (hmD1 C)).mkQ.comp inc) hinc_kill) (Submodule.Quotient.mk a') =
          (LinearMap.range (hmD1 C)).mkQ (DirectSum.lof k (Fin n) (fun j => C.Hom j j) i a)
        rw [Submodule.liftQ_apply, LinearMap.comp_apply]
        exact (hdiff_obj i a').symm
      | add u v hu hv =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hu hv ⊢
        change invFun (toFun (Submodule.Quotient.mk (u + v))) = Submodule.Quotient.mk (u + v)
        rw [show Submodule.Quotient.mk (u + v) = Submodule.Quotient.mk u + Submodule.Quotient.mk v from rfl,
          map_add, map_add, hu, hv]

private lemma matrix_hh0 {k A : Type} [Field k] [Ring A] [Algebra k A] (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (algHH0 k (Matrix (Fin n) (Fin n) A) ≃ₗ[k] algHH0 k A) := by
  let i0 : Fin n := ⟨0, hn⟩
  let commA : Submodule k A := Submodule.span k {x : A | ∃ a b : A, x = a * b - b * a}
  let commM : Submodule k (Matrix (Fin n) (Fin n) A) :=
    Submodule.span k {x | ∃ M N : Matrix (Fin n) (Fin n) A, x = M * N - N * M}
  let qA : A →ₗ[k] algHH0 k A := commA.mkQ
  let trQ : Matrix (Fin n) (Fin n) A →ₗ[k] algHH0 k A :=
    qA.comp (Matrix.traceLinearMap (Fin n) k A)
  have htr_kill : commM ≤ LinearMap.ker trQ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, N, rfl⟩
    change qA (Matrix.trace (M * N - N * M)) = 0
    have htr : Matrix.trace (M * N - N * M) =
        ∑ i : Fin n, ∑ j : Fin n, (M i j * N j i - N j i * M i j) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply,
        Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
    rw [htr, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨M i j, N j i, rfl⟩
  let toFun : algHH0 k (Matrix (Fin n) (Fin n) A) →ₗ[k] algHH0 k A := commM.liftQ trQ htr_kill
  let embed : A →ₗ[k] Matrix (Fin n) (Fin n) A :=
    { toFun := fun a => Matrix.single i0 i0 a
      map_add' := fun a b => Matrix.single_add i0 i0 a b
      map_smul' := fun c a => by ext r s; by_cases h : r = i0 ∧ s = i0 <;> simp [Matrix.single_apply, h] }
  have hemb_kill : commA ≤ LinearMap.ker (commM.mkQ.comp embed) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    change commM.mkQ (embed (a * b - b * a)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.subset_span ⟨Matrix.single i0 i0 a, Matrix.single i0 i0 b, ?_⟩
    ext r s; rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same]
    by_cases h : i0 = r ∧ i0 = s
    · rcases h with ⟨rfl, rfl⟩; simp [embed, Matrix.single_apply]
    · simp [embed, Matrix.single_apply, h]
  let invFun : algHH0 k A →ₗ[k] algHH0 k (Matrix (Fin n) (Fin n) A) :=
    commA.liftQ (commM.mkQ.comp embed) hemb_kill
  have hsingle_eq : ∀ (i j : Fin n) (a : A),
      commM.mkQ (Matrix.single i j a) =
      if i = j then commM.mkQ (Matrix.single i0 i0 a) else 0 := by
    intro i j a
    by_cases h : i = j
    · subst h; rw [if_pos rfl, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨Matrix.single i i0 a, Matrix.single i0 i 1, by
        ext r s
        rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, one_mul]⟩
    · rw [if_neg h, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨Matrix.single i i a, Matrix.single i j 1, by
        ext r s
        simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sub_apply, h, Ne.symm h]⟩
  refine ⟨LinearEquiv.ofLinearMap toFun invFun ?_ ?_⟩
  · apply LinearMap.ext; intro y
    induction y using Submodule.Quotient.induction_on with
    | H a =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, toFun, Submodule.liftQ_apply,
        LinearMap.comp_apply, trQ, qA, embed, LinearMap.coe_mk, AddHom.coe_mk]
      have htr : Matrix.trace (Matrix.single i0 i0 a) = a := by
        simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
      change qA (Matrix.trace (Matrix.single i0 i0 a)) = qA a
      rw [htr]
  · apply LinearMap.ext; intro y
    induction y using Submodule.Quotient.induction_on with
    | H M =>
      have hM : M = ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (M i j) := by
        ext r s
        rw [Matrix.sum_apply, Finset.sum_eq_single r]
        · rw [Matrix.sum_apply, Finset.sum_eq_single s]
          · simp [Matrix.single_apply]
          · intro j _ hj; simp [Matrix.single_apply, hj]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro i _ hi
          rw [Matrix.sum_apply]
          exact Finset.sum_eq_zero fun j _ => by simp [Matrix.single_apply, hi]
        · intro h; exact absurd (Finset.mem_univ r) h
      change invFun (toFun (commM.mkQ M)) = commM.mkQ M
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
      change invFun (commA.mkQ (Matrix.trace M)) = commM.mkQ M
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply]
      conv_rhs => rw [hM]
      change (commM.mkQ.comp embed) (∑ i : Fin n, M i i) =
        commM.mkQ (∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (M i j))
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_eq_single i]
      · rw [hsingle_eq, if_pos rfl]; rfl
      · intro j _ hj; rw [hsingle_eq, if_neg hj.symm]
      · intro h; exact absurd (Finset.mem_univ i) h

private lemma poset_hom_sub {k P : Type} [Field k] [PartialOrder P] [DecidableEq P] :
    Nonempty (HH0 (posetCat k P) ≃ₗ[k] (P →₀ k)) ∧ Subsingleton (HH1 (posetCat k P)) := by
  let C := posetCat k P
  let homDiagEq (p : P) : C.Hom p p ≃ₗ[k] k :=
    { toFun := fun x => x ⟨le_refl p⟩
      invFun := fun c _ => c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => funext fun _ => rfl
      right_inv := fun _ => rfl }
  have hd1_zero : hmD1 C = 0 := by
    apply DirectSum.linearMap_ext; intro ⟨i, j⟩
    apply TensorProduct.ext'; intro f g
    by_cases hij : i ≤ j
    · by_cases hji : j ≤ i
      · have heq : i = j := le_antisymm hij hji
        subst heq
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply]
        change DirectSum.toModule k (P × P) (HM0 C) _
          (DirectSum.lof k (P × P) (fun q => C.Hom q.2 q.1 ⊗[k] C.Hom q.1 q.2) (i, i) (f ⊗ₜ[k] g)) = 0
        rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
        change DirectSum.lof k P (fun q => C.Hom q q) i (C.comp f g) -
            DirectSum.lof k P (fun q => C.Hom q q) i (C.comp g f) = 0
        have hcomm : C.comp f g = C.comp g f := by
          funext h; dsimp [C, posetCat]; simp only [le_refl, dite_true]; exact mul_comm _ _
        rw [hcomm, sub_self]
      · have hf0 : f = 0 := funext fun h => absurd h.down hji
        rw [hf0, TensorProduct.zero_tmul, map_zero]; rfl
    · have hg0 : g = 0 := funext fun h => absurd h.down hij
      rw [hg0, TensorProduct.tmul_zero, map_zero]; rfl
  have hHH0 : Nonempty (HH0 C ≃ₗ[k] (P →₀ k)) := by
    let e0 : HM0 C ≃ₗ[k] (P →₀ k) :=
      { toFun := DirectSum.toModule k P (P →₀ k) fun p => (Finsupp.lsingle p).comp (homDiagEq p).toLinearMap
        invFun := Finsupp.lsum k fun p => (DirectSum.lof k P (fun q => C.Hom q q) p).comp (homDiagEq p).symm.toLinearMap
        map_add' := fun x y => map_add _ x y
        map_smul' := fun c x => map_smul _ c x
        left_inv := fun x => by
          induction x using DirectSum.induction_on with
          | zero => simp
          | of p v =>
            change Finsupp.lsum k (fun p => (DirectSum.lof k P (fun q => C.Hom q q) p).comp (homDiagEq p).symm.toLinearMap)
              (DirectSum.toModule k P (P →₀ k) (fun p => (Finsupp.lsingle p).comp (homDiagEq p).toLinearMap)
                (DirectSum.lof k P (fun q => C.Hom q q) p v)) =
              DirectSum.lof k P (fun q => C.Hom q q) p v
            rw [DirectSum.toModule_lof]; simp
          | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv]
        right_inv := fun y => by
          induction y using Finsupp.induction_linear with
          | zero => simp
          | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv]
          | single p c => simp }
    have hrng : LinearMap.range (hmD1 C) = ⊥ := by rw [hd1_zero]; exact LinearMap.range_zero
    exact ⟨(Submodule.quotEquivOfEqBot _ hrng).trans e0⟩
  have hHH1 : Subsingleton (HH1 C) := by
    have hsurj : Function.Surjective (hmD2 C) := by
      intro x
      induction x using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | of pq t =>
        rcases pq with ⟨i, j⟩
        by_cases hij : i ≤ j
        · by_cases hji : j ≤ i
          · have heq : i = j := le_antisymm hij hji
            subst heq
            induction t using TensorProduct.induction_on with
            | zero => exact ⟨0, by simp⟩
            | add u v hu hv =>
              rcases hu with ⟨a, ha⟩; rcases hv with ⟨b, hb⟩
              refine ⟨a + b, ?_⟩
              rw [map_add, ha, hb, ← map_add]
            | tmul f g =>
              refine ⟨DirectSum.lof k (P × P × P)
                (fun p => C.Hom p.2.2 p.1 ⊗[k] C.Hom p.2.1 p.2.2 ⊗[k] C.Hom p.1 p.2.1)
                (i, i, i) ((f ⊗ₜ[k] g) ⊗ₜ[k] C.id i), ?_⟩
              rw [hmD2, DirectSum.toModule_lof, TensorProduct.lift.tmul]
              change DirectSum.lof k (P × P) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) (i, i)
                  (C.comp f g ⊗ₜ[k] C.id i) -
                DirectSum.lof k (P × P) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) (i, i)
                  (f ⊗ₜ[k] C.comp g (C.id i)) +
                DirectSum.lof k (P × P) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) (i, i)
                  (C.comp (C.id i) f ⊗ₜ[k] g) =
                DirectSum.lof k (P × P) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) (i, i) (f ⊗ₜ[k] g)
              have hcomm : C.comp f g ⊗ₜ[k] C.id i = C.comp g f ⊗ₜ[k] C.id i := by
                congr 1; funext _; simp [C, posetCat, mul_comm]
              rw [C.comp_id, C.id_comp, show C.comp f g ⊗ₜ[k] C.id i =
                (C.comp f g) ⊗ₜ[k] C.id i from rfl]
              let fc : k := f ⟨le_refl i⟩
              let gc : k := g ⟨le_refl i⟩
              have hfg : C.comp f g = (fc * gc) • C.id i := by
                funext h; dsimp [C, posetCat]; simp only [le_refl, dite_true]
                change f ⟨le_refl i⟩ * g ⟨le_refl i⟩ = (fc * gc) * 1; rw [mul_one]
              have hf' : f = fc • C.id i := by
                funext h; exact (mul_one (f h)).symm
              have hg' : g = gc • C.id i := by
                funext h; exact (mul_one (g h)).symm
              rw [hfg, hf', hg']
              have htm1 : (fc • C.id i) ⊗ₜ[k] (gc • C.id i) = (fc * gc) • (C.id i ⊗ₜ[k] C.id i) :=
                TensorProduct.smul_tmul_smul fc gc (C.id i) (C.id i)
              have htm2 : ((fc * gc) • C.id i) ⊗ₜ[k] C.id i = (fc * gc) • (C.id i ⊗ₜ[k] C.id i) := rfl
              rw [htm1, htm2]; abel
          · have hf0 : t = 0 := by
              induction t using TensorProduct.induction_on with
              | zero => rfl
              | add u v hu hv => rw [hu, hv, add_zero]
              | tmul f g =>
                have : f = 0 := funext fun h => absurd h.down hji
                rw [this, TensorProduct.zero_tmul]
            exact ⟨0, by rw [hf0, map_zero, map_zero]⟩
        · have ht0 : t = 0 := by
            induction t using TensorProduct.induction_on with
            | zero => rfl
            | add u v hu hv => rw [hu, hv, add_zero]
            | tmul f g =>
              have : g = 0 := funext fun h => absurd h.down hij
              rw [this, TensorProduct.tmul_zero]
          exact ⟨0, by rw [ht0, map_zero, map_zero]⟩
      | add u v hu hv =>
        rcases hu with ⟨a, ha⟩; rcases hv with ⟨b, hb⟩
        exact ⟨a + b, by rw [map_add, ha, hb]⟩
    have htop : Submodule.comap (LinearMap.ker (hmD1 C)).subtype (LinearMap.range (hmD2 C)) = ⊤ := by
      rw [LinearMap.range_eq_top.mpr hsurj, Submodule.comap_top]
    constructor; intro x y
    induction x using Submodule.Quotient.induction_on with
    | H a => induction y using Submodule.Quotient.induction_on with
      | H b =>
        rw [Submodule.Quotient.eq, htop]; trivial
  exact ⟨hHH0, hHH1⟩

set_option maxHeartbeats 600000 in
private lemma nontrivial_examples {k : Type} [Field k] :
    Nonempty (HH0 (singleObjCat k (DualNumber k)) ≃ₗ[k] DualNumber k) ∧
    Nontrivial (HH1 (singleObjCat k (DualNumber k))) ∧
    Nonempty (HH0 (c2Cat k) ≃ₗ[k] (Fin 2 → k)) ∧
    Nontrivial (HH1 (c2Cat k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let C := singleObjCat k (DualNumber k)
    have hd1 : hmD1 C = 0 := by
      apply DirectSum.linearMap_ext; intro ⟨⟨⟩, ⟨⟩⟩
      apply TensorProduct.ext'; intro f g
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply]
      change DirectSum.toModule k (Unit × Unit) (HM0 C) _
        (DirectSum.lof k (Unit × Unit) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) ((), ()) (f ⊗ₜ[k] g)) = 0
      rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
      change DirectSum.lof k Unit (fun i => C.Hom i i) () (C.comp f g) -
          DirectSum.lof k Unit (fun i => C.Hom i i) () (C.comp g f) = 0
      have hcomm : C.comp f g = C.comp g f := by
        let f' : DualNumber k := f; let g' : DualNumber k := g
        exact mul_comm f' g'
      rw [hcomm, sub_self]
    have hrng : LinearMap.range (hmD1 C) = ⊥ := by rw [hd1]; exact LinearMap.range_zero
    let homDualEq (i j : Unit) : C.Hom i j ≃ₗ[k] DualNumber k :=
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let toD : HM0 C →ₗ[k] DualNumber k :=
      DirectSum.toModule k Unit (DualNumber k) fun i => (homDualEq i i).toLinearMap
    let fromD : DualNumber k →ₗ[k] HM0 C :=
      (DirectSum.lof k Unit (fun i => C.Hom i i) ()).comp (homDualEq () ()).symm.toLinearMap
    let e0 : HM0 C ≃ₗ[k] DualNumber k :=
      { toFun := toD
        invFun := fromD
        map_add' := fun x y => map_add toD x y
        map_smul' := fun c x => map_smul toD c x
        left_inv := fun x => by
          induction x using DirectSum.induction_on with
          | zero => rw [map_zero, map_zero]
          | of u a =>
            cases u
            change fromD (toD (DirectSum.lof k Unit (fun i => C.Hom i i) () a)) =
              DirectSum.lof k Unit (fun i => C.Hom i i) () a
            dsimp only [toD, fromD]; rw [DirectSum.toModule_lof]; rfl
          | add u v hu hv =>
            change fromD (toD (u + v)) = u + v
            rw [map_add, map_add]; exact congrArg₂ (· + ·) hu hv
        right_inv := fun a => by dsimp only [toD, fromD]; exact DirectSum.toModule_lof _ _ _ }
    exact ⟨(Submodule.quotEquivOfEqBot _ hrng).trans e0⟩
  · let C := singleObjCat k (DualNumber k)
    let homDualEq (i j : Unit) : C.Hom i j ≃ₗ[k] DualNumber k :=
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let ε : DualNumber k := DualNumber.eps
    let z : HM1 C := DirectSum.lof k (Unit × Unit) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) ((), ())
      ((homDualEq () ()).symm (1 : DualNumber k) ⊗ₜ[k] (homDualEq () ()).symm ε)
    have hz_ker : z ∈ LinearMap.ker (hmD1 C) := by
      change DirectSum.toModule k (Unit × Unit) (HM0 C) _ z = 0
      dsimp only [z]; rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
      change DirectSum.lof k Unit (fun i => C.Hom i i) () ((1 : DualNumber k) * ε) -
          DirectSum.lof k Unit (fun i => C.Hom i i) () (ε * (1 : DualNumber k)) = 0
      simp [mul_comm]
    let ψ : HM1 C →ₗ[k] k :=
      DirectSum.toModule k (Unit × Unit) k fun p =>
        TensorProduct.lift
          { toFun := fun a =>
              { toFun := fun b => (homDualEq p.2 p.1 a).fst * (homDualEq p.1 p.2 b).snd
                map_add' := fun b₁ b₂ => by
                  rw [map_add, TrivSqZeroExt.snd_add, mul_add]
                map_smul' := fun c b => by
                  rw [map_smul, TrivSqZeroExt.snd_smul, smul_eq_mul]; simp only [RingHom.id_apply]; ring }
            map_add' := fun a₁ a₂ => by
              ext b; change (homDualEq p.2 p.1 (a₁ + a₂)).fst * _ = _
              rw [map_add, TrivSqZeroExt.fst_add, add_mul]; rfl
            map_smul' := fun c a => by
              ext b; change (homDualEq p.2 p.1 (c • a)).fst * _ = c * ((homDualEq p.2 p.1 a).fst * _)
              rw [map_smul, TrivSqZeroExt.fst_smul, smul_eq_mul]; ring }
    have hψ_lof : ∀ (x : C.Hom ((), ()).2 ((), ()).1) (y : C.Hom ((), ()).1 ((), ()).2),
        ψ (DirectSum.lof k (Unit × Unit) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) ((), ()) (x ⊗ₜ[k] y)) =
          (homDualEq () () x).fst * (homDualEq () () y).snd := fun x y => by
      dsimp only [ψ]; rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]; rfl
    have hψ_d2 : ∀ w : HM2 C, ψ (hmD2 C w) = 0 := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | of p t =>
        rcases p with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv, add_zero]
        | tmul fg h =>
          induction fg using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢; rw [hu, hv, add_zero]
          | tmul f g =>
            change ψ (DirectSum.toModule k (Unit × Unit × Unit) (HM1 C) _
              (DirectSum.lof k (Unit × Unit × Unit)
                (fun q => C.Hom q.2.2 q.1 ⊗[k] C.Hom q.2.1 q.2.2 ⊗[k] C.Hom q.1 q.2.1)
                ((), (), ()) ((f ⊗ₜ[k] g) ⊗ₜ[k] h))) = 0
            rw [DirectSum.toModule_lof, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
            change ψ (DirectSum.lof k _ _ _ _ - DirectSum.lof k _ _ _ _ + DirectSum.lof k _ _ _ _) = 0
            rw [map_add, map_sub, hψ_lof, hψ_lof, hψ_lof]
            let f' : DualNumber k := homDualEq () () f
            let g' : DualNumber k := homDualEq () () g
            let h' : DualNumber k := homDualEq () () h
            change (f' * g').fst * h'.snd - f'.fst * (g' * h').snd + (h' * f').fst * g'.snd = 0
            simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
              MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
            ring
      | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv, add_zero]
    have hz_nmem : z ∉ LinearMap.range (hmD2 C) := by
      rintro ⟨w, hw⟩
      have h0 := hψ_d2 w; rw [hw] at h0
      have h1 : ψ z = 1 := by
        dsimp only [z]; rw [hψ_lof]
        change (1 : DualNumber k).fst * (DualNumber.eps : DualNumber k).snd = 1
        rw [show (1 : DualNumber k).fst = 1 from rfl,
          show (DualNumber.eps : DualNumber k).snd = 1 from rfl, mul_one]
      rw [h1] at h0; exact one_ne_zero h0
    refine ⟨⟨Submodule.Quotient.mk (p := _) ⟨z, hz_ker⟩, (0 : HH1 C), ?_⟩⟩
    intro heq
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at heq
    exact hz_nmem heq
  · let C := c2Cat k
    let homK (i j : Fin 2) : C.Hom i j ≃ₗ[k] k :=
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hd1 : hmD1 C = 0 := by
      apply DirectSum.linearMap_ext; intro ⟨i, j⟩
      apply TensorProduct.ext'; intro f g
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply]
      change DirectSum.toModule k (Fin 2 × Fin 2) (HM0 C) _
        (DirectSum.lof k (Fin 2 × Fin 2) (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) (i, j) (f ⊗ₜ[k] g)) = 0
      rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
      change DirectSum.lof k (Fin 2) (fun q => C.Hom q q) i (C.comp f g) -
          DirectSum.lof k (Fin 2) (fun q => C.Hom q q) j (C.comp g f) = 0
      fin_cases i <;> fin_cases j
      · have : C.comp f g = C.comp g f := mul_comm (homK 0 0 f) (homK 0 0 g)
        rw [this, sub_self]
      · rw [show C.comp f g = 0 from rfl, show C.comp g f = 0 from rfl, map_zero, map_zero, sub_self]
      · rw [show C.comp f g = 0 from rfl, show C.comp g f = 0 from rfl, map_zero, map_zero, sub_self]
      · have : C.comp f g = C.comp g f := mul_comm (homK 1 1 f) (homK 1 1 g)
        rw [this, sub_self]
    have hrng : LinearMap.range (hmD1 C) = ⊥ := by rw [hd1]; exact LinearMap.range_zero
    let toF : HM0 C →ₗ[k] (Fin 2 → k) :=
      DirectSum.toModule k (Fin 2) (Fin 2 → k) fun i => (LinearMap.single k (fun _ => k) i).comp (homK i i).toLinearMap
    let fromF : (Fin 2 → k) →ₗ[k] HM0 C :=
      { toFun := fun v => DirectSum.lof k (Fin 2) (fun q => C.Hom q q) 0 ((homK 0 0).symm (v 0)) +
                          DirectSum.lof k (Fin 2) (fun q => C.Hom q q) 1 ((homK 1 1).symm (v 1))
        map_add' := fun u v => by simp only [Pi.add_apply, map_add]; abel
        map_smul' := fun c v => by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add] }
    let e0 : HM0 C ≃ₗ[k] (Fin 2 → k) :=
      { toFun := toF
        invFun := fromF
        map_add' := fun x y => map_add toF x y
        map_smul' := fun c x => map_smul toF c x
        left_inv := fun x => by
          induction x using DirectSum.induction_on with
          | zero => rw [map_zero, map_zero]
          | of i a =>
            change fromF (toF (DirectSum.lof k (Fin 2) (fun j => C.Hom j j) i a)) =
              DirectSum.lof k (Fin 2) (fun j => C.Hom j j) i a
            dsimp only [toF]; rw [DirectSum.toModule_lof]
            fin_cases i
            · change fromF (LinearMap.single k (fun _ => k) 0 (homK 0 0 a)) =
                DirectSum.lof k (Fin 2) (fun j => C.Hom j j) 0 a
              dsimp only [fromF, LinearMap.coe_mk, AddHom.coe_mk]
              rw [LinearMap.single_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, map_zero, add_zero]
              rfl
            · change fromF (LinearMap.single k (fun _ => k) 1 (homK 1 1 a)) =
                DirectSum.lof k (Fin 2) (fun j => C.Hom j j) 1 a
              dsimp only [fromF, LinearMap.coe_mk, AddHom.coe_mk]
              rw [LinearMap.single_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, map_zero, zero_add]
              rfl
          | add u v hu hv =>
            change fromF (toF (u + v)) = u + v
            rw [map_add, map_add]; exact congrArg₂ (· + ·) hu hv
        right_inv := fun v => by
          funext i
          dsimp only [toF, fromF, LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_add, DirectSum.toModule_lof, DirectSum.toModule_lof]
          fin_cases i <;> simp }
    exact ⟨(Submodule.quotEquivOfEqBot _ hrng).trans e0⟩
  · let C := c2Cat k
    let homK (i j : Fin 2) : C.Hom i j ≃ₗ[k] k :=
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let z : HM1 C := DirectSum.lof k (Fin 2 × Fin 2)
      (fun p => C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2) (0, 1)
      ((homK 1 0).symm 1 ⊗ₜ[k] (homK 0 1).symm 1)
    have hz_ker : z ∈ LinearMap.ker (hmD1 C) := by
      change DirectSum.toModule k (Fin 2 × Fin 2) (HM0 C) _ z = 0
      dsimp only [z]; rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
      change DirectSum.lof k (Fin 2) (fun i => C.Hom i i) 0 (C.comp ((homK 1 0).symm 1) ((homK 0 1).symm 1)) -
          DirectSum.lof k (Fin 2) (fun i => C.Hom i i) 1 (C.comp ((homK 0 1).symm 1) ((homK 1 0).symm 1)) = 0
      rw [show C.comp ((homK 1 0).symm 1) ((homK 0 1).symm 1) = 0 from rfl,
        show C.comp ((homK 0 1).symm 1) ((homK 1 0).symm 1) = 0 from rfl, map_zero, map_zero, sub_self]
    let ψ : HM1 C →ₗ[k] k :=
      DirectSum.toModule k (Fin 2 × Fin 2) k fun p =>
        let sgn : k := if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
        TensorProduct.lift
          { toFun := fun a =>
              { toFun := fun b => sgn * (homK p.2 p.1 a * homK p.1 p.2 b)
                map_add' := fun b₁ b₂ => by rw [map_add]; ring
                map_smul' := fun c b => by rw [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
            map_add' := fun a₁ a₂ => by
              apply LinearMap.ext; intro b
              change sgn * (homK p.2 p.1 (a₁ + a₂) * homK p.1 p.2 b) =
                sgn * (homK p.2 p.1 a₁ * homK p.1 p.2 b) + sgn * (homK p.2 p.1 a₂ * homK p.1 p.2 b)
              rw [map_add]; ring
            map_smul' := fun c a => by
              apply LinearMap.ext; intro b
              change sgn * (homK p.2 p.1 (c • a) * homK p.1 p.2 b) =
                c * (sgn * (homK p.2 p.1 a * homK p.1 p.2 b))
              rw [map_smul, smul_eq_mul]; ring }
    have hψ_lof : ∀ (p : Fin 2 × Fin 2) (x : C.Hom p.2 p.1) (y : C.Hom p.1 p.2),
        ψ (DirectSum.lof k (Fin 2 × Fin 2) (fun q => C.Hom q.2 q.1 ⊗[k] C.Hom q.1 q.2) p (x ⊗ₜ[k] y)) =
          (if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0) * (homK p.2 p.1 x * homK p.1 p.2 y) :=
      fun p x y => by dsimp only [ψ]; rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]; rfl
    have hψ_d2 : ∀ w : HM2 C, ψ (hmD2 C w) = 0 := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | of p t =>
        rcases p with ⟨i, j, l⟩
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv, add_zero]
        | tmul fg h =>
          induction fg using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢; rw [hu, hv, add_zero]
          | tmul f g =>
            change ψ (DirectSum.toModule k (Fin 2 × Fin 2 × Fin 2) (HM1 C) _
              (DirectSum.lof k (Fin 2 × Fin 2 × Fin 2)
                (fun q => C.Hom q.2.2 q.1 ⊗[k] C.Hom q.2.1 q.2.2 ⊗[k] C.Hom q.1 q.2.1)
                (i, j, l) ((f ⊗ₜ[k] g) ⊗ₜ[k] h))) = 0
            rw [DirectSum.toModule_lof, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
            change ψ (DirectSum.lof k _ _ _ _ - DirectSum.lof k _ _ _ _ + DirectSum.lof k _ _ _ _) = 0
            rw [map_add, map_sub, hψ_lof, hψ_lof, hψ_lof]
            let f' : k := homK l i f
            let g' : k := homK j l g
            let h' : k := homK i j h
            change (if (i, j) = (0, 1) then (1 : k) else if (i, j) = (1, 0) then -1 else 0) *
                ((if j = l ∨ l = i then f' * g' else 0) * h') -
              (if (i, l) = (0, 1) then (1 : k) else if (i, l) = (1, 0) then -1 else 0) *
                (f' * (if i = j ∨ j = l then g' * h' else 0)) +
              (if (j, l) = (0, 1) then (1 : k) else if (j, l) = (1, 0) then -1 else 0) *
                ((if l = i ∨ i = j then h' * f' else 0) * g') = 0
            fin_cases i <;> fin_cases j <;> fin_cases l <;>
              (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, Prod.mk.injEq,
                and_self, and_false, false_and, or_self, or_true, true_or,
                ite_true, ite_false, mul_zero, zero_mul, add_zero,
                sub_zero, zero_sub, one_mul, neg_one_mul]; try ring)
      | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv, add_zero]
    have hz_nmem : z ∉ LinearMap.range (hmD2 C) := by
      rintro ⟨w, hw⟩
      have h0 := hψ_d2 w; rw [hw] at h0
      have h1 : ψ z = 1 := by
        dsimp only [z]; rw [hψ_lof]; simp [homK]
      rw [h1] at h0; exact one_ne_zero h0
    refine ⟨⟨Submodule.Quotient.mk (p := _) ⟨z, hz_ker⟩, (0 : HH1 C), ?_⟩⟩
    intro heq
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at heq
    exact hz_nmem heq

end OMAMo308913Proof

theorem OMA.solution : type_of% @OMA.S_mo_308913.main :=
  ⟨fun _ _ _ _ C => OMAMo308913Proof.hm_d1_d2 C,
   fun _ _ _ _ _ n hn => ⟨OMAMo308913Proof.indisc_hh0 n hn, OMAMo308913Proof.matrix_hh0 n hn⟩,
   fun _ _ _ _ _ => OMAMo308913Proof.poset_hom_sub,
   fun _ _ => OMAMo308913Proof.nontrivial_examples⟩
