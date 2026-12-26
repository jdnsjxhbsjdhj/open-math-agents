import OMAStatements.S_mo_363288
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

open OMA.S_mo_363288

/- Section 1: Shuffle coproduct on TensorAlgebra Z M and primitivity of gammaLie Z M -/

private noncomputable def tComul (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    TensorAlgebra R M →ₐ[R] TensorProduct R (TensorAlgebra R M) (TensorAlgebra R M) :=
  TensorAlgebra.lift R
    (((TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M)).flip 1).comp
      (TensorAlgebra.ι R) +
    (TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M) 1).comp
      (TensorAlgebra.ι R))

private noncomputable def tPrim (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    Submodule R (TensorAlgebra R M) :=
  LinearMap.ker
    ((tComul R M).toLinearMap -
      (TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M)).flip 1 -
      TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M) 1)

private theorem mem_tPrim_iff {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (w : TensorAlgebra R M) :
    w ∈ tPrim R M ↔ tComul R M w = w ⊗ₜ[R] 1 + 1 ⊗ₜ[R] w := by
  simp only [tPrim, LinearMap.mem_ker, LinearMap.sub_apply, sub_sub, sub_eq_zero]
  rfl

private theorem iota_mem_tPrim {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (x : M) :
    TensorAlgebra.ι R x ∈ tPrim R M := by
  rw [mem_tPrim_iff]
  simp [tComul, TensorAlgebra.lift_ι_apply]

private theorem bracket_mem_tPrim {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {u v : TensorAlgebra R M} (hu : u ∈ tPrim R M) (hv : v ∈ tPrim R M) :
    u * v - v * u ∈ tPrim R M := by
  rw [mem_tPrim_iff] at hu hv ⊢
  rw [map_sub, map_mul, map_mul, hu, hv]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private theorem freeLie_le_tPrim (R : Type) [CommRing R] (n : ℕ) :
    freeLieSubmodule R n ≤ tPrim R (Fin n → R) :=
  sInf_le ⟨fun _ => iota_mem_tPrim _, fun _ hu _ hv => bracket_mem_tPrim hu hv⟩

private theorem permToTensor_mem_tPrim {R : Type} [CommRing R] {n : ℕ} (p : lieOperad R n) :
    permToTensor R n p.1 ∈ tPrim R (Fin n → R) :=
  freeLie_le_tPrim R n p.2

private theorem tComul_list_prod_iota {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] :
    ∀ (m : ℕ) (x : Fin m → M),
      tComul R M (List.ofFn (fun i : Fin m => TensorAlgebra.ι R (x i))).prod =
        ∑ S : Finset (Fin m),
          (((List.finRange m).filter (fun i => i ∈ S)).map
            (fun i => TensorAlgebra.ι R (x i))).prod ⊗ₜ[R]
          (((List.finRange m).filter (fun i => i ∉ S)).map
            (fun i => TensorAlgebra.ι R (x i))).prod
  | 0, _ => by
      rw [List.ofFn_zero, List.prod_nil, map_one, Finset.univ_unique,
        show (default : Finset (Fin 0)) = ∅ from Subsingleton.elim _ _, Finset.sum_singleton]
      rfl
  | m + 1, x => by
      rw [List.ofFn_succ, List.prod_cons, map_mul,
        tComul_list_prod_iota (R := R) m (fun j => x j.succ)]
      have h0 : tComul R M (TensorAlgebra.ι R (x 0)) =
          TensorAlgebra.ι R (x 0) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] TensorAlgebra.ι R (x 0) := by
        simp [tComul, TensorAlgebra.lift_ι_apply]
      rw [h0, Finset.mul_sum, Finset.sum_congr rfl (fun _ _ => add_mul _ _ _),
        Finset.sum_add_distrib]
      let eIn : Finset (Fin m) ↪ Finset (Fin (m + 1)) :=
        ⟨fun S => insert 0 (S.map (Fin.succEmb m)), fun S₁ S₂ h => by
          ext j
          simpa [Fin.succ_ne_zero] using Finset.ext_iff.mp h j.succ⟩
      let eOut : Finset (Fin m) ↪ Finset (Fin (m + 1)) :=
        ⟨fun S => S.map (Fin.succEmb m), fun S₁ S₂ h => by
          ext j
          simpa using Finset.ext_iff.mp h j.succ⟩
      have hpartIn : ∀ T : Finset (Fin (m + 1)),
          (0 : Fin (m + 1)) ∈ T ↔ T ∈ Finset.univ.map eIn := by
        intro T
        constructor
        · intro hT
          refine Finset.mem_map.mpr ⟨T.preimage Fin.succ (Fin.succ_injective m).injOn,
            Finset.mem_univ _, ?_⟩
          ext k
          cases k using Fin.cases with
          | zero => exact iff_of_true (Finset.mem_insert_self _ _) hT
          | succ j =>
              change j.succ ∈ insert 0 (Finset.map (Fin.succEmb m) _) ↔ j.succ ∈ T
              simp [Fin.succ_ne_zero]
        · intro hk; rcases Finset.mem_map.mp hk with ⟨S, _, rfl⟩; exact Finset.mem_insert_self _ _
      have hpartOut : ∀ T : Finset (Fin (m + 1)),
          (0 : Fin (m + 1)) ∉ T ↔ T ∈ Finset.univ.map eOut := by
        intro T
        constructor
        · intro hT
          refine Finset.mem_map.mpr ⟨T.preimage Fin.succ (Fin.succ_injective m).injOn,
            Finset.mem_univ _, ?_⟩
          ext k
          cases k using Fin.cases with
          | zero =>
              change (0 : Fin (m + 1)) ∈ Finset.map (Fin.succEmb m) _ ↔ 0 ∈ T
              exact iff_of_false (by simp) hT
          | succ j =>
              change j.succ ∈ Finset.map (Fin.succEmb m) _ ↔ j.succ ∈ T
              simp
        · intro hk; rcases Finset.mem_map.mp hk with ⟨S, _, rfl⟩
          change (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m); simp
      have hL : ∑ S : Finset (Fin m),
          (TensorAlgebra.ι R (x 0) ⊗ₜ[R] (1 : TensorAlgebra R M)) *
            (((List.finRange m).filter (fun i => i ∈ S)).map
              (fun i => TensorAlgebra.ι R (x i.succ))).prod ⊗ₜ[R]
            (((List.finRange m).filter (fun i => i ∉ S)).map
              (fun i => TensorAlgebra.ι R (x i.succ))).prod =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ T),
            (((List.finRange (m + 1)).filter (fun i => i ∈ T)).map
              (fun i => TensorAlgebra.ι R (x i))).prod ⊗ₜ[R]
            (((List.finRange (m + 1)).filter (fun i => i ∉ T)).map
              (fun i => TensorAlgebra.ι R (x i))).prod := by
        have hfeq : Finset.univ.filter (fun T : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ T) =
            Finset.univ.map eIn := by
          ext T; simp [hpartIn]
        rw [hfeq, Finset.sum_map]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        have h1 : ((List.finRange (m + 1)).filter (fun i => i ∈ eIn S)) =
            0 :: ((List.finRange m).filter (fun i => i ∈ S)).map Fin.succ := by
          rw [List.finRange_succ, List.filter_cons, if_pos (decide_eq_true
              (show (0 : Fin (m + 1)) ∈ eIn S from Finset.mem_insert_self 0 _)),
            List.filter_map]
          exact congrArg (0 :: List.map Fin.succ ·)
            (List.filter_congr (fun j _ => by
              exact decide_eq_decide.mpr (by
                change j.succ ∈ insert 0 (S.map (Fin.succEmb m)) ↔ j ∈ S
                simp [Fin.succ_ne_zero])))
        have h2 : ((List.finRange (m + 1)).filter (fun i => i ∉ eIn S)) =
            ((List.finRange m).filter (fun i => i ∉ S)).map Fin.succ := by
          rw [List.finRange_succ, List.filter_cons_of_neg (by
            rw [decide_eq_false (show ¬ (0 : Fin (m + 1)) ∉ eIn S from
              not_not.mpr (Finset.mem_insert_self 0 _))]
            exact Bool.false_ne_true), List.filter_map]
          exact congrArg (List.map Fin.succ)
            (List.filter_congr (fun j _ => by
              exact decide_eq_decide.mpr (not_congr (by
                change j.succ ∈ insert 0 (S.map (Fin.succEmb m)) ↔ j ∈ S
                simp [Fin.succ_ne_zero]))))
        rw [h1, h2, List.map_cons, List.prod_cons, List.map_map, List.map_map,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl
      have hR : ∑ S : Finset (Fin m),
          ((1 : TensorAlgebra R M) ⊗ₜ[R] TensorAlgebra.ι R (x 0)) *
            (((List.finRange m).filter (fun i => i ∈ S)).map
              (fun i => TensorAlgebra.ι R (x i.succ))).prod ⊗ₜ[R]
            (((List.finRange m).filter (fun i => i ∉ S)).map
              (fun i => TensorAlgebra.ι R (x i.succ))).prod =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ T),
            (((List.finRange (m + 1)).filter (fun i => i ∈ T)).map
              (fun i => TensorAlgebra.ι R (x i))).prod ⊗ₜ[R]
            (((List.finRange (m + 1)).filter (fun i => i ∉ T)).map
              (fun i => TensorAlgebra.ι R (x i))).prod := by
        have hfeq : Finset.univ.filter (fun T : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ T) =
            Finset.univ.map eOut := by
          ext T; simp [hpartOut]
        rw [hfeq, Finset.sum_map]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        have h1 : ((List.finRange (m + 1)).filter (fun i => i ∈ eOut S)) =
            ((List.finRange m).filter (fun i => i ∈ S)).map Fin.succ := by
          rw [List.finRange_succ, List.filter_cons_of_neg (by
            rw [decide_eq_false (show (0 : Fin (m + 1)) ∉ eOut S by
              change (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m); simp)]
            exact Bool.false_ne_true), List.filter_map]
          exact congrArg (List.map Fin.succ)
            (List.filter_congr (fun j _ => by
              exact decide_eq_decide.mpr (by change j.succ ∈ S.map (Fin.succEmb m) ↔ j ∈ S; simp)))
        have h2 : ((List.finRange (m + 1)).filter (fun i => i ∉ eOut S)) =
            0 :: ((List.finRange m).filter (fun i => i ∉ S)).map Fin.succ := by
          rw [List.finRange_succ, List.filter_cons, if_pos (decide_eq_true
              (show (0 : Fin (m + 1)) ∉ eOut S by
                change (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m); simp)),
            List.filter_map]
          exact congrArg (0 :: List.map Fin.succ ·)
            (List.filter_congr (fun j _ => by
              exact decide_eq_decide.mpr (not_congr (by
                change j.succ ∈ S.map (Fin.succEmb m) ↔ j ∈ S; simp))))
        rw [h1, h2, List.map_cons, List.prod_cons, List.map_map, List.map_map,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl
      rw [hL, hR, Finset.sum_filter_add_sum_filter_not]

private def stepEnd (R : Type) [CommRing R] (d a : ℕ) : Module.End R (Fin (d + 1) → R) where
  toFun v k := if h : a < d ∧ k.1 = a then v ⟨a + 1, Nat.succ_lt_succ h.1⟩ else 0
  map_add' u v := by ext k; dsimp; split_ifs <;> simp
  map_smul' r v := by ext k; dsimp; split_ifs <;> simp

private theorem list_prod_stepEnd_apply (R : Type) [CommRing R] (d : ℕ) :
    ∀ (L : List ℕ) (j : ℕ) (hj : j ≤ d),
      ((L.map (stepEnd R d)).prod (Pi.single ⟨d, Nat.lt_succ_self d⟩ (1 : R)))
        ⟨j, Nat.lt_succ_of_le hj⟩ =
        if L = List.range' j (d - j) then 1 else 0
  | [], j, hj => by
      simp only [List.map_nil, List.prod_nil, Module.End.one_apply, Pi.single_apply, Fin.ext_iff]
      by_cases hjd : j = d
      · subst hjd; simp
      · have hne : d - j ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hj hjd)
        have hln : ([] : List ℕ) ≠ List.range' j (d - j) := by
          intro h; exact hne (by simpa using congrArg List.length h.symm)
        simp [hjd, hln]
  | a :: L, j, hj => by
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, stepEnd,
        LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ha : a < d ∧ j = a
      · rcases ha with ⟨had, rfl⟩
        rw [dif_pos ⟨had, rfl⟩, list_prod_stepEnd_apply R d L (j + 1) had]
        have hsub : d - j = (d - (j + 1)) + 1 := by omega
        rw [hsub, List.range'_succ]
        simp
      · rw [dif_neg ha]
        have hne : a :: L ≠ List.range' j (d - j) := by
          intro h
          by_cases hjd : j < d
          · have hsub : d - j = (d - (j + 1)) + 1 := by omega
            rw [hsub, List.range'_succ] at h
            injection h with h1 _
            exact ha ⟨h1 ▸ hjd, h1.symm⟩
          · have h0 : d - j = 0 := by omega
            rw [h0, List.range'_zero] at h
            exact List.cons_ne_nil _ _ h
        rw [if_neg hne]

private noncomputable def seqDetectAlg (R : Type) [CommRing R] (n offset d : ℕ) :
    TensorAlgebra R (Fin n → R) →ₐ[R] Module.End R (Fin (d + 1) → R) :=
  TensorAlgebra.lift R
    { toFun := fun v => ∑ i : Fin n, v i •
        (if offset ≤ i.1 ∧ i.1 < offset + d then stepEnd R d (i.1 - offset) else 0)
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }

private noncomputable def seqDetect (R : Type) [CommRing R] (n offset d : ℕ) :
    TensorAlgebra R (Fin n → R) →ₗ[R] R where
  toFun u := (seqDetectAlg R n offset d u) (Pi.single ⟨d, Nat.lt_succ_self d⟩ 1)
    ⟨0, Nat.zero_lt_succ d⟩
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private theorem seqDetect_one (R : Type) [CommRing R] (n offset d : ℕ) (hd : 0 < d) :
    seqDetect R n offset d 1 = 0 := by
  change ((seqDetectAlg R n offset d 1) (Pi.single ⟨d, Nat.lt_succ_self d⟩ 1))
    ⟨0, Nat.zero_lt_succ d⟩ = 0
  rw [map_one, Module.End.one_apply]
  exact Pi.single_eq_of_ne (fun h => Nat.ne_of_lt hd (Fin.mk.inj h)) 1

private theorem range'_map_add (offset : ℕ) :
    ∀ d : ℕ, (List.range' 0 d).map (· + offset) = List.range' offset d
  | 0 => rfl
  | k + 1 => by
      rw [List.range'_concat, List.range'_concat, List.map_append, range'_map_add offset k]
      simp [Nat.add_comm]

private theorem range'_map_sub (offset : ℕ) :
    ∀ d : ℕ, (List.range' offset d).map (· - offset) = List.range' 0 d
  | 0 => rfl
  | k + 1 => by
      rw [List.range'_concat, List.range'_concat, List.map_append, range'_map_sub offset k]
      simp

private theorem seqDetect_list_iota (R : Type) [CommRing R] (n offset d : ℕ) (L : List (Fin n)) :
    seqDetect R n offset d
      (L.map (fun i : Fin n => TensorAlgebra.ι R (Pi.single i (1 : R)))).prod =
      if L.map Fin.val = List.range' offset d then 1 else 0 := by
  have hgen : ∀ i : Fin n,
      seqDetectAlg R n offset d (TensorAlgebra.ι R (Pi.single i (1 : R))) =
        if offset ≤ i.1 ∧ i.1 < offset + d then stepEnd R d (i.1 - offset) else 0 := by
    intro i
    simp only [seqDetectAlg, TensorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i (fun j _ hji => by
      rw [Pi.single_eq_of_ne hji, zero_smul])
      (fun hi => (hi (Finset.mem_univ i)).elim)]
    rw [Pi.single_eq_same, one_smul]
  by_cases hall : ∀ i ∈ L, offset ≤ i.1 ∧ i.1 < offset + d
  · have hmap : L.map (fun i : Fin n =>
        seqDetectAlg R n offset d (TensorAlgebra.ι R (Pi.single i (1 : R)))) =
        (L.map (fun i : Fin n => i.1 - offset)).map (stepEnd R d) := by
      rw [List.map_map]
      exact List.map_congr_left (fun i hi => (hgen i).trans (if_pos (hall i hi)))
    have heval : seqDetect R n offset d
        (L.map (fun i : Fin n => TensorAlgebra.ι R (Pi.single i (1 : R)))).prod =
        if L.map (fun i : Fin n => i.1 - offset) = List.range' 0 d then 1 else 0 := by
      change ((seqDetectAlg R n offset d
        (L.map (fun i : Fin n => TensorAlgebra.ι R (Pi.single i (1 : R)))).prod)
        (Pi.single ⟨d, Nat.lt_succ_self d⟩ 1)) ⟨0, Nat.zero_lt_succ d⟩ = _
      rw [map_list_prod, List.map_map]
      change ((L.map (fun i : Fin n =>
          seqDetectAlg R n offset d (TensorAlgebra.ι R (Pi.single i (1 : R))))).prod
        (Pi.single ⟨d, Nat.lt_succ_self d⟩ 1)) ⟨0, Nat.zero_lt_succ d⟩ = _
      rw [hmap]
      exact Nat.sub_zero d ▸
        list_prod_stepEnd_apply R d (L.map (fun i : Fin n => i.1 - offset)) 0 (Nat.zero_le d)
    rw [heval]
    have hiff : L.map (fun i : Fin n => i.1 - offset) = List.range' 0 d ↔
        L.map Fin.val = List.range' offset d := by
      constructor
      · intro h
        have h2 := congrArg (List.map (· + offset)) h
        rw [List.map_map] at h2
        have hL : L.map ((· + offset) ∘ fun i : Fin n => i.1 - offset) = L.map Fin.val :=
          List.map_congr_left (fun i hi => Nat.sub_add_cancel (hall i hi).1)
        exact hL.symm.trans (h2.trans (range'_map_add offset d))
      · intro h
        have h2 := congrArg (List.map (· - offset)) h
        rw [List.map_map] at h2
        exact h2.trans (range'_map_sub offset d)
    by_cases hc : L.map Fin.val = List.range' offset d
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (mt hiff.mp hc), if_neg hc]
  · have hex : ∃ i₀ ∈ L, ¬ (offset ≤ i₀.1 ∧ i₀.1 < offset + d) := by
      by_contra hno
      exact hall (fun i hi => Classical.not_not.mp (fun hn => hno ⟨i, hi, hn⟩))
    rcases hex with ⟨i₀, hi₀, hbad⟩
    have hzero : (L.map (fun i : Fin n =>
        seqDetectAlg R n offset d (TensorAlgebra.ι R (Pi.single i (1 : R))))).prod = 0 := by
      rcases List.append_of_mem hi₀ with ⟨L₁, L₂, rfl⟩
      rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hgen i₀,
        if_neg hbad, zero_mul, mul_zero]
    have hne : L.map Fin.val ≠ List.range' offset d := by
      intro h
      have hmem : i₀.1 ∈ List.range' offset d := h ▸ List.mem_map_of_mem hi₀
      rw [List.mem_range'_1] at hmem
      exact hbad hmem
    rw [if_neg hne]
    change ((seqDetectAlg R n offset d
      (L.map (fun i : Fin n => TensorAlgebra.ι R (Pi.single i (1 : R)))).prod)
      (Pi.single ⟨d, Nat.lt_succ_self d⟩ 1)) ⟨0, Nat.zero_lt_succ d⟩ = 0
    rw [map_list_prod, List.map_map]
    change ((L.map (fun i : Fin n =>
        seqDetectAlg R n offset d (TensorAlgebra.ι R (Pi.single i (1 : R))))).prod
      (Pi.single ⟨d, Nat.lt_succ_self d⟩ 1)) ⟨0, Nat.zero_lt_succ d⟩ = 0
    rw [hzero]
    rfl

private def IsUnshuffleInv (n r : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ a b : Fin n, a.1 < b.1 → b.1 < r → σ.symm a < σ.symm b) ∧
  (∀ a b : Fin n, r ≤ a.1 → a.1 < b.1 → σ.symm a < σ.symm b)

private noncomputable def shuffleFunctional (R : Type) [CommRing R] (n r : ℕ) :
    (Equiv.Perm (Fin n) →₀ R) →ₗ[R] R :=
  (TensorProduct.lift ((LinearMap.mul R R).compl₁₂
    (seqDetect R n 0 r) (seqDetect R n r (n - r)))).comp
    ((tComul R (Fin n → R)).toLinearMap.comp (permToTensor R n))

private theorem shuffleFunctional_lieOperad {R : Type} [CommRing R] {n r : ℕ}
    (hr0 : 0 < r) (hrn : r < n)
    (p : lieOperad R n) : shuffleFunctional R n r p.1 = 0 := by
  have hp := (mem_tPrim_iff _).mp (permToTensor_mem_tPrim p)
  simp only [shuffleFunctional, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hp, map_add,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    seqDetect_one R n 0 r hr0, seqDetect_one R n r (n - r) (Nat.sub_pos_of_lt hrn),
    mul_zero, zero_mul, add_zero]

private theorem sorted_filter_val_eq_range_iff {n offset d : ℕ} (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hd : offset + d ≤ n) :
    (((List.finRange n).filter (fun i => i ∈ S)).map (fun i => (σ i).1) =
      List.range' offset d) ↔
      (S = Finset.univ.filter (fun i : Fin n => offset ≤ (σ i).1 ∧ (σ i).1 < offset + d) ∧
        ∀ a b : Fin n, offset ≤ a.1 → a.1 < b.1 → b.1 < offset + d → σ.symm a < σ.symm b) := by
  constructor
  · intro h
    have hS : S = Finset.univ.filter (fun i => offset ≤ (σ i).1 ∧ (σ i).1 < offset + d) := by
      ext i
      have hmem : (σ i).1 ∈ ((List.finRange n).filter (fun j => j ∈ S)).map (fun j => (σ j).1) ↔
          i ∈ S := by
        constructor
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
          rintro ⟨j, hj, hij⟩
          have hji : j = i := σ.injective (Fin.ext hij)
          subst hji; simpa using hj
        · intro hi
          exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simpa⟩, rfl⟩
      rw [← hmem, h, List.mem_range'_1]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hS, fun a b ha hab hbd => ?_⟩
    set L := (List.finRange n).filter (fun i => i ∈ S)
    have hlen : L.length = d := by
      have hl := congrArg List.length h; simpa using hl
    have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
    have hka : a.1 - offset < L.length := by rw [hlen]; omega
    have hkb : b.1 - offset < L.length := by rw [hlen]; omega
    have hga : (σ L[a.1 - offset]).1 = a.1 := by
      have hg := congrArg (fun K => K[a.1 - offset]?) h
      rw [List.getElem?_map, List.getElem?_eq_getElem hka, Option.map_some,
        List.getElem?_range' (by omega)] at hg
      have hv := Option.some.inj hg; omega
    have hgb : (σ L[b.1 - offset]).1 = b.1 := by
      have hg := congrArg (fun K => K[b.1 - offset]?) h
      rw [List.getElem?_map, List.getElem?_eq_getElem hkb, Option.map_some,
        List.getElem?_range' (by omega)] at hg
      have hv := Option.some.inj hg; omega
    have hLa : L[a.1 - offset] = σ.symm a :=
      (σ.symm_apply_apply _).symm.trans (congrArg σ.symm (Fin.ext hga))
    have hLb : L[b.1 - offset] = σ.symm b :=
      (σ.symm_apply_apply _).symm.trans (congrArg σ.symm (Fin.ext hgb))
    rw [← hLa, ← hLb]
    exact List.pairwise_iff_getElem.mp hpw (a.1 - offset) (b.1 - offset) hka hkb (by omega)
  · rintro ⟨rfl, hmono⟩
    set S₀ : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n => offset ≤ (σ j).1 ∧ (σ j).1 < offset + d)
    set L := (List.finRange n).filter (fun i : Fin n => i ∈ S₀)
    set K := (List.finRange d).map (fun k : Fin d => σ.symm ⟨offset + k.1, by omega⟩)
    have hLK : L = K := by
      refine List.Perm.eq_of_pairwise
        (fun _ _ _ _ h1 h2 => le_antisymm (le_of_lt h1) (le_of_lt h2))
        ((List.pairwise_lt_finRange n).filter _) ?_ ?_
      · exact List.pairwise_map.mpr ((List.pairwise_lt_finRange d).imp (fun {k₁ k₂} hk =>
          hmono ⟨offset + k₁.1, lt_of_lt_of_le (Nat.add_lt_add_left k₁.2 offset) hd⟩
            ⟨offset + k₂.1, lt_of_lt_of_le (Nat.add_lt_add_left k₂.2 offset) hd⟩
            (Nat.le_add_right offset k₁.1) (Nat.add_lt_add_left hk offset)
            (Nat.add_lt_add_left k₂.2 offset)))
      · refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) ?_).mpr (fun i => ?_)
        · exact (List.nodup_finRange d).map (fun k₁ k₂ hk => by
            have hv := congrArg Fin.val (σ.symm.injective hk)
            dsimp at hv
            exact Fin.ext (by omega))
        · change i ∈ L ↔ i ∈ K
          simp only [L, K, List.mem_filter, List.mem_finRange, true_and, List.mem_map,
            Bool.decide_iff, S₀, Finset.mem_filter, Finset.mem_univ]
          constructor
          · rintro ⟨h1, h2⟩
            have hsub : (σ i).1 - offset < d := by omega
            have hadd : offset + ((σ i).1 - offset) = (σ i).1 := by omega
            exact ⟨⟨(σ i).1 - offset, hsub⟩, by
              have hfin : (⟨offset + ((σ i).1 - offset), by omega⟩ : Fin n) = σ i := Fin.ext hadd
              rw [hfin, Equiv.symm_apply_apply]⟩
          · rintro ⟨k, rfl⟩
            simp only [Equiv.apply_symm_apply]
            exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.2 _⟩

    change (L.map fun i => (σ i).1) = List.range' offset d
    rw [hLK, List.map_map]
    exact List.ext_getElem (by simp) (fun k _ _ => by simp)

private theorem shuffleFunctional_single {R : Type} [CommRing R] {n r : ℕ} (hrn : r ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ∀ [Decidable (IsUnshuffleInv n r σ)],
      shuffleFunctional R n r (Finsupp.single σ 1) = if IsUnshuffleInv n r σ then 1 else 0 := by
  intro _
  change (TensorProduct.lift ((LinearMap.mul R R).compl₁₂
    (seqDetect R n 0 r) (seqDetect R n r (n - r))))
    (tComul R (Fin n → R) (permToTensor R n (Finsupp.single σ 1))) = _
  have hpt : tComul R (Fin n → R) (permToTensor R n (Finsupp.single σ 1)) =
      ∑ S : Finset (Fin n),
        (((List.finRange n).filter (fun i => i ∈ S)).map
          (fun i => TensorAlgebra.ι R (Pi.single (σ i) (1 : R)))).prod ⊗ₜ[R]
        (((List.finRange n).filter (fun i => i ∉ S)).map
          (fun i => TensorAlgebra.ι R (Pi.single (σ i) (1 : R)))).prod := by
    have h1 : permToTensor R n (Finsupp.single σ 1) =
        (List.ofFn (fun i : Fin n => TensorAlgebra.ι R (Pi.single (σ i) (1 : R)))).prod := by
      simp [permToTensor]
    rw [h1]
    exact tComul_list_prod_iota (R := R) (M := Fin n → R) n (fun i => Pi.single (σ i) (1 : R))
  rw [hpt, map_sum]
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  have hterm : ∀ S : Finset (Fin n),
      seqDetect R n 0 r (((List.finRange n).filter (fun i => i ∈ S)).map
        (fun i => TensorAlgebra.ι R (Pi.single (σ i) (1 : R)))).prod *
      seqDetect R n r (n - r) (((List.finRange n).filter (fun i => i ∉ S)).map
        (fun i => TensorAlgebra.ι R (Pi.single (σ i) (1 : R)))).prod =
      if S = Finset.univ.filter (fun i : Fin n => (σ i).1 < r) ∧ IsUnshuffleInv n r σ
      then 1 else 0 := by
    intro S
    have h1 := seqDetect_list_iota R n 0 r (((List.finRange n).filter (fun i => i ∈ S)).map σ)
    have h2 := seqDetect_list_iota R n r (n - r)
      (((List.finRange n).filter (fun i => i ∉ S)).map σ)
    rw [List.map_map, List.map_map] at h1 h2
    exact (congrArg₂ (· * ·) h1 h2).trans (by
      have e1 := sorted_filter_val_eq_range_iff (offset := 0) (d := r) σ S (by omega)
      have e2 := sorted_filter_val_eq_range_iff (offset := r) (d := n - r) σ Sᶜ (by omega)
      have hSc : (List.finRange n).filter (fun i => i ∈ Sᶜ) =
          (List.finRange n).filter (fun i => i ∉ S) :=
        List.filter_congr (fun i _ => by simp)
      change (if (((List.finRange n).filter (fun i => i ∈ S)).map (fun i => (σ i).1)) =
          List.range' 0 r then (1 : R) else 0) *
        (if (((List.finRange n).filter (fun i => i ∉ S)).map (fun i => (σ i).1)) =
          List.range' r (n - r) then (1 : R) else 0) = _
      by_cases hL : (((List.finRange n).filter (fun i => i ∈ S)).map (fun i => (σ i).1)) =
          List.range' 0 r
      · rw [if_pos hL, one_mul]
        rcases e1.mp hL with ⟨hS_eq, hm1⟩
        have hS_simp : S = Finset.univ.filter (fun i : Fin n => (σ i).1 < r) := by
          simpa using hS_eq
        have hSc_eq : Sᶜ = Finset.univ.filter
            (fun i : Fin n => r ≤ (σ i).1 ∧ (σ i).1 < r + (n - r)) := by
          ext i; simp [hS_simp]; omega
        by_cases hR : (((List.finRange n).filter (fun i => i ∉ S)).map (fun i => (σ i).1)) =
            List.range' r (n - r)
        · rw [if_pos hR]
          have hR' : (((List.finRange n).filter (fun i => i ∈ Sᶜ)).map (fun i => (σ i).1)) =
              List.range' r (n - r) := by rw [hSc]; exact hR
          rcases e2.mp hR' with ⟨_, hm2⟩
          exact (if_pos ⟨hS_simp,
            fun a b hab hbr => hm1 a b (Nat.zero_le _) hab (by simpa using hbr),
            fun a b ha hab => hm2 a b ha hab (by omega)⟩).symm
        · rw [if_neg hR, if_neg]
          rintro ⟨_, _, hm2⟩
          exact hR (hSc ▸ e2.mpr ⟨hSc_eq, fun a b ha hab _ => hm2 a b ha hab⟩)
      · rw [if_neg hL, zero_mul, if_neg]
        rintro ⟨hS_simp, hm1, _⟩
        exact hL (e1.mpr ⟨by simpa using hS_simp,
          fun a b _ hab hbr => hm1 a b hab (by simpa using hbr)⟩)) -- END_HTERM
  simp_rw [hterm]
  by_cases hu : IsUnshuffleInv n r σ
  · rw [if_pos hu, Finset.sum_eq_single (Finset.univ.filter (fun i : Fin n => (σ i).1 < r))
      (fun S _ hne => if_neg (fun h => hne h.1))
      (fun h => (h (Finset.mem_univ _)).elim), if_pos ⟨rfl, hu⟩]
  · rw [if_neg hu]
    exact Finset.sum_eq_zero (fun S _ => if_neg (fun h => hu h.2))

private noncomputable def unshuffleOfFinset {n : ℕ} (S : Finset (Fin n)) :
    Equiv.Perm (Fin n) :=
  (Equiv.ofBijective
    (fun k : Fin n =>
      if hk : k.1 < S.card then
        (S.orderEmbOfFin rfl) ⟨k.1, hk⟩
      else
        (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
          ⟨k.1 - S.card, by have := k.2; omega⟩)
    (Finite.injective_iff_bijective.mp (fun k₁ k₂ h => by
      by_cases h1 : k₁.1 < S.card <;> by_cases h2 : k₂.1 < S.card
      · rw [dif_pos h1, dif_pos h2] at h
        exact Fin.ext (Fin.mk.inj ((S.orderEmbOfFin rfl).injective h))
      · rw [dif_pos h1, dif_neg h2] at h
        have hm1 := Finset.orderEmbOfFin_mem S rfl ⟨k₁.1, h1⟩
        have hm2 := Finset.orderEmbOfFin_mem Sᶜ
          (by rw [Finset.card_compl, Fintype.card_fin]) ⟨k₂.1 - S.card, by have := k₂.2; omega⟩
        rw [h] at hm1
        exact (Finset.mem_compl.mp hm2 hm1).elim
      · rw [dif_neg h1, dif_pos h2] at h
        have hm1 := Finset.orderEmbOfFin_mem Sᶜ
          (by rw [Finset.card_compl, Fintype.card_fin]) ⟨k₁.1 - S.card, by have := k₁.2; omega⟩
        have hm2 := Finset.orderEmbOfFin_mem S rfl ⟨k₂.1, h2⟩
        rw [← h] at hm2
        exact (Finset.mem_compl.mp hm1 hm2).elim
      · rw [dif_neg h1, dif_neg h2] at h
        have hv := Fin.mk.inj ((Sᶜ.orderEmbOfFin _).injective h)
        exact Fin.ext (by omega)))).symm

private theorem isUnshuffleInv_unshuffleOfFinset {n : ℕ} (S : Finset (Fin n)) :
    IsUnshuffleInv n S.card (unshuffleOfFinset S) := by
  refine ⟨fun a b hab hbr => ?_, fun a b ha hab => ?_⟩
  · have ha : a.1 < S.card := lt_trans hab hbr
    simp only [unshuffleOfFinset, Equiv.symm_symm, Equiv.ofBijective_apply, dif_pos ha,
      dif_pos hbr]
    exact (S.orderEmbOfFin rfl).strictMono hab
  · have ha' : ¬ a.1 < S.card := not_lt_of_ge ha
    have hb' : ¬ b.1 < S.card := not_lt_of_ge (le_trans ha (le_of_lt hab))
    simp only [unshuffleOfFinset, Equiv.symm_symm, Equiv.ofBijective_apply,
      dif_neg ha', dif_neg hb']
    exact (Sᶜ.orderEmbOfFin _).strictMono (show a.1 - S.card < b.1 - S.card by omega)

private theorem eq_unshuffleOfFinset {n r : ℕ} (hrn : r ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : IsUnshuffleInv n r σ) :
    σ = unshuffleOfFinset (Finset.univ.filter (fun i : Fin n => (σ i).1 < r)) := by
  set S := Finset.univ.filter (fun i : Fin n => (σ i).1 < r)
  have hcard : S.card = r := by
    have hbij : S = (Finset.univ.filter (fun a : Fin n => a.1 < r)).map σ.symm.toEmbedding := by
      ext i; simp [S]
    rw [hbij, Finset.card_map]
    exact (Finset.card_bij (fun (a : Fin n) _ => a.1)
      (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hrn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
      (Finset.card_range r)
  have hsymm : σ.symm = (unshuffleOfFinset S).symm := by
    ext k
    simp only [unshuffleOfFinset, Equiv.symm_symm, Equiv.ofBijective_apply]
    by_cases hk : k.1 < S.card
    · rw [dif_pos hk]
      have hkr : ∀ j : Fin S.card, j.1 < r := fun j => hcard ▸ j.2
      have huniq := Finset.orderEmbOfFin_unique (s := S) rfl
        (fun j : Fin S.card => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp only [Equiv.apply_symm_apply]; exact hkr j⟩)
        (fun (a b : Fin S.card) (hab : a < b) =>
          hσ.1 ⟨a.1, lt_of_lt_of_le (hkr a) hrn⟩ ⟨b.1, lt_of_lt_of_le (hkr b) hrn⟩ hab (hkr b))
      exact congrArg Fin.val (congrFun huniq ⟨k.1, hk⟩)
    · rw [dif_neg hk]
      have hcc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hkr : ∀ j : Fin (n - S.card), S.card + j.1 < n := fun j => by have := j.2; omega
      have huniq := Finset.orderEmbOfFin_unique (s := Sᶜ) hcc
        (fun j : Fin (n - S.card) => Finset.mem_compl.mpr (by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply,
            not_lt]
          exact le_trans (le_of_eq hcard.symm) (Nat.le_add_right S.card j.1)))
        (fun (a b : Fin (n - S.card)) (hab : a < b) =>
          hσ.2 ⟨S.card + a.1, hkr a⟩ ⟨S.card + b.1, hkr b⟩
            (le_trans (le_of_eq hcard.symm) (Nat.le_add_right S.card a.1))
            (Nat.add_lt_add_left (show a.1 < b.1 from hab) S.card))
      have happ : σ.symm ⟨S.card + (k.1 - S.card), hkr ⟨k.1 - S.card, by have := k.2; omega⟩⟩ =
          (Sᶜ.orderEmbOfFin hcc) ⟨k.1 - S.card, by have := k.2; omega⟩ :=
        congrFun huniq ⟨k.1 - S.card, by have := k.2; omega⟩
      have hidx : (⟨S.card + (k.1 - S.card), by have := k.2; omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp; omega)
      exact congrArg Fin.val ((congrArg σ.symm hidx.symm).trans happ)
  exact Equiv.symm_bijective.injective hsymm

private theorem filter_update_add {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] {n : ℕ}
    (p : Fin n → Bool) (x : Fin n → M) (i : Fin n) (u v : M) :
    (((List.finRange n).filter p).map
      (fun j => TensorAlgebra.ι R (Function.update x i (u + v) j))).prod =
    if p i then
      (((List.finRange n).filter p).map
        (fun j => TensorAlgebra.ι R (Function.update x i u j))).prod +
      (((List.finRange n).filter p).map
        (fun j => TensorAlgebra.ι R (Function.update x i v j))).prod
    else
      (((List.finRange n).filter p).map (fun j => TensorAlgebra.ι R (x j))).prod := by
  by_cases hpi : p i = true
  · rw [if_pos hpi]
    have hmem : i ∈ (List.finRange n).filter p :=
      List.mem_filter.mpr ⟨List.mem_finRange i, hpi⟩
    have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rcases List.append_of_mem hmem with ⟨L₁, L₂, hL⟩
    rw [hL] at hnd ⊢
    have hn1 : i ∉ L₁ := fun h =>
      (List.nodup_append.mp hnd).2.2 i h i (List.mem_cons.mpr (Or.inl rfl)) rfl
    have hn2 : i ∉ L₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
    have hm1 : ∀ w : M, L₁.map (fun j => TensorAlgebra.ι R (Function.update x i w j)) =
        L₁.map (fun j => TensorAlgebra.ι R (x j)) := fun w =>
      List.map_congr_left (fun j hj => by
        rw [Function.update_of_ne (fun h : j = i => hn1 (h ▸ hj))])
    have hm2 : ∀ w : M, L₂.map (fun j => TensorAlgebra.ι R (Function.update x i w j)) =
        L₂.map (fun j => TensorAlgebra.ι R (x j)) := fun w =>
      List.map_congr_left (fun j hj => by
        rw [Function.update_of_ne (fun h : j = i => hn2 (h ▸ hj))])
    simp only [List.map_append, List.map_cons, hm1, hm2, Function.update_self,
      List.prod_append, List.prod_cons, map_add, add_mul, mul_add]
  · rw [if_neg hpi]
    exact congrArg List.prod (List.map_congr_left (fun j hj => by
      have hne : j ≠ i := fun h => hpi (h ▸ (List.mem_filter.mp hj).2)
      exact congrArg (TensorAlgebra.ι R) (Function.update_of_ne hne (u + v) x)))

private theorem filter_update_off {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] {n : ℕ}
    (p : Fin n → Bool) (x : Fin n → M) (i : Fin n) (w : M) (hpi : p i = false) :
    (((List.finRange n).filter p).map
      (fun j => TensorAlgebra.ι R (Function.update x i w j))).prod =
    (((List.finRange n).filter p).map (fun j => TensorAlgebra.ι R (x j))).prod :=
  congrArg List.prod (List.map_congr_left (fun j hj => by
    rw [Function.update_of_ne (fun h => by
      rw [h] at hj; exact Bool.false_ne_true (hpi.symm.trans (List.mem_filter.mp hj).2))]))

private theorem filter_update_smul {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] {n : ℕ}
    (p : Fin n → Bool) (x : Fin n → M) (i : Fin n) (c : R) (m : M) :
    (((List.finRange n).filter p).map
      (fun j => TensorAlgebra.ι R (Function.update x i (c • m) j))).prod =
    if p i then
      c • (((List.finRange n).filter p).map
        (fun j => TensorAlgebra.ι R (Function.update x i m j))).prod
    else
      (((List.finRange n).filter p).map
        (fun j => TensorAlgebra.ι R (Function.update x i m j))).prod := by
  by_cases hpi : p i = true
  · rw [if_pos hpi]
    have hmem : i ∈ (List.finRange n).filter p :=
      List.mem_filter.mpr ⟨List.mem_finRange i, hpi⟩
    have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rcases List.append_of_mem hmem with ⟨L₁, L₂, hL⟩
    rw [hL] at hnd ⊢
    have hn1 : i ∉ L₁ := fun h =>
      (List.nodup_append.mp hnd).2.2 i h i (List.mem_cons.mpr (Or.inl rfl)) rfl
    have hn2 : i ∉ L₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
    have hm1 : ∀ w : M, L₁.map (fun j => TensorAlgebra.ι R (Function.update x i w j)) =
        L₁.map (fun j => TensorAlgebra.ι R (x j)) := fun w =>
      List.map_congr_left (fun j hj => by
        rw [Function.update_of_ne (fun h : j = i => hn1 (h ▸ hj))])
    have hm2 : ∀ w : M, L₂.map (fun j => TensorAlgebra.ι R (Function.update x i w j)) =
        L₂.map (fun j => TensorAlgebra.ι R (x j)) := fun w =>
      List.map_congr_left (fun j hj => by
        rw [Function.update_of_ne (fun h : j = i => hn2 (h ▸ hj))])
    rw [List.map_append, List.map_cons, List.map_append, List.map_cons,
      hm1 (c • m), hm1 m, hm2 (c • m), hm2 m, Function.update_self, Function.update_self,
      List.prod_append, List.prod_cons, List.prod_append, List.prod_cons,
      map_smul, smul_mul_assoc, mul_smul_comm]
  · rw [if_neg hpi]
    have hpf : p i = false := Bool.eq_false_iff.mpr hpi
    rw [filter_update_off (R := R) p x i (c • m) hpf, filter_update_off (R := R) p x i m hpf]

private noncomputable def splitTensorPower (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] (n r : ℕ) :
    PiTensorProduct R (fun _ : Fin n => M) →ₗ[R]
      TensorProduct R (TensorAlgebra R M) (TensorAlgebra R M) :=
  PiTensorProduct.lift
    { toFun := fun x =>
        (((List.finRange n).filter (fun i : Fin n => Nat.ble (i.1 + 1) r)).map
          (fun i => TensorAlgebra.ι R (x i))).prod ⊗ₜ[R]
        (((List.finRange n).filter (fun i : Fin n => !Nat.ble (i.1 + 1) r)).map
          (fun i => TensorAlgebra.ι R (x i))).prod
      map_update_add' := fun {dec} x i m₁ m₂ => by
        have hdec : dec = instDecidableEqFin n := Subsingleton.elim _ _; subst hdec
        let p : Fin n → Bool := fun j => Nat.ble (j.1 + 1) r
        let q : Fin n → Bool := fun j => !p j
        refine (congrArg₂ (TensorProduct.tmul R)
          (filter_update_add (R := R) p x i m₁ m₂)
          (filter_update_add (R := R) q x i m₁ m₂)).trans ?_
        cases hpi : p i
        · have hqi : q i = true := by simp [q, hpi]
          rw [if_neg Bool.false_ne_true, if_pos hqi, TensorProduct.tmul_add]
          exact congrArg₂ (· + ·)
            (congrArg (· ⊗ₜ[R] _) (filter_update_off (R := R) p x i m₁ hpi).symm)
            (congrArg (· ⊗ₜ[R] _) (filter_update_off (R := R) p x i m₂ hpi).symm)
        · have hqi : q i = false := by simp [q, hpi]
          have hqne : ¬ q i = true := by rw [hqi]; exact Bool.false_ne_true
          rw [if_pos (rfl : true = true), if_neg hqne, TensorProduct.add_tmul]
          exact congrArg₂ (· + ·)
            (congrArg (_ ⊗ₜ[R] ·) (filter_update_off (R := R) q x i m₁ hqi).symm)
            (congrArg (_ ⊗ₜ[R] ·) (filter_update_off (R := R) q x i m₂ hqi).symm)
      map_update_smul' := fun {dec} x i c m => by
        have hdec : dec = instDecidableEqFin n := Subsingleton.elim _ _; subst hdec
        let p : Fin n → Bool := fun j => Nat.ble (j.1 + 1) r
        let q : Fin n → Bool := fun j => !p j
        refine (congrArg₂ (TensorProduct.tmul R)
          (filter_update_smul (R := R) p x i c m)
          (filter_update_smul (R := R) q x i c m)).trans ?_
        cases hpi : p i
        · have hqi : q i = true := by simp [q, hpi]
          rw [if_neg Bool.false_ne_true, if_pos hqi, TensorProduct.tmul_smul]
        · have hqi : q i = false := by simp [q, hpi]
          have hqne : ¬ q i = true := by rw [hqi]; exact Bool.false_ne_true
          rw [if_pos (rfl : true = true), if_neg hqne, TensorProduct.smul_tmul'] }

private theorem splitTensorPower_unshuffle {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] {n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → M) :
    splitTensorPower R M n S.card
      (PiTensorProduct.reindex R (fun _ : Fin n => M) (unshuffleOfFinset S)
        (PiTensorProduct.tprod R x)) =
      (((List.finRange n).filter (fun i => i ∈ S)).map
        (fun i => TensorAlgebra.ι R (x i))).prod ⊗ₜ[R]
      (((List.finRange n).filter (fun i => i ∉ S)).map
        (fun i => TensorAlgebra.ι R (x i))).prod := by
  rw [PiTensorProduct.reindex_tprod, splitTensorPower, PiTensorProduct.lift.tprod]
  have hσ := isUnshuffleInv_unshuffleOfFinset S
  have hL : (((List.finRange n).filter (fun i : Fin n => Nat.ble (i.1 + 1) S.card)).map
      (fun i => (unshuffleOfFinset S).symm i)) =
      (List.finRange n).filter (fun i : Fin n => i ∈ S) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm (le_of_lt h1) (le_of_lt h2))
      ?_ ((List.pairwise_lt_finRange n).filter _) ?_
    swap
    · refine (List.perm_ext_iff_of_nodup ?_ ((List.nodup_finRange n).filter _)).mpr (fun j => ?_)
      · exact ((List.nodup_finRange n).filter _).map (unshuffleOfFinset S).symm.injective
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, Nat.ble_eq]
        rw [Bool.decide_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hilt : i.1 < S.card := hi
          simp only [unshuffleOfFinset, Equiv.symm_symm, Equiv.ofBijective_apply, dif_pos hilt,
            Finset.orderEmbOfFin_mem]
        · intro hj
          have hjr : j ∈ Set.range (S.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hj
          rcases hjr with ⟨k, rfl⟩
          have hklt : k.1 < n :=
            lt_of_lt_of_le k.2 (le_trans (Finset.card_le_univ S) (le_of_eq (Fintype.card_fin n)))
          exact ⟨⟨k.1, hklt⟩, k.2, by simp [unshuffleOfFinset]⟩
    · exact List.pairwise_map.mpr (((List.pairwise_lt_finRange n).filter _).imp_of_mem
        (fun {a b} _ hb hab => hσ.1 a b hab (Nat.ble_eq.mp (List.mem_filter.mp hb).2)))
  have hR : (((List.finRange n).filter (fun i : Fin n => !Nat.ble (i.1 + 1) S.card)).map
      (fun i => (unshuffleOfFinset S).symm i)) =
      (List.finRange n).filter (fun i : Fin n => i ∉ S) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm (le_of_lt h1) (le_of_lt h2))
      ?_ ((List.pairwise_lt_finRange n).filter _) ?_
    swap
    · refine (List.perm_ext_iff_of_nodup ?_ ((List.nodup_finRange n).filter _)).mpr (fun j => ?_)
      · exact ((List.nodup_finRange n).filter _).map (unshuffleOfFinset S).symm.injective
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true, Nat.ble_eq, not_le]
        rw [Bool.decide_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hi' : ¬ i.1 < S.card := by omega
          simp only [unshuffleOfFinset, Equiv.symm_symm, Equiv.ofBijective_apply, dif_neg hi']
          exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ _ _)
        · intro hj
          have hcc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
          have hjr : j ∈ Set.range (Sᶜ.orderEmbOfFin hcc) := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hj
          rcases hjr with ⟨k, rfl⟩
          have hklt : S.card + k.1 < n := by have := k.2; omega
          refine ⟨⟨S.card + k.1, hklt⟩, by dsimp; omega, ?_⟩
          have hnk : ¬ S.card + k.1 < S.card := by omega
          simp only [unshuffleOfFinset, Equiv.symm_symm, Equiv.ofBijective_apply, dif_neg hnk]
          exact congrArg (Sᶜ.orderEmbOfFin hcc) (Fin.ext (by dsimp; omega))
    · exact List.pairwise_map.mpr (((List.pairwise_lt_finRange n).filter _).imp_of_mem
        (fun {a b} ha _ hab => hσ.2 a b (by
          have h := (List.mem_filter.mp ha).2
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true, Nat.ble_eq] at h
          omega) hab))
  have hmapL := congrArg (List.map (fun i => TensorAlgebra.ι R (x i))) hL
  have hmapR := congrArg (List.map (fun i => TensorAlgebra.ι R (x i))) hR
  rw [List.map_map] at hmapL hmapR
  change (((List.finRange n).filter (fun i : Fin n => Nat.ble (i.1 + 1) S.card)).map
      ((fun i => TensorAlgebra.ι R (x i)) ∘ fun i => (unshuffleOfFinset S).symm i)).prod ⊗ₜ[R]
    (((List.finRange n).filter (fun i : Fin n => !Nat.ble (i.1 + 1) S.card)).map
      ((fun i => TensorAlgebra.ι R (x i)) ∘ fun i => (unshuffleOfFinset S).symm i)).prod = _
  rw [hmapL, hmapR]

private noncomputable def extractCoord (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    TensorProduct R (Equiv.Perm (Fin n) →₀ R) (PiTensorProduct R (fun _ : Fin n => M)) →ₗ[R]
      PiTensorProduct R (fun _ : Fin n => M) :=
  (TensorProduct.lid R (PiTensorProduct R (fun _ : Fin n => M))).toLinearMap.comp
    (TensorProduct.map (Finsupp.lapply σ) LinearMap.id)

private theorem inv_sum_decomp {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] {n : ℕ}
    (z : gammaLieArity R M n) :
    TensorProduct.map (lieOperad R n).subtype
      (LinearMap.id : PiTensorProduct R (fun _ : Fin n => M) →ₗ[R] _) z.1 =
    ∑ σ : Equiv.Perm (Fin n),
      Finsupp.single σ (1 : R) ⊗ₜ[R]
        PiTensorProduct.reindex R (fun _ : Fin n => M) σ
          (extractCoord R M n 1 (TensorProduct.map (lieOperad R n).subtype LinearMap.id z.1)) := by
  set u := TensorProduct.map (lieOperad R n).subtype
    (LinearMap.id : PiTensorProduct R (fun _ : Fin n => M) →ₗ[R] _) z.1
  have hcoord : ∀ σ : Equiv.Perm (Fin n),
      extractCoord R M n σ u =
        PiTensorProduct.reindex R (fun _ : Fin n => M) σ (extractCoord R M n 1 u) := by
    intro σ
    have hinv : diagPermAction R M n σ u = u := (Submodule.mem_iInf _).mp z.2 σ
    conv_lhs => rw [← hinv]
    have hfn : (extractCoord R M n σ).comp (diagPermAction R M n σ) =
        (PiTensorProduct.reindex R (fun _ : Fin n => M) σ).toLinearMap.comp
          (extractCoord R M n 1) := by
      refine TensorProduct.ext' (fun p v => ?_)
      have hd : Finsupp.mapDomain (σ * ·) p σ = p 1 := by
        simpa only [mul_one] using Finsupp.mapDomain_apply ((fun _ _ h => mul_left_cancel h)) p 1
      change (Finsupp.mapDomain (σ * ·) p σ) •
          (PiTensorProduct.reindex R (fun _ : Fin n => M) σ v) =
        PiTensorProduct.reindex R (fun _ : Fin n => M) σ (p 1 • v)
      rw [hd, LinearEquiv.map_smul]
    exact LinearMap.congr_fun hfn u
  have hself : ∀ w : TensorProduct R (Equiv.Perm (Fin n) →₀ R)
      (PiTensorProduct R (fun _ : Fin n => M)),
      w = ∑ σ : Equiv.Perm (Fin n), Finsupp.single σ (1 : R) ⊗ₜ[R] extractCoord R M n σ w := by
    intro w
    refine TensorProduct.induction_on w (by simp) (fun p v => ?_) (fun a b ha hb => by
      simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ← ha, ← hb])
    have hp : p = ∑ σ : Equiv.Perm (Fin n), p σ • Finsupp.single σ (1 : R) := by
      conv_lhs => rw [← Finsupp.univ_sum_single p]
      exact Finset.sum_congr rfl (fun σ _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one])
    conv_lhs => rw [hp]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    change (p σ • Finsupp.single σ (1 : R)) ⊗ₜ[R] v =
      Finsupp.single σ (1 : R) ⊗ₜ[R] (p σ • v)
    rw [TensorProduct.smul_tmul]
  conv_lhs => rw [hself u]
  exact Finset.sum_congr rfl (fun σ _ => by rw [hcoord σ])

private theorem gammaLie_le_tPrim (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] :
    gammaLie R M ≤ tPrim R M := by
  refine iSup_le (fun k => ?_)
  rintro _ ⟨z, rfl⟩
  let n := k + 1
  set inc := TensorProduct.map (lieOperad R n).subtype
    (LinearMap.id : PiTensorProduct R (fun _ : Fin n => M) →ₗ[R] _)
  set v := extractCoord R M n 1 (inc z.1)
  have hmid : ∀ r : ℕ, 0 < r → r < n →
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
        splitTensorPower R M n S.card
          (PiTensorProduct.reindex R (fun _ : Fin n => M) (unshuffleOfFinset S) v) = 0 := by
    intro r hr0 hrn
    classical
    let Phi : TensorProduct R (Equiv.Perm (Fin n) →₀ R)
        (PiTensorProduct R (fun _ : Fin n => M)) →ₗ[R]
        TensorProduct R (TensorAlgebra R M) (TensorAlgebra R M) :=
      (TensorProduct.lid R _).toLinearMap.comp
        (TensorProduct.map (shuffleFunctional R n r) (splitTensorPower R M n r))
    have hzero : Phi (inc z.1) = 0 := by
      have hcomp : Phi.comp inc = 0 := TensorProduct.ext' (fun p u => by
        change shuffleFunctional R n r p.1 • splitTensorPower R M n r u = 0
        rw [shuffleFunctional_lieOperad hr0 hrn p, zero_smul])
      exact LinearMap.congr_fun hcomp z.1
    rw [inv_sum_decomp z, map_sum] at hzero
    have hsimp : ∑ σ : Equiv.Perm (Fin n),
        Phi (Finsupp.single σ 1 ⊗ₜ[R] PiTensorProduct.reindex R (fun _ : Fin n => M) σ v) =
        ∑ σ ∈ Finset.univ.filter (IsUnshuffleInv n r),
          splitTensorPower R M n r (PiTensorProduct.reindex R (fun _ : Fin n => M) σ v) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      change shuffleFunctional R n r (Finsupp.single σ 1) •
        splitTensorPower R M n r (PiTensorProduct.reindex R (fun _ : Fin n => M) σ v) = _
      rw [shuffleFunctional_single (le_of_lt hrn) σ]
      split_ifs <;> simp
    rw [hsimp] at hzero
    rw [← hzero]
    refine Finset.sum_bij (fun S _ => unshuffleOfFinset S) ?_ ?_ ?_ ?_
    · intro S hS
      have hc : S.card = r := (Finset.mem_filter.mp hS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc ▸ isUnshuffleInv_unshuffleOfFinset S⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      ext i
      have hc1 : S₁.card = r := (Finset.mem_filter.mp hS₁).2
      have hc2 : S₂.card = r := (Finset.mem_filter.mp hS₂).2
      have hmem : ∀ T : Finset (Fin n), i ∈ T ↔ (unshuffleOfFinset T i).1 < T.card := by
        intro T
        set j := unshuffleOfFinset T i
        have hij : i = (unshuffleOfFinset T).symm j := by simp [j]
        rw [hij]
        simp only [unshuffleOfFinset, Equiv.symm_symm, Equiv.ofBijective_apply]
        by_cases hj : j.1 < T.card
        · rw [dif_pos hj]; exact iff_of_true (Finset.orderEmbOfFin_mem T rfl _) hj
        · rw [dif_neg hj]
          exact iff_of_false (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Tᶜ _ _)) hj
      rw [hmem S₁, hmem S₂, hc1, hc2, heq]
    · intro σ hσ
      have hu : IsUnshuffleInv n r σ := (Finset.mem_filter.mp hσ).2
      set S := Finset.univ.filter (fun i : Fin n => (σ i).1 < r)
      have hcard : S.card = r := by
        have hbij :
            S = (Finset.univ.filter (fun a : Fin n => a.1 < r)).map σ.symm.toEmbedding := by
          ext i; simp [S]
        rw [hbij, Finset.card_map]
        exact (Finset.card_bij (fun (a : Fin n) _ => a.1)
          (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hrn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
          (Finset.card_range r)
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩,
        (eq_unshuffleOfFinset (le_of_lt hrn) hu).symm⟩
    · intro S hS
      rw [(Finset.mem_filter.mp hS).2]
  have htot : tComul R M (tensorPowerToAlgebra R M n v) =
      tensorPowerToAlgebra R M n v ⊗ₜ[R] 1 + 1 ⊗ₜ[R] tensorPowerToAlgebra R M n v +
      ∑ r ∈ Finset.Ioo 0 n,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
          splitTensorPower R M n S.card
            (PiTensorProduct.reindex R (fun _ : Fin n => M) (unshuffleOfFinset S) v) := by
    let gL : PiTensorProduct R (fun _ : Fin n => M) →ₗ[R]
        TensorProduct R (TensorAlgebra R M) (TensorAlgebra R M) :=
      (tComul R M).toLinearMap.comp (tensorPowerToAlgebra R M n)
    let gR : PiTensorProduct R (fun _ : Fin n => M) →ₗ[R]
        TensorProduct R (TensorAlgebra R M) (TensorAlgebra R M) :=
      ((TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M)).flip 1).comp
        (tensorPowerToAlgebra R M n) +
      (TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M) 1).comp
        (tensorPowerToAlgebra R M n) +
      ∑ r ∈ Finset.Ioo 0 n,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
          (splitTensorPower R M n S.card).comp
            (PiTensorProduct.reindex R (fun _ : Fin n => M) (unshuffleOfFinset S)).toLinearMap
    have hgeq : gL = gR := by
      refine PiTensorProduct.ext (MultilinearMap.ext (fun x => ?_))
      simp only [gL, gR, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearMap.add_apply, LinearMap.sum_apply, TensorProduct.mk_apply,
        LinearMap.flip_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
      change tComul R M (tensorPowerToAlgebra R M n (PiTensorProduct.tprod R x)) =
        tensorPowerToAlgebra R M n (PiTensorProduct.tprod R x) ⊗ₜ[R] 1 +
        1 ⊗ₜ[R] tensorPowerToAlgebra R M n (PiTensorProduct.tprod R x) +
        ∑ r ∈ Finset.Ioo 0 n,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
            splitTensorPower R M n S.card
              (PiTensorProduct.reindex R (fun _ : Fin n => M) (unshuffleOfFinset S)
                (PiTensorProduct.tprod R x))
      have htp : tensorPowerToAlgebra R M n (PiTensorProduct.tprod R x) =
          (List.ofFn (fun i : Fin n => TensorAlgebra.ι R (x i))).prod := by
        simp [tensorPowerToAlgebra, MultilinearMap.mkPiAlgebraFin_apply]
      rw [htp, tComul_list_prod_iota (R := R) n x]
      simp_rw [splitTensorPower_unshuffle]
      have hpart : ∑ S : Finset (Fin n),
          (((List.finRange n).filter (fun i => i ∈ S)).map
            (fun i => TensorAlgebra.ι R (x i))).prod ⊗ₜ[R]
          (((List.finRange n).filter (fun i => i ∉ S)).map
            (fun i => TensorAlgebra.ι R (x i))).prod =
          ∑ r ∈ Finset.range (n + 1),
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
              (((List.finRange n).filter (fun i => i ∈ S)).map
                (fun i => TensorAlgebra.ι R (x i))).prod ⊗ₜ[R]
              (((List.finRange n).filter (fun i => i ∉ S)).map
                (fun i => TensorAlgebra.ι R (x i))).prod :=
        (Finset.sum_fiberwise_of_maps_to (fun S _ => Finset.mem_range.mpr
          (Nat.lt_succ_of_le
            (le_trans (Finset.card_le_univ S) (le_of_eq (Fintype.card_fin n))))) _).symm
      rw [hpart, Finset.sum_range_succ, add_comm (∑ r ∈ Finset.range n,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r), _)]
      have hIoo : Finset.range n = insert 0 (Finset.Ioo 0 n) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        have : 0 < n := Nat.succ_pos k; omega
      rw [hIoo, Finset.sum_insert
        (by simp only [Finset.mem_Ioo, lt_self_iff_false, false_and, not_false_eq_true])]
      have hcard_n :
          Finset.univ.filter (fun S : Finset (Fin n) => S.card = n) = {Finset.univ} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Finset.eq_univ_of_card S (h.trans (Fintype.card_fin n).symm),
          fun h => by rw [h, Finset.card_fin]⟩
      have hcard_0 : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0) = {∅} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.card_eq_zero]
      rw [hcard_n, hcard_0, Finset.sum_singleton, Finset.sum_singleton, ← add_assoc]
      have hofFn : ((List.finRange n).map (fun i => TensorAlgebra.ι R (x i))).prod =
          (List.ofFn (fun i : Fin n => TensorAlgebra.ι R (x i))).prod :=
        congrArg List.prod (List.ofFn_eq_map.symm)
      have hfU1 : (List.finRange n).filter (fun i : Fin n => i ∈ (Finset.univ : Finset (Fin n))) =
          List.finRange n :=
        List.filter_eq_self.mpr (fun _ _ => decide_eq_true (Finset.mem_univ _))
      have hfU2 : (List.finRange n).filter (fun i : Fin n => i ∉ (Finset.univ : Finset (Fin n))) =
          [] := List.filter_eq_nil_iff.mpr (fun i _ => by
            rw [decide_eq_false (not_not.mpr (Finset.mem_univ i))]; exact Bool.false_ne_true)
      have hfE1 : (List.finRange n).filter (fun i : Fin n => i ∈ (∅ : Finset (Fin n))) =
          [] := List.filter_eq_nil_iff.mpr (fun i _ => by
            rw [decide_eq_false (Finset.notMem_empty i)]; exact Bool.false_ne_true)
      have hfE2 : (List.finRange n).filter (fun i : Fin n => i ∉ (∅ : Finset (Fin n))) =
          List.finRange n :=
        List.filter_eq_self.mpr (fun i _ => decide_eq_true (Finset.notMem_empty i))
      rw [hfU1, hfU2, hfE1, hfE2, List.map_nil, List.prod_nil, hofFn]
    have hv := LinearMap.congr_fun hgeq v
    simp only [gL, gR, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
      TensorProduct.mk_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
      AlgHom.toLinearMap_apply] at hv
    exact hv
  have hga : gammaLieArityToTensor R M n z = tensorPowerToAlgebra R M n v := by
    let f1 : TensorProduct R (lieOperad R n) (PiTensorProduct R (fun _ : Fin n => M)) →ₗ[R]
        PiTensorProduct R (fun _ : Fin n => M) :=
      (TensorProduct.lid R (PiTensorProduct R (fun _ : Fin n => M))).toLinearMap.comp
        (TensorProduct.map ((Finsupp.lapply (1 : Equiv.Perm (Fin n))).comp
          (lieOperad R n).subtype) LinearMap.id)
    let f2 : TensorProduct R (lieOperad R n) (PiTensorProduct R (fun _ : Fin n => M)) →ₗ[R]
        PiTensorProduct R (fun _ : Fin n => M) :=
      (extractCoord R M n 1).comp (TensorProduct.map (lieOperad R n).subtype LinearMap.id)
    exact congrArg (tensorPowerToAlgebra R M n)
      (LinearMap.congr_fun (TensorProduct.ext' (fun _ _ => rfl) : f1 = f2) z.1)
  rw [mem_tPrim_iff]
  have hga' : gammaLieArityToTensor R M (k + 1) z = tensorPowerToAlgebra R M n v := hga
  rw [hga']
  exact (htot.trans (by rw [Finset.sum_eq_zero (fun r hr =>
    hmid r (Finset.mem_Ioo.mp hr).1 (Finset.mem_Ioo.mp hr).2), add_zero]))

/- Section 2: Canonical primitive-elements functor HopfAlgCat R => DPLieAlgCat R -/

private theorem mem_primitiveSubmodule_iff {R : Type} [CommRing R] {H : Type} [Ring H]
    [Bialgebra R H] (x : H) :
    x ∈ primitiveSubmodule R H ↔
      Coalgebra.comul (R := R) x = x ⊗ₜ[R] (1 : H) + (1 : H) ⊗ₜ[R] x := by
  simp only [primitiveSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, sub_sub, sub_eq_zero]
  rfl

private theorem lift_primitive_mem (R : Type) [CommRing R] (H : Type) [Ring H] [Bialgebra R H]
    (w : gammaLie R (primitiveSubmodule R H)) :
    TensorAlgebra.lift R (primitiveSubmodule R H).subtype w.1 ∈ primitiveSubmodule R H := by
  let P := primitiveSubmodule R H
  let phi : TensorAlgebra R P →ₐ[R] H := TensorAlgebra.lift R P.subtype
  have hcomul : ∀ u : TensorAlgebra R P,
      Coalgebra.comul (R := R) (phi u) =
        TensorProduct.map phi.toLinearMap phi.toLinearMap (tComul R P u) := by
    intro u
    refine TensorAlgebra.induction
      (C := fun u => Coalgebra.comul (R := R) (phi u) =
        TensorProduct.map phi.toLinearMap phi.toLinearMap (tComul R P u))
      (fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, Bialgebra.comul_one,
          map_smul, map_smul, map_one]
        exact congrArg (r • ·) (by
          rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def,
            TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one]))
      (fun x => by
        have ht : tComul R P (TensorAlgebra.ι R x) =
            TensorAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] TensorAlgebra.ι R x := by
          simp [tComul, TensorAlgebra.lift_ι_apply]
        have hp : phi (TensorAlgebra.ι R x) = x.1 := TensorAlgebra.lift_ι_apply P.subtype x
        rw [hp, ht, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
        change Coalgebra.comul x.1 = phi (TensorAlgebra.ι R x) ⊗ₜ[R] phi 1 +
          phi 1 ⊗ₜ[R] phi (TensorAlgebra.ι R x)
        rw [hp, map_one]
        exact (mem_primitiveSubmodule_iff x.1).mp x.2)
      (fun a b ha hb => by
        have hcm : Coalgebra.comul (R := R) (phi a * phi b) =
            Coalgebra.comul (R := R) (phi a) * Coalgebra.comul (R := R) (phi b) :=
          LinearMap.congr_fun₂ (Bialgebra.mul_compr₂_comul (R := R) (A := H)) (phi a) (phi b)
        rw [map_mul, hcm, ha, hb, map_mul]
        exact TensorProduct.induction_on (tComul R P a) (by simp)
          (fun p1 p2 => TensorProduct.induction_on (tComul R P b) (by simp)
            (fun q1 q2 => by simp [Algebra.TensorProduct.tmul_mul_tmul])
            (fun _ _ h1 h2 => by rw [map_add, mul_add, h1, h2, ← map_add, ← mul_add]))
          (fun _ _ h1 h2 => by rw [map_add, add_mul, h1, h2, ← map_add, ← add_mul]))
      (fun a b ha hb => by simp [map_add, ha, hb]) u
  rw [mem_primitiveSubmodule_iff]
  have hw := (mem_tPrim_iff w.1).mp (gammaLie_le_tPrim R P w.2)
  have h1 := hcomul w.1
  rw [hw, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul] at h1
  change Coalgebra.comul (phi w.1) = phi w.1 ⊗ₜ[R] phi 1 + phi 1 ⊗ₜ[R] phi w.1 at h1
  rwa [map_one] at h1

private noncomputable abbrev primDPLieInstance (R : Type) [CommRing R] (H : Type) [Ring H]
    [Bialgebra R H] : DPLieAlgebra R (primitiveSubmodule R H) where
  eval :=
    { toFun := fun w => ⟨TensorAlgebra.lift R (primitiveSubmodule R H).subtype w.1,
        lift_primitive_mem R H w⟩
      map_add' := fun u v => Subtype.ext (map_add _ u.1 v.1)
      map_smul' := fun r u => Subtype.ext (map_smul _ r u.1) }
  eval_unit x _ := Subtype.ext (TensorAlgebra.lift_ι_apply _ x)
  eval_mul w _ := Subtype.ext (by
    let P := primitiveSubmodule R H
    let ev : gammaLie R P →ₗ[R] P :=
      { toFun := fun u => ⟨TensorAlgebra.lift R P.subtype u.1, lift_primitive_mem R H u⟩
        map_add' := fun u v => Subtype.ext (map_add _ u.1 v.1)
        map_smul' := fun r u => Subtype.ext (map_smul _ r u.1) }
    change TensorAlgebra.lift R P.subtype (gammaLieFlatten R P w.1) =
      TensorAlgebra.lift R P.subtype (tensorAlgebraMap R ev w.1)
    have heq : (TensorAlgebra.lift R P.subtype).comp (gammaLieFlatten R P) =
        (TensorAlgebra.lift R P.subtype).comp (tensorAlgebraMap R ev) :=
      TensorAlgebra.hom_ext (LinearMap.ext (fun u => by
        simp [gammaLieFlatten, tensorAlgebraMap, ev]))
    exact AlgHom.congr_fun heq w.1)

private noncomputable def primDPLieObj (R : Type) [CommRing R] (H : HopfAlgCat.{0, 0} R) :
    DPLieAlgCat.{0} R :=
  @DPLieAlgCat.mk R _ (primitiveSubmodule R H.carrier) _ _ (primDPLieInstance R H.carrier)

private theorem bialgHom_mem_prim {R : Type} [CommRing R] {H₁ H₂ : HopfAlgCat.{0, 0} R}
    (f : H₁ ⟶ H₂) (x : primitiveSubmodule R H₁.carrier) :
    f.toBialgHom' x.1 ∈ primitiveSubmodule R H₂.carrier := by
  rw [mem_primitiveSubmodule_iff]
  have hx := (mem_primitiveSubmodule_iff x.1).mp x.2
  have hc := LinearMap.congr_fun (CoalgHomClass.map_comp_comul f.toBialgHom') x.1
  change TensorProduct.map f.toBialgHom'.toLinearMap f.toBialgHom'.toLinearMap
    (Coalgebra.comul x.1) = Coalgebra.comul (f.toBialgHom' x.1) at hc
  rw [hx, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul] at hc
  have h1 : f.toBialgHom'.toLinearMap 1 = 1 := map_one f.toBialgHom'
  rw [h1] at hc
  exact hc.symm

private noncomputable def primLinearMap {R : Type} [CommRing R] {H₁ H₂ : HopfAlgCat.{0, 0} R}
    (f : H₁ ⟶ H₂) :
    primitiveSubmodule R H₁.carrier →ₗ[R] primitiveSubmodule R H₂.carrier where
  toFun x := ⟨f.toBialgHom' x.1, bialgHom_mem_prim f x⟩
  map_add' u v := Subtype.ext (map_add f.toBialgHom' u.1 v.1)
  map_smul' r u := Subtype.ext (map_smul f.toBialgHom' r u.1)

private noncomputable def primitivesFunctor (R : Type) [CommRing R] :
    CategoryTheory.Functor (HopfAlgCat.{0, 0} R) (DPLieAlgCat.{0} R) where
  obj := primDPLieObj R
  map {H₁ H₂} f :=
    { toLinearMap := primLinearMap f
      map_eval := fun w => Subtype.ext (by
        let fAlg : H₁.carrier →ₐ[R] H₂.carrier := f.toBialgHom'
        change fAlg (TensorAlgebra.lift R (primitiveSubmodule R H₁.carrier).subtype w.1) =
          TensorAlgebra.lift R (primitiveSubmodule R H₂.carrier).subtype
            (tensorAlgebraMap R (primLinearMap f) w.1)
        have heq : fAlg.comp (TensorAlgebra.lift R (primitiveSubmodule R H₁.carrier).subtype) =
            (TensorAlgebra.lift R (primitiveSubmodule R H₂.carrier).subtype).comp
              (tensorAlgebraMap R (primLinearMap f)) :=
          TensorAlgebra.hom_ext (LinearMap.ext (fun _ => by
            simp [tensorAlgebraMap, primLinearMap, fAlg]))
        exact AlgHom.congr_fun heq w.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem primitivesFunctor_isPrimitives (R : Type) [CommRing R] :
    IsPrimitivesFunctor R (primitivesFunctor R) :=
  ⟨fun H => LinearEquiv.refl R (primitiveSubmodule R H.carrier),
    fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/- Section 3: Explicit divided-power elements 2 * iota(x)^2 and 2 * iota(x)^4 when 4 * x = 0 -/

private theorem iota_mem_freeLie {n : ℕ} (i : Fin n) :
    TensorAlgebra.ι ℤ (Pi.single i (1 : ℤ)) ∈ freeLieSubmodule ℤ n :=
  Submodule.mem_sInf.mpr (fun _ hS => hS.1 i)

private theorem bracket_mem_freeLie {n : ℕ} {u v : TensorAlgebra ℤ (Fin n → ℤ)}
    (hu : u ∈ freeLieSubmodule ℤ n) (hv : v ∈ freeLieSubmodule ℤ n) :
    u * v - v * u ∈ freeLieSubmodule ℤ n :=
  Submodule.mem_sInf.mpr (fun S hS =>
    hS.2 _ (Submodule.mem_sInf.mp hu S hS) _ (Submodule.mem_sInf.mp hv S hS))

private theorem two_smul_sq_mem_gammaLie {M : Type} [AddCommGroup M] {x : M}
    (hx : (4 : ℤ) • x = 0) :
    (2 : ℤ) • (TensorAlgebra.ι ℤ x * TensorAlgebra.ι ℤ x) ∈ gammaLie ℤ M := by
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let p₂ : Equiv.Perm (Fin 2) →₀ ℤ := Finsupp.single 1 1 - Finsupp.single s 1
  have hp₂ : p₂ ∈ lieOperad ℤ 2 := by
    change permToTensor ℤ 2 p₂ ∈ freeLieSubmodule ℤ 2
    have heq : permToTensor ℤ 2 p₂ =
        TensorAlgebra.ι ℤ (Pi.single (0 : Fin 2) 1) *
          TensorAlgebra.ι ℤ (Pi.single (1 : Fin 2) 1) -
        TensorAlgebra.ι ℤ (Pi.single (1 : Fin 2) 1) *
          TensorAlgebra.ι ℤ (Pi.single (0 : Fin 2) 1) := by
      simp [p₂, s, permToTensor, List.ofFn_succ]
    rw [heq]
    exact bracket_mem_freeLie (iota_mem_freeLie 0) (iota_mem_freeLie 1)
  let v : PiTensorProduct ℤ (fun _ : Fin 2 => M) := PiTensorProduct.tprod ℤ (fun _ => x)
  have h2neg : (-(2 : ℤ)) • v = (2 : ℤ) • v := by
    apply eq_of_sub_eq_zero
    rw [← sub_smul, show (-(2 : ℤ) - 2) = -(4 : ℤ) by norm_num, neg_smul, neg_eq_zero]
    have h4v : (4 : ℤ) • v =
        PiTensorProduct.tprod ℤ (Function.update (fun _ : Fin 2 => x) 0 ((4 : ℤ) • x)) :=
      (by have hm :=
            ((PiTensorProduct.tprod ℤ).map_update_smul (fun _ : Fin 2 => x) 0 (4 : ℤ) x).symm;
          rwa [Function.update_eq_self] at hm)
    rw [h4v, hx, (PiTensorProduct.tprod ℤ).map_coord_zero 0 (Function.update_self 0 0 _)]
  let z0 : TensorProduct ℤ (lieOperad ℤ 2) (PiTensorProduct ℤ (fun _ : Fin 2 => M)) :=
    ⟨p₂, hp₂⟩ ⊗ₜ[ℤ] ((2 : ℤ) • v)
  have hz : z0 ∈ gammaLieArity ℤ M 2 := by
    refine (Submodule.mem_iInf _).mpr (fun τ => ?_)
    have hcases : τ = 1 ∨ τ = s := by
      have h2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := fun y => by
        have hy := y.2
        by_cases h0 : y.1 = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by omega))
      rcases h2 (τ 0) with ha | ha <;> rcases h2 (τ 1) with hb | hb
      · exact absurd (τ.injective (ha.trans hb.symm)) (Fin.ne_of_val_ne (by norm_num))
      · left; apply Equiv.ext; intro k; rcases h2 k with rfl | rfl
        · exact ha
        · exact hb
      · right; apply Equiv.ext; intro k; rcases h2 k with rfl | rfl
        · exact ha
        · exact hb
      · exact absurd (τ.injective (ha.trans hb.symm)) (Fin.ne_of_val_ne (by norm_num))
    rcases hcases with rfl | rfl
    · change diagPermAction ℤ M 2 1 (p₂ ⊗ₜ[ℤ] ((2 : ℤ) • v)) = p₂ ⊗ₜ[ℤ] ((2 : ℤ) • v)
      change Finsupp.lmapDomain ℤ ℤ ((1 : Equiv.Perm (Fin 2)) * ·) p₂ ⊗ₜ[ℤ]
        PiTensorProduct.reindex ℤ (fun _ : Fin 2 => M) 1 ((2 : ℤ) • v) = p₂ ⊗ₜ[ℤ] ((2 : ℤ) • v)
      have hp0 : Finsupp.lmapDomain ℤ ℤ ((1 : Equiv.Perm (Fin 2)) * ·) p₂ = p₂ := by
        simp only [p₂, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, one_mul]
      have hv0 : PiTensorProduct.reindex ℤ (fun _ : Fin 2 => M) 1 ((2 : ℤ) • v) = (2 : ℤ) • v := by
        rw [LinearEquiv.map_smul]; exact congrArg ((2 : ℤ) • ·) (PiTensorProduct.reindex_tprod 1 _)
      rw [hp0, hv0]
    · have hps : Finsupp.lmapDomain ℤ ℤ (s * ·) p₂ = -p₂ := by
        have hss : s * s = 1 := Equiv.ext (fun i => by fin_cases i <;> rfl)
        simp only [p₂, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, mul_one, hss]
        abel
      have hvs : PiTensorProduct.reindex ℤ (fun _ : Fin 2 => M) s ((2 : ℤ) • v) = (2 : ℤ) • v := by
        rw [LinearEquiv.map_smul]; exact congrArg ((2 : ℤ) • ·) (PiTensorProduct.reindex_tprod s _)
      change diagPermAction ℤ M 2 s (p₂ ⊗ₜ[ℤ] ((2 : ℤ) • v)) = p₂ ⊗ₜ[ℤ] ((2 : ℤ) • v)
      change (Finsupp.lmapDomain ℤ ℤ (s * ·) p₂) ⊗ₜ[ℤ]
        (PiTensorProduct.reindex ℤ (fun _ : Fin 2 => M) s ((2 : ℤ) • v)) = _
      rw [hps, hvs, TensorProduct.neg_tmul, ← TensorProduct.tmul_neg, ← neg_smul, h2neg]
  refine le_iSup (fun k => LinearMap.range (gammaLieArityToTensor ℤ M (k + 1))) 1 ⟨⟨z0, hz⟩, ?_⟩
  have hp1 : p₂ 1 = 1 := by
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ s := fun h => by
      have hv : (0 : ℕ) = 1 := congrArg (fun π : Equiv.Perm (Fin 2) => (π 0).1) h
      omega
    simp only [p₂, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
      sub_zero]
  change tensorPowerToAlgebra ℤ M 2 (p₂ 1 • ((2 : ℤ) • v)) = _
  rw [hp1, one_smul, map_smul]
  exact congrArg ((2 : ℤ) • ·) (by
    simp only [v, tensorPowerToAlgebra, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one])

private noncomputable def mkPerm4 (a b c d : Fin 4)
    (h : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![a, b, c, d] ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨fun y => by
      have hy : y ∈ ({a, b, c, d} : Finset (Fin 4)) := h.symm ▸ Finset.mem_univ y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩, rfl⟩)

private noncomputable def doubleBracketFinsupp (a b c : Fin 4)
    (h : ({(0 : Fin 4), a, b, c} : Finset (Fin 4)) = Finset.univ) :
    Equiv.Perm (Fin 4) →₀ ℤ :=
  Finsupp.single (mkPerm4 0 a b c h) 1 -
  Finsupp.single (mkPerm4 a 0 b c (by rw [← h]; ext y; simp; tauto)) 1 -
  Finsupp.single (mkPerm4 0 a c b (by rw [← h]; ext y; simp; tauto)) 1 +
  Finsupp.single (mkPerm4 a 0 c b (by rw [← h]; ext y; simp; tauto)) 1 -
  Finsupp.single (mkPerm4 b c 0 a (by rw [← h]; ext y; simp; tauto)) 1 +
  Finsupp.single (mkPerm4 c b 0 a (by rw [← h]; ext y; simp; tauto)) 1 +
  Finsupp.single (mkPerm4 b c a 0 (by rw [← h]; ext y; simp; tauto)) 1 -
  Finsupp.single (mkPerm4 c b a 0 (by rw [← h]; ext y; simp; tauto)) 1

private theorem doubleBracketFinsupp_mem_lieOperad (a b c : Fin 4)
    (h : ({(0 : Fin 4), a, b, c} : Finset (Fin 4)) = Finset.univ) :
    doubleBracketFinsupp a b c h ∈ lieOperad ℤ 4 := by
  change permToTensor ℤ 4 _ ∈ freeLieSubmodule ℤ 4
  let g : Fin 4 → TensorAlgebra ℤ (Fin 4 → ℤ) := fun i => TensorAlgebra.ι ℤ (Pi.single i 1)
  have hm : ∀ (u v w t : Fin 4) (hu : ({u, v, w, t} : Finset (Fin 4)) = Finset.univ),
      permToTensor ℤ 4 (Finsupp.single (mkPerm4 u v w t hu) 1) = g u * g v * g w * g t := by
    intro u v w t hu
    simp [permToTensor, mkPerm4, List.ofFn_succ, g, mul_assoc]
  have hexp : permToTensor ℤ 4 (doubleBracketFinsupp a b c h) =
      (g 0 * g a - g a * g 0) * (g b * g c - g c * g b) -
      (g b * g c - g c * g b) * (g 0 * g a - g a * g 0) := by
    simp only [doubleBracketFinsupp, map_sub, map_add, hm]
    noncomm_ring
  rw [hexp]
  exact bracket_mem_freeLie
    (bracket_mem_freeLie (iota_mem_freeLie 0) (iota_mem_freeLie a))
    (bracket_mem_freeLie (iota_mem_freeLie b) (iota_mem_freeLie c))

private theorem doubleBracketFinsupp_eq_zero (a b c : Fin 4)
    (h : ({(0 : Fin 4), a, b, c} : Finset (Fin 4)) = Finset.univ)
    (σ : Equiv.Perm (Fin 4))
    (hnot : ¬ (({σ 0, σ 1} : Finset (Fin 4)) = {0, a} ∨ ({σ 2, σ 3} : Finset (Fin 4)) = {0, a})) :
    doubleBracketFinsupp a b c h σ = 0 := by
  have hn1 : ¬ (σ 0 = 0 ∧ σ 1 = a) := fun hh => hnot (Or.inl (by rw [hh.1, hh.2]))
  have hn2 : ¬ (σ 0 = a ∧ σ 1 = 0) := fun hh =>
    hnot (Or.inl (by rw [hh.1, hh.2, Finset.pair_comm]))
  have hn3 : ¬ (σ 2 = 0 ∧ σ 3 = a) := fun hh => hnot (Or.inr (by rw [hh.1, hh.2]))
  have hn4 : ¬ (σ 2 = a ∧ σ 3 = 0) := fun hh =>
    hnot (Or.inr (by rw [hh.1, hh.2, Finset.pair_comm]))
  have hval : ∀ (u v w t : Fin 4) (hu : ({u, v, w, t} : Finset (Fin 4)) = Finset.univ),
      ((u = 0 ∧ v = a) ∨ (u = a ∧ v = 0) ∨ (w = 0 ∧ t = a) ∨ (w = a ∧ t = 0)) →
      Finsupp.single (mkPerm4 u v w t hu) (1 : ℤ) σ = 0 := by
    intro u v w t hu hcond
    rw [Finsupp.single_eq_of_ne]
    intro heq
    have e0 : σ 0 = u := congrArg (fun π : Equiv.Perm (Fin 4) => π 0) heq
    have e1 : σ 1 = v := congrArg (fun π : Equiv.Perm (Fin 4) => π 1) heq
    have e2 : σ 2 = w := congrArg (fun π : Equiv.Perm (Fin 4) => π 2) heq
    have e3 : σ 3 = t := congrArg (fun π : Equiv.Perm (Fin 4) => π 3) heq
    rcases hcond with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact hn1 ⟨e0.trans r1, e1.trans r2⟩
    · exact hn2 ⟨e0.trans r1, e1.trans r2⟩
    · exact hn3 ⟨e2.trans r1, e3.trans r2⟩
    · exact hn4 ⟨e2.trans r1, e3.trans r2⟩
  simp only [doubleBracketFinsupp, Finsupp.sub_apply, Finsupp.add_apply]
  rw [hval 0 a b c _ (Or.inl ⟨rfl, rfl⟩), hval a 0 b c _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    hval 0 a c b _ (Or.inl ⟨rfl, rfl⟩), hval a 0 c b _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    hval b c 0 a _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    hval c b 0 a _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    hval b c a 0 _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
    hval c b a 0 _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
  norm_num

private theorem doubleBracketFinsupp_pm (a b c : Fin 4)
    (h : ({(0 : Fin 4), a, b, c} : Finset (Fin 4)) = Finset.univ)
    (σ : Equiv.Perm (Fin 4))
    (hc : ({σ 0, σ 1} : Finset (Fin 4)) = {0, a} ∨ ({σ 2, σ 3} : Finset (Fin 4)) = {0, a}) :
    doubleBracketFinsupp a b c h σ = 1 ∨ doubleBracketFinsupp a b c h σ = -1 := by
  have hc3 : ∀ x y z : Fin 4, ({x, y, z} : Finset (Fin 4)).card ≤ 3 := fun x y z =>
    (Finset.card_insert_le x {y, z}).trans
      (Nat.add_le_add_right ((Finset.card_insert_le y {z}).trans (by simp)) 1)
  have hcard : ({(0 : Fin 4), a, b, c} : Finset (Fin 4)).card = 4 := by rw [h]; rfl
  have hdist : (0 : Fin 4) ≠ a ∧ (0 : Fin 4) ≠ b ∧ (0 : Fin 4) ≠ c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; have hle := hc3 0 b c; rw [Finset.insert_eq_of_mem (by simp)] at hcard; omega
    · rintro rfl; have hle := hc3 0 a c
      have heq : ({(0 : Fin 4), a, 0, c} : Finset (Fin 4)) = {0, a, c} := by
        ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq] at hcard; omega
    · rintro rfl; have hle := hc3 0 a b
      have heq : ({(0 : Fin 4), a, b, 0} : Finset (Fin 4)) = {0, a, b} := by
        ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq] at hcard; omega
    · rintro rfl; have hle := hc3 0 a c
      have heq : ({(0 : Fin 4), a, a, c} : Finset (Fin 4)) = {0, a, c} := by
        ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq] at hcard; omega
    · rintro rfl; have hle := hc3 0 a b
      have heq : ({(0 : Fin 4), a, b, a} : Finset (Fin 4)) = {0, a, b} := by
        ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq] at hcard; omega
    · rintro rfl; have hle := hc3 0 a b
      have heq : ({(0 : Fin 4), a, b, b} : Finset (Fin 4)) = {0, a, b} := by
        ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq] at hcard; omega
  rcases hdist with ⟨h0a, h0b, h0c, hab, hac, hbc⟩
  have hval : ∀ (u v w t : Fin 4) (hu : ({u, v, w, t} : Finset (Fin 4)) = Finset.univ),
      Finsupp.single (mkPerm4 u v w t hu) (1 : ℤ) σ =
        if σ 0 = u ∧ σ 1 = v ∧ σ 2 = w ∧ σ 3 = t then 1 else 0 := by
    intro u v w t hu
    rw [Finsupp.single_apply]
    by_cases he : mkPerm4 u v w t hu = σ
    · rw [if_pos he, if_pos ⟨(congrArg (fun π : Equiv.Perm (Fin 4) => π 0) he).symm,
        (congrArg (fun π : Equiv.Perm (Fin 4) => π 1) he).symm,
        (congrArg (fun π : Equiv.Perm (Fin 4) => π 2) he).symm,
        (congrArg (fun π : Equiv.Perm (Fin 4) => π 3) he).symm⟩]
    · rw [if_neg he, if_neg (fun ⟨e0, e1, e2, e3⟩ => he (by
        ext k; fin_cases k <;> simp [mkPerm4, e0, e1, e2, e3]))]
  have hpair : ∀ x y u v : Fin 4, u ≠ v →
      ({x, y} : Finset (Fin 4)) = {u, v} → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    intro x y u v huv hp
    have hu_in : u ∈ ({x, y} : Finset (Fin 4)) := hp.symm ▸ by simp
    have hv_in : v ∈ ({x, y} : Finset (Fin 4)) := hp.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
    · exact (huv rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (huv rfl).elim
  simp only [doubleBracketFinsupp, Finsupp.sub_apply, Finsupp.add_apply, hval]
  rcases hc with hp | hp
  · have hcp : ({σ 2, σ 3} : Finset (Fin 4)) = {b, c} := by
      ext y
      have huniv : y = 0 ∨ y = a ∨ y = b ∨ y = c := by
        have hy : y ∈ ({(0 : Fin 4), a, b, c} : Finset (Fin 4)) := by
          rw [h]; exact Finset.mem_univ y
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
      have h01 : y = 0 ∨ y = a ↔ y = σ 0 ∨ y = σ 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hp.symm y
      have hdisj : ¬ ((y = σ 0 ∨ y = σ 1) ∧ (y = σ 2 ∨ y = σ 3)) := by
        rintro ⟨e1 | e1, e2 | e2⟩ <;>
          exact Fin.ne_of_val_ne (by norm_num) (σ.injective (e1.symm.trans e2))
      have hall : (y = σ 0 ∨ y = σ 1) ∨ (y = σ 2 ∨ y = σ 3) := by
        rcases σ.surjective y with ⟨k, rfl⟩
        fin_cases k; exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr rfl);
          exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      have hdisj2 : ¬ ((y = 0 ∨ y = a) ∧ (y = b ∨ y = c)) := by
        rintro ⟨rfl | rfl, rfl | rfl⟩; exact h0b rfl; exact h0c rfl; exact hab rfl; exact hac rfl
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h23' => ?_, fun hbc' => ?_⟩
      · rcases huniv with rfl | rfl | rfl | rfl
        · exact (hdisj ⟨h01.mp (Or.inl rfl), h23'⟩).elim
        · exact (hdisj ⟨h01.mp (Or.inr rfl), h23'⟩).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hall with h01' | h23'
        · exact (hdisj2 ⟨h01.mpr h01', hbc'⟩).elim
        · exact h23'
    rcases hpair _ _ _ _ h0a hp with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      rcases hpair _ _ _ _ hbc hcp with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
      (rw [e0, e1, e2, e3]; simp only [and_self, h0a, h0a.symm, h0b, h0b.symm, h0c, h0c.symm,
        hab, hab.symm, hac, hac.symm, hbc, hbc.symm, false_and, and_false, ↓reduceIte]; norm_num)
  · have hcp : ({σ 0, σ 1} : Finset (Fin 4)) = {b, c} := by
      ext y
      have huniv : y = 0 ∨ y = a ∨ y = b ∨ y = c := by
        have hy : y ∈ ({(0 : Fin 4), a, b, c} : Finset (Fin 4)) := by
          rw [h]; exact Finset.mem_univ y
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
      have h23 : y = 0 ∨ y = a ↔ y = σ 2 ∨ y = σ 3 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hp.symm y
      have hdisj : ¬ ((y = σ 0 ∨ y = σ 1) ∧ (y = σ 2 ∨ y = σ 3)) := by
        rintro ⟨e1 | e1, e2 | e2⟩ <;>
          exact Fin.ne_of_val_ne (by norm_num) (σ.injective (e1.symm.trans e2))
      have hall : (y = σ 0 ∨ y = σ 1) ∨ (y = σ 2 ∨ y = σ 3) := by
        rcases σ.surjective y with ⟨k, rfl⟩
        fin_cases k; exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr rfl);
          exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      have hdisj2 : ¬ ((y = 0 ∨ y = a) ∧ (y = b ∨ y = c)) := by
        rintro ⟨rfl | rfl, rfl | rfl⟩; exact h0b rfl; exact h0c rfl; exact hab rfl; exact hac rfl
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h01' => ?_, fun hbc' => ?_⟩
      · rcases huniv with rfl | rfl | rfl | rfl
        · exact (hdisj ⟨h01', h23.mp (Or.inl rfl)⟩).elim
        · exact (hdisj ⟨h01', h23.mp (Or.inr rfl)⟩).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hall with h01' | h23'
        · exact h01'
        · exact (hdisj2 ⟨h23.mpr h23', hbc'⟩).elim
    rcases hpair _ _ _ _ h0a hp with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
      rcases hpair _ _ _ _ hbc hcp with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      (rw [e0, e1, e2, e3]; simp only [and_self, h0a, h0a.symm, h0b, h0b.symm, h0c, h0c.symm,
        hab, hab.symm, hac, hac.symm, hbc, hbc.symm, false_and, and_false, ↓reduceIte]; norm_num)

private theorem two_smul_pow4_mem_gammaLie {M : Type} [AddCommGroup M] {x : M}
    (hx : (4 : ℤ) • x = 0) :
    (2 : ℤ) • (TensorAlgebra.ι ℤ x ^ 4) ∈ gammaLie ℤ M := by
  have hu1 : ({(0 : Fin 4), 1, 2, 3} : Finset (Fin 4)) = Finset.univ := by
    ext k; fin_cases k <;> simp
  have hu2 : ({(0 : Fin 4), 2, 1, 3} : Finset (Fin 4)) = Finset.univ := by
    ext k; fin_cases k <;> simp
  have hu3 : ({(0 : Fin 4), 3, 1, 2} : Finset (Fin 4)) = Finset.univ := by
    ext k; fin_cases k <;> simp
  let p₄ : Equiv.Perm (Fin 4) →₀ ℤ :=
    doubleBracketFinsupp 1 2 3 hu1 +
    doubleBracketFinsupp 2 1 3 hu2 +
    doubleBracketFinsupp 3 1 2 hu3
  have hp₄ : p₄ ∈ lieOperad ℤ 4 :=
    Submodule.add_mem _
      (Submodule.add_mem _
        (doubleBracketFinsupp_mem_lieOperad 1 2 3 hu1)
        (doubleBracketFinsupp_mem_lieOperad 2 1 3 hu2))
      (doubleBracketFinsupp_mem_lieOperad 3 1 2 hu3)
  have hp₄_pm : ∀ σ : Equiv.Perm (Fin 4), p₄ σ = 1 ∨ p₄ σ = -1 := by
    intro σ
    let Q : Fin 4 → Prop := fun a =>
      ({σ 0, σ 1} : Finset (Fin 4)) = {0, a} ∨ ({σ 2, σ 3} : Finset (Fin 4)) = {0, a}
    have hex : ∃ a : Fin 4, a ≠ 0 ∧ Q a := by
      rcases σ.surjective 0 with ⟨k, hk⟩
      fin_cases k
      · exact ⟨σ 1, fun h => Fin.ne_of_val_ne (by norm_num) (σ.injective (h.trans hk.symm)),
          Or.inl (by dsimp at hk; rw [hk])⟩
      · exact ⟨σ 0, fun h => Fin.ne_of_val_ne (by norm_num) (σ.injective (h.trans hk.symm)),
          Or.inl (by dsimp at hk; rw [hk, Finset.pair_comm])⟩
      · exact ⟨σ 3, fun h => Fin.ne_of_val_ne (by norm_num) (σ.injective (h.trans hk.symm)),
          Or.inr (by dsimp at hk; rw [hk])⟩
      · exact ⟨σ 2, fun h => Fin.ne_of_val_ne (by norm_num) (σ.injective (h.trans hk.symm)),
          Or.inr (by dsimp at hk; rw [hk, Finset.pair_comm])⟩
    have huniq : ∀ a b : Fin 4, a ≠ 0 → Q a → Q b → a = b := by
      intro a b ha hpa hpb
      have hsame : ({(0 : Fin 4), a} : Finset (Fin 4)) = {0, b} := by
        rcases hpa with h1 | h1 <;> rcases hpb with h2 | h2
        · exact h1.symm.trans h2
        · exfalso
          have h01 : (0 : Fin 4) ∈ ({σ 0, σ 1} : Finset (Fin 4)) := h1.symm ▸ by simp
          have h23 : (0 : Fin 4) ∈ ({σ 2, σ 3} : Finset (Fin 4)) := h2.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h01 h23
          rcases h01 with e1 | e1 <;> rcases h23 with e2 | e2 <;>
            exact Fin.ne_of_val_ne (by norm_num) (σ.injective (e1.symm.trans e2))
        · exfalso
          have h23 : (0 : Fin 4) ∈ ({σ 2, σ 3} : Finset (Fin 4)) := h1.symm ▸ by simp
          have h01 : (0 : Fin 4) ∈ ({σ 0, σ 1} : Finset (Fin 4)) := h2.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h01 h23
          rcases h01 with e1 | e1 <;> rcases h23 with e2 | e2 <;>
            exact Fin.ne_of_val_ne (by norm_num) (σ.injective (e1.symm.trans e2))
        · exact h1.symm.trans h2
      have hain : a ∈ ({(0 : Fin 4), b} : Finset (Fin 4)) := hsame ▸ by simp
      simpa [ha] using hain
    rcases hex with ⟨a, ha0, hpa⟩
    simp only [p₄, Finsupp.add_apply]
    fin_cases a
    · exact (ha0 rfl).elim
    · rw [doubleBracketFinsupp_eq_zero 2 1 3 hu2 σ
          (fun h => Fin.ne_of_val_ne (by norm_num)
            (huniq 1 2 (Fin.ne_of_val_ne (by norm_num)) hpa h)),
        doubleBracketFinsupp_eq_zero 3 1 2 hu3 σ
          (fun h => Fin.ne_of_val_ne (by norm_num)
            (huniq 1 3 (Fin.ne_of_val_ne (by norm_num)) hpa h)),
        add_zero, add_zero]
      exact doubleBracketFinsupp_pm 1 2 3 hu1 σ hpa
    · rw [doubleBracketFinsupp_eq_zero 1 2 3 hu1 σ
          (fun h => Fin.ne_of_val_ne (by norm_num)
            (huniq 2 1 (Fin.ne_of_val_ne (by norm_num)) hpa h)),
        doubleBracketFinsupp_eq_zero 3 1 2 hu3 σ
          (fun h => Fin.ne_of_val_ne (by norm_num)
            (huniq 2 3 (Fin.ne_of_val_ne (by norm_num)) hpa h)),
        zero_add, add_zero]
      exact doubleBracketFinsupp_pm 2 1 3 hu2 σ hpa
    · rw [doubleBracketFinsupp_eq_zero 1 2 3 hu1 σ
          (fun h => Fin.ne_of_val_ne (by norm_num)
            (huniq 3 1 (Fin.ne_of_val_ne (by norm_num)) hpa h)),
        doubleBracketFinsupp_eq_zero 2 1 3 hu2 σ
          (fun h => Fin.ne_of_val_ne (by norm_num)
            (huniq 3 2 (Fin.ne_of_val_ne (by norm_num)) hpa h)),
        zero_add, zero_add]
      exact doubleBracketFinsupp_pm 3 1 2 hu3 σ hpa
  let v : PiTensorProduct ℤ (fun _ : Fin 4 => M) := PiTensorProduct.tprod ℤ (fun _ => x)
  have h2neg : (-(2 : ℤ)) • v = (2 : ℤ) • v := by
    apply eq_of_sub_eq_zero
    rw [← sub_smul, show (-(2 : ℤ) - 2) = -(4 : ℤ) by norm_num, neg_smul, neg_eq_zero]
    have h4v : (4 : ℤ) • v =
        PiTensorProduct.tprod ℤ (Function.update (fun _ : Fin 4 => x) 0 ((4 : ℤ) • x)) :=
      (by have hm :=
            ((PiTensorProduct.tprod ℤ).map_update_smul (fun _ : Fin 4 => x) 0 (4 : ℤ) x).symm;
          rwa [Function.update_eq_self] at hm)
    rw [h4v, hx, (PiTensorProduct.tprod ℤ).map_coord_zero 0 (Function.update_self 0 0 _)]
  have hsum : p₄ ⊗ₜ[ℤ] ((2 : ℤ) • v) =
      ∑ σ : Equiv.Perm (Fin 4), Finsupp.single σ (1 : ℤ) ⊗ₜ[ℤ] ((2 : ℤ) • v) := by
    have hp : p₄ = ∑ σ : Equiv.Perm (Fin 4), p₄ σ • Finsupp.single σ (1 : ℤ) := by
      conv_lhs => rw [← Finsupp.univ_sum_single p₄]
      exact Finset.sum_congr rfl (fun σ _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one])
    conv_lhs => rw [hp]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [TensorProduct.smul_tmul]
    rcases hp₄_pm σ with hs | hs
    · rw [hs, one_smul]
    · rw [hs, neg_one_smul, ← neg_smul, h2neg]
  let z0 : TensorProduct ℤ (lieOperad ℤ 4) (PiTensorProduct ℤ (fun _ : Fin 4 => M)) :=
    ⟨p₄, hp₄⟩ ⊗ₜ[ℤ] ((2 : ℤ) • v)
  have hz : z0 ∈ gammaLieArity ℤ M 4 := by
    refine (Submodule.mem_iInf _).mpr (fun τ => ?_)
    change diagPermAction ℤ M 4 τ (p₄ ⊗ₜ[ℤ] ((2 : ℤ) • v)) = p₄ ⊗ₜ[ℤ] ((2 : ℤ) • v)
    simp only [hsum, map_sum, diagPermAction, TensorProduct.map_tmul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, LinearEquiv.coe_coe, map_smul,
      v, PiTensorProduct.reindex_tprod]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)
  refine le_iSup (fun k => LinearMap.range (gammaLieArityToTensor ℤ M (k + 1))) 3 ⟨⟨z0, hz⟩, ?_⟩
  have hp1 : p₄ 1 = 1 := by
    have h12 : doubleBracketFinsupp 2 1 3 hu2 1 = 0 :=
      doubleBracketFinsupp_eq_zero 2 1 3 hu2 1 (by
        rintro (h | h)
        · have : (2 : Fin 4) ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)) := h.symm ▸ by simp
          rcases Finset.mem_insert.mp this with e | e
          · exact Fin.ne_of_val_ne (by norm_num) e
          · exact Fin.ne_of_val_ne (by norm_num) (Finset.mem_singleton.mp e)
        · have : (0 : Fin 4) ∈ ({(2 : Fin 4), 3} : Finset (Fin 4)) := h.symm ▸ by simp
          rcases Finset.mem_insert.mp this with e | e
          · exact Fin.ne_of_val_ne (by norm_num) e
          · exact Fin.ne_of_val_ne (by norm_num) (Finset.mem_singleton.mp e))
    have h13 : doubleBracketFinsupp 3 1 2 hu3 1 = 0 :=
      doubleBracketFinsupp_eq_zero 3 1 2 hu3 1 (by
        rintro (h | h)
        · have : (3 : Fin 4) ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)) := h.symm ▸ by simp
          rcases Finset.mem_insert.mp this with e | e
          · exact Fin.ne_of_val_ne (by norm_num) e
          · exact Fin.ne_of_val_ne (by norm_num) (Finset.mem_singleton.mp e)
        · have : (0 : Fin 4) ∈ ({(2 : Fin 4), 3} : Finset (Fin 4)) := h.symm ▸ by simp
          rcases Finset.mem_insert.mp this with e | e
          · exact Fin.ne_of_val_ne (by norm_num) e
          · exact Fin.ne_of_val_ne (by norm_num) (Finset.mem_singleton.mp e))
    have hmk : ∀ (u v w t : Fin 4) (hu : ({u, v, w, t} : Finset (Fin 4)) = Finset.univ),
        Finsupp.single (mkPerm4 u v w t hu) (1 : ℤ) 1 =
          if u = 0 ∧ v = 1 ∧ w = 2 ∧ t = 3 then 1 else 0 := by
      intro u v w t hu
      rw [Finsupp.single_apply]
      by_cases hc : mkPerm4 u v w t hu = 1
      · rw [if_pos hc, if_pos ⟨congrArg (fun π : Equiv.Perm (Fin 4) => π 0) hc,
          congrArg (fun π : Equiv.Perm (Fin 4) => π 1) hc,
          congrArg (fun π : Equiv.Perm (Fin 4) => π 2) hc,
          congrArg (fun π : Equiv.Perm (Fin 4) => π 3) hc⟩]
      · rw [if_neg hc, if_neg (fun ⟨e0, e1, e2, e3⟩ => hc (by
          ext k; fin_cases k <;> simp [mkPerm4, e0, e1, e2, e3]))]
    simp only [p₄, Finsupp.add_apply, h12, h13, add_zero]
    simp [doubleBracketFinsupp, hmk]
  simp only [gammaLieArityToTensor, LinearMap.comp_apply, Submodule.coe_subtype, z0,
    TensorProduct.map_tmul, LinearMap.id_apply, Finsupp.lapply_apply, hp1,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul, map_smul, v,
    tensorPowerToAlgebra, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, pow_succ, pow_zero, one_mul, mul_assoc]

/- Section 4: The order-8 divided-power Lie algebra L = ZMod 4 x (ZMod 4)[2] -/

private def deg1End {M : Type} [AddCommGroup M] (x : M) : Module.End ℤ (ℤ × M) where
  toFun p := (0, p.1 • x)
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [mul_smul]

private noncomputable def deg1Alg (M : Type) [AddCommGroup M] :
    TensorAlgebra ℤ M →ₐ[ℤ] Module.End ℤ (ℤ × M) :=
  TensorAlgebra.lift ℤ
    { toFun := deg1End
      map_add' := fun _ _ => by ext p <;> simp [deg1End, smul_add]
      map_smul' := fun r _ => by ext p <;> simp [deg1End] }

private noncomputable def deg1Proj (M : Type) [AddCommGroup M] :
    TensorAlgebra ℤ M →ₗ[ℤ] M where
  toFun w := ((deg1Alg M w) (1, 0)).2
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private theorem deg1Proj_one (M : Type) [AddCommGroup M] : deg1Proj M 1 = 0 := by simp [deg1Proj]

private theorem deg1Proj_iota {M : Type} [AddCommGroup M] (x : M) :
    deg1Proj M (TensorAlgebra.ι ℤ x) = x := by
  simp [deg1Proj, deg1Alg, deg1End]

private theorem deg1Alg_fst_one (M : Type) [AddCommGroup M] :
    ((deg1Alg M 1) (1, 0)).1 = 1 := by simp

private theorem deg1Alg_fst_iota {M : Type} [AddCommGroup M] (x : M) :
    ((deg1Alg M (TensorAlgebra.ι ℤ x)) (1, 0)).1 = 0 := by
  simp [deg1Alg, deg1End]

private theorem deg1Alg_apply_pair {M : Type} [AddCommGroup M] (u : TensorAlgebra ℤ M)
    (r : ℤ) (y : M) :
    (deg1Alg M u) (r, y) =
      (r * ((deg1Alg M u) (1, 0)).1,
        r • deg1Proj M u + ((deg1Alg M u) (1, 0)).1 • y) := by
  revert r y
  refine TensorAlgebra.induction (M := M)
    (C := fun u => ∀ (r : ℤ) (y : M), (deg1Alg M u) (r, y) =
      (r * ((deg1Alg M u) (1, 0)).1, r • deg1Proj M u + ((deg1Alg M u) (1, 0)).1 • y))
    (fun c r y => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, deg1Proj_one, smul_zero,
        smul_zero, zero_add]
      exact Prod.ext (by dsimp; ring) (by dsimp; rw [mul_one]))
    (fun x r y => by simp [deg1Alg, deg1End, deg1Proj_iota])
    (fun a b ha hb r y => by
      have hdp : deg1Proj M (a * b) =
          ((deg1Alg M b) (1, 0)).1 • deg1Proj M a + ((deg1Alg M a) (1, 0)).1 • deg1Proj M b := by
        change ((deg1Alg M (a * b)) (1, 0)).2 = _
        rw [map_mul, Module.End.mul_apply, hb 1 0, one_mul, one_smul, smul_zero, add_zero, ha]
      have hfp : ((deg1Alg M (a * b)) (1, 0)).1 =
          ((deg1Alg M b) (1, 0)).1 * ((deg1Alg M a) (1, 0)).1 := by
        rw [map_mul, Module.End.mul_apply, hb 1 0, one_mul, one_smul, smul_zero, add_zero, ha]
      rw [hdp, hfp, map_mul, Module.End.mul_apply, hb r y, ha]
      apply Prod.ext
      · dsimp; ring
      · dsimp; simp only [smul_add, smul_smul, mul_comm, add_assoc])
    (fun a b ha hb r y => by
      rw [map_add, LinearMap.add_apply, ha r y, hb r y, map_add]
      ext
      · change r * ((deg1Alg M a) (1, 0)).1 + r * ((deg1Alg M b) (1, 0)).1 =
          r * (((deg1Alg M a) (1, 0)).1 + ((deg1Alg M b) (1, 0)).1); ring
      · change (r • deg1Proj M a + ((deg1Alg M a) (1, 0)).1 • y) +
          (r • deg1Proj M b + ((deg1Alg M b) (1, 0)).1 • y) =
          r • (deg1Proj M a + deg1Proj M b) +
          (((deg1Alg M a) (1, 0)).1 + ((deg1Alg M b) (1, 0)).1) • y
        simp only [smul_add, add_smul]; abel) u

private theorem deg1Alg_fst_mul {M : Type} [AddCommGroup M] (u v : TensorAlgebra ℤ M) :
    ((deg1Alg M (u * v)) (1, 0)).1 = ((deg1Alg M u) (1, 0)).1 * ((deg1Alg M v) (1, 0)).1 := by
  simp only [map_mul, Module.End.mul_apply]
  rw [deg1Alg_apply_pair u ((deg1Alg M v) (1, 0)).1 ((deg1Alg M v) (1, 0)).2]
  exact mul_comm _ _

private theorem deg1Proj_mul {M : Type} [AddCommGroup M] (u v : TensorAlgebra ℤ M) :
    deg1Proj M (u * v) =
      ((deg1Alg M v) (1, 0)).1 • deg1Proj M u + ((deg1Alg M u) (1, 0)).1 • deg1Proj M v := by
  simp only [deg1Proj, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Module.End.mul_apply]
  rw [deg1Alg_apply_pair]
  rfl

private theorem deg1Alg_fst_gammaLie {M : Type} [AddCommGroup M] (w : gammaLie ℤ M) :
    ((deg1Alg M w.1) (1, 0)).1 = 0 := by
  let aug : TensorAlgebra ℤ M →ₗ[ℤ] ℤ :=
    { toFun := fun u => ((deg1Alg M u) (1, 0)).1
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  have hle : gammaLie ℤ M ≤ LinearMap.ker aug := by
    refine iSup_le (fun k => ?_)
    rintro _ ⟨z, rfl⟩
    let n := k + 1
    set v := extractCoord ℤ M n 1 (TensorProduct.map (lieOperad ℤ n).subtype LinearMap.id z.1)
    have hcomp : aug.comp (tensorPowerToAlgebra ℤ M n) = 0 :=
      PiTensorProduct.ext (MultilinearMap.ext (fun x => by
        change ((deg1Alg M (tensorPowerToAlgebra ℤ M n (PiTensorProduct.tprod ℤ x))) (1, 0)).1 = 0
        rw [tensorPowerToAlgebra, PiTensorProduct.lift.tprod,
          MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
          List.ofFn_succ, List.prod_cons, deg1Alg_fst_mul, deg1Alg_fst_iota, zero_mul]))
    have hga : gammaLieArityToTensor ℤ M n z = tensorPowerToAlgebra ℤ M n v := by
      let f1 : TensorProduct ℤ (lieOperad ℤ n) (PiTensorProduct ℤ (fun _ : Fin n => M)) →ₗ[ℤ]
          PiTensorProduct ℤ (fun _ : Fin n => M) :=
        (TensorProduct.lid ℤ (PiTensorProduct ℤ (fun _ : Fin n => M))).toLinearMap.comp
          (TensorProduct.map ((Finsupp.lapply (1 : Equiv.Perm (Fin n))).comp
            (lieOperad ℤ n).subtype) LinearMap.id)
      let f2 : TensorProduct ℤ (lieOperad ℤ n) (PiTensorProduct ℤ (fun _ : Fin n => M)) →ₗ[ℤ]
          PiTensorProduct ℤ (fun _ : Fin n => M) :=
        (extractCoord ℤ M n 1).comp (TensorProduct.map (lieOperad ℤ n).subtype LinearMap.id)
      exact congrArg (tensorPowerToAlgebra ℤ M n)
        (LinearMap.congr_fun (TensorProduct.ext' (fun _ _ => rfl) : f1 = f2) z.1)
    rw [LinearMap.mem_ker]
    have hga' : gammaLieArityToTensor ℤ M (k + 1) z = tensorPowerToAlgebra ℤ M n v := hga
    rw [hga']
    exact LinearMap.congr_fun hcomp v
  exact hle w.2

private theorem deg1Proj_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (w : TensorAlgebra ℤ M) :
    deg1Proj N (tensorAlgebraMap ℤ f w) = f (deg1Proj M w) := by
  have hboth : ((deg1Alg N (tensorAlgebraMap ℤ f w)) (1, 0)).1 = ((deg1Alg M w) (1, 0)).1 ∧
      deg1Proj N (tensorAlgebraMap ℤ f w) = f (deg1Proj M w) := by
    refine TensorAlgebra.induction (M := M)
      (C := fun w =>
        ((deg1Alg N (tensorAlgebraMap ℤ f w)) (1, 0)).1 = ((deg1Alg M w) (1, 0)).1 ∧
        deg1Proj N (tensorAlgebraMap ℤ f w) = f (deg1Proj M w))
      (fun r => ⟨by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_smul,
          LinearMap.smul_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_fst,
          deg1Alg_fst_one, deg1Alg_fst_one],
        by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_smul,
          deg1Proj_one, deg1Proj_one, smul_zero, smul_zero, map_zero]⟩)
      (fun x => by simp [tensorAlgebraMap, deg1Proj_iota, deg1Alg_fst_iota])
      (fun a b ha hb => ⟨by rw [map_mul, deg1Alg_fst_mul, deg1Alg_fst_mul, ha.1, hb.1],
        by rw [map_mul, deg1Proj_mul, deg1Proj_mul, ha.1, hb.1, ha.2, hb.2, map_add,
          map_smul, map_smul]⟩)
      (fun a b ha hb => ⟨by simp [map_add, ha.1, hb.1], by simp [map_add, ha.2, hb.2]⟩) w
  exact hboth.2

private theorem deg1Proj_flatten {M : Type} [AddCommGroup M]
    (W : TensorAlgebra ℤ (gammaLie ℤ M)) :
    deg1Proj M (gammaLieFlatten ℤ M W) = deg1Proj M (deg1Proj (gammaLie ℤ M) W).1 := by
  have hboth :
      ((deg1Alg M (gammaLieFlatten ℤ M W)) (1, 0)).1 = ((deg1Alg (gammaLie ℤ M) W) (1, 0)).1 ∧
      deg1Proj M (gammaLieFlatten ℤ M W) = deg1Proj M (deg1Proj (gammaLie ℤ M) W).1 := by
    refine TensorAlgebra.induction (M := gammaLie ℤ M)
      (C := fun s =>
        ((deg1Alg M (gammaLieFlatten ℤ M s)) (1, 0)).1 = ((deg1Alg (gammaLie ℤ M) s) (1, 0)).1 ∧
        deg1Proj M (gammaLieFlatten ℤ M s) = deg1Proj M (deg1Proj (gammaLie ℤ M) s).1)
      (fun r => ⟨by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_smul,
          LinearMap.smul_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_fst,
          deg1Alg_fst_one, deg1Alg_fst_one],
        by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_smul,
          deg1Proj_one, deg1Proj_one, smul_zero, smul_zero, Submodule.coe_zero, map_zero]⟩)
      (fun u => by simp [gammaLieFlatten, deg1Proj_iota, deg1Alg_fst_iota, deg1Alg_fst_gammaLie u])
      (fun a b ha hb => ⟨by rw [map_mul, deg1Alg_fst_mul, deg1Alg_fst_mul, ha.1, hb.1],
        by rw [map_mul, deg1Proj_mul, deg1Proj_mul, ha.1, hb.1, ha.2, hb.2,
          Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
          map_add, map_smul, map_smul]⟩)
      (fun a b ha hb => ⟨by simp [map_add, ha.1, hb.1], by simp [map_add, ha.2, hb.2]⟩) W
  exact hboth.2

private def z4Shift (c : ZMod 4) : Module.End ℤ (Fin 5 → ZMod 4) where
  toFun v k := if hk : 0 < k.1 then c * v ⟨k.1 - 1, by omega⟩ else 0
  map_add' u v := by ext k; dsimp; split_ifs <;> simp [mul_add]
  map_smul' r v := by ext k; dsimp; split_ifs <;> simp [zsmul_eq_mul, mul_left_comm]

private noncomputable def z4TruncAlg :
    TensorAlgebra ℤ (ZMod 4) →ₐ[ℤ] Module.End ℤ (Fin 5 → ZMod 4) :=
  TensorAlgebra.lift ℤ
    { toFun := z4Shift
      map_add' := fun a b => LinearMap.ext (fun v => funext (fun k => by
        change z4Shift (a + b) v k = z4Shift a v k + z4Shift b v k
        dsimp [z4Shift]; split_ifs <;> simp [add_mul]))
      map_smul' := fun r a => LinearMap.ext (fun v => funext (fun k => by
        change z4Shift (r • a) v k = r • z4Shift a v k
        dsimp [z4Shift]; split_ifs <;> simp [zsmul_eq_mul, mul_assoc])) }

private noncomputable def z4Coeff (k : Fin 5) : TensorAlgebra ℤ (ZMod 4) →ₗ[ℤ] ZMod 4 where
  toFun u := (z4TruncAlg u) (Pi.single 0 1) k
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private theorem z4TruncAlg_shift_basis (u : TensorAlgebra ℤ (ZMod 4)) (j k : Fin 5) :
    (z4TruncAlg u) (Pi.single j 1) k =
      if h : j.1 ≤ k.1 then z4Coeff ⟨k.1 - j.1, by omega⟩ u else 0 := by
  revert j k
  refine TensorAlgebra.induction (M := ZMod 4)
    (C := fun u => ∀ j k : Fin 5, (z4TruncAlg u) (Pi.single j 1) k =
      if h : j.1 ≤ k.1 then z4Coeff ⟨k.1 - j.1, by omega⟩ u else 0)
    (fun r j k => by
      rw [Algebra.algebraMap_eq_smul_one]
      have hL : (z4TruncAlg (r • 1)) (Pi.single j 1) k =
          r • (Pi.single j (1 : ZMod 4) : Fin 5 → ZMod 4) k := by
        rw [map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply]
      have hR : ∀ m : Fin 5, z4Coeff m (r • 1) =
          r • (Pi.single 0 (1 : ZMod 4) : Fin 5 → ZMod 4) m := fun m => by
        change (z4TruncAlg (r • 1)) (Pi.single 0 1) m = _
        rw [map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply]
      rw [hL]; simp only [hR]
      by_cases hjk : j.1 ≤ k.1
      · rw [dif_pos hjk]
        by_cases heq : k.1 = j.1
        · have hjkeq : k = j := Fin.ext heq
          have h0eq : (⟨k.1 - j.1, by omega⟩ : Fin 5) = 0 := Fin.ext (by dsimp; omega)
          have h1 : (Pi.single j (1 : ZMod 4) : Fin 5 → ZMod 4) k = 1 :=
            hjkeq ▸ Pi.single_eq_same j 1
          rw [h0eq, h1, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (fun h => heq (congrArg Fin.val h)),
            Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · rw [dif_neg hjk, Pi.single_eq_of_ne (fun h => hjk (le_of_eq (congrArg Fin.val h).symm)),
          smul_zero])
    (fun c j k => by
      simp only [z4TruncAlg, z4Coeff, TensorAlgebra.lift_ι_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      dsimp only [z4Shift, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : k.1 = j.1 + 1
      · have hk0 : 0 < k.1 := by omega
        have hjk : j.1 ≤ k.1 := by omega
        have hkj0 : 0 < k.1 - j.1 := by omega
        have he1 : (⟨k.1 - 1, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
        have he2 : (⟨k.1 - j.1 - 1, by omega⟩ : Fin 5) = 0 := Fin.ext (by dsimp; omega)
        rw [dif_pos hk0, dif_pos hjk, dif_pos hkj0, he1, he2, Pi.single_eq_same,
          Pi.single_eq_same]
      · have hL0 : (if hk : 0 < k.1 then c * (Pi.single j (1 : ZMod 4) : Fin 5 → ZMod 4)
            ⟨k.1 - 1, by omega⟩ else 0) = 0 := by
          split_ifs with hk
          · rw [Pi.single_eq_of_ne (fun he => h1 (by
              have := congrArg Fin.val he; dsimp at this; omega)), mul_zero]
          · rfl
        rw [hL0]
        split_ifs with hjk hkj0
        · rw [Pi.single_eq_of_ne (fun he => h1 (by
            have := congrArg Fin.val he; dsimp at this; omega)), mul_zero]
        · rfl
        · rfl)
    (fun a b ha hb j k => by
      have hv : ∀ t : Fin 5, (z4TruncAlg b) (Pi.single t 1) =
          ∑ m : Fin 5, ((z4TruncAlg b) (Pi.single t 1) m) • Pi.single m (1 : ZMod 4) := by
        intro t; ext m; simp [Pi.single_apply]
      have hsmul : ∀ (c : ZMod 4) (w : Fin 5 → ZMod 4) (m : Fin 5),
          (z4TruncAlg a) (c • w) m = c * (z4TruncAlg a) w m := by
        intro c w m
        have hc : (c.val : ℤ) • w = c • w := by ext i; simp [zsmul_eq_mul]
        have hms := congrFun (LinearMap.map_smul (z4TruncAlg a) (c.val : ℤ) w) m
        rw [hc] at hms
        rw [hms, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [map_mul, Module.End.mul_apply, z4Coeff, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hv j, map_sum, Finset.sum_apply]
      simp_rw [hsmul, ha, hb]
      by_cases hjk : j.1 ≤ k.1
      · rw [dif_pos hjk]
        conv_rhs => rw [hv 0, map_sum, Finset.sum_apply]
        simp_rw [hsmul, ha, hb]
        have hsplitL : ∑ m : Fin 5,
            (if h : j.1 ≤ m.1 then z4Coeff ⟨m.1 - j.1, by omega⟩ b else 0) *
              (if h : m.1 ≤ k.1 then z4Coeff ⟨k.1 - m.1, by omega⟩ a else 0) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin 5 => j.1 ≤ m.1 ∧ m.1 ≤ k.1),
              z4Coeff ⟨m.1 - j.1, by omega⟩ b * z4Coeff ⟨k.1 - m.1, by omega⟩ a := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          by_cases h1 : j.1 ≤ m.1 <;> by_cases h2 : m.1 ≤ k.1 <;> simp [h1, h2]
        have hsplitR : ∑ t : Fin 5,
            (if h : (0 : Fin 5).1 ≤ t.1 then
              z4Coeff ⟨t.1 - (0 : Fin 5).1, by omega⟩ b else 0) *
              (if h : t.1 ≤ (⟨k.1 - j.1, by omega⟩ : Fin 5).1 then
                z4Coeff ⟨(⟨k.1 - j.1, by omega⟩ : Fin 5).1 - t.1, by omega⟩ a else 0) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin 5 => t.1 ≤ k.1 - j.1),
              z4Coeff t b * z4Coeff ⟨(k.1 - j.1) - t.1, by omega⟩ a := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          by_cases ht : t.1 ≤ k.1 - j.1 <;> simp [ht]
        rw [hsplitL, hsplitR]
        refine Finset.sum_bij (fun m _ => ⟨m.1 - j.1, by omega⟩)
          (fun m hm => by
            have := (Finset.mem_filter.mp hm).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun m1 hm1 m2 hm2 heq => by
            have := (Finset.mem_filter.mp hm1).2
            have := (Finset.mem_filter.mp hm2).2
            have hv' := congrArg Fin.val heq; dsimp at hv'
            exact Fin.ext (by omega))
          (fun t ht => by
            have := (Finset.mem_filter.mp ht).2
            exact ⟨⟨j.1 + t.1, by have := k.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
          (fun m hm => by
            have := (Finset.mem_filter.mp hm).2
            have he : (⟨(k.1 - j.1) - (m.1 - j.1), by omega⟩ : Fin 5) =
                ⟨k.1 - m.1, by omega⟩ := Fin.ext (by dsimp; omega)
            dsimp only; rw [he])
      · rw [dif_neg hjk]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        by_cases hjm : j.1 ≤ m.1
        · have hmk : ¬ m.1 ≤ k.1 := by omega
          simp [hjm, hmk]
        · simp [hjm])
    (fun a b ha hb j k => by
      rw [map_add, LinearMap.add_apply, Pi.add_apply, ha j k, hb j k]
      split_ifs <;> simp [map_add]) u

private theorem z4Coeff_mul (k : Fin 5) (u v : TensorAlgebra ℤ (ZMod 4)) :
    z4Coeff k (u * v) =
      ∑ i : Fin 5, if h : i.1 ≤ k.1 then
        z4Coeff ⟨k.1 - i.1, by omega⟩ u * z4Coeff i v else 0 := by
  have hv : (z4TruncAlg v) (Pi.single 0 1) =
      ∑ i : Fin 5, (z4Coeff i v) • Pi.single i (1 : ZMod 4) := by
    ext i; simp [Pi.single_apply, z4Coeff]
  have hsmul : ∀ (c : ZMod 4) (w : Fin 5 → ZMod 4),
      (z4TruncAlg u) (c • w) k = c * (z4TruncAlg u) w k := by
    intro c w
    have hc : (c.val : ℤ) • w = c • w := by ext i; simp [zsmul_eq_mul]
    have hms := congrFun (LinearMap.map_smul (z4TruncAlg u) (c.val : ℤ) w) k
    rw [hc] at hms; rw [hms, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  change (z4TruncAlg (u * v)) (Pi.single 0 1) k = _
  rw [map_mul, Module.End.mul_apply, hv, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hsmul, z4TruncAlg_shift_basis u i k]
  split_ifs
  · exact mul_comm _ _
  · exact mul_zero _

private theorem z4Coeff_one (k : Fin 5) : z4Coeff k 1 = if k = 0 then 1 else 0 := by
  fin_cases k <;> simp [z4Coeff]

private theorem z4Coeff_iota (k : Fin 5) (c : ZMod 4) :
    z4Coeff k (TensorAlgebra.ι ℤ c) = if k = 1 then c else 0 := by
  fin_cases k <;> simp [z4Coeff, z4TruncAlg, z4Shift]

private theorem z4Coeff1_eq_deg1Proj (u : TensorAlgebra ℤ (ZMod 4)) :
    z4Coeff 1 u = deg1Proj (ZMod 4) u := by
  have hboth : z4Coeff 0 u = (((deg1Alg (ZMod 4) u) (1, 0)).1 : ZMod 4) ∧
      z4Coeff 1 u = deg1Proj (ZMod 4) u := by
    refine TensorAlgebra.induction (M := ZMod 4)
      (C := fun u => z4Coeff 0 u = (((deg1Alg (ZMod 4) u) (1, 0)).1 : ZMod 4) ∧
        z4Coeff 1 u = deg1Proj (ZMod 4) u)
      (fun r => ⟨by rw [Algebra.algebraMap_eq_smul_one, map_smul, z4Coeff_one,
          if_pos rfl, zsmul_eq_mul, mul_one, map_smul, LinearMap.smul_apply,
          Prod.smul_fst, deg1Alg_fst_one, smul_eq_mul, mul_one],
        by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, z4Coeff_one,
          deg1Proj_one]; simp⟩)
      (fun c => by simp [z4Coeff_iota, deg1Proj_iota, deg1Alg_fst_iota])
      (fun a b ha hb => by
        refine ⟨?_, ?_⟩
        · rw [z4Coeff_mul, deg1Alg_fst_mul]
          simp [ha.1, hb.1]
        · rw [z4Coeff_mul, deg1Proj_mul]
          simp [Fin.sum_univ_five, ha.1, hb.1, ha.2, hb.2, zsmul_eq_mul]
          ring)
      (fun a b ha hb => by simp [map_add, ha.1, hb.1, ha.2, hb.2]) u
  exact hboth.2

private noncomputable def z4PairMap (i j : Fin 5) :
    TensorProduct ℤ (TensorAlgebra ℤ (ZMod 4)) (TensorAlgebra ℤ (ZMod 4)) →ₗ[ℤ] ZMod 4 :=
  TensorProduct.lift ((LinearMap.mul ℤ (ZMod 4)).compl₁₂ (z4Coeff i) (z4Coeff j))

private theorem z4PairMap_tComul (i j : Fin 5) (hij : i.1 + j.1 < 5)
    (u : TensorAlgebra ℤ (ZMod 4)) :
    z4PairMap i j (tComul ℤ (ZMod 4) u) =
      (Nat.choose (i.1 + j.1) i.1 : ZMod 4) * z4Coeff ⟨i.1 + j.1, hij⟩ u := by
  suffices haux : ∀ (i j : Fin 5), i.1 + j.1 < 5 →
      z4PairMap i j (tComul ℤ (ZMod 4) u) =
        (Nat.choose (i.1 + j.1) i.1 : ZMod 4) * z4Coeff (Fin.ofNat 5 (i.1 + j.1)) u by
    have hfin : Fin.ofNat 5 (i.1 + j.1) = ⟨i.1 + j.1, hij⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hij)
    simpa only [hfin] using haux i j hij
  refine TensorAlgebra.induction (M := ZMod 4)
    (C := fun u => ∀ (i j : Fin 5), i.1 + j.1 < 5 →
      z4PairMap i j (tComul ℤ (ZMod 4) u) =
        (Nat.choose (i.1 + j.1) i.1 : ZMod 4) * z4Coeff (Fin.ofNat 5 (i.1 + j.1)) u)
    (fun r i j hij => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_one,
        Algebra.TensorProduct.one_def]
      change r • (z4Coeff i 1 * z4Coeff j 1) = _ * (r • z4Coeff (Fin.ofNat 5 (i.1 + j.1)) 1)
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj; simp [z4Coeff_one, Fin.ofNat]
      · subst hi
        have hne : Fin.ofNat 5 ((0 : Fin 5).1 + j.1) ≠ 0 := by
          intro h; apply hj; apply Fin.ext
          have hv := congrArg Fin.val h; dsimp [Fin.ofNat] at hv; omega
        rw [z4Coeff_one j, if_neg hj, z4Coeff_one (Fin.ofNat 5 _), if_neg hne,
          mul_zero, smul_zero, mul_zero]
      · subst hj
        have hne : Fin.ofNat 5 (i.1 + (0 : Fin 5).1) ≠ 0 := by
          intro h; apply hi; apply Fin.ext
          have hv := congrArg Fin.val h; dsimp [Fin.ofNat] at hv; omega
        rw [z4Coeff_one i, if_neg hi, z4Coeff_one (Fin.ofNat 5 _), if_neg hne,
          zero_mul, smul_zero, mul_zero]
      · have hne : Fin.ofNat 5 (i.1 + j.1) ≠ 0 := by
          intro h; apply hi; apply Fin.ext
          have hv := congrArg Fin.val h; dsimp [Fin.ofNat] at hv; omega
        rw [z4Coeff_one i, if_neg hi, z4Coeff_one (Fin.ofNat 5 _), if_neg hne,
          zero_mul, smul_zero, mul_zero])
    (fun c i j hij => by
      have ht : tComul ℤ (ZMod 4) (TensorAlgebra.ι ℤ c) =
          TensorAlgebra.ι ℤ c ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] TensorAlgebra.ι ℤ c := by
        simp [tComul, TensorAlgebra.lift_ι_apply]
      rw [ht, map_add]
      change z4Coeff i (TensorAlgebra.ι ℤ c) * z4Coeff j 1 +
        z4Coeff i 1 * z4Coeff j (TensorAlgebra.ι ℤ c) = _
      rcases i with ⟨iv, hi5⟩; rcases j with ⟨jv, hj5⟩
      interval_cases iv <;> interval_cases jv <;> (dsimp at hij; first | omega |
        simp [z4Coeff_one, z4Coeff_iota, Nat.choose, Fin.ofNat, Fin.ext_iff]))
    (fun a b ha hb i j hij => by
      have hmul_pair : ∀ p q : TensorProduct ℤ (TensorAlgebra ℤ (ZMod 4))
          (TensorAlgebra ℤ (ZMod 4)),
          z4PairMap i j (p * q) =
            ∑ i' : Fin 5, ∑ j' : Fin 5,
              if h : i'.1 ≤ i.1 ∧ j'.1 ≤ j.1 then
                z4PairMap ⟨i.1 - i'.1, by omega⟩ ⟨j.1 - j'.1, by omega⟩ p * z4PairMap i' j' q
              else 0 := by
        intro p q
        refine TensorProduct.induction_on p (by simp) (fun p1 p2 => ?_) (fun _ _ hx hy => by
          rw [add_mul, map_add, hx, hy, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i' _ => ?_)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j' _ => by split_ifs <;> simp [add_mul]))
        refine TensorProduct.induction_on q (by simp) (fun q1 q2 => ?_) (fun _ _ hx hy => by
          rw [mul_add, map_add, hx, hy, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i' _ => ?_)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j' _ => by split_ifs <;> simp [mul_add]))
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change z4Coeff i (p1 * q1) * z4Coeff j (p2 * q2) = _
        rw [z4Coeff_mul, z4Coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i' _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j' _ => ?_)
        by_cases hi' : i'.1 ≤ i.1 <;> by_cases hj' : j'.1 ≤ j.1
        · rw [dif_pos hi', dif_pos hj', dif_pos ⟨hi', hj'⟩]
          change _ = (z4Coeff _ p1 * z4Coeff _ p2) * (z4Coeff i' q1 * z4Coeff j' q2)
          ring
        · simp [hi', hj']
        · simp [hi', hj']
        · simp [hi', hj']
      rw [map_mul, hmul_pair, z4Coeff_mul]
      let cN : ℕ → TensorAlgebra ℤ (ZMod 4) → ZMod 4 := fun m w =>
        match m with
        | 0 => z4Coeff 0 w | 1 => z4Coeff 1 w | 2 => z4Coeff 2 w
        | 3 => z4Coeff 3 w | 4 => z4Coeff 4 w | _ => 0
      have hcN : ∀ (m : ℕ), m < 5 → ∀ w, z4Coeff (Fin.ofNat 5 m) w = cN m w := by
        intro m hm w; interval_cases m <;> rfl
      have hcNf : ∀ (m : Fin 5) w, z4Coeff m w = cN m.1 w := by
        intro m w; fin_cases m <;> rfl
      have hsimp : ∑ i' : Fin 5, ∑ j' : Fin 5,
          (if h : i'.1 ≤ i.1 ∧ j'.1 ≤ j.1 then
            z4PairMap ⟨i.1 - i'.1, by omega⟩ ⟨j.1 - j'.1, by omega⟩ (tComul ℤ (ZMod 4) a) *
              z4PairMap i' j' (tComul ℤ (ZMod 4) b) else 0) =
          ∑ i' : Fin 5, ∑ j' : Fin 5,
            (if i'.1 ≤ i.1 ∧ j'.1 ≤ j.1 then
              ((Nat.choose ((i.1 - i'.1) + (j.1 - j'.1)) (i.1 - i'.1) : ZMod 4) *
                cN ((i.1 - i'.1) + (j.1 - j'.1)) a) *
              ((Nat.choose (i'.1 + j'.1) i'.1 : ZMod 4) *
                cN (i'.1 + j'.1) b) else 0) :=
        Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j' _ => by
          by_cases h : i'.1 ≤ i.1 ∧ j'.1 ≤ j.1
          · rw [dif_pos h, if_pos h]
            have hi' := h.1; have hj' := h.2
            have h1 : (i.1 - i'.1) + (j.1 - j'.1) < 5 := by omega
            have h2 : i'.1 + j'.1 < 5 := by omega
            rw [ha ⟨i.1 - i'.1, by omega⟩ ⟨j.1 - j'.1, by omega⟩ (by dsimp; exact h1),
              hb i' j' h2]
            dsimp only
            rw [hcN _ h1 a, hcN _ h2 b]
          · rw [dif_neg h, if_neg h]))
      have hsimpR : ∑ k : Fin 5,
          (if hk : k.1 ≤ (Fin.ofNat 5 (i.1 + j.1)).1 then
            z4Coeff ⟨(Fin.ofNat 5 (i.1 + j.1)).1 - k.1, by omega⟩ a * z4Coeff k b else 0) =
          ∑ k : Fin 5,
            (if k.1 ≤ i.1 + j.1 then cN (i.1 + j.1 - k.1) a * cN k.1 b else 0) :=
        Finset.sum_congr rfl (fun k _ => by
          have hmod : (Fin.ofNat 5 (i.1 + j.1)).1 = i.1 + j.1 := Nat.mod_eq_of_lt hij
          by_cases hk : k.1 ≤ (Fin.ofNat 5 (i.1 + j.1)).1
          · rw [dif_pos hk, if_pos (hmod ▸ hk), hcNf, hcNf]; dsimp only; rw [hmod]
          · rw [dif_neg hk, if_neg (fun h' => hk (hmod.symm ▸ h'))])
      rw [hsimp, hsimpR]
      rcases i with ⟨iv, hi5⟩; rcases j with ⟨jv, hj5⟩
      interval_cases iv <;> interval_cases jv <;> (dsimp at hij; first | omega |
        (simp only [Fin.sum_univ_five, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two];
         dsimp [Nat.choose]; norm_num; try ring)))
    (fun a b ha hb i j hij => by simp [map_add, ha i j hij, hb i j hij, mul_add]) u

private theorem z4Coeff_of_tPrim {u : TensorAlgebra ℤ (ZMod 4)} (hu : u ∈ tPrim ℤ (ZMod 4)) :
    z4Coeff 0 u = 0 ∧ 2 * z4Coeff 2 u = 0 ∧ z4Coeff 3 u = 0 ∧ 2 * z4Coeff 4 u = 0 := by
  have hc := (mem_tPrim_iff u).mp hu
  have h0 : z4Coeff 0 u = 0 := by
    have h := z4PairMap_tComul 0 0 (by omega) u
    rw [hc, map_add] at h
    change z4Coeff 0 u * z4Coeff 0 1 + z4Coeff 0 1 * z4Coeff 0 u =
      (1 : ZMod 4) * z4Coeff 0 u at h
    simp only [z4Coeff_one, ↓reduceIte, mul_one, one_mul] at h
    calc z4Coeff 0 u = (z4Coeff 0 u + z4Coeff 0 u) - z4Coeff 0 u := by ring
      _ = 0 := by rw [h, sub_self]
  have h2 : 2 * z4Coeff 2 u = 0 := by
    have h := z4PairMap_tComul 1 1 (by omega) u
    rw [hc, map_add] at h
    change z4Coeff 1 u * z4Coeff 1 1 + z4Coeff 1 1 * z4Coeff 1 u =
      (2 : ZMod 4) * z4Coeff 2 u at h
    simpa [z4Coeff_one] using h.symm
  have h3 : z4Coeff 3 u = 0 := by
    have h := z4PairMap_tComul 1 2 (by omega) u
    rw [hc, map_add] at h
    change z4Coeff 1 u * z4Coeff 2 1 + z4Coeff 1 1 * z4Coeff 2 u =
      (3 : ZMod 4) * z4Coeff 3 u at h
    have h3m : (3 : ZMod 4) * z4Coeff 3 u = 0 := by simpa [z4Coeff_one] using h.symm
    have h9 : (3 : ZMod 4) * 3 = 1 := rfl
    calc z4Coeff 3 u = 1 * z4Coeff 3 u := (one_mul _).symm
      _ = (3 : ZMod 4) * ((3 : ZMod 4) * z4Coeff 3 u) := by rw [← mul_assoc, h9]
      _ = 0 := by rw [h3m, mul_zero]
  have h4 : 2 * z4Coeff 4 u = 0 := by
    have h := z4PairMap_tComul 2 2 (by omega) u
    rw [hc, map_add] at h
    change z4Coeff 2 u * z4Coeff 2 1 + z4Coeff 2 1 * z4Coeff 2 u =
      (6 : ZMod 4) * z4Coeff 4 u at h
    have h6 : (6 : ZMod 4) * z4Coeff 4 u = 0 := by simpa [z4Coeff_one] using h.symm
    have h62 : (6 : ZMod 4) = 2 := rfl
    rwa [h62] at h6
  exact ⟨h0, h2, h3, h4⟩

private theorem z4_two_tor_mul_zero {u v : ZMod 4} (hu : (2 : ZMod 4) * u = 0)
    (hv : (2 : ZMod 4) * v = 0) : u * v = 0 := by
  have h02 : ∀ w : ZMod 4, (2 : ZMod 4) * w = 0 → w = 0 ∨ w = 2 := by
    intro w hw; fin_cases w
    · exact Or.inl rfl
    · exact absurd (show (2 : ℕ) = 0 from congrArg ZMod.val hw) (by omega)
    · exact Or.inr rfl
    · exact absurd (show (2 : ℕ) = 0 from congrArg ZMod.val hw) (by omega)
  rcases h02 u hu with rfl | rfl <;> rcases h02 v hv with rfl | rfl <;> rfl

private theorem tComul_counitL_der {Q : Type} [AddCommGroup Q]
    (e d : TensorAlgebra ℤ Q →ₗ[ℤ] ZMod 4)
    (he1 : e 1 = 1) (hd1 : d 1 = 0)
    (hemul : ∀ x y : TensorAlgebra ℤ Q, e (x * y) = e x * e y)
    (hdmul : ∀ x y : TensorAlgebra ℤ Q, d (x * y) = e y * d x + e x * d y)
    (hecounit : ∀ t : TensorAlgebra ℤ Q,
      TensorProduct.lift ((LinearMap.mul ℤ (ZMod 4)).compl₁₂ e e) (tComul ℤ Q t) = e t)
    (t : TensorAlgebra ℤ Q) :
    TensorProduct.lift ((LinearMap.mul ℤ (ZMod 4)).compl₁₂ e d) (tComul ℤ Q t) = d t := by
  let L0 := TensorProduct.lift ((LinearMap.mul ℤ (ZMod 4)).compl₁₂ e d)
  let E0 := TensorProduct.lift ((LinearMap.mul ℤ (ZMod 4)).compl₁₂ e e)
  have hmp : ∀ u v : TensorProduct ℤ (TensorAlgebra ℤ Q) (TensorAlgebra ℤ Q),
      L0 (u * v) = E0 v * L0 u + E0 u * L0 v := fun u v => by
    refine TensorProduct.induction_on u (by simp) (fun u1 u2 => ?_)
      (fun _ _ h1 h2 => by rw [add_mul, map_add, map_add, map_add, h1, h2]; ring)
    refine TensorProduct.induction_on v (by simp) (fun v1 v2 => ?_)
      (fun _ _ h1 h2 => by rw [mul_add, map_add, map_add, map_add, h1, h2]; ring)
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    change e (u1 * v1) * d (u2 * v2) =
      (e v1 * e v2) * (e u1 * d u2) + (e u1 * e u2) * (e v1 * d v2)
    rw [hemul, hdmul]; ring
  refine TensorAlgebra.induction (M := Q) (C := fun t => L0 (tComul ℤ Q t) = d t)
    (fun r => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one,
        Algebra.TensorProduct.one_def, map_smul]
      change r • (e 1 * d 1) = r • d 1; rw [hd1, mul_zero])
    (fun q => by
      have ht : tComul ℤ Q (TensorAlgebra.ι ℤ q) =
          TensorAlgebra.ι ℤ q ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] TensorAlgebra.ι ℤ q := by simp [tComul]
      rw [ht, map_add]
      change e (TensorAlgebra.ι ℤ q) * d 1 + e 1 * d (TensorAlgebra.ι ℤ q) = _
      rw [hd1, he1, mul_zero, one_mul, zero_add])
    (fun x y hx hy => by
      rw [map_mul, hmp, hx, hy, hecounit y, hecounit x, hdmul])
    (fun x y hx hy => by rw [map_add, map_add, map_add, hx, hy]) t

private theorem z4_flatten_coeff4_gen {Q : Type} [AddCommGroup Q]
    (sub : Q →ₗ[ℤ] TensorAlgebra ℤ (ZMod 4))
    (hsub : ∀ q : Q, sub q ∈ tPrim ℤ (ZMod 4))
    (hsub_d1 : ∀ s : TensorAlgebra ℤ Q, sub (deg1Proj Q s) ∈ tPrim ℤ (ZMod 4))
    (w : TensorAlgebra ℤ Q) (hw : w ∈ tPrim ℤ Q) :
    z4Coeff 4 (TensorAlgebra.lift ℤ sub w) =
      z4Coeff 4 (sub (deg1Proj Q w)) +
      z4Coeff 4 (tensorAlgebraMap ℤ ((deg1Proj (ZMod 4)).comp sub) w) := by
  let fl : TensorAlgebra ℤ Q →ₐ[ℤ] TensorAlgebra ℤ (ZMod 4) := TensorAlgebra.lift ℤ sub
  let d1 : Q →ₗ[ℤ] ZMod 4 := (z4Coeff 1).comp sub
  let d2 : Q →ₗ[ℤ] ZMod 4 := (z4Coeff 2).comp sub
  let tm : Fin 5 → TensorAlgebra ℤ Q →ₗ[ℤ] ZMod 4 :=
    fun k => (z4Coeff k).comp (tensorAlgebraMap ℤ d1).toLinearMap
  let l1 : TensorAlgebra ℤ Q →ₗ[ℤ] ZMod 4 := d2.comp (deg1Proj Q)
  let pMap : (TensorAlgebra ℤ Q →ₗ[ℤ] ZMod 4) → (TensorAlgebra ℤ Q →ₗ[ℤ] ZMod 4) →
      TensorProduct ℤ (TensorAlgebra ℤ Q) (TensorAlgebra ℤ Q) →ₗ[ℤ] ZMod 4 :=
    fun f g => TensorProduct.lift ((LinearMap.mul ℤ (ZMod 4)).compl₁₂ f g)
  let cMap := pMap (tm 1) l1
  let bMap := pMap (tm 2) l1
  have hB_prim : bMap (tComul ℤ Q w) = 0 := by
    rw [(mem_tPrim_iff w).mp hw, map_add]
    change tm 2 w * l1 1 + tm 2 1 * l1 w = 0
    simp [tm, l1, z4Coeff_one, deg1Proj_one]
  have haug : ∀ s : TensorAlgebra ℤ Q, tm 0 s = (((deg1Alg Q s) (1, 0)).1 : ZMod 4) := fun s =>
    TensorAlgebra.induction (M := Q)
      (C := fun s => tm 0 s = (((deg1Alg Q s) (1, 0)).1 : ZMod 4))
      (fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply,
          Prod.smul_fst, deg1Alg_fst_one, smul_eq_mul, mul_one]
        change r • z4Coeff 0 (tensorAlgebraMap ℤ d1 1) = (r : ZMod 4)
        rw [map_one, z4Coeff_one, if_pos rfl, zsmul_eq_mul, mul_one])
      (fun q => by simp [tm, tensorAlgebraMap, z4Coeff_iota, deg1Alg_fst_iota])
      (fun a b ha hb => by
        rw [deg1Alg_fst_mul, Int.cast_mul, ← ha, ← hb]
        change z4Coeff 0 (tensorAlgebraMap ℤ d1 (a * b)) = _
        rw [map_mul, z4Coeff_mul 0, Fin.sum_univ_five]; simp; rfl)
      (fun a b ha hb => by simp [map_add, ha, hb]) s
  have hl1_mul : ∀ x y : TensorAlgebra ℤ Q, l1 (x * y) = tm 0 y * l1 x + tm 0 x * l1 y := by
    intro x y
    change d2 (deg1Proj Q (x * y)) = _
    rw [deg1Proj_mul, map_add, map_smul, map_smul, zsmul_eq_mul, zsmul_eq_mul,
      ← haug x, ← haug y]; rfl
  have htm0_mul : ∀ x y : TensorAlgebra ℤ Q, tm 0 (x * y) = tm 0 x * tm 0 y := fun x y => by
    change z4Coeff 0 (tensorAlgebraMap ℤ d1 (x * y)) = _
    rw [map_mul, z4Coeff_mul 0, Fin.sum_univ_five]; simp; rfl
  have hcounitR : ∀ (k : Fin 5) (t : TensorAlgebra ℤ Q),
      pMap (tm k) (tm 0) (tComul ℤ Q t) = tm k t := fun k t => by
    have hint : (Algebra.TensorProduct.map (tensorAlgebraMap ℤ d1)
        (tensorAlgebraMap ℤ d1)).comp (tComul ℤ Q) =
        (tComul ℤ (ZMod 4)).comp (tensorAlgebraMap ℤ d1) :=
      TensorAlgebra.hom_ext (LinearMap.ext (fun _ => by simp [tComul, tensorAlgebraMap]))
    have h := z4PairMap_tComul k 0 (by dsimp; exact k.2) (tensorAlgebraMap ℤ d1 t)
    have hint_t : (Algebra.TensorProduct.map (tensorAlgebraMap ℤ d1)
        (tensorAlgebraMap ℤ d1)) (tComul ℤ Q t) =
        tComul ℤ (ZMod 4) (tensorAlgebraMap ℤ d1 t) := AlgHom.congr_fun hint t
    have hl : z4PairMap k 0 ((Algebra.TensorProduct.map (tensorAlgebraMap ℤ d1)
        (tensorAlgebraMap ℤ d1)) (tComul ℤ Q t)) = pMap (tm k) (tm 0) (tComul ℤ Q t) :=
      TensorProduct.induction_on (tComul ℤ Q t) (by simp) (fun _ _ => rfl)
        (fun _ _ h1 h2 => by simp [h1, h2])
    have hk : (⟨k.1 + (0 : Fin 5).1, by dsimp; exact k.2⟩ : Fin 5) = k :=
      Fin.ext (Nat.add_zero k.1)
    rw [← hint_t, hl, hk] at h
    simp only [Fin.val_zero, add_zero, Nat.choose_self, Nat.cast_one, one_mul] at h
    exact h
  have hcounitL : ∀ t : TensorAlgebra ℤ Q, pMap (tm 0) l1 (tComul ℤ Q t) = l1 t :=
    tComul_counitL_der (tm 0) l1 (by simp [tm, z4Coeff_one]) (by simp [l1, deg1Proj_one])
      htm0_mul hl1_mul (hcounitR 0)
  let invP : TensorAlgebra ℤ Q → Prop := fun acc =>
    z4Coeff 0 (fl acc) = tm 0 acc ∧
    z4Coeff 1 (fl acc) = tm 1 acc ∧
    z4Coeff 2 (fl acc) = tm 2 acc + l1 acc ∧
    z4Coeff 3 (fl acc) = tm 3 acc + cMap (tComul ℤ Q acc) ∧
    z4Coeff 4 (fl acc) = z4Coeff 4 (sub (deg1Proj Q acc)) + tm 4 acc + bMap (tComul ℤ Q acc)
  have hstep : ∀ s acc : TensorAlgebra ℤ Q, invP acc → invP (acc * s) := fun s =>
    TensorAlgebra.induction (M := Q)
      (C := fun s => ∀ acc : TensorAlgebra ℤ Q, invP acc → invP (acc * s))
      (fun r acc hacc => by
        have hr : acc * algebraMap ℤ (TensorAlgebra ℤ Q) r = r • acc := by
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        rw [hr]
        rcases hacc with ⟨e0, e1, e2, e3, e4⟩
        simp only [invP, AlgHom.map_smul_of_tower, map_smul, e0, e1, e2, e3, e4, smul_add,
          and_self])
      (fun q acc hacc => by
        rcases hacc with ⟨e0, e1, e2, e3, e4⟩
        rcases z4Coeff_of_tPrim (hsub q) with ⟨hq0, hq2_two, hq3, _⟩
        have hfl_q : fl (TensorAlgebra.ι ℤ q) = sub q := TensorAlgebra.lift_ι_apply sub q
        have htm0_q : tm 0 (TensorAlgebra.ι ℤ q) = 0 := by
          simp [tm, tensorAlgebraMap, z4Coeff_iota]
        have htm_step : ∀ x : TensorAlgebra ℤ Q,
            tm 0 (x * TensorAlgebra.ι ℤ q) = 0 ∧
            tm 1 (x * TensorAlgebra.ι ℤ q) = tm 0 x * z4Coeff 1 (sub q) ∧
            tm 2 (x * TensorAlgebra.ι ℤ q) = tm 1 x * z4Coeff 1 (sub q) ∧
            tm 3 (x * TensorAlgebra.ι ℤ q) = tm 2 x * z4Coeff 1 (sub q) ∧
            tm 4 (x * TensorAlgebra.ι ℤ q) = tm 3 x * z4Coeff 1 (sub q) := fun x => by
          have hq1 : tensorAlgebraMap ℤ d1 (TensorAlgebra.ι ℤ q) =
              TensorAlgebra.ι ℤ (z4Coeff 1 (sub q)) := by simp [tensorAlgebraMap, d1]
          have hmk : ∀ k : Fin 5, tm k (x * TensorAlgebra.ι ℤ q) =
              z4Coeff k (tensorAlgebraMap ℤ d1 x * TensorAlgebra.ι ℤ (z4Coeff 1 (sub q))) :=
            fun k => by change z4Coeff k (tensorAlgebraMap ℤ d1 (x * _)) = _; rw [map_mul, hq1]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
            (rw [hmk, z4Coeff_mul, Fin.sum_univ_five]; simp [z4Coeff_iota, tm])
        have htp : tComul ℤ Q (TensorAlgebra.ι ℤ q) =
            TensorAlgebra.ι ℤ q ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] TensorAlgebra.ι ℤ q := by simp [tComul]
        have hC_step : cMap (tComul ℤ Q (acc * TensorAlgebra.ι ℤ q)) =
            l1 acc * z4Coeff 1 (sub q) + tm 1 acc * z4Coeff 2 (sub q) := by
          rw [map_mul, htp, mul_add, map_add]
          have hp1 : ∀ t, cMap (t * (TensorAlgebra.ι ℤ q ⊗ₜ[ℤ] 1)) =
              z4Coeff 1 (sub q) * pMap (tm 0) l1 t := fun t =>
            TensorProduct.induction_on t (by simp)
              (fun x y => by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
                change tm 1 (x * TensorAlgebra.ι ℤ q) * l1 y = z4Coeff 1 (sub q) * (tm 0 x * l1 y)
                rw [(htm_step x).2.1]; ring)
              (fun _ _ h1 h2 => by rw [add_mul, map_add, map_add, h1, h2, mul_add])
          have hp2 : ∀ t, cMap (t * (1 ⊗ₜ[ℤ] TensorAlgebra.ι ℤ q)) =
              z4Coeff 2 (sub q) * pMap (tm 1) (tm 0) t := fun t =>
            TensorProduct.induction_on t (by simp)
              (fun x y => by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
                change tm 1 x * l1 (y * TensorAlgebra.ι ℤ q) =
                  z4Coeff 2 (sub q) * (tm 1 x * tm 0 y)
                have hlq : l1 (TensorAlgebra.ι ℤ q) = z4Coeff 2 (sub q) := by
                  simp [l1, d2, deg1Proj_iota]
                rw [hl1_mul, htm0_q, zero_mul, zero_add, hlq]; ring)
              (fun _ _ h1 h2 => by rw [add_mul, map_add, map_add, h1, h2, mul_add])
          rw [hp1, hp2, hcounitL, hcounitR 1]; ring
        have hB_step : bMap (tComul ℤ Q (acc * TensorAlgebra.ι ℤ q)) =
            cMap (tComul ℤ Q acc) * z4Coeff 1 (sub q) + tm 2 acc * z4Coeff 2 (sub q) := by
          rw [map_mul, htp, mul_add, map_add]
          have hp1 : ∀ t, bMap (t * (TensorAlgebra.ι ℤ q ⊗ₜ[ℤ] 1)) =
              cMap t * z4Coeff 1 (sub q) := fun t =>
            TensorProduct.induction_on t (by simp)
              (fun x y => by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
                change tm 2 (x * TensorAlgebra.ι ℤ q) * l1 y =
                  (tm 1 x * l1 y) * z4Coeff 1 (sub q)
                rw [(htm_step x).2.2.1]; ring)
              (fun _ _ h1 h2 => by rw [add_mul, map_add, map_add, h1, h2, add_mul])
          have hp2 : ∀ t, bMap (t * (1 ⊗ₜ[ℤ] TensorAlgebra.ι ℤ q)) =
              z4Coeff 2 (sub q) * pMap (tm 2) (tm 0) t := fun t =>
            TensorProduct.induction_on t (by simp)
              (fun x y => by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
                change tm 2 x * l1 (y * TensorAlgebra.ι ℤ q) =
                  z4Coeff 2 (sub q) * (tm 2 x * tm 0 y)
                have hlq : l1 (TensorAlgebra.ι ℤ q) = z4Coeff 2 (sub q) := by
                  simp [l1, d2, deg1Proj_iota]
                rw [hl1_mul, htm0_q, zero_mul, zero_add, hlq]; ring)
              (fun _ _ h1 h2 => by rw [add_mul, map_add, map_add, h1, h2, mul_add])
          rw [hp1, hp2, hcounitR 2]; ring
        have hd1_step : z4Coeff 4 (sub (deg1Proj Q (acc * TensorAlgebra.ι ℤ q))) =
            tm 0 acc * z4Coeff 4 (sub q) := by
          rw [deg1Proj_mul, deg1Alg_fst_iota, zero_smul, zero_add, deg1Proj_iota,
            map_smul, map_smul, zsmul_eq_mul, haug]
        have hkill22 : l1 acc * z4Coeff 2 (sub q) = 0 :=
          z4_two_tor_mul_zero (z4Coeff_of_tPrim (hsub_d1 acc)).2.1 hq2_two
        rcases htm_step acc with ⟨s0, s1, s2, s3, s4⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [map_mul, hfl_q, z4Coeff_mul 0, Fin.sum_univ_five, s0]; simp [hq0]
        · rw [map_mul, hfl_q, z4Coeff_mul 1, Fin.sum_univ_five, s1]; simp [hq0, e0]
        · have hlq : l1 (TensorAlgebra.ι ℤ q) = z4Coeff 2 (sub q) := by
            simp [l1, d2, deg1Proj_iota]
          rw [map_mul, hfl_q, z4Coeff_mul 2, Fin.sum_univ_five, s2, hl1_mul, htm0_q, hlq]
          simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hq0]
          dsimp; rw [e0, e1]; ring
        · rw [map_mul, hfl_q, z4Coeff_mul 3, Fin.sum_univ_five, s3, hC_step]
          simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hq0, hq3]
          dsimp; rw [e1, e2]; ring
        · have hlhs : z4Coeff 4 (fl (acc * TensorAlgebra.ι ℤ q)) =
              z4Coeff 3 (fl acc) * z4Coeff 1 (sub q) +
              z4Coeff 2 (fl acc) * z4Coeff 2 (sub q) +
              z4Coeff 0 (fl acc) * z4Coeff 4 (sub q) := by
            rw [map_mul, hfl_q, z4Coeff_mul 4, Fin.sum_univ_five]
            simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hq0, hq3]
            dsimp; ring
          rw [hlhs, e3, e2, e0, hd1_step, s4, hB_step]
          have hlin : (tm 3 acc + cMap (tComul ℤ Q acc)) * z4Coeff 1 (sub q) +
              (tm 2 acc + l1 acc) * z4Coeff 2 (sub q) + tm 0 acc * z4Coeff 4 (sub q) =
              (tm 0 acc * z4Coeff 4 (sub q) + tm 3 acc * z4Coeff 1 (sub q) +
                (cMap (tComul ℤ Q acc) * z4Coeff 1 (sub q) +
                  tm 2 acc * z4Coeff 2 (sub q))) + l1 acc * z4Coeff 2 (sub q) := by ring
          rw [hlin, hkill22, add_zero])
      (fun a b ha hb acc hacc => by rw [← mul_assoc]; exact hb (acc * a) (ha acc hacc))
      (fun a b ha hb acc hacc => by
        rcases ha acc hacc with ⟨a0, a1, a2, a3, a4⟩
        rcases hb acc hacc with ⟨b0, b1, b2, b3, b4⟩
        rw [mul_add]
        exact ⟨by simp only [map_add, a0, b0], by simp only [map_add, a1, b1],
          by simp only [map_add, a2, b2]; ring, by simp only [map_add, a3, b3]; ring,
          by simp only [map_add, a4, b4]; ring⟩) s
  have hInv1 : invP 1 := by
    have hc1 : cMap 1 = 0 := by
      rw [Algebra.TensorProduct.one_def]
      change tm 1 1 * l1 1 = 0; simp [l1, deg1Proj_one]
    have hb1 : bMap 1 = 0 := by
      rw [Algebra.TensorProduct.one_def]
      change tm 2 1 * l1 1 = 0; simp [l1, deg1Proj_one]
    exact ⟨by simp [fl, tm, z4Coeff_one], by simp [fl, tm, z4Coeff_one],
      by simp [fl, tm, z4Coeff_one, l1, deg1Proj_one],
      by simp [fl, tm, z4Coeff_one, hc1],
      by simp [fl, tm, z4Coeff_one, deg1Proj_one, hb1]⟩
  have hW := hstep w 1 hInv1
  rw [one_mul] at hW
  have h4 := hW.2.2.2.2
  rw [hB_prim, add_zero] at h4
  have hd1_eq : d1 = (deg1Proj (ZMod 4)).comp sub :=
    LinearMap.ext (fun q => z4Coeff1_eq_deg1Proj (sub q))
  change z4Coeff 4 (fl w) = z4Coeff 4 (sub (deg1Proj Q w)) +
    z4Coeff 4 (tensorAlgebraMap ℤ d1 w) at h4
  rw [hd1_eq] at h4
  exact h4

private theorem z4_flatten_coeff4 (W : gammaLie ℤ (gammaLie ℤ (ZMod 4))) :
    z4Coeff 4 (gammaLieFlatten ℤ (ZMod 4) W.1) =
      z4Coeff 4 (deg1Proj (gammaLie ℤ (ZMod 4)) W.1).1 +
      z4Coeff 4 (tensorAlgebraMap ℤ
        ((deg1Proj (ZMod 4)).comp (gammaLie ℤ (ZMod 4)).subtype) W.1) :=
  z4_flatten_coeff4_gen (gammaLie ℤ (ZMod 4)).subtype
    (fun q => gammaLie_le_tPrim ℤ (ZMod 4) q.2)
    (fun s => gammaLie_le_tPrim ℤ (ZMod 4) (deg1Proj (gammaLie ℤ (ZMod 4)) s).2)
    W.1 (gammaLie_le_tPrim ℤ (gammaLie ℤ (ZMod 4)) W.2)

private noncomputable def twoTorSub : Submodule ℤ (ZMod 4) :=
  LinearMap.ker (LinearMap.mulLeft ℤ (2 : ZMod 4))

private abbrev CounterCarrier : Type := ZMod 4 × twoTorSub

private theorem coeff4_mem_twoTor {u : TensorAlgebra ℤ (ZMod 4)} (hu : u ∈ gammaLie ℤ (ZMod 4)) :
    z4Coeff 4 u ∈ twoTorSub :=
  (z4Coeff_of_tPrim (gammaLie_le_tPrim ℤ (ZMod 4) hu)).2.2.2

private theorem gammaLieMap_coe {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (w : gammaLie ℤ M) :
    (gammaLieMap ℤ f w).1 = tensorAlgebraMap ℤ f w.1 :=
  rfl

private theorem tensorAlgebraMap_comp {M N K : Type}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup K]
    (g : N →ₗ[ℤ] K) (f : M →ₗ[ℤ] N) (w : TensorAlgebra ℤ M) :
    tensorAlgebraMap ℤ g (tensorAlgebraMap ℤ f w) = tensorAlgebraMap ℤ (g.comp f) w := by
  have h : (tensorAlgebraMap ℤ g).comp (tensorAlgebraMap ℤ f) = tensorAlgebraMap ℤ (g.comp f) :=
    TensorAlgebra.hom_ext (LinearMap.ext (fun _ => by simp [tensorAlgebraMap]))
  exact AlgHom.congr_fun h w

private theorem tensorAlgebraMap_zero_coeff4 {M : Type} [AddCommGroup M]
    (w : TensorAlgebra ℤ M) :
    z4Coeff 4 (tensorAlgebraMap ℤ (0 : M →ₗ[ℤ] ZMod 4) w) = 0 := by
  have h : tensorAlgebraMap ℤ (0 : M →ₗ[ℤ] ZMod 4) w =
      algebraMap ℤ (TensorAlgebra ℤ (ZMod 4)) ((deg1Alg M w) (1, 0)).1 := by
    refine TensorAlgebra.induction (M := M)
      (C := fun s => tensorAlgebraMap ℤ (0 : M →ₗ[ℤ] ZMod 4) s =
        algebraMap ℤ (TensorAlgebra ℤ (ZMod 4)) ((deg1Alg M s) (1, 0)).1)
      (fun r => by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul,
        LinearMap.smul_apply, Prod.smul_fst, deg1Alg_fst_one, smul_eq_mul, mul_one,
        Algebra.algebraMap_eq_smul_one])
      (fun _ => by simp [tensorAlgebraMap, deg1Alg_fst_iota])
      (fun a b ha hb => by rw [map_mul, ha, hb, deg1Alg_fst_mul, map_mul])
      (fun a b ha hb => by simp [map_add, ha, hb]) w
  rw [h, Algebra.algebraMap_eq_smul_one, map_smul, z4Coeff_one 4]
  simp

private noncomputable def counterEval : gammaLie ℤ CounterCarrier →ₗ[ℤ] CounterCarrier where
  toFun w :=
    let p1 := deg1Proj CounterCarrier w.1
    let w4 := gammaLieMap ℤ (LinearMap.fst ℤ (ZMod 4) twoTorSub) w
    (p1.1, p1.2 + ⟨z4Coeff 4 w4.1, coeff4_mem_twoTor w4.2⟩)
  map_add' _ _ := by
    apply Prod.ext
    · simp [map_add]
    · apply Subtype.ext; simp [map_add]; ring
  map_smul' _ _ := by
    apply Prod.ext
    · simp only [map_smul, Submodule.coe_smul, RingHom.id_apply, Prod.smul_fst]
    · apply Subtype.ext
      simp only [map_smul, Submodule.coe_smul, RingHom.id_apply, Prod.smul_snd,
        Submodule.coe_add, Submodule.coe_smul, smul_add]

private theorem counterEval_unit (x : CounterCarrier)
    (hx : TensorAlgebra.ι ℤ x ∈ gammaLie ℤ CounterCarrier) :
    counterEval ⟨TensorAlgebra.ι ℤ x, hx⟩ = x := by
  apply Prod.ext
  · simp [counterEval, deg1Proj_iota]
  · apply Subtype.ext
    simp [counterEval, deg1Proj_iota, gammaLieMap_coe, tensorAlgebraMap, z4Coeff_iota]

private theorem counterEval_mul (W : gammaLie ℤ (gammaLie ℤ CounterCarrier))
    (hW : gammaLieFlatten ℤ CounterCarrier W.1 ∈ gammaLie ℤ CounterCarrier) :
    counterEval ⟨gammaLieFlatten ℤ CounterCarrier W.1, hW⟩ =
      counterEval (gammaLieMap ℤ counterEval W) := by
    set fstMap := LinearMap.fst ℤ (ZMod 4) twoTorSub
    have hfst_eval : fstMap.comp counterEval =
        (deg1Proj (ZMod 4)).comp
          ((gammaLie ℤ (ZMod 4)).subtype.comp (gammaLieMap ℤ fstMap)) := by
      ext w; simp [fstMap, counterEval, gammaLieMap_coe, deg1Proj_map]
    have hWbar_flat : tensorAlgebraMap ℤ fstMap (gammaLieFlatten ℤ CounterCarrier W.1) =
        gammaLieFlatten ℤ (ZMod 4) (gammaLieMap ℤ (gammaLieMap ℤ fstMap) W).1 := by
      have h : (tensorAlgebraMap ℤ fstMap).comp (gammaLieFlatten ℤ CounterCarrier) =
          (gammaLieFlatten ℤ (ZMod 4)).comp (tensorAlgebraMap ℤ (gammaLieMap ℤ fstMap)) :=
        TensorAlgebra.hom_ext (LinearMap.ext (fun _ => by
          simp [gammaLieFlatten, tensorAlgebraMap, gammaLieMap_coe]))
      exact AlgHom.congr_fun h W.1
    have hWbar_map : tensorAlgebraMap ℤ fstMap (gammaLieMap ℤ counterEval W).1 =
        tensorAlgebraMap ℤ ((deg1Proj (ZMod 4)).comp (gammaLie ℤ (ZMod 4)).subtype)
          (gammaLieMap ℤ (gammaLieMap ℤ fstMap) W).1 := by
      simp only [gammaLieMap_coe, tensorAlgebraMap_comp, hfst_eval, LinearMap.comp_assoc]
    have hWbar_d1 : (deg1Proj (gammaLie ℤ (ZMod 4))
        (gammaLieMap ℤ (gammaLieMap ℤ fstMap) W).1).1 =
        tensorAlgebraMap ℤ fstMap (deg1Proj (gammaLie ℤ CounterCarrier) W.1).1 :=
      congrArg Subtype.val (deg1Proj_map (gammaLieMap ℤ fstMap) W.1)
    have h1 := deg1Proj_flatten W.1
    have h2 : deg1Proj CounterCarrier (gammaLieMap ℤ counterEval W).1 =
        counterEval (deg1Proj (gammaLie ℤ CounterCarrier) W.1) :=
      deg1Proj_map counterEval W.1
    let W0 := deg1Proj (gammaLie ℤ CounterCarrier) W.1
    let Wbar := gammaLieMap ℤ (gammaLieMap ℤ fstMap) W
    apply Prod.ext
    · change (deg1Proj CounterCarrier (gammaLieFlatten ℤ CounterCarrier W.1)).1 =
        (deg1Proj CounterCarrier (gammaLieMap ℤ counterEval W).1).1
      rw [h1, h2]; rfl
    · apply Subtype.ext
      change (deg1Proj CounterCarrier (gammaLieFlatten ℤ CounterCarrier W.1)).2.1 +
          z4Coeff 4 (tensorAlgebraMap ℤ fstMap (gammaLieFlatten ℤ CounterCarrier W.1)) =
        (deg1Proj CounterCarrier (gammaLieMap ℤ counterEval W).1).2.1 +
          z4Coeff 4 (tensorAlgebraMap ℤ fstMap (gammaLieMap ℤ counterEval W).1)
      have h4 := z4_flatten_coeff4 Wbar
      have hce : (counterEval W0).2.1 =
          (deg1Proj CounterCarrier W0.1).2.1 + z4Coeff 4 (tensorAlgebraMap ℤ fstMap W0.1) := rfl
      have hlhs1 : (deg1Proj CounterCarrier (gammaLieFlatten ℤ CounterCarrier W.1)).2.1 =
          (deg1Proj CounterCarrier W0.1).2.1 := congrArg (fun q => q.2.1) h1
      have hrhs1 : (deg1Proj CounterCarrier (gammaLieMap ℤ counterEval W).1).2.1 =
          (deg1Proj CounterCarrier W0.1).2.1 + z4Coeff 4 (tensorAlgebraMap ℤ fstMap W0.1) :=
        (congrArg (fun q => q.2.1) h2).trans hce
      have hfl4 : z4Coeff 4 (tensorAlgebraMap ℤ fstMap (gammaLieFlatten ℤ CounterCarrier W.1)) =
          z4Coeff 4 (deg1Proj (gammaLie ℤ (ZMod 4)) Wbar.1).1 +
            z4Coeff 4 (tensorAlgebraMap ℤ
              ((deg1Proj (ZMod 4)).comp (gammaLie ℤ (ZMod 4)).subtype) Wbar.1) :=
        (congrArg (z4Coeff 4) hWbar_flat).trans h4
      have hmp4 : z4Coeff 4 (tensorAlgebraMap ℤ fstMap (gammaLieMap ℤ counterEval W).1) =
          z4Coeff 4 (tensorAlgebraMap ℤ
            ((deg1Proj (ZMod 4)).comp (gammaLie ℤ (ZMod 4)).subtype) Wbar.1) :=
        congrArg (z4Coeff 4) hWbar_map
      have hd14 : z4Coeff 4 (deg1Proj (gammaLie ℤ (ZMod 4)) Wbar.1).1 =
          z4Coeff 4 (tensorAlgebraMap ℤ fstMap W0.1) := congrArg (z4Coeff 4) hWbar_d1
      exact (congrArg₂ (· + ·) hlhs1 (hfl4.trans (congrArg₂ (· + ·) hd14 rfl))).trans
        ((add_assoc _ _ _).symm.trans (congrArg₂ (· + ·) hrhs1.symm hmp4.symm))

private noncomputable abbrev counterDPLie : DPLieAlgebra ℤ CounterCarrier where
  eval := counterEval
  eval_unit := counterEval_unit
  eval_mul := counterEval_mul

private noncomputable def counterObj : DPLieAlgCat.{0} ℤ :=
  @DPLieAlgCat.mk ℤ _ CounterCarrier _ _ counterDPLie

private noncomputable abbrev trivTwoTorDPLie : DPLieAlgebra ℤ twoTorSub where
  eval := (deg1Proj twoTorSub).comp (gammaLie ℤ twoTorSub).subtype
  eval_unit _ _ := by simp [deg1Proj_iota]
  eval_mul W _ := by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, deg1Proj_flatten,
      gammaLieMap_coe, deg1Proj_map]

private noncomputable def twoTorObj : DPLieAlgCat.{0} ℤ :=
  @DPLieAlgCat.mk ℤ _ twoTorSub _ _ trivTwoTorDPLie

private theorem two_mem_twoTor : (2 : ZMod 4) ∈ twoTorSub := rfl

private noncomputable def inrHom : twoTorObj ⟶ counterObj where
  toLinearMap := LinearMap.inr ℤ (ZMod 4) twoTorSub
  map_eval w := by
    have hcomp : (LinearMap.fst ℤ (ZMod 4) twoTorSub).comp
        (LinearMap.inr ℤ (ZMod 4) twoTorSub) = 0 := by ext; rfl
    set inrMap := LinearMap.inr ℤ (ZMod 4) twoTorSub
    set fstMap := LinearMap.fst ℤ (ZMod 4) twoTorSub
    change inrMap (deg1Proj twoTorSub w.1) = counterEval (gammaLieMap ℤ inrMap w)
    apply Prod.ext
    · change (0 : ZMod 4) = (deg1Proj CounterCarrier (tensorAlgebraMap ℤ inrMap w.1)).1
      rw [deg1Proj_map inrMap w.1]; rfl
    · apply Subtype.ext
      change (deg1Proj twoTorSub w.1).1 =
        (deg1Proj CounterCarrier (tensorAlgebraMap ℤ inrMap w.1)).2.1 +
        z4Coeff 4 (tensorAlgebraMap ℤ fstMap (tensorAlgebraMap ℤ inrMap w.1))
      have hzr : z4Coeff 4 (tensorAlgebraMap ℤ fstMap (tensorAlgebraMap ℤ inrMap w.1)) = 0 := by
        rw [tensorAlgebraMap_comp fstMap inrMap w.1, hcomp]
        exact tensorAlgebraMap_zero_coeff4 w.1
      rw [deg1Proj_map inrMap w.1, hzr, add_zero]; rfl

private noncomputable def zeroHom : twoTorObj ⟶ counterObj where
  toLinearMap := 0
  map_eval w := by
    set zMap : twoTorSub →ₗ[ℤ] CounterCarrier := 0
    set fstMap := LinearMap.fst ℤ (ZMod 4) twoTorSub
    change (0 : CounterCarrier) = counterEval (gammaLieMap ℤ zMap w)
    apply Prod.ext
    · change (0 : ZMod 4) = (deg1Proj CounterCarrier (tensorAlgebraMap ℤ zMap w.1)).1
      rw [deg1Proj_map zMap w.1]; rfl
    · apply Subtype.ext
      change (0 : ZMod 4) = (deg1Proj CounterCarrier (tensorAlgebraMap ℤ zMap w.1)).2.1 +
        z4Coeff 4 (tensorAlgebraMap ℤ fstMap (tensorAlgebraMap ℤ zMap w.1))
      have hfz : fstMap.comp zMap = 0 := LinearMap.comp_zero fstMap
      have hzr : z4Coeff 4 (tensorAlgebraMap ℤ fstMap (tensorAlgebraMap ℤ zMap w.1)) = 0 := by
        rw [tensorAlgebraMap_comp fstMap zMap w.1, hfz]
        exact tensorAlgebraMap_zero_coeff4 w.1
      rw [deg1Proj_map zMap w.1, hzr, add_zero]; rfl

/- Section 5: Every morphism counterObj -> P(H) kills (0, 2), refuting main -/

private theorem prim_hom_lift_eq (R : Type) [CommRing R] (X : DPLieAlgCat.{0} R)
    (H : HopfAlgCat.{0, 0} R) (g : X ⟶ (primitivesFunctor R).obj H)
    (w : gammaLie R X.carrier) :
    (g.toLinearMap (DPLieAlgebra.eval w)).1 =
      TensorAlgebra.lift R ((primitiveSubmodule R H.carrier).subtype.comp g.toLinearMap) w.1 := by
  have hg : (g.toLinearMap (DPLieAlgebra.eval w)).1 =
      TensorAlgebra.lift R (primitiveSubmodule R H.carrier).subtype
        (tensorAlgebraMap R g.toLinearMap w.1) :=
    congrArg Subtype.val (g.map_eval w)
  rw [hg]
  have hl : (TensorAlgebra.lift R (primitiveSubmodule R H.carrier).subtype).comp
      (tensorAlgebraMap R g.toLinearMap) =
      TensorAlgebra.lift R ((primitiveSubmodule R H.carrier).subtype.comp g.toLinearMap) :=
    TensorAlgebra.hom_ext (LinearMap.ext (fun c => by
      change TensorAlgebra.lift R (primitiveSubmodule R H.carrier).subtype
          (tensorAlgebraMap R g.toLinearMap (TensorAlgebra.ι R c)) =
        TensorAlgebra.lift R ((primitiveSubmodule R H.carrier).subtype.comp g.toLinearMap)
          (TensorAlgebra.ι R c)
      have h1 : tensorAlgebraMap R g.toLinearMap (TensorAlgebra.ι R c) =
          TensorAlgebra.ι R (g.toLinearMap c) := TensorAlgebra.lift_ι_apply _ c
      have h2 : TensorAlgebra.lift R (primitiveSubmodule R H.carrier).subtype
          (TensorAlgebra.ι R (g.toLinearMap c)) = (g.toLinearMap c).1 :=
        TensorAlgebra.lift_ι_apply (primitiveSubmodule R H.carrier).subtype (g.toLinearMap c)
      have h3 : TensorAlgebra.lift R ((primitiveSubmodule R H.carrier).subtype.comp g.toLinearMap)
          (TensorAlgebra.ι R c) = (g.toLinearMap c).1 := TensorAlgebra.lift_ι_apply _ c
      exact (congrArg (TensorAlgebra.lift R (primitiveSubmodule R H.carrier).subtype) h1).trans
        (h2.trans h3.symm)))
  exact AlgHom.congr_fun hl w.1

private theorem prim_hom_eval_two_sq (R : Type) [CommRing R] (X : DPLieAlgCat.{0} R)
    (H : HopfAlgCat.{0, 0} R) (g : X ⟶ (primitivesFunctor R).obj H) (x : X.carrier)
    (hw : (2 : R) • (TensorAlgebra.ι R x * TensorAlgebra.ι R x) ∈ gammaLie R X.carrier) :
    (g.toLinearMap (DPLieAlgebra.eval ⟨_, hw⟩)).1 =
      (2 : H.carrier) * ((g.toLinearMap x).1 * (g.toLinearMap x).1) := by
  rw [prim_hom_lift_eq R X H g ⟨_, hw⟩, map_smul, map_mul, TensorAlgebra.lift_ι_apply,
    Algebra.smul_def, map_ofNat]; rfl

private theorem prim_hom_eval_two_pow4 (R : Type) [CommRing R] (X : DPLieAlgCat.{0} R)
    (H : HopfAlgCat.{0, 0} R) (g : X ⟶ (primitivesFunctor R).obj H) (x : X.carrier)
    (hw : (2 : R) • (TensorAlgebra.ι R x ^ 4) ∈ gammaLie R X.carrier) :
    (g.toLinearMap (DPLieAlgebra.eval ⟨_, hw⟩)).1 =
      ((2 : H.carrier) * ((g.toLinearMap x).1 * (g.toLinearMap x).1)) *
        ((g.toLinearMap x).1 * (g.toLinearMap x).1) := by
  rw [prim_hom_lift_eq R X H g ⟨_, hw⟩, map_smul, map_pow, TensorAlgebra.lift_ι_apply,
    Algebra.smul_def, map_ofNat]
  have hv : ((primitiveSubmodule R H.carrier).subtype.comp g.toLinearMap) x =
      (g.toLinearMap x).1 := rfl
  rw [hv]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

private theorem counter_hom_kills_z (H : HopfAlgCat.{0, 0} ℤ)
    (g : counterObj ⟶ (primitivesFunctor ℤ).obj H) :
    g.toLinearMap ((0 : ZMod 4), ⟨2, two_mem_twoTor⟩) = 0 := by
  let x : CounterCarrier := (1, 0)
  let z : CounterCarrier := (0, ⟨2, two_mem_twoTor⟩)
  have h4x : (4 : ℤ) • x = 0 :=
    Prod.ext (show (4 : ZMod 4) * 1 = 0 from rfl) (smul_zero 4)
  let w2 : gammaLie ℤ CounterCarrier :=
    ⟨(2 : ℤ) • (TensorAlgebra.ι ℤ x * TensorAlgebra.ι ℤ x), two_smul_sq_mem_gammaLie h4x⟩
  let w4 : gammaLie ℤ CounterCarrier :=
    ⟨(2 : ℤ) • (TensorAlgebra.ι ℤ x ^ 4), two_smul_pow4_mem_gammaLie h4x⟩
  have hev2 : counterEval w2 = 0 := by
    have hd1 : deg1Proj CounterCarrier w2.1 = 0 := by
      change deg1Proj CounterCarrier ((2 : ℤ) • _) = 0
      rw [map_smul, deg1Proj_mul, deg1Alg_fst_iota]; simp
    have hc4 : z4Coeff 4 (tensorAlgebraMap ℤ (LinearMap.fst ℤ (ZMod 4) twoTorSub) w2.1) = 0 := by
      have hm : tensorAlgebraMap ℤ (LinearMap.fst ℤ (ZMod 4) twoTorSub) w2.1 =
          (2 : ℤ) • (TensorAlgebra.ι ℤ (1 : ZMod 4) * TensorAlgebra.ι ℤ (1 : ZMod 4)) := by
        change tensorAlgebraMap ℤ _ ((2 : ℤ) • _) = _
        rw [AlgHom.map_smul_of_tower]; simp [x, tensorAlgebraMap]
      rw [hm, map_smul, z4Coeff_mul 4]
      simp [Fin.sum_univ_five, z4Coeff_iota]
    exact Prod.ext (by simp [counterEval, hd1])
      (Subtype.ext (by simp [counterEval, hd1, gammaLieMap_coe, hc4]))
  have hev4 : counterEval w4 = z := by
    have hd1 : deg1Proj CounterCarrier w4.1 = 0 := by
      have hp4 : TensorAlgebra.ι ℤ x ^ 4 =
          (TensorAlgebra.ι ℤ x * TensorAlgebra.ι ℤ x) *
          (TensorAlgebra.ι ℤ x * TensorAlgebra.ι ℤ x) := by
        simp [pow_succ, pow_zero, mul_assoc]
      change deg1Proj CounterCarrier ((2 : ℤ) • (TensorAlgebra.ι ℤ x ^ 4)) = 0
      rw [map_smul, hp4]; simp [deg1Proj_mul, deg1Alg_fst_iota]
    have hc4 : z4Coeff 4 (tensorAlgebraMap ℤ (LinearMap.fst ℤ (ZMod 4) twoTorSub) w4.1) = 2 := by
      have hm : tensorAlgebraMap ℤ (LinearMap.fst ℤ (ZMod 4) twoTorSub) w4.1 =
          (2 : ℤ) • (TensorAlgebra.ι ℤ (1 : ZMod 4) ^ 4) := by
        change tensorAlgebraMap ℤ _ ((2 : ℤ) • _) = _
        rw [AlgHom.map_smul_of_tower]; simp [x, tensorAlgebraMap]
      have hsq : ∀ k : Fin 5,
          z4Coeff k (TensorAlgebra.ι ℤ (1 : ZMod 4) * TensorAlgebra.ι ℤ (1 : ZMod 4)) =
            if k = 2 then 1 else 0 := fun k => by
        rw [z4Coeff_mul]; fin_cases k <;> simp [Fin.sum_univ_five, z4Coeff_iota]
      have hp4 : TensorAlgebra.ι ℤ (1 : ZMod 4) ^ 4 =
          (TensorAlgebra.ι ℤ (1 : ZMod 4) * TensorAlgebra.ι ℤ (1 : ZMod 4)) *
          (TensorAlgebra.ι ℤ (1 : ZMod 4) * TensorAlgebra.ι ℤ (1 : ZMod 4)) := by
        simp [pow_succ, pow_zero, mul_assoc]
      rw [hm, map_smul, hp4, z4Coeff_mul 4]
      simp [Fin.sum_univ_five, hsq]
    exact Prod.ext (by simp [counterEval, hd1, z])
      (Subtype.ext (by simp [counterEval, hd1, gammaLieMap_coe, hc4, z]))
  have h2a2 : (2 : H.carrier) * ((g.toLinearMap x).1 * (g.toLinearMap x).1) = 0 := by
    have h := prim_hom_eval_two_sq ℤ counterObj H g x w2.2
    have he : (g.toLinearMap (counterEval w2)).1 = (g.toLinearMap 0).1 :=
      congrArg (fun u : CounterCarrier => (g.toLinearMap u).1) hev2
    have hz0 : (g.toLinearMap 0).1 = 0 := congrArg Subtype.val (map_zero g.toLinearMap)
    exact h.symm.trans (he.trans hz0)
  have hgz : (g.toLinearMap z).1 = 0 := by
    have h := prim_hom_eval_two_pow4 ℤ counterObj H g x w4.2
    have he : (g.toLinearMap z).1 = (g.toLinearMap (counterEval w4)).1 :=
      congrArg (fun u : CounterCarrier => (g.toLinearMap u).1) hev4.symm
    have hr : ((2 : H.carrier) * ((g.toLinearMap x).1 * (g.toLinearMap x).1)) *
        ((g.toLinearMap x).1 * (g.toLinearMap x).1) = 0 :=
      (congrArg (· * ((g.toLinearMap x).1 * (g.toLinearMap x).1)) h2a2).trans (zero_mul _)
    exact he.trans (h.trans hr)
  exact Subtype.ext hgz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363288.main) := by
  intro hmain
  rcases hmain (primitivesFunctor ℤ) (primitivesFunctor_isPrimitives ℤ) with ⟨U, adj, _, hfaith⟩
  have hcomp : CategoryTheory.CategoryStruct.comp inrHom (adj.unit.app counterObj) =
      CategoryTheory.CategoryStruct.comp zeroHom (adj.unit.app counterObj) := by
    have hkill := counter_hom_kills_z (U.obj counterObj) (adj.unit.app counterObj)
    have hlin :
        (CategoryTheory.CategoryStruct.comp inrHom (adj.unit.app counterObj)).toLinearMap =
        (CategoryTheory.CategoryStruct.comp zeroHom (adj.unit.app counterObj)).toLinearMap := by
      refine DFunLike.ext _ _ (fun b => ?_)
      rcases b with ⟨c, hc⟩
      have hc02 : c = 0 ∨ c = 2 := by
        change (2 : ZMod 4) * c = 0 at hc
        fin_cases c
        · exact Or.inl rfl
        · exact absurd (show (2 : ℕ) = 0 from congrArg ZMod.val hc) (by omega)
        · exact Or.inr rfl
        · exact absurd (show (2 : ℕ) = 0 from congrArg ZMod.val hc) (by omega)
      rcases hc02 with rfl | rfl
      · exact rfl
      · change (adj.unit.app counterObj).toLinearMap ((0 : ZMod 4), ⟨2, two_mem_twoTor⟩) =
          (adj.unit.app counterObj).toLinearMap 0
        rw [map_zero]; exact hkill
    cases h1 : CategoryTheory.CategoryStruct.comp inrHom (adj.unit.app counterObj) with
    | mk f1 m1 =>
      cases h2 : CategoryTheory.CategoryStruct.comp zeroHom (adj.unit.app counterObj) with
      | mk f2 m2 =>
        rw [h1, h2] at hlin
        cases hlin
        rfl
  have hU : U.map inrHom = U.map zeroHom := by
    apply (adj.homEquiv twoTorObj (U.obj counterObj)).injective
    have he : ∀ f : twoTorObj ⟶ counterObj,
        adj.homEquiv twoTorObj (U.obj counterObj) (U.map f) =
          CategoryTheory.CategoryStruct.comp f (adj.unit.app counterObj) := by
      intro f
      rw [CategoryTheory.Adjunction.homEquiv_unit]
      exact (adj.unit.naturality f).symm
    rw [he inrHom, he zeroHom, hcomp]
  have heq : inrHom = zeroHom := hfaith.map_injective hU
  have hval : (2 : ZMod 4) = 0 := congrArg
    (fun h : twoTorObj ⟶ counterObj => (h.toLinearMap ⟨2, two_mem_twoTor⟩).2.1) heq
  exact absurd (show (2 : ℕ) = 0 from congrArg ZMod.val hval) (by omega)
