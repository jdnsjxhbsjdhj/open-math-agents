import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1
import Mathlib

/-!
# Lower Bound `n ≤ 32 → ¬ Admissible n` for 3-Error-Correcting PI Qubit Codes

Adapted from Chucheng Xiang's MIT-licensed `pi-qec-t3-exact` v1.0.0
(https://doi.org/10.5281/zenodo.25003938, `lean/PIQEC/Lower/`).
Copyright (c) 2026 Chucheng Xiang (MIT License).
Ported to a single Lean 4.33.1 file with recurrence-generated `FInt`/`PInt` tables
and bridged to `OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible`.
-/


-- === Defs.lean ===

namespace PIQEC

inductive Pauli : Type
  | I : Pauli
  | X : Pauli
  | Y : Pauli
  | Z : Pauli
  deriving DecidableEq, Repr

instance : Fintype Pauli where
  elems := {Pauli.I, Pauli.X, Pauli.Y, Pauli.Z}
  complete p := by cases p <;> simp

def pauliFlip : Pauli → Bool → Bool
  | Pauli.I, b => b
  | Pauli.X, b => !b
  | Pauli.Y, b => !b
  | Pauli.Z, b => b

def pauliPhase : Pauli → Bool → ℂ
  | Pauli.I, _ => 1
  | Pauli.X, _ => 1
  | Pauli.Y, false => Complex.I
  | Pauli.Y, true => -Complex.I
  | Pauli.Z, false => 1
  | Pauli.Z, true => -1

lemma pauliFlip_involutive (p : Pauli) (b : Bool) :
    pauliFlip p (pauliFlip p b) = b := by
  cases p <;> cases b <;> rfl

lemma star_pauliPhase_eq_pauliPhase_flip (p : Pauli) (b : Bool) :
    star (pauliPhase p b) = pauliPhase p (pauliFlip p b) := by
  cases p <;> cases b <;> simp [pauliPhase, pauliFlip]

lemma pauliPhase_mul_flip (p : Pauli) (b : Bool) :
    pauliPhase p b * pauliPhase p (pauliFlip p b) = 1 := by
  cases p <;> cases b <;> simp [pauliPhase, pauliFlip]

def applyPauliFlip {n : ℕ} (P : Fin n → Pauli) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => pauliFlip (P i) (x i)

def applyPauliPhase {n : ℕ} (P : Fin n → Pauli) (x : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, pauliPhase (P i) (x i)

lemma applyPauliFlip_involutive {n : ℕ} (P : Fin n → Pauli) (x : Fin n → Bool) :
    applyPauliFlip P (applyPauliFlip P x) = x := by
  funext i
  exact pauliFlip_involutive (P i) (x i)

def applyPauli {n : ℕ} (P : Fin n → Pauli) (c : (Fin n → Bool) → ℂ) :
    (Fin n → Bool) → ℂ :=
  fun y => applyPauliPhase P (applyPauliFlip P y) * c (applyPauliFlip P y)

def innerProd {n : ℕ} (u v : (Fin n → Bool) → ℂ) : ℂ :=
  ∑ x : Fin n → Bool, star (u x) * v x

def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card

def pauliWeight {n : ℕ} (P : Fin n → Pauli) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => P i ≠ Pauli.I)).card

def IsSymmetric {n : ℕ} (c : (Fin n → Bool) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), c (x ∘ σ) = c x

structure IsAdmissiblePICode (n t : ℕ) where
  c : Fin 2 → (Fin n → Bool) → ℂ
  sym : ∀ a : Fin 2, IsSymmetric (c a)
  orthonormal : ∀ a b : Fin 2, innerProd (c a) (c b) = if a = b then 1 else 0
  kl : ∀ P : Fin n → Pauli, pauliWeight P ≤ 2 * t →
    ∃ lam : ℂ, ∀ a b : Fin 2,
      innerProd (c a) (applyPauli P (c b)) = if a = b then lam else 0

def piCodeExists (n t : ℕ) : Prop :=
  Nonempty (IsAdmissiblePICode n t)

lemma innerProd_conj_symm {n : ℕ} (u v : (Fin n → Bool) → ℂ) :
    star (innerProd u v) = innerProd v u := by
  simp only [innerProd, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma innerProd_applyPauli_eq {n : ℕ} (P : Fin n → Pauli) (u v : (Fin n → Bool) → ℂ) :
    innerProd u (applyPauli P v) =
      ∑ x : Fin n → Bool,
        star (u (applyPauliFlip P x)) * applyPauliPhase P x * v x := by
  unfold innerProd applyPauli
  refine Fintype.sum_equiv
    { toFun := applyPauliFlip P
      invFun := applyPauliFlip P
      left_inv := applyPauliFlip_involutive P
      right_inv := applyPauliFlip_involutive P }
    _ _ (fun y => ?_)
  simp only [Equiv.coe_fn_mk, applyPauliFlip_involutive]
  ring

lemma innerProd_applyPauli_hermitian {n : ℕ} (P : Fin n → Pauli) (u v : (Fin n → Bool) → ℂ) :
    star (innerProd u (applyPauli P v)) = innerProd v (applyPauli P u) := by
  rw [innerProd_applyPauli_eq, innerProd_applyPauli_eq]
  simp only [star_sum, star_mul', star_star]
  refine Fintype.sum_equiv
    { toFun := applyPauliFlip P
      invFun := applyPauliFlip P
      left_inv := applyPauliFlip_involutive P
      right_inv := applyPauliFlip_involutive P }
    _ _ (fun x => ?_)
  simp only [Equiv.coe_fn_mk, applyPauliFlip_involutive]
  have hphase : star (applyPauliPhase P x) = applyPauliPhase P (applyPauliFlip P x) := by
    simp only [applyPauliPhase, applyPauliFlip, star_prod]
    exact Finset.prod_congr rfl (fun i _ => star_pauliPhase_eq_pauliPhase_flip (P i) (x i))
  rw [hphase]
  ring

lemma hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  calc hammingWeight x
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma hammingWeight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  unfold hammingWeight
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

lemma isSymmetric_of_hammingWeight {n : ℕ} (f : ℕ → ℂ) :
    IsSymmetric (fun x : Fin n → Bool => f (hammingWeight x)) := by
  intro σ x
  simp [hammingWeight_comp_perm]

lemma kl_of_diag_off {n : ℕ} {c₀ c₁ : (Fin n → Bool) → ℂ} {P : Fin n → Pauli}
    (hdiag : innerProd c₀ (applyPauli P c₀) = innerProd c₁ (applyPauli P c₁))
    (hoff : innerProd c₀ (applyPauli P c₁) = 0) :
    ∃ lam : ℂ, ∀ a b : Fin 2,
      innerProd (fun x => if a = 0 then c₀ x else c₁ x)
        (applyPauli P (fun x => if b = 0 then c₀ x else c₁ x)) = if a = b then lam else 0 := by
  refine ⟨innerProd c₀ (applyPauli P c₀), fun a b => ?_⟩
  fin_cases a <;> fin_cases b
  · simp
  · simp [hoff]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
    rw [← innerProd_applyPauli_hermitian, hoff, star_zero]
  · simp [hdiag]

end PIQEC

-- === PauliDicke.lean ===

namespace PIQEC

lemma sum_bool_fun_card {α : Type*} [Fintype α] [DecidableEq α] (f : ℕ → ℂ) :
    (∑ x : α → Bool, f (Finset.univ.filter (fun i : α => x i = true)).card) =
      ∑ k ∈ Finset.range (Fintype.card α + 1), ((Fintype.card α).choose k : ℂ) * f k := by
  let e : (α → Bool) ≃ Finset α :=
    { toFun := fun x => Finset.univ.filter (fun i => x i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun x => by
        funext i
        by_cases h : x i = true <;> simp [h]
      right_inv := fun s => by
        ext i
        simp }
  have h1 : (∑ x : α → Bool, f (Finset.univ.filter (fun i : α => x i = true)).card) =
      ∑ s : Finset α, f s.card :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [h1]
  have hpart : (Finset.univ : Finset (Finset α)) =
      (Finset.range (Fintype.card α + 1)).biUnion
        (fun k => Finset.powersetCard k (Finset.univ : Finset α)) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
    exact ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_univ s), rfl⟩
  have hdisj : Set.PairwiseDisjoint
      (Finset.range (Fintype.card α + 1) : Set ℕ)
      (fun k => Finset.powersetCard k (Finset.univ : Finset α)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hconst : ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset α), f s.card =
      ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset α), f k := by
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

lemma innerProd_hammingWeight {n : ℕ} (U V : ℕ → ℂ) :
    innerProd (fun x : Fin n → Bool => U (hammingWeight x))
              (fun x : Fin n → Bool => V (hammingWeight x)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (star (U k) * V k) := by
  unfold innerProd hammingWeight
  simpa [Fintype.card_fin] using
    sum_bool_fun_card (α := Fin n) (fun k => star (U k) * V k)

def reducedForm (n d : ℕ) (U V : ℕ → ℂ) (a b : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n - d + 1),
    ((n - d).choose j : ℂ) * (star (U (j + a)) * V (j + b))

lemma exists_superset_support_card {n d : ℕ} (P : Fin n → Pauli)
    (hw : pauliWeight P ≤ d) (hd : d ≤ n) :
    ∃ T : Finset (Fin n), T.card = d ∧ ∀ i : Fin n, i ∉ T → P i = Pauli.I := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => P i ≠ Pauli.I)
  have hScard : S.card ≤ d := hw
  have hcompl : d - S.card ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcompl
  refine ⟨S ∪ R, ?_, ?_⟩
  · have hdisj : Disjoint S R :=
      Finset.disjoint_left.mpr (fun x hxS hxR => (Finset.mem_compl.mp (hRsub hxR)) hxS)
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
    omega
  · intro i hi
    by_contra hne
    have hiS : i ∈ S := by simp [S, hne]
    exact hi (Finset.mem_union_left R hiS)

lemma innerProd_applyPauli_hammingWeight_of_subset {n d : ℕ}
    (U V : ℕ → ℂ) (P : Fin n → Pauli) (T : Finset (Fin n))
    (hTcard : T.card = d) (hsupp : ∀ i : Fin n, i ∉ T → P i = Pauli.I) :
    innerProd (fun x : Fin n → Bool => U (hammingWeight x))
              (applyPauli P (fun x : Fin n → Bool => V (hammingWeight x))) =
      ∑ x₁ : {i : Fin n // i ∈ T} → Bool,
        (∏ i : {i : Fin n // i ∈ T}, pauliPhase (P i.1) (x₁ i)) *
          reducedForm n d U V
            (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => pauliFlip (P i.1) (x₁ i) = true)).card
            (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => x₁ i = true)).card := by
  rw [innerProd_applyPauli_eq]
  let e : (Fin n → Bool) ≃ ({i : Fin n // i ∈ T} → Bool) × ({i : Fin n // i ∉ T} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if hi : i ∈ T then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun x => by
        funext i
        by_cases hi : i ∈ T <;> simp [hi]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext ⟨i, hi⟩ <;> simp [hi] }
  have hhw : ∀ x : Fin n → Bool,
      hammingWeight x =
        (Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => x i.1 = true)).card +
        (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => x i.1 = true)).card := by
    intro x
    unfold hammingWeight
    have hsplit : (Finset.univ.filter (fun i : Fin n => x i = true)) =
        (Finset.univ.filter (fun i : Fin n => i ∉ T ∧ x i = true)) ∪
        (Finset.univ.filter (fun i : Fin n => i ∈ T ∧ x i = true)) := by
      ext i
      by_cases hi : i ∈ T <;> simp [hi]
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin n => i ∉ T ∧ x i = true))
        (Finset.univ.filter (fun i : Fin n => i ∈ T ∧ x i = true)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.1 h2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    congr 1
    · refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · intro ⟨i, hiT⟩ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, by simp [hiT, hi], rfl⟩
    · refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · intro ⟨i, hiT⟩ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, by simp [hiT, hi], rfl⟩
  have hphase : ∀ x : Fin n → Bool,
      applyPauliPhase P x = ∏ i : {i : Fin n // i ∈ T}, pauliPhase (P i.1) (x i.1) := by
    intro x
    unfold applyPauliPhase
    rw [← Finset.prod_subset (Finset.subset_univ T)]
    · exact (Finset.prod_coe_sort T (fun i => pauliPhase (P i) (x i))).symm
    · intro i _ hiT
      rw [hsupp i hiT]
      rfl
  have hflip_out : ∀ (x : Fin n → Bool) (i : {i : Fin n // i ∉ T}),
      applyPauliFlip P x i.1 = x i.1 := by
    intro x ⟨i, hi⟩
    simp [applyPauliFlip, hsupp i hi, pauliFlip]
  have hsum := Fintype.sum_equiv e
    (fun x : Fin n → Bool =>
      star (U (hammingWeight (applyPauliFlip P x))) * applyPauliPhase P x * V (hammingWeight x))
    (fun p : ({i : Fin n // i ∈ T} → Bool) × ({i : Fin n // i ∉ T} → Bool) =>
      (∏ i : {i : Fin n // i ∈ T}, pauliPhase (P i.1) (p.1 i)) *
        (star (U ((Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => p.2 i = true)).card +
                  (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => pauliFlip (P i.1) (p.1 i) = true)).card)) *
         V ((Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => p.2 i = true)).card +
            (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => p.1 i = true)).card)))
    (fun x => by
      rw [hhw (applyPauliFlip P x), hhw x, hphase x]
      have hfilt : (Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => applyPauliFlip P x i.1 = true)) =
          Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => x i.1 = true) := by
        ext i
        simp [hflip_out x i]
      rw [hfilt]
      simp only [e, Equiv.coe_fn_mk, applyPauliFlip]
      rw [mul_comm (star _) _, mul_assoc]
      congr 2)
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x₁ _ => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  have hcard_compl : Fintype.card {i : Fin n // i ∉ T} = n - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hTcard]
  have hres := sum_bool_fun_card (α := {i : Fin n // i ∉ T}) (fun j =>
    star (U (j + (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => pauliFlip (P i.1) (x₁ i) = true)).card)) *
    V (j + (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => x₁ i = true)).card))
  rw [hcard_compl] at hres
  exact hres

end PIQEC

-- === Singleton.lean ===

namespace PIQEC.Lower

def pauliMat (p : Pauli) (a b : Bool) : ℂ :=
  if pauliFlip p b = a then pauliPhase p b else 0

lemma single_qubit_pauli_completeness (a b a' b' : Bool) :
    (∑ p : Pauli, pauliMat p a b * pauliMat p b' a') =
      if a = a' ∧ b = b' then 2 else 0 := by
  have huniv : (Finset.univ : Finset Pauli) = {Pauli.I, Pauli.X, Pauli.Y, Pauli.Z} := rfl
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Pauli.noConfusion, or_self, not_false_eq_true, reduceCtorEq]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [pauliMat, pauliFlip, pauliPhase] <;> ring

lemma multi_qubit_pauli_completeness {α : Type*} [Fintype α] [DecidableEq α]
    (x y x' y' : α → Bool) :
    (∑ P : α → Pauli,
      (∏ i : α, pauliMat (P i) (x i) (y i)) * (∏ i : α, pauliMat (P i) (y' i) (x' i))) =
      if x = x' ∧ y = y' then (2 : ℂ) ^ (Fintype.card α) else 0 := by
  have h1 :
      (∑ P : α → Pauli,
        (∏ i : α, pauliMat (P i) (x i) (y i)) * (∏ i : α, pauliMat (P i) (y' i) (x' i))) =
      ∑ P : α → Pauli, ∏ i : α, (pauliMat (P i) (x i) (y i) * pauliMat (P i) (y' i) (x' i)) := by
    refine Finset.sum_congr rfl (fun P _ => (Finset.prod_mul_distrib).symm)
  rw [h1]
  rw [← Fintype.prod_sum (fun (i : α) (p : Pauli) => pauliMat p (x i) (y i) * pauliMat p (y' i) (x' i))]
  simp_rw [single_qubit_pauli_completeness]
  by_cases h : x = x' ∧ y = y'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [if_neg h]
    have hex : ∃ i : α, ¬ (x i = x' i ∧ y i = y' i) := by
      by_contra hall
      push_neg at hall
      exact h ⟨funext (fun i => (hall i).1), funext (fun i => (hall i).2)⟩
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

lemma eq_zero_of_pauli_trace_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : (α → Bool) → (α → Bool) → ℂ)
    (hzero : ∀ P : α → Pauli,
      (∑ x : α → Bool, ∑ y : α → Bool, M x y * ∏ i : α, pauliMat (P i) (y i) (x i)) = 0) :
    ∀ x y : α → Bool, M x y = 0 := by
  intro x' y'
  have hsum :
      (∑ P : α → Pauli,
        (∑ x : α → Bool, ∑ y : α → Bool, M x y * ∏ i : α, pauliMat (P i) (y i) (x i)) *
          (∏ i : α, pauliMat (P i) (x' i) (y' i))) = 0 :=
    Finset.sum_eq_zero (fun P _ => by rw [hzero P, zero_mul])
  have hswap :
      (∑ P : α → Pauli,
        (∑ x : α → Bool, ∑ y : α → Bool, M x y * ∏ i : α, pauliMat (P i) (y i) (x i)) *
          (∏ i : α, pauliMat (P i) (x' i) (y' i))) =
      ∑ x : α → Bool, ∑ y : α → Bool, M x y *
        (∑ P : α → Pauli,
          (∏ i : α, pauliMat (P i) (y i) (x i)) * (∏ i : α, pauliMat (P i) (x' i) (y' i))) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum]
  rw [hswap] at hsum
  simp_rw [multi_qubit_pauli_completeness] at hsum
  have hcollapse :
      (∑ x : α → Bool, ∑ y : α → Bool,
        M x y * (if y = y' ∧ x = x' then (2 : ℂ) ^ Fintype.card α else 0)) =
      M x' y' * (2 : ℂ) ^ Fintype.card α := by
    have hinner : ∀ x : α → Bool,
        (∑ y : α → Bool, M x y * (if y = y' ∧ x = x' then (2 : ℂ) ^ Fintype.card α else 0)) =
          if x = x' then M x y' * (2 : ℂ) ^ Fintype.card α else 0 := by
      intro x
      by_cases hx : x = x'
      · subst hx
        simp only [and_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hx]
    simp_rw [hinner]
    simp
  rw [hcollapse] at hsum
  have hpow : ((2 : ℂ) ^ Fintype.card α) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp hsum).resolve_right hpow

lemma reduced_density_of_kl_subset {n t : ℕ} (code : IsAdmissiblePICode n t)
    (S : Finset (Fin n)) (hScard : S.card ≤ 2 * t) :
    let e : (Fin n → Bool) ≃ ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
      { toFun := fun x => (fun i => x i.1, fun i => x i.1)
        invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
        left_inv := fun x => by funext i; by_cases hi : i ∈ S <;> simp [hi]
        right_inv := fun ⟨p₁, p₂⟩ => by ext ⟨i, hi⟩ <;> simp [hi] }
    let M : Fin 2 → Fin 2 → ({i : Fin n // i ∈ S} → Bool) → ({i : Fin n // i ∈ S} → Bool) → ℂ :=
      fun a b xA yA => ∑ xB : {i : Fin n // i ∉ S} → Bool,
        code.c a (e.symm (xA, xB)) * star (code.c b (e.symm (yA, xB)))
    (∀ xA yA, M 0 0 xA yA = M 1 1 xA yA) ∧
    (∀ xA yA, M 0 1 xA yA = 0) ∧
    (∀ xA yA, M 1 0 xA yA = 0) := by
  intro e M
  have htrace : ∀ (a b : Fin 2) (PA : {i : Fin n // i ∈ S} → Pauli),
      (∑ xA, ∑ yA, M a b xA yA * ∏ i : {i : Fin n // i ∈ S}, pauliMat (PA i) (yA i) (xA i)) =
        innerProd (code.c b) (applyPauli (fun i => if hi : i ∈ S then PA ⟨i, hi⟩ else Pauli.I) (code.c a)) := by
    intro a b PA
    let P : Fin n → Pauli := fun i => if hi : i ∈ S then PA ⟨i, hi⟩ else Pauli.I
    rw [innerProd_applyPauli_eq]
    have hphase : ∀ x : Fin n → Bool,
        applyPauliPhase P x = ∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (x i.1) := by
      intro x
      unfold applyPauliPhase
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · rw [← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl (fun ⟨i, hi⟩ _ => by simp [P, hi])
      · intro i _ hiS; simp [P, hiS, pauliPhase]
    have hflip : ∀ (xA : {i : Fin n // i ∈ S} → Bool) (xB : {i : Fin n // i ∉ S} → Bool),
        applyPauliFlip P (e.symm (xA, xB)) =
          e.symm (fun i => pauliFlip (PA i) (xA i), xB) := by
      intro xA xB
      funext i
      by_cases hi : i ∈ S
      · simp [applyPauliFlip, e, P, hi]
      · simp [applyPauliFlip, e, P, hi, pauliFlip]
    have hrhs :
        (∑ x : Fin n → Bool, star (code.c b (applyPauliFlip P x)) * applyPauliPhase P x * code.c a x) =
        ∑ xA : {i : Fin n // i ∈ S} → Bool, ∑ xB : {i : Fin n // i ∉ S} → Bool,
          star (code.c b (e.symm (fun i => pauliFlip (PA i) (xA i), xB))) *
            (∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (xA i)) *
            code.c a (e.symm (xA, xB)) := by
      have hprod_sum :
          (∑ xA : {i : Fin n // i ∈ S} → Bool, ∑ xB : {i : Fin n // i ∉ S} → Bool,
            star (code.c b (e.symm (fun i => pauliFlip (PA i) (xA i), xB))) *
              (∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (xA i)) *
              code.c a (e.symm (xA, xB))) =
          ∑ p : ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool),
            star (code.c b (e.symm (fun i => pauliFlip (PA i) (p.1 i), p.2))) *
              (∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (p.1 i)) *
              code.c a (e.symm p) :=
        (Fintype.sum_prod_type (fun p : ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool) =>
          star (code.c b (e.symm (fun i => pauliFlip (PA i) (p.1 i), p.2))) *
            (∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (p.1 i)) *
            code.c a (e.symm p))).symm
      rw [hprod_sum]
      refine Fintype.sum_equiv e _ _ (fun x => ?_)
      have hx : e.symm (e x) = x := e.symm_apply_apply x
      have hf := hflip (e x).1 (e x).2
      rw [hx] at hf
      rw [hf, hphase x, hx]
      rfl
    rw [hrhs]
    have hlhs : ∀ xA : {i : Fin n // i ∈ S} → Bool,
        (∑ yA : {i : Fin n // i ∈ S} → Bool,
          M a b xA yA * ∏ i : {i : Fin n // i ∈ S}, pauliMat (PA i) (yA i) (xA i)) =
        M a b xA (fun i => pauliFlip (PA i) (xA i)) *
          ∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (xA i) := by
      intro xA
      let y₀ : {i : Fin n // i ∈ S} → Bool := fun i => pauliFlip (PA i) (xA i)
      have hprod : ∀ yA : {i : Fin n // i ∈ S} → Bool,
          (∏ i : {i : Fin n // i ∈ S}, pauliMat (PA i) (yA i) (xA i)) =
            if yA = y₀ then ∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (xA i) else 0 := by
        intro yA
        by_cases hy : yA = y₀
        · subst hy
          rw [if_pos rfl]
          refine Finset.prod_congr rfl (fun i _ => by simp [pauliMat, y₀])
        · rw [if_neg hy]
          have hex : ∃ i, pauliFlip (PA i) (xA i) ≠ yA i := by
            by_contra hall; push_neg at hall
            exact hy (funext (fun i => (hall i).symm))
          obtain ⟨i₀, hi₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [pauliMat, hi₀])
      simp_rw [hprod, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ y₀, if_pos (Finset.mem_univ y₀)]
    simp_rw [hlhs]
    refine Finset.sum_congr rfl (fun xA _ => ?_)
    dsimp only [M]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun xB _ => by ring)
  have hwt : ∀ PA : {i : Fin n // i ∈ S} → Pauli,
      pauliWeight (fun i => if hi : i ∈ S then PA ⟨i, hi⟩ else Pauli.I) ≤ 2 * t := by
    intro PA
    calc pauliWeight (fun i => if hi : i ∈ S then PA ⟨i, hi⟩ else Pauli.I)
        ≤ S.card := by
          refine Finset.card_le_card (fun i hi => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_contra hiS
          simp [hiS] at hi
      _ ≤ 2 * t := hScard
  refine ⟨?_, ?_, ?_⟩
  · have hz := eq_zero_of_pauli_trace_zero (fun xA yA => M 0 0 xA yA - M 1 1 xA yA) (fun PA => by
      simp_rw [sub_mul, Finset.sum_sub_distrib, htrace]
      obtain ⟨lam, hlam⟩ := code.kl _ (hwt PA)
      rw [hlam 0 0, hlam 1 1]; simp)
    intro xA yA
    exact sub_eq_zero.mp (hz xA yA)
  · exact eq_zero_of_pauli_trace_zero (M 0 1) (fun PA => by
      rw [htrace]
      obtain ⟨lam, hlam⟩ := code.kl _ (hwt PA)
      simpa using hlam 1 0)
  · exact eq_zero_of_pauli_trace_zero (M 1 0) (fun PA => by
      rw [htrace]
      obtain ⟨lam, hlam⟩ := code.kl _ (hwt PA)
      simpa using hlam 0 1)

theorem no_pi_code_le_four_t {n t : ℕ} (hn : n ≤ 4 * t) : ¬ piCodeExists n t := by
  rintro ⟨code⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < 2 * t)
  have hScard : S.card ≤ 2 * t := by
    have hsub : (S.image Fin.val) ⊆ Finset.range (2 * t) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.range (2 * t)).card := Finset.card_le_card hsub
      _ = 2 * t := Finset.card_range (2 * t)
  have hScompl_card : Sᶜ.card ≤ 2 * t := by
    rw [Finset.card_compl, Fintype.card_fin]
    by_cases h2t : 2 * t ≤ n
    · have hSeq : S.card = 2 * t := by
        have him : S.image Fin.val = Finset.range (2 * t) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, S]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
        rw [← Finset.card_image_of_injective S Fin.val_injective, him, Finset.card_range]
      omega
    · omega
  let e : (Fin n → Bool) ≃ ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun x => by funext i; by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨p₁, p₂⟩ => by ext ⟨i, hi⟩ <;> simp [hi] }
  let M : Fin 2 → Fin 2 → ({i : Fin n // i ∈ S} → Bool) → ({i : Fin n // i ∈ S} → Bool) → ℂ :=
    fun a b xA yA => ∑ xB : {i : Fin n // i ∉ S} → Bool,
      code.c a (e.symm (xA, xB)) * star (code.c b (e.symm (yA, xB)))
  let N : Fin 2 → Fin 2 → ({i : Fin n // i ∉ S} → Bool) → ({i : Fin n // i ∉ S} → Bool) → ℂ :=
    fun a b xB yB => ∑ xA : {i : Fin n // i ∈ S} → Bool,
      code.c a (e.symm (xA, xB)) * star (code.c b (e.symm (xA, yB)))
  obtain ⟨hM_diag', hM01', hM10'⟩ := reduced_density_of_kl_subset code S hScard
  have hM_diag : ∀ xA yA, M 0 0 xA yA = M 1 1 xA yA := hM_diag'
  have hM01 : ∀ xA yA, M 0 1 xA yA = 0 := hM01'
  have hM10 : ∀ xA yA, M 1 0 xA yA = 0 := hM10'

  obtain ⟨hN_diag', hN01', hN10'⟩ := reduced_density_of_kl_subset code Sᶜ hScompl_card
  have hN_eq : ∀ a b xB yB,
      N a b xB yB =
        ∑ xA : {i : Fin n // i ∉ Sᶜ} → Bool,
          code.c a (fun i => if hi : i ∈ Sᶜ then xB ⟨i, Finset.mem_compl.mp hi⟩ else xA ⟨i, hi⟩) *
            star (code.c b (fun i => if hi : i ∈ Sᶜ then yB ⟨i, Finset.mem_compl.mp hi⟩ else xA ⟨i, hi⟩)) := by
    intro a b xB yB
    let fB : {i : Fin n // i ∈ S} ≃ {i : Fin n // i ∉ Sᶜ} :=
      { toFun := fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩
        invFun := fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    refine Fintype.sum_equiv (Equiv.arrowCongr fB (Equiv.refl Bool)) _ _ (fun xA => ?_)
    have hfun : ∀ zB : {i : Fin n // i ∉ S} → Bool,
        e.symm (xA, zB) = (fun i => if hi : i ∈ Sᶜ then zB ⟨i, Finset.mem_compl.mp hi⟩
          else (Equiv.arrowCongr fB (Equiv.refl Bool) xA) ⟨i, hi⟩) := by
      intro zB
      funext i
      by_cases hi : i ∈ S
      · have hi' : i ∉ Sᶜ := by simpa using hi
        simp [e, hi, hi', fB]
      · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        simp [e, hi, hi']
    rw [hfun xB, hfun yB]
  have hN_diag : ∀ xB yB, N 0 0 xB yB = N 1 1 xB yB := by
    intro xB yB
    let gB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => xB ⟨i, Finset.mem_compl.mp hi⟩
    let hB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => yB ⟨i, Finset.mem_compl.mp hi⟩
    simpa [hN_eq, gB, hB] using hN_diag' gB hB
  have hN01 : ∀ xB yB, N 0 1 xB yB = 0 := by
    intro xB yB
    let gB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => xB ⟨i, Finset.mem_compl.mp hi⟩
    let hB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => yB ⟨i, Finset.mem_compl.mp hi⟩
    simpa [hN_eq, gB, hB] using hN01' gB hB
  have hN10 : ∀ xB yB, N 1 0 xB yB = 0 := by
    intro xB yB
    let gB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => xB ⟨i, Finset.mem_compl.mp hi⟩
    let hB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => yB ⟨i, Finset.mem_compl.mp hi⟩
    simpa [hN_eq, gB, hB] using hN10' gB hB

  have hswap1 :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ xA, ∑ yA, M a b xA yA * star (M a b xA yA)) =
      ∑ xB, ∑ yB, (N 0 0 xB yB + N 1 1 xB yB) * star (N 0 0 xB yB + N 1 1 xB yB) := by
    have hL :
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ xA, ∑ yA, M a b xA yA * star (M a b xA yA)) =
        ∑ xB, ∑ yB,
          (∑ a : Fin 2, ∑ xA, code.c a (e.symm (xA, xB)) * star (code.c a (e.symm (xA, yB)))) *
          (∑ b : Fin 2, ∑ yA, star (code.c b (e.symm (yA, xB))) * code.c b (e.symm (yA, yB))) := by
      simp only [M, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; arg 2; ext xA; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun xB _ => ?_)
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; arg 2; ext xA; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun yB _ => ?_)
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun xA _ =>
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun yA _ => by ring))))
    rw [hL]
    refine Finset.sum_congr rfl (fun xB _ => Finset.sum_congr rfl (fun yB _ => ?_))
    have h1 : (∑ a : Fin 2, ∑ xA, code.c a (e.symm (xA, xB)) * star (code.c a (e.symm (xA, yB)))) =
        N 0 0 xB yB + N 1 1 xB yB := Fin.sum_univ_two _
    have h2 : (∑ b : Fin 2, ∑ yA, star (code.c b (e.symm (yA, xB))) * code.c b (e.symm (yA, yB))) =
        star (N 0 0 xB yB + N 1 1 xB yB) := by
      rw [Fin.sum_univ_two]
      simp only [N, star_add, star_sum, star_mul', star_star]
    rw [h1, h2]

  have hswap2 :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ xB, ∑ yB, N a b xB yB * star (N a b xB yB)) =
      ∑ xA, ∑ yA, (M 0 0 xA yA + M 1 1 xA yA) * star (M 0 0 xA yA + M 1 1 xA yA) := by
    have hL :
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ xB, ∑ yB, N a b xB yB * star (N a b xB yB)) =
        ∑ xA, ∑ yA,
          (∑ a : Fin 2, ∑ xB, code.c a (e.symm (xA, xB)) * star (code.c a (e.symm (yA, xB)))) *
          (∑ b : Fin 2, ∑ yB, star (code.c b (e.symm (xA, yB))) * code.c b (e.symm (yA, yB))) := by
      simp only [N, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; arg 2; ext xB; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun xA _ => ?_)
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; arg 2; ext xB; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun yA _ => ?_)
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun xB _ =>
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun yB _ => by ring))))
    rw [hL]
    refine Finset.sum_congr rfl (fun xA _ => Finset.sum_congr rfl (fun yA _ => ?_))
    have h1 : (∑ a : Fin 2, ∑ xB, code.c a (e.symm (xA, xB)) * star (code.c a (e.symm (yA, xB)))) =
        M 0 0 xA yA + M 1 1 xA yA := Fin.sum_univ_two _
    have h2 : (∑ b : Fin 2, ∑ yB, star (code.c b (e.symm (xA, yB))) * code.c b (e.symm (yA, yB))) =
        star (M 0 0 xA yA + M 1 1 xA yA) := by
      rw [Fin.sum_univ_two]
      simp only [M, star_add, star_sum, star_mul', star_star]
    rw [h1, h2]
  let PM : ℂ := ∑ xA, ∑ yA, M 0 0 xA yA * star (M 0 0 xA yA)
  let PN : ℂ := ∑ xB, ∑ yB, N 0 0 xB yB * star (N 0 0 xB yB)
  have h1 : 2 * PM = 4 * PN := by
    have hL : (∑ a : Fin 2, ∑ b : Fin 2, ∑ xA, ∑ yA, M a b xA yA * star (M a b xA yA)) = 2 * PM := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [← hM_diag, hM01, hM10, star_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      dsimp only [PM]; ring
    have hR : (∑ xB, ∑ yB, (N 0 0 xB yB + N 1 1 xB yB) * star (N 0 0 xB yB + N 1 1 xB yB)) = 4 * PN := by
      dsimp only [PN]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun xB _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun yB _ => ?_)
      rw [← hN_diag xB yB, star_add]; ring
    rw [← hL, ← hR]; exact hswap1
  have h2 : 2 * PN = 4 * PM := by
    have hL : (∑ a : Fin 2, ∑ b : Fin 2, ∑ xB, ∑ yB, N a b xB yB * star (N a b xB yB)) = 2 * PN := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [← hN_diag, hN01, hN10, star_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      dsimp only [PN]; ring
    have hR : (∑ xA, ∑ yA, (M 0 0 xA yA + M 1 1 xA yA) * star (M 0 0 xA yA + M 1 1 xA yA)) = 4 * PM := by
      dsimp only [PM]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun xA _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun yA _ => ?_)
      rw [← hM_diag xA yA, star_add]; ring
    rw [← hL, ← hR]; exact hswap2
  have hPM0 : PM = 0 := by
    have h3 : (6 : ℂ) * PM = 0 := by linear_combination -h1 - 2 * h2
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hPM_re : (∑ xA, ∑ yA, Complex.normSq (M 0 0 xA yA)) = 0 := by
    have h := congrArg Complex.reAddGroupHom hPM0
    dsimp only [PM] at h
    rw [map_sum] at h
    have hterm : ∀ xA, Complex.reAddGroupHom (∑ yA, M 0 0 xA yA * star (M 0 0 xA yA)) =
        ∑ yA, Complex.normSq (M 0 0 xA yA) := by
      intro xA
      rw [map_sum]
      refine Finset.sum_congr rfl (fun yA _ => ?_)
      change Complex.re (M 0 0 xA yA * star (M 0 0 xA yA)) = Complex.normSq (M 0 0 xA yA)
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hterm] at h
    simpa using h
  have hM00_zero : ∀ xA yA, M 0 0 xA yA = 0 := by
    intro xA yA
    have houter : (∑ yA', Complex.normSq (M 0 0 xA yA')) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp
        hPM_re xA (Finset.mem_univ xA)
    have hinner : Complex.normSq (M 0 0 xA yA) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
        houter yA (Finset.mem_univ yA)
    exact Complex.normSq_eq_zero.mp hinner
  have hnorm0 : innerProd (code.c 0) (code.c 0) = 1 := by
    simpa using code.orthonormal 0 0
  have hnorm_sum : innerProd (code.c 0) (code.c 0) = ∑ xA, M 0 0 xA xA := by
    unfold innerProd
    have h := Fintype.sum_equiv e
      (fun x : Fin n → Bool => star (code.c 0 x) * code.c 0 x)
      (fun p => code.c 0 (e.symm p) * star (code.c 0 (e.symm p)))
      (fun x => by rw [e.symm_apply_apply]; ring)
    rw [h, Fintype.sum_prod_type]
  rw [hnorm_sum] at hnorm0
  simp_rw [hM00_zero, Finset.sum_const_zero] at hnorm0
  exact zero_ne_one hnorm0

end PIQEC.Lower

-- === SpinCasimir.lean ===

namespace PIQEC.Lower

open Matrix

def tridiagL (n : ℕ) (b a : Fin (n + 1)) : ℚ :=
  if a.1 = b.1 then
    ((n * (n + 2) : ℚ) - (b.1 * (b.1 + 1) : ℚ)) / 2
  else if a.1 + 1 = b.1 then
    -((b.1 : ℚ) * (((n + 1 : ℚ) ^ 2) - (b.1 : ℚ) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1))
  else if a.1 = b.1 + 1 then
    -(((b.1 + 1 : ℚ)) * (((n + 1 : ℚ) ^ 2) - ((b.1 + 1 : ℚ)) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1))
  else 0

noncomputable def dickeJz (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun u v => if u = v then ((n : ℂ) / 2 - (u.1 : ℂ)) else 0

noncomputable def dickeJp (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun u v =>
    if v.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0

noncomputable def dickeJm (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun u v =>
    if u.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0

noncomputable def dickeJx (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((1 : ℂ) / 2) • (dickeJp n + dickeJm n)

noncomputable def dickeJy (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (-Complex.I / 2) • (dickeJp n - dickeJm n)

lemma dickeJz_conjTranspose (n : ℕ) : (dickeJz n)ᴴ = dickeJz n := by
  ext u v
  simp only [Matrix.conjTranspose_apply, dickeJz, Matrix.of_apply]
  by_cases h : v = u
  · subst h; simp
  · have h' : u ≠ v := Ne.symm h
    simp [h, h']

lemma dickeJp_conjTranspose (n : ℕ) : (dickeJp n)ᴴ = dickeJm n := by
  ext u v
  simp only [Matrix.conjTranspose_apply, dickeJp, dickeJm, Matrix.of_apply]
  split_ifs <;> simp

lemma dickeJm_conjTranspose (n : ℕ) : (dickeJm n)ᴴ = dickeJp n := by
  rw [← dickeJp_conjTranspose, Matrix.conjTranspose_conjTranspose]

lemma dickeJx_conjTranspose (n : ℕ) : (dickeJx n)ᴴ = dickeJx n := by
  ext u v
  simp only [dickeJx, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, dickeJp_conjTranspose,
    dickeJm_conjTranspose, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_div₀, star_one,
    star_ofNat]
  ring

lemma dickeJy_conjTranspose (n : ℕ) : (dickeJy n)ᴴ = dickeJy n := by
  ext u v
  simp only [dickeJy, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, dickeJp_conjTranspose,
    dickeJm_conjTranspose, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_div₀, star_neg,
    Complex.star_def, Complex.conj_I, star_ofNat]
  ring

lemma dickeJp_mul_dickeJm (n : ℕ) :
    dickeJp n * dickeJm n =
      Matrix.of fun u v => if u = v then (((n - u.1) * (u.1 + 1) : ℕ) : ℂ) else 0 := by
  ext u v
  simp only [Matrix.mul_apply, dickeJp, dickeJm, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    by_cases hu : u.1 < n
    · let k₀ : Fin (n + 1) := ⟨u.1 + 1, by omega⟩
      have hterm : ∀ k : Fin (n + 1),
          (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
          (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) =
          if k = k₀ then (((n - u.1) * (u.1 + 1) : ℕ) : ℂ) else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          simp only [↓reduceIte, k₀]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        · have hk' : k.1 ≠ u.1 + 1 := fun h => hk (Fin.ext h)
          rw [if_neg hk', if_neg hk, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
    · have hun : u.1 = n := by omega
      have hz : ∀ k : Fin (n + 1), k.1 ≠ u.1 + 1 := by intro k; omega
      have hsum : (∑ k : Fin (n + 1),
          (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
          (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero (fun k _ => by rw [if_neg (hz k), zero_mul])
      rw [hsum, hun]
      simp
  · rw [if_neg huv]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases h1 : k.1 = u.1 + 1
    · have h2 : k.1 ≠ v.1 + 1 := fun h => huv (Fin.ext (by omega))
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma dickeJm_mul_dickeJp (n : ℕ) :
    dickeJm n * dickeJp n =
      Matrix.of fun u v => if u = v then ((u.1 * (n + 1 - u.1) : ℕ) : ℂ) else 0 := by
  ext u v
  simp only [Matrix.mul_apply, dickeJp, dickeJm, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    by_cases hu : 0 < u.1
    · let k₀ : Fin (n + 1) := ⟨u.1 - 1, by omega⟩
      have hterm : ∀ k : Fin (n + 1),
          (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
          (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) =
          if k = k₀ then ((u.1 * (n + 1 - u.1) : ℕ) : ℂ) else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          have heq : u.1 = k₀.1 + 1 := by dsimp [k₀]; omega
          have hmul : (n - k₀.1) * (k₀.1 + 1) = u.1 * (n + 1 - u.1) := by
            dsimp [k₀]
            have h1 : n - (u.1 - 1) = n + 1 - u.1 := by omega
            have h2 : u.1 - 1 + 1 = u.1 := by omega
            rw [h1, h2, mul_comm]
          rw [if_pos heq, if_pos rfl, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
            Complex.ofReal_natCast, hmul]
        · have hk' : u.1 ≠ k.1 + 1 := fun h => hk (Fin.ext (by dsimp [k₀]; omega))
          rw [if_neg hk', if_neg hk, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
    · have hu0 : u.1 = 0 := by omega
      have hz : ∀ k : Fin (n + 1), u.1 ≠ k.1 + 1 := by intro k; omega
      have hsum : (∑ k : Fin (n + 1),
          (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
          (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero (fun k _ => by rw [if_neg (hz k), zero_mul])
      rw [hsum, hu0]
      simp
  · rw [if_neg huv]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases h1 : u.1 = k.1 + 1
    · have h2 : v.1 ≠ k.1 + 1 := fun h => huv (Fin.ext (by omega))
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma comm_dickeJz_dickeJp (n : ℕ) :
    dickeJz n * dickeJp n - dickeJp n * dickeJz n = dickeJp n := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.mul_apply, dickeJz, dickeJp, Matrix.of_apply]
  have h1 : (∑ k : Fin (n + 1),
      (if u = k then (n : ℂ) / 2 - (u.1 : ℂ) else 0) *
      (if v.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) =
      ((n : ℂ) / 2 - (u.1 : ℂ)) *
        (if v.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ k : Fin (n + 1),
      (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
      (if k = v then (n : ℂ) / 2 - (k.1 : ℂ) else 0)) =
      (if v.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
        ((n : ℂ) / 2 - (v.1 : ℂ)) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2]
  by_cases h : v.1 = u.1 + 1
  · rw [if_pos h, h]; push_cast; ring
  · rw [if_neg h]; ring

lemma comm_dickeJz_dickeJm (n : ℕ) :
    dickeJz n * dickeJm n - dickeJm n * dickeJz n = -dickeJm n := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, dickeJz, dickeJm, Matrix.of_apply]
  have h1 : (∑ k : Fin (n + 1),
      (if u = k then (n : ℂ) / 2 - (u.1 : ℂ) else 0) *
      (if k.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) =
      ((n : ℂ) / 2 - (u.1 : ℂ)) *
        (if u.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ k : Fin (n + 1),
      (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
      (if k = v then (n : ℂ) / 2 - (k.1 : ℂ) else 0)) =
      (if u.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
        ((n : ℂ) / 2 - (v.1 : ℂ)) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2]
  by_cases h : u.1 = v.1 + 1
  · rw [if_pos h, h]; push_cast; ring
  · rw [if_neg h]; ring

lemma comm_dickeJp_dickeJm (n : ℕ) :
    dickeJp n * dickeJm n - dickeJm n * dickeJp n = (2 : ℂ) • dickeJz n := by
  rw [dickeJp_mul_dickeJm, dickeJm_mul_dickeJp]
  ext u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, dickeJz, Matrix.of_apply]
  by_cases h : u = v
  · subst h
    have hle : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
    have hle1 : u.1 ≤ n + 1 := by omega
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    simp only [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg h, if_neg h, if_neg h]; ring

lemma dickeJ_casimir (n : ℕ) :
    dickeJx n * dickeJx n + dickeJy n * dickeJy n + dickeJz n * dickeJz n =
      (((n * (n + 2) : ℕ) : ℂ) / 4) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hxy : dickeJx n * dickeJx n + dickeJy n * dickeJy n =
      ((1 : ℂ) / 2) • (dickeJp n * dickeJm n + dickeJm n * dickeJp n) := by
    unfold dickeJx dickeJy
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, sub_mul, mul_sub]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 4 : ℂ) *
      ((dickeJp n * dickeJp n) u v - (dickeJm n * dickeJp n) u v -
       (dickeJp n * dickeJm n) u v + (dickeJm n * dickeJm n) u v)) * hI
  rw [hxy, dickeJp_mul_dickeJm, dickeJm_mul_dickeJp]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, dickeJz,
    Matrix.of_apply, Matrix.one_apply]
  have hzz : (∑ k : Fin (n + 1),
      (if u = k then (n : ℂ) / 2 - (u.1 : ℂ) else 0) *
      (if k = v then (n : ℂ) / 2 - (k.1 : ℂ) else 0)) =
      if u = v then ((n : ℂ) / 2 - (u.1 : ℂ)) ^ 2 else 0 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases h : u = v
    · subst h; simp [sq]
    · simp [h]
  rw [hzz]
  by_cases h : u = v
  · subst h
    have hle : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
    have hle1 : u.1 ≤ n + 1 := by omega
    rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
    simp only [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg h, if_neg h, if_neg h, if_neg h]; ring

lemma comm_dickeJx_dickeJy (n : ℕ) :
    dickeJx n * dickeJy n - dickeJy n * dickeJx n = Complex.I • dickeJz n := by
  unfold dickeJx dickeJy
  have hpm := comm_dickeJp_dickeJm n
  ext u v
  have hpm_uv := congrFun (congrFun hpm u) v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, sub_mul, mul_sub, Matrix.add_apply] at hpm_uv ⊢
  linear_combination (Complex.I / 2) * hpm_uv

lemma comm_dickeJy_dickeJz (n : ℕ) :
    dickeJy n * dickeJz n - dickeJz n * dickeJy n = Complex.I • dickeJx n := by
  unfold dickeJx dickeJy
  have hp := comm_dickeJz_dickeJp n
  have hm := comm_dickeJz_dickeJm n
  ext u v
  have hp_uv := congrFun (congrFun hp u) v
  have hm_uv := congrFun (congrFun hm u) v
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub] at hp_uv hm_uv ⊢
  linear_combination (Complex.I / 2) * hp_uv - (Complex.I / 2) * hm_uv

lemma comm_dickeJz_dickeJx (n : ℕ) :
    dickeJz n * dickeJx n - dickeJx n * dickeJz n = Complex.I • dickeJy n := by
  unfold dickeJx dickeJy
  have hp := comm_dickeJz_dickeJp n
  have hm := comm_dickeJz_dickeJm n
  ext u v
  have hp_uv := congrFun (congrFun hp u) v
  have hm_uv := congrFun (congrFun hm u) v
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    smul_mul_assoc, mul_smul_comm, add_mul, mul_add] at hp_uv hm_uv ⊢
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * hp_uv + (1 / 2 : ℂ) * hm_uv +
    ((1 / 2 : ℂ) * (dickeJp n u v - dickeJm n u v)) * hI2

noncomputable def dickeEmbed {n : ℕ} (v : Fin (n + 1) → ℂ) : (Fin n → Bool) → ℂ :=
  fun x => v ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ /
    (Real.sqrt ((n.choose (hammingWeight x) : ℕ) : ℝ) : ℂ)

lemma dickeEmbed_isSymmetric {n : ℕ} (v : Fin (n + 1) → ℂ) : IsSymmetric (dickeEmbed v) := by
  intro σ x
  simp [dickeEmbed, hammingWeight_comp_perm]

lemma dickeEmbed_innerProd {n : ℕ} (u v : Fin (n + 1) → ℂ) :
    innerProd (dickeEmbed u) (dickeEmbed v) = ∑ w : Fin (n + 1), star (u w) * v w := by
  let U : ℕ → ℂ := fun w => if h : w < n + 1 then u ⟨w, h⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) else 0
  let V : ℕ → ℂ := fun w => if h : w < n + 1 then v ⟨w, h⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) else 0
  have hu : dickeEmbed u = fun x => U (hammingWeight x) := by
    funext x
    have hx : hammingWeight x < n + 1 := Nat.lt_succ_of_le (hammingWeight_le x)
    dsimp only [dickeEmbed, U]
    rw [dif_pos hx]
  have hv : dickeEmbed v = fun x => V (hammingWeight x) := by
    funext x
    have hx : hammingWeight x < n + 1 := Nat.lt_succ_of_le (hammingWeight_le x)
    dsimp only [dickeEmbed, V]
    rw [dif_pos hx]
  rw [hu, hv, innerProd_hammingWeight]
  have hrhs : (∑ w : Fin (n + 1), star (u w) * v w) =
      ∑ w ∈ Finset.range (n + 1), if h : w < n + 1 then star (u ⟨w, h⟩) * v ⟨w, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun w => if h : w < n + 1 then star (u ⟨w, h⟩) * v ⟨w, h⟩ else 0)]
    refine Finset.sum_congr rfl (fun w _ => by rw [dif_pos w.2])
  rw [hrhs]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  have hw' : w < n + 1 := Finset.mem_range.mp hw
  have hpos : (0 : ℝ) < ((n.choose w : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp hw')
  have hsq : (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) * (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) =
      ((n.choose w : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpos), Complex.ofReal_natCast]
  have hne : (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  dsimp only [U, V]
  rw [dif_pos hw', dif_pos hw', dif_pos hw', star_div₀, Complex.star_def, Complex.conj_ofReal]
  field_simp [hne]
  rw [sq, hsq]
  ring

lemma exists_dickeEmbed_of_isSymmetric {n : ℕ} {c : (Fin n → Bool) → ℂ} (hc : IsSymmetric c) :
    ∃ v : Fin (n + 1) → ℂ, dickeEmbed v = c := by
  have heq_hw : ∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → c x = c y := by
    intro x y hxy
    let Sx : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
    let Sy : Finset (Fin n) := Finset.univ.filter (fun i => y i = true)
    have hcardT : Fintype.card {i : Fin n // i ∈ Sx} = Fintype.card {i : Fin n // i ∈ Sy} := by
      rw [Fintype.card_coe, Fintype.card_coe]; exact hxy
    have hcardF : Fintype.card {i : Fin n // i ∉ Sx} = Fintype.card {i : Fin n // i ∉ Sy} := by
      simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      have : Sx.card = Sy.card := hxy
      omega
    let eT : {i : Fin n // i ∈ Sx} ≃ {i : Fin n // i ∈ Sy} := Fintype.equivOfCardEq hcardT
    let eF : {i : Fin n // i ∉ Sx} ≃ {i : Fin n // i ∉ Sy} := Fintype.equivOfCardEq hcardF
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i => if h : i ∈ Sx then (eT ⟨i, h⟩).1 else (eF ⟨i, h⟩).1
        invFun := fun j => if h : j ∈ Sy then (eT.symm ⟨j, h⟩).1 else (eF.symm ⟨j, h⟩).1
        left_inv := fun i => by
          by_cases h : i ∈ Sx
          · simp only [h, ↓reduceDIte, (eT ⟨i, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
          · simp only [h, ↓reduceDIte, (eF ⟨i, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun j => by
          by_cases h : j ∈ Sy
          · simp only [h, ↓reduceDIte, (eT.symm ⟨j, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
          · simp only [h, ↓reduceDIte, (eF.symm ⟨j, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hcomp : y ∘ σ = x := by
      funext i
      by_cases h : i ∈ Sx
      · have hy : y (σ i) = true := by
          have hm : σ i ∈ Sy := by
            change (if h : i ∈ Sx then (eT ⟨i, h⟩).1 else (eF ⟨i, h⟩).1) ∈ Sy
            rw [dif_pos h]; exact (eT ⟨i, h⟩).2
          exact (Finset.mem_filter.mp hm).2
        have hx : x i = true := (Finset.mem_filter.mp h).2
        simp [hy, hx]
      · have hy : y (σ i) = false := by
          have hm : σ i ∉ Sy := by
            change (if h : i ∈ Sx then (eT ⟨i, h⟩).1 else (eF ⟨i, h⟩).1) ∉ Sy
            rw [dif_neg h]; exact (eF ⟨i, h⟩).2
          cases hyb : y (σ i)
          · rfl
          · exfalso; exact hm (by simp [Sy, hyb])
        have hx : x i = false := by
          cases hxb : x i
          · rfl
          · exfalso; exact h (by simp [Sx, hxb])
        simp [hy, hx]
    rw [← hcomp, hc σ y]
  let stdVec : Fin (n + 1) → (Fin n → Bool) := fun w i => decide (i.1 < w.1)
  have hstd_hw : ∀ w : Fin (n + 1), hammingWeight (stdVec w) = w.1 := by
    intro w
    unfold hammingWeight stdVec
    have him : (Finset.univ.filter (fun i : Fin n => decide (i.1 < w.1) = true)).image Fin.val =
        Finset.range w.1 := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
  refine ⟨fun w => c (stdVec w) * (Real.sqrt ((n.choose w.1 : ℕ) : ℝ) : ℂ), ?_⟩
  funext x
  unfold dickeEmbed
  have hpos : (0 : ℝ) < ((n.choose (hammingWeight x) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (hammingWeight_le x)
  have hne : (Real.sqrt ((n.choose (hammingWeight x) : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [mul_div_cancel_right₀ _ hne]
  exact heq_hw (stdVec ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩) x
    (hstd_hw ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩)

def singlePauli {n : ℕ} (i : Fin n) (p : Pauli) : Fin n → Pauli :=
  fun j => if j = i then p else Pauli.I

noncomputable def collectiveSpin {n : ℕ} (p : Pauli) (c : (Fin n → Bool) → ℂ) : (Fin n → Bool) → ℂ :=
  fun x => ((1 : ℂ) / 2) * ∑ i : Fin n, applyPauli (singlePauli i p) c x

lemma singlePauli_flip {n : ℕ} (i : Fin n) (p : Pauli) (x : Fin n → Bool) (j : Fin n) :
    applyPauliFlip (singlePauli i p) x j = if j = i then pauliFlip p (x i) else x j := by
  unfold applyPauliFlip singlePauli
  by_cases h : j = i
  · subst h; simp
  · simp [h, pauliFlip]

lemma singlePauli_phase {n : ℕ} (i : Fin n) (p : Pauli) (x : Fin n → Bool) :
    applyPauliPhase (singlePauli i p) x = pauliPhase p (x i) := by
  unfold applyPauliPhase singlePauli
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hne; simp [hne, pauliPhase]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma hammingWeight_update_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) (hi : x i = false) :
    hammingWeight (fun j => if j = i then true else x j) = hammingWeight x + 1 := by
  unfold hammingWeight
  have hset : (Finset.univ.filter (fun j : Fin n => (if j = i then true else x j) = true)) =
      insert i (Finset.univ.filter (fun j : Fin n => x j = true)) := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => x j = true) := by simp [hi]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

lemma hammingWeight_update_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) (hi : x i = true) :
    hammingWeight (fun j => if j = i then false else x j) + 1 = hammingWeight x := by
  unfold hammingWeight
  have hset : (Finset.univ.filter (fun j : Fin n => x j = true)) =
      insert i (Finset.univ.filter (fun j : Fin n => (if j = i then false else x j) = true)) := by
    ext j
    by_cases h : j = i
    · subst h; simp [hi]
    · simp [h]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => (if j = i then false else x j) = true) := by simp
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private lemma card_filter_not_hw {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin n => ¬ (x i = true))).card = n - hammingWeight x := by
  have htot : (Finset.univ.filter (fun i : Fin n => x i = true)).card +
      (Finset.univ.filter (fun i : Fin n => ¬ (x i = true))).card = (Finset.univ : Finset (Fin n)).card :=
    Finset.card_filter_add_card_filter_not (fun i : Fin n => x i = true)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  unfold hammingWeight; omega

private lemma sqrt_choose_ratio_up (n w : ℕ) (hwn : w < n) :
    (((n - w : ℕ) : ℂ) / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) =
      (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < (n.choose w : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos1 : (0 : ℝ) < (n.choose (w + 1) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hrat2 : ((n - w : ℕ) : ℝ) / Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) =
      Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) / Real.sqrt ((n.choose w : ℕ) : ℝ) := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hpos1).ne' (Real.sqrt_pos.mpr hpos).ne']
    have hident : n.choose (w + 1) * (w + 1) = n.choose w * (n - w) :=
      Nat.choose_succ_right_eq n w
    have hidentR : ((n.choose (w + 1) : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) =
        ((n.choose w : ℕ) : ℝ) * ((n - w : ℕ) : ℝ) := by exact_mod_cast hident
    have hsq : (((n - w : ℕ) : ℝ) * Real.sqrt ((n.choose w : ℕ) : ℝ)) ^ 2 =
        (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) * Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos), Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (le_of_lt hpos1)]
      push_cast at hidentR ⊢; nlinarith
    have hnn1 : 0 ≤ ((n - w : ℕ) : ℝ) * Real.sqrt ((n.choose w : ℕ) : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) * Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) := by positivity
    nlinarith
  exact_mod_cast hrat2

private lemma sqrt_choose_ratio_down (n w : ℕ) (hw0 : 0 < w) (hw_le : w ≤ n) :
    ((w : ℂ) / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) =
      (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by
  have hpos0 : (0 : ℝ) < (n.choose (w - 1) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos : (0 : ℝ) < (n.choose w : ℕ) := by exact_mod_cast Nat.choose_pos hw_le
  have hrat2 : (w : ℝ) / Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) =
      Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) / Real.sqrt ((n.choose w : ℕ) : ℝ) := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hpos0).ne' (Real.sqrt_pos.mpr hpos).ne']
    have hident : n.choose w * w = n.choose (w - 1) * (n - (w - 1)) := by
      have := Nat.choose_succ_right_eq n (w - 1)
      rwa [Nat.sub_add_cancel hw0] at this
    have hidentR : ((n.choose w : ℕ) : ℝ) * (w : ℝ) =
        ((n.choose (w - 1) : ℕ) : ℝ) * ((n - (w - 1) : ℕ) : ℝ) := by exact_mod_cast hident
    have hsq : ((w : ℝ) * Real.sqrt ((n.choose w : ℕ) : ℝ)) ^ 2 =
        (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) * Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos), Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (le_of_lt hpos0)]
      push_cast; nlinarith
    have hnn1 : 0 ≤ (w : ℝ) * Real.sqrt ((n.choose w : ℕ) : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) * Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) := by positivity
    nlinarith
  exact_mod_cast hrat2

private lemma dickeJp_mulVec_apply {n : ℕ} (v : Fin (n + 1) → ℂ) (w : ℕ) (hw : w ≤ n) :
    (dickeJp n).mulVec v ⟨w, Nat.lt_succ_of_le hw⟩ =
      if hwn : w < n then (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) * v ⟨w + 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, dickeJp, Matrix.of_apply]
  by_cases hwn : w < n
  · rw [dif_pos hwn]
    let k₀ : Fin (n + 1) := ⟨w + 1, by omega⟩
    have hcongr : ∀ k : Fin (n + 1),
        (if k.1 = w + 1 then (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) else 0) * v k =
        if k = k₀ then (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) * v k else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk; rw [if_pos rfl, if_pos rfl]
      · have hk' : k.1 ≠ w + 1 := fun h => hk (Fin.ext h)
        rw [if_neg hk', if_neg hk, zero_mul]
    simp_rw [hcongr]
    rw [Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
  · rw [dif_neg hwn]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hne : k.1 ≠ w + 1 := by omega
    rw [if_neg hne, zero_mul]

private lemma dickeJm_mulVec_apply {n : ℕ} (v : Fin (n + 1) → ℂ) (w : ℕ) (hw : w ≤ n) :
    (dickeJm n).mulVec v ⟨w, Nat.lt_succ_of_le hw⟩ =
      if hw0 : 0 < w then (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) * v ⟨w - 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, dickeJm, Matrix.of_apply]
  by_cases hw0 : 0 < w
  · rw [dif_pos hw0]
    let k₀ : Fin (n + 1) := ⟨w - 1, by omega⟩
    have hcongr : ∀ k : Fin (n + 1),
        (if w = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) * v k =
        if k = k₀ then (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) * v k else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk
        have heq : w = k₀.1 + 1 := by dsimp [k₀]; omega
        rw [if_pos heq, if_pos rfl, Nat.sub_add_cancel hw0]
      · have hk' : w ≠ k.1 + 1 := fun h => hk (Fin.ext (by dsimp [k₀]; omega))
        rw [if_neg hk', if_neg hk, zero_mul]
    simp_rw [hcongr]
    rw [Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
  · rw [dif_neg hw0]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hne : w ≠ k.1 + 1 := by omega
    rw [if_neg hne, zero_mul]

lemma collectiveSpin_Z_dickeEmbed {n : ℕ} (v : Fin (n + 1) → ℂ) :
    collectiveSpin Pauli.Z (dickeEmbed v) = dickeEmbed ((dickeJz n).mulVec v) := by
  funext x
  unfold collectiveSpin applyPauli
  have hterm : ∀ i : Fin n,
      applyPauliPhase (singlePauli i Pauli.Z) (applyPauliFlip (singlePauli i Pauli.Z) x) *
        dickeEmbed v (applyPauliFlip (singlePauli i Pauli.Z) x) =
      (if x i = true then (-1 : ℂ) else 1) * dickeEmbed v x := by
    intro i
    have hfl : applyPauliFlip (singlePauli i Pauli.Z) x = x := by
      funext j; rw [singlePauli_flip]; by_cases hj : j = i
      · subst hj; simp [pauliFlip]
      · simp [hj]
    rw [hfl, singlePauli_phase]
    cases hxi : x i <;> simp [pauliPhase]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (∑ i : Fin n, if x i = true then (-1 : ℂ) else 1) =
      (n : ℂ) - 2 * (hammingWeight x : ℂ) := by
    have hsplit : (∑ i : Fin n, if x i = true then (-1 : ℂ) else 1) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = true), (-1 : ℂ)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (x i = true)), (1 : ℂ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => x i = true)]
      congr 1
      · exact Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      · exact Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_filter_not_hw x, Nat.cast_sub (hammingWeight_le x)]
    unfold hammingWeight; ring
  rw [hsum]
  unfold dickeEmbed
  simp only [Matrix.mulVec, dotProduct, dickeJz, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

lemma collectiveSpin_X_dickeEmbed {n : ℕ} (v : Fin (n + 1) → ℂ) :
    collectiveSpin Pauli.X (dickeEmbed v) = dickeEmbed ((dickeJx n).mulVec v) := by
  funext x
  let w := hammingWeight x
  have hw_le : w ≤ n := hammingWeight_le x
  unfold collectiveSpin applyPauli
  have hterm : ∀ i : Fin n,
      applyPauliPhase (singlePauli i Pauli.X) (applyPauliFlip (singlePauli i Pauli.X) x) *
        dickeEmbed v (applyPauliFlip (singlePauli i Pauli.X) x) =
      if h : x i = true then
        if hw0 : 0 < w then
          v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)
        else 0
      else
        if hwn : w < n then
          v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)
        else 0 := by
    intro i
    rw [singlePauli_phase, pauliPhase, one_mul]
    by_cases hxi : x i = true
    · have hw0 : 0 < w := Finset.card_pos.mpr ⟨i, by simp [hxi]⟩
      have hfl : applyPauliFlip (singlePauli i Pauli.X) x = fun j => if j = i then false else x j := by
        funext j; rw [singlePauli_flip]; split_ifs <;> simp [pauliFlip, hxi]
      have hhw : hammingWeight (applyPauliFlip (singlePauli i Pauli.X) x) = w - 1 := by
        rw [hfl]; have := hammingWeight_update_false x i hxi; dsimp only [w]; omega
      simp only [hxi, hw0, ↓reduceDIte, dickeEmbed, hhw]
    · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      have hwn : w < n := by
        have hlt : (Finset.univ.filter (fun j : Fin n => x j = true)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          exact ⟨i, Finset.mem_univ i, by simp [hxf]⟩
        calc w < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hlt
          _ = n := by simp
      have hfl : applyPauliFlip (singlePauli i Pauli.X) x = fun j => if j = i then true else x j := by
        funext j; rw [singlePauli_flip]; split_ifs <;> simp [pauliFlip, hxf]
      have hhw : hammingWeight (applyPauliFlip (singlePauli i Pauli.X) x) = w + 1 := by
        rw [hfl]; exact hammingWeight_update_true x i hxf
      rw [dif_neg hxi, dif_pos hwn]
      simp only [dickeEmbed, hhw]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => x i = true)]
  have hS1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
      if h : x i = true then
        if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0
      else
        if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0) =
      (w : ℂ) * (if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0) := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [dif_pos (Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]; rfl
  have hS2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (x i = true)),
      if h : x i = true then
        if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0
      else
        if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0) =
      ((n - w : ℕ) : ℂ) * (if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0) := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [dif_neg (Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul, card_filter_not_hw x]
  rw [hS1, hS2]
  have hrhs : dickeEmbed ((dickeJx n).mulVec v) x =
      ((1 : ℂ) / 2) *
        (((dickeJp n).mulVec v ⟨w, Nat.lt_succ_of_le hw_le⟩ +
          (dickeJm n).mulVec v ⟨w, Nat.lt_succ_of_le hw_le⟩) /
          (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) := by
    unfold dickeEmbed dickeJx
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, w]
    ring
  rw [hrhs, dickeJp_mulVec_apply v w hw_le, dickeJm_mulVec_apply v w hw_le, add_div]
  congr 1
  rw [add_comm]
  congr 1
  · by_cases hwn : w < n
    · rw [dif_pos hwn, dif_pos hwn]
      calc ((n - w : ℕ) : ℂ) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ))
          = (((n - w : ℕ) : ℂ) / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) * v ⟨w + 1, by omega⟩ := by ring
        _ = ((Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) * v ⟨w + 1, by omega⟩ := by rw [sqrt_choose_ratio_up n w hwn]
        _ = (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) * v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by ring
    · rw [dif_neg hwn, dif_neg hwn, mul_zero, zero_div]
  · by_cases hw0 : 0 < w
    · rw [dif_pos hw0, dif_pos hw0]
      calc (w : ℂ) * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ))
          = ((w : ℂ) / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) * v ⟨w - 1, by omega⟩ := by ring
        _ = ((Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) * v ⟨w - 1, by omega⟩ := by rw [sqrt_choose_ratio_down n w hw0 hw_le]
        _ = (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) * v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by ring
    · rw [dif_neg hw0, dif_neg hw0, mul_zero, zero_div]

lemma collectiveSpin_Y_dickeEmbed {n : ℕ} (v : Fin (n + 1) → ℂ) :
    collectiveSpin Pauli.Y (dickeEmbed v) = dickeEmbed ((dickeJy n).mulVec v) := by
  funext x
  let w := hammingWeight x
  have hw_le : w ≤ n := hammingWeight_le x
  unfold collectiveSpin applyPauli
  have hterm : ∀ i : Fin n,
      applyPauliPhase (singlePauli i Pauli.Y) (applyPauliFlip (singlePauli i Pauli.Y) x) *
        dickeEmbed v (applyPauliFlip (singlePauli i Pauli.Y) x) =
      if h : x i = true then
        if hw0 : 0 < w then
          Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ))
        else 0
      else
        if hwn : w < n then
          (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ))
        else 0 := by
    intro i
    rw [singlePauli_phase]
    by_cases hxi : x i = true
    · have hw0 : 0 < w := Finset.card_pos.mpr ⟨i, by simp [hxi]⟩
      have hfl : applyPauliFlip (singlePauli i Pauli.Y) x = fun j => if j = i then false else x j := by
        funext j; rw [singlePauli_flip]; split_ifs <;> simp [pauliFlip, hxi]
      have hhw : hammingWeight (applyPauliFlip (singlePauli i Pauli.Y) x) = w - 1 := by
        rw [hfl]; have := hammingWeight_update_false x i hxi; dsimp only [w]; omega
      have hph : pauliPhase Pauli.Y (applyPauliFlip (singlePauli i Pauli.Y) x i) = Complex.I := by
        rw [hfl]; simp [pauliPhase]
      rw [hph]
      simp only [hxi, hw0, ↓reduceDIte, dickeEmbed, hhw]
    · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      have hwn : w < n := by
        have hlt : (Finset.univ.filter (fun j : Fin n => x j = true)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          exact ⟨i, Finset.mem_univ i, by simp [hxf]⟩
        calc w < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hlt
          _ = n := by simp
      have hfl : applyPauliFlip (singlePauli i Pauli.Y) x = fun j => if j = i then true else x j := by
        funext j; rw [singlePauli_flip]; split_ifs <;> simp [pauliFlip, hxf]
      have hhw : hammingWeight (applyPauliFlip (singlePauli i Pauli.Y) x) = w + 1 := by
        rw [hfl]; exact hammingWeight_update_true x i hxf
      have hph : pauliPhase Pauli.Y (applyPauliFlip (singlePauli i Pauli.Y) x i) = -Complex.I := by
        rw [hfl]; simp [pauliPhase]
      rw [hph, dif_neg hxi, dif_pos hwn]
      simp only [dickeEmbed, hhw]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => x i = true)]
  have hS1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
      if h : x i = true then
        if hw0 : 0 < w then Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) else 0
      else
        if hwn : w < n then (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) else 0) =
      Complex.I * ((w : ℂ) * (if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0)) := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
        (if h : x i = true then
          if hw0 : 0 < w then Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) else 0
        else
          if hwn : w < n then (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) else 0) =
        Complex.I * (if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0) := by
      intro i hi; rw [dif_pos (Finset.mem_filter.mp hi).2]; by_cases hw0 : 0 < w <;> simp [hw0]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]; change (w : ℂ) * _ = _; ring
  have hS2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (x i = true)),
      if h : x i = true then
        if hw0 : 0 < w then Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) else 0
      else
        if hwn : w < n then (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) else 0) =
      (-Complex.I) * (((n - w : ℕ) : ℂ) * (if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0)) := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (x i = true)),
        (if h : x i = true then
          if hw0 : 0 < w then Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) else 0
        else
          if hwn : w < n then (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) else 0) =
        (-Complex.I) * (if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0) := by
      intro i hi; rw [dif_neg (Finset.mem_filter.mp hi).2]; by_cases hwn : w < n <;> simp [hwn]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_not_hw x]; ring
  rw [hS1, hS2]
  have hrhs : dickeEmbed ((dickeJy n).mulVec v) x =
      ((1 : ℂ) / 2) *
        ((-Complex.I) * ((dickeJp n).mulVec v ⟨w, Nat.lt_succ_of_le hw_le⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) +
          Complex.I * ((dickeJm n).mulVec v ⟨w, Nat.lt_succ_of_le hw_le⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ))) := by
    unfold dickeEmbed dickeJy
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, w]
    ring
  rw [hrhs, dickeJp_mulVec_apply v w hw_le, dickeJm_mulVec_apply v w hw_le]
  congr 1
  rw [add_comm]
  congr 1
  · congr 1
    by_cases hwn : w < n
    · rw [dif_pos hwn, dif_pos hwn]
      calc ((n - w : ℕ) : ℂ) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ))
          = (((n - w : ℕ) : ℂ) / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) * v ⟨w + 1, by omega⟩ := by ring
        _ = ((Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) * v ⟨w + 1, by omega⟩ := by rw [sqrt_choose_ratio_up n w hwn]
        _ = (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) * v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by ring
    · rw [dif_neg hwn, dif_neg hwn, mul_zero, zero_div]
  · congr 1
    by_cases hw0 : 0 < w
    · rw [dif_pos hw0, dif_pos hw0]
      calc (w : ℂ) * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ))
          = ((w : ℂ) / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) * v ⟨w - 1, by omega⟩ := by ring
        _ = ((Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) * v ⟨w - 1, by omega⟩ := by rw [sqrt_choose_ratio_down n w hw0 hw_le]
        _ = (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) * v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by ring
    · rw [dif_neg hw0, dif_neg hw0, mul_zero, zero_div]

end PIQEC.Lower

-- === TwoCopyProjectors.lean ===

namespace PIQEC.Lower

open Matrix

def kron {ι : Type*} (A B : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

lemma kron_mul {ι : Type*} [Fintype ι] (A B C D : Matrix ι ι ℂ) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k₂ _ => by ring)

lemma kron_one {ι : Type*} [DecidableEq ι] :
    kron (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

lemma kron_conjTranspose {ι : Type*} (A B : Matrix ι ι ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, kron, Matrix.of_apply, star_mul']

lemma kron_add_left {ι : Type*} (A B C : Matrix ι ι ℂ) :
    kron (A + B) C = kron A C + kron B C := by
  ext p q; simp [kron, add_mul]

lemma kron_add_right {ι : Type*} (A B C : Matrix ι ι ℂ) :
    kron A (B + C) = kron A B + kron A C := by
  ext p q; simp [kron, mul_add]

lemma kron_sub_left {ι : Type*} (A B C : Matrix ι ι ℂ) :
    kron (A - B) C = kron A C - kron B C := by
  ext p q; simp [kron, sub_mul]

lemma kron_sub_right {ι : Type*} (A B C : Matrix ι ι ℂ) :
    kron A (B - C) = kron A B - kron A C := by
  ext p q; simp [kron, mul_sub]

lemma kron_smul_left {ι : Type*} (c : ℂ) (A B : Matrix ι ι ℂ) :
    kron (c • A) B = c • kron A B := by
  ext p q; simp [kron, mul_assoc]

lemma kron_smul_right {ι : Type*} (c : ℂ) (A B : Matrix ι ι ℂ) :
    kron A (c • B) = c • kron A B := by
  ext p q; simp [kron]; ring

lemma kron_trace {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Matrix.trace (kron A B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

def swapMat (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

lemma swapMat_conjTranspose (ι : Type*) [DecidableEq ι] :
    (swapMat ι)ᴴ = swapMat ι := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, swapMat, Matrix.of_apply]
  by_cases h : j₁ = i₂ ∧ j₂ = i₁
  · have h' : i₁ = j₂ ∧ i₂ = j₁ := ⟨h.2.symm, h.1.symm⟩
    rw [if_pos h, if_pos h', star_one]
  · have h' : ¬ (i₁ = j₂ ∧ i₂ = j₁) := fun hc => h ⟨hc.2.symm, hc.1.symm⟩
    rw [if_neg h, if_neg h', star_zero]

lemma swapMat_mul_kron {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    swapMat ι * kron A B * swapMat ι = kron B A := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, swapMat, kron, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 : ∀ k₁ k₂ : ι,
      (∑ x : ι, ∑ y : ι, (if i₁ = y ∧ i₂ = x then (1 : ℂ) else 0) * (A x k₁ * B y k₂)) =
        A i₂ k₁ * B i₁ k₂ := by
    intro k₁ k₂
    have hin : ∀ x : ι,
        (∑ y : ι, (if i₁ = y ∧ i₂ = x then (1 : ℂ) else 0) * (A x k₁ * B y k₂)) =
          if i₂ = x then A x k₁ * B i₁ k₂ else 0 := by
      intro x; by_cases hx : i₂ = x <;> simp [hx]
    simp_rw [hin]; simp
  simp_rw [h1]
  have h2 : ∀ k₁ : ι,
      (∑ k₂ : ι, A i₂ k₁ * B i₁ k₂ * (if k₁ = j₂ ∧ k₂ = j₁ then 1 else 0)) =
        if k₁ = j₂ then A i₂ k₁ * B i₁ j₁ else 0 := by
    intro k₁; by_cases hk : k₁ = j₂ <;> simp [hk]
  simp_rw [h2]; simp [mul_comm]

lemma swapMat_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    swapMat ι * swapMat ι = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Prod.mk.injEq]
  have hin : ∀ k₁ : ι,
      (∑ k₂ : ι, (if i₁ = k₂ ∧ i₂ = k₁ then (1 : ℂ) else 0) * (if k₁ = j₂ ∧ k₂ = j₁ then 1 else 0)) =
        if i₂ = k₁ ∧ k₁ = j₂ ∧ i₁ = j₁ then 1 else 0 := by
    intro k₁
    by_cases h : i₂ = k₁ ∧ k₁ = j₂
    · rcases h with ⟨h1, h2⟩
      simp only [h1, h2, and_true, true_and]
      have : ∀ k₂ : ι, (if i₁ = k₂ then (1 : ℂ) else 0) * (if k₂ = j₁ then 1 else 0) =
          if k₂ = i₁ then (if i₁ = j₁ then 1 else 0) else 0 := by
        intro k₂; by_cases hk : k₂ = i₁
        · subst hk; simp
        · have hk' : i₁ ≠ k₂ := Ne.symm hk; simp [hk, hk']
      simp_rw [this]; simp
    · rw [if_neg (fun hc => h ⟨hc.1, hc.2.1⟩)]
      refine Finset.sum_eq_zero (fun k₂ _ => ?_)
      by_cases h1 : i₁ = k₂ ∧ i₂ = k₁
      · have h2 : ¬ (k₁ = j₂ ∧ k₂ = j₁) := fun hc => h ⟨h1.2, hc.1⟩
        simp [h1, h2]
      · simp [h1]
  simp_rw [hin]
  by_cases h : i₁ = j₁ ∧ i₂ = j₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_true, ↓reduceIte]
    have hfilt : ∀ k₁ : ι, (if i₂ = k₁ ∧ k₁ = i₂ then (1 : ℂ) else 0) = if k₁ = i₂ then 1 else 0 := by
      intro k₁; by_cases hk : k₁ = i₂
      · subst hk; simp
      · have hk' : i₂ ≠ k₁ := Ne.symm hk; simp [hk, hk']
    simp_rw [hfilt]; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun k₁ _ => ?_)
    have hne : ¬ (i₂ = k₁ ∧ k₁ = j₂ ∧ i₁ = j₁) := by
      rintro ⟨h1, h2, h3⟩; exact h ⟨h3, h1.trans h2⟩
    rw [if_neg hne]

lemma trace_swapMat_mul_kron {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Matrix.trace (swapMat ι * kron A B) = Matrix.trace (A * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapMat, kron, Matrix.of_apply,
    Fintype.sum_prod_type]
  have h1 : ∀ i₁ i₂ : ι,
      (∑ k₁ : ι, ∑ k₂ : ι, (if i₁ = k₂ ∧ i₂ = k₁ then (1 : ℂ) else 0) * (A k₁ i₁ * B k₂ i₂)) =
        A i₂ i₁ * B i₁ i₂ := by
    intro i₁ i₂
    have hin : ∀ k₁ : ι,
        (∑ k₂ : ι, (if i₁ = k₂ ∧ i₂ = k₁ then (1 : ℂ) else 0) * (A k₁ i₁ * B k₂ i₂)) =
          if k₁ = i₂ then A i₂ i₁ * B i₁ i₂ else 0 := by
      intro k₁; by_cases hk : k₁ = i₂
      · subst hk; simp
      · have hk' : i₂ ≠ k₁ := Ne.symm hk; simp [hk, hk']
    simp_rw [hin]; simp
  simp_rw [h1]
  rw [Finset.sum_comm]

abbrev TwoCopyIdx (n : ℕ) := Fin (n + 1) × Fin (n + 1)

noncomputable def J1x (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron (dickeJx n) 1
noncomputable def J1y (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron (dickeJy n) 1
noncomputable def J1z (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron (dickeJz n) 1

noncomputable def Kx (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron 1 (dickeJx n)
noncomputable def Ky (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron 1 (dickeJy n)
noncomputable def Kz (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron 1 (dickeJz n)

noncomputable def Sx (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := J1x n + Kx n
noncomputable def Sy (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := J1y n + Ky n
noncomputable def Sz (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := J1z n + Kz n

noncomputable def Sp (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  kron (dickeJp n) 1 + kron 1 (dickeJp n)

noncomputable def Sm (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  kron (dickeJm n) 1 + kron 1 (dickeJm n)

noncomputable def heisH (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) + kron (dickeJz n) (dickeJz n)

noncomputable def casimirS2 (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  Sx n * Sx n + Sy n * Sy n + Sz n * Sz n

noncomputable def adjL (n : ℕ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  (((n * (n + 2) : ℕ) : ℂ) / 2) • Ω -
    (2 : ℂ) • (Kx n * Ω * Kx n + Ky n * Ω * Ky n + Kz n * Ω * Kz n)

lemma Sx_eq_Sp_Sm (n : ℕ) : Sx n = ((1 : ℂ) / 2) • (Sp n + Sm n) := by
  unfold Sx J1x Kx Sp Sm dickeJx
  rw [kron_smul_left, kron_smul_right, kron_add_left, kron_add_right]
  ext p q; simp [Matrix.add_apply, Matrix.smul_apply]; ring

lemma Sy_eq_Sp_Sm (n : ℕ) : Sy n = (-Complex.I / 2) • (Sp n - Sm n) := by
  unfold Sy J1y Ky Sp Sm dickeJy
  rw [kron_smul_left, kron_smul_right]
  ext p q; simp [kron, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring

lemma Sp_conjTranspose (n : ℕ) : (Sp n)ᴴ = Sm n := by
  unfold Sp Sm
  rw [Matrix.conjTranspose_add, kron_conjTranspose, kron_conjTranspose,
    dickeJp_conjTranspose, Matrix.conjTranspose_one]

lemma Sm_conjTranspose (n : ℕ) : (Sm n)ᴴ = Sp n := by
  rw [← Sp_conjTranspose, Matrix.conjTranspose_conjTranspose]

lemma Sx_conjTranspose (n : ℕ) : (Sx n)ᴴ = Sx n := by
  unfold Sx J1x Kx
  rw [Matrix.conjTranspose_add, kron_conjTranspose, kron_conjTranspose,
    dickeJx_conjTranspose, Matrix.conjTranspose_one]

lemma Sy_conjTranspose (n : ℕ) : (Sy n)ᴴ = Sy n := by
  unfold Sy J1y Ky
  rw [Matrix.conjTranspose_add, kron_conjTranspose, kron_conjTranspose,
    dickeJy_conjTranspose, Matrix.conjTranspose_one]

lemma Sz_conjTranspose (n : ℕ) : (Sz n)ᴴ = Sz n := by
  unfold Sz J1z Kz
  rw [Matrix.conjTranspose_add, kron_conjTranspose, kron_conjTranspose,
    dickeJz_conjTranspose, Matrix.conjTranspose_one]

lemma casimirS2_conjTranspose (n : ℕ) : (casimirS2 n)ᴴ = casimirS2 n := by
  unfold casimirS2
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Sx_conjTranspose, Sy_conjTranspose, Sz_conjTranspose]

lemma comm_J1_K {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    kron A 1 * kron 1 B = kron 1 B * kron A 1 := by
  rw [kron_mul, kron_mul, mul_one, one_mul, mul_one, one_mul]

lemma comm_Sz_Sp (n : ℕ) : Sz n * Sp n - Sp n * Sz n = Sp n := by
  unfold Sz J1z Kz Sp
  have h1 : kron (dickeJz n) 1 * kron (dickeJp n) 1 - kron (dickeJp n) 1 * kron (dickeJz n) 1 =
      kron (dickeJp n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJz_dickeJp]
  have h2 : kron 1 (dickeJz n) * kron 1 (dickeJp n) - kron 1 (dickeJp n) * kron 1 (dickeJz n) =
      kron 1 (dickeJp n) := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJz_dickeJp]
  have hc1 := comm_J1_K (dickeJz n) (dickeJp n)
  have hc2 := comm_J1_K (dickeJp n) (dickeJz n)
  calc (kron (dickeJz n) 1 + kron 1 (dickeJz n)) * (kron (dickeJp n) 1 + kron 1 (dickeJp n)) -
        (kron (dickeJp n) 1 + kron 1 (dickeJp n)) * (kron (dickeJz n) 1 + kron 1 (dickeJz n))
      = (kron (dickeJz n) 1 * kron (dickeJp n) 1 - kron (dickeJp n) 1 * kron (dickeJz n) 1) +
        (kron 1 (dickeJz n) * kron 1 (dickeJp n) - kron 1 (dickeJp n) * kron 1 (dickeJz n)) +
        (kron (dickeJz n) 1 * kron 1 (dickeJp n) - kron 1 (dickeJp n) * kron (dickeJz n) 1) +
        (kron 1 (dickeJz n) * kron (dickeJp n) 1 - kron (dickeJp n) 1 * kron 1 (dickeJz n)) := by
          simp only [add_mul, mul_add]; abel
    _ = kron (dickeJp n) 1 + kron 1 (dickeJp n) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero]

lemma comm_Sz_Sm (n : ℕ) : Sz n * Sm n - Sm n * Sz n = -Sm n := by
  have h := congrArg Matrix.conjTranspose (comm_Sz_Sp n)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Sz_conjTranspose, Sp_conjTranspose] at h
  calc Sz n * Sm n - Sm n * Sz n = -(Sm n * Sz n - Sz n * Sm n) := by abel
    _ = -Sm n := by rw [h]

lemma comm_Sp_Sm (n : ℕ) : Sp n * Sm n - Sm n * Sp n = (2 : ℂ) • Sz n := by
  unfold Sp Sm Sz J1z Kz
  have h1 : kron (dickeJp n) 1 * kron (dickeJm n) 1 - kron (dickeJm n) 1 * kron (dickeJp n) 1 =
      (2 : ℂ) • kron (dickeJz n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJp_dickeJm, kron_smul_left]
  have h2 : kron 1 (dickeJp n) * kron 1 (dickeJm n) - kron 1 (dickeJm n) * kron 1 (dickeJp n) =
      (2 : ℂ) • kron 1 (dickeJz n) := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJp_dickeJm, kron_smul_right]
  have hc1 := comm_J1_K (dickeJp n) (dickeJm n)
  have hc2 := comm_J1_K (dickeJm n) (dickeJp n)
  calc (kron (dickeJp n) 1 + kron 1 (dickeJp n)) * (kron (dickeJm n) 1 + kron 1 (dickeJm n)) -
        (kron (dickeJm n) 1 + kron 1 (dickeJm n)) * (kron (dickeJp n) 1 + kron 1 (dickeJp n))
      = (kron (dickeJp n) 1 * kron (dickeJm n) 1 - kron (dickeJm n) 1 * kron (dickeJp n) 1) +
        (kron 1 (dickeJp n) * kron 1 (dickeJm n) - kron 1 (dickeJm n) * kron 1 (dickeJp n)) +
        (kron (dickeJp n) 1 * kron 1 (dickeJm n) - kron 1 (dickeJm n) * kron (dickeJp n) 1) +
        (kron 1 (dickeJp n) * kron (dickeJm n) 1 - kron (dickeJm n) 1 * kron 1 (dickeJp n)) := by
          simp only [add_mul, mul_add]; abel
    _ = (2 : ℂ) • (kron (dickeJz n) 1 + kron 1 (dickeJz n)) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero, smul_add]

lemma casimirS2_eq_Sz_Sm_Sp (n : ℕ) :
    casimirS2 n = Sz n * Sz n + Sz n + Sm n * Sp n := by
  have hxy : Sx n * Sx n + Sy n * Sy n = ((1 : ℂ) / 2) • (Sp n * Sm n + Sm n * Sp n) := by
    rw [Sx_eq_Sp_Sm, Sy_eq_Sp_Sm]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 4 : ℂ) *
      ((Sp n * Sp n) u v - (Sm n * Sp n) u v - (Sp n * Sm n) u v + (Sm n * Sm n) u v)) * hI
  unfold casimirS2
  rw [hxy]
  have hpm := comm_Sp_Sm n
  ext u v
  have hpm_uv := congrFun (congrFun hpm u) v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hpm_uv ⊢
  linear_combination (1 / 2 : ℂ) * hpm_uv

lemma casimirS2_eq_heisH (n : ℕ) :
    casimirS2 n = (((n * (n + 2) : ℕ) : ℂ) / 2) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) +
      (2 : ℂ) • heisH n := by
  unfold casimirS2 Sx Sy Sz J1x J1y J1z Kx Ky Kz heisH
  have hJ1 : kron (dickeJx n) 1 * kron (dickeJx n) 1 + kron (dickeJy n) 1 * kron (dickeJy n) 1 +
      kron (dickeJz n) 1 * kron (dickeJz n) 1 = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
    rw [kron_mul, kron_mul, kron_mul, mul_one, ← kron_add_left, ← kron_add_left, dickeJ_casimir,
      kron_smul_left, kron_one]
  have hK : kron 1 (dickeJx n) * kron 1 (dickeJx n) + kron 1 (dickeJy n) * kron 1 (dickeJy n) +
      kron 1 (dickeJz n) * kron 1 (dickeJz n) = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
    rw [kron_mul, kron_mul, kron_mul, mul_one, ← kron_add_right, ← kron_add_right, dickeJ_casimir,
      kron_smul_right, kron_one]
  have hcross : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      kron A 1 * kron 1 A + kron 1 A * kron A 1 = (2 : ℂ) • kron A A := by
    intro A
    rw [kron_mul, kron_mul, mul_one, one_mul, ← two_smul ℂ]
  calc (kron (dickeJx n) 1 + kron 1 (dickeJx n)) * (kron (dickeJx n) 1 + kron 1 (dickeJx n)) +
        (kron (dickeJy n) 1 + kron 1 (dickeJy n)) * (kron (dickeJy n) 1 + kron 1 (dickeJy n)) +
        (kron (dickeJz n) 1 + kron 1 (dickeJz n)) * (kron (dickeJz n) 1 + kron 1 (dickeJz n))
      = (kron (dickeJx n) 1 * kron (dickeJx n) 1 + kron (dickeJy n) 1 * kron (dickeJy n) 1 +
          kron (dickeJz n) 1 * kron (dickeJz n) 1) +
        (kron 1 (dickeJx n) * kron 1 (dickeJx n) + kron 1 (dickeJy n) * kron 1 (dickeJy n) +
          kron 1 (dickeJz n) * kron 1 (dickeJz n)) +
        (kron (dickeJx n) 1 * kron 1 (dickeJx n) + kron 1 (dickeJx n) * kron (dickeJx n) 1) +
        (kron (dickeJy n) 1 * kron 1 (dickeJy n) + kron 1 (dickeJy n) * kron (dickeJy n) 1) +
        (kron (dickeJz n) 1 * kron 1 (dickeJz n) + kron 1 (dickeJz n) * kron (dickeJz n) 1) := by
          simp only [add_mul, mul_add]; abel
    _ = (((n * (n + 2) : ℕ) : ℂ) / 2) • 1 +
          (2 : ℂ) • (kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) +
            kron (dickeJz n) (dickeJz n)) := by
          rw [hJ1, hK, hcross, hcross, hcross, ← add_smul, smul_add, smul_add]
          ext p q; simp [Matrix.add_apply, Matrix.smul_apply]; ring

lemma comm_casimirS2_Sm (n : ℕ) : casimirS2 n * Sm n = Sm n * casimirS2 n := by
  rw [casimirS2_eq_Sz_Sm_Sp]
  have hz := comm_Sz_Sm n
  have hpm := comm_Sp_Sm n
  have h1 : Sz n * Sm n = Sm n * Sz n - Sm n := by
    calc Sz n * Sm n = Sm n * Sz n + (Sz n * Sm n - Sm n * Sz n) := by abel
      _ = Sm n * Sz n - Sm n := by rw [hz]; abel
  have h2 : Sp n * Sm n = Sm n * Sp n + (2 : ℂ) • Sz n := by
    calc Sp n * Sm n = Sm n * Sp n + (Sp n * Sm n - Sm n * Sp n) := by abel
      _ = Sm n * Sp n + (2 : ℂ) • Sz n := by rw [hpm]
  calc (Sz n * Sz n + Sz n + Sm n * Sp n) * Sm n
      = Sz n * (Sz n * Sm n) + Sz n * Sm n + Sm n * (Sp n * Sm n) := by
          simp only [add_mul, Matrix.mul_assoc]
    _ = Sz n * (Sm n * Sz n - Sm n) + (Sm n * Sz n - Sm n) + Sm n * (Sm n * Sp n + (2 : ℂ) • Sz n) := by
          rw [h1, h2]
    _ = (Sz n * Sm n) * Sz n - Sz n * Sm n + Sm n * Sz n - Sm n +
          Sm n * (Sm n * Sp n) + (2 : ℂ) • (Sm n * Sz n) := by
          simp only [mul_sub, mul_add, Matrix.mul_assoc, mul_smul_comm]; abel
    _ = (Sm n * Sz n - Sm n) * Sz n - (Sm n * Sz n - Sm n) + Sm n * Sz n - Sm n +
          Sm n * (Sm n * Sp n) + (2 : ℂ) • (Sm n * Sz n) := by rw [h1]
    _ = Sm n * (Sz n * Sz n + Sz n + Sm n * Sp n) := by
          simp only [sub_mul, mul_add, Matrix.mul_assoc, two_smul]; abel

lemma comm_swapMat_Sm (n : ℕ) :
    swapMat (Fin (n + 1)) * Sm n = Sm n * swapMat (Fin (n + 1)) := by
  have h := swapMat_mul_kron (dickeJm n) 1
  have h2 := swapMat_mul_kron 1 (dickeJm n)
  calc swapMat (Fin (n + 1)) * Sm n
      = (swapMat (Fin (n + 1)) * Sm n * swapMat (Fin (n + 1))) * swapMat (Fin (n + 1)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, swapMat_mul_self, mul_one]
    _ = (swapMat (Fin (n + 1)) * kron (dickeJm n) 1 * swapMat (Fin (n + 1)) +
         swapMat (Fin (n + 1)) * kron 1 (dickeJm n) * swapMat (Fin (n + 1))) * swapMat (Fin (n + 1)) := by
          unfold Sm; simp only [mul_add, add_mul]
    _ = Sm n * swapMat (Fin (n + 1)) := by
          rw [h, h2, add_comm (kron 1 (dickeJm n))]; rfl

lemma comm_swapMat_S2 (n : ℕ) :
    swapMat (Fin (n + 1)) * casimirS2 n = casimirS2 n * swapMat (Fin (n + 1)) := by
  have hS : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      swapMat (Fin (n + 1)) * kron A A = kron A A * swapMat (Fin (n + 1)) := by
    intro A
    calc swapMat (Fin (n + 1)) * kron A A
        = (swapMat (Fin (n + 1)) * kron A A * swapMat (Fin (n + 1))) * swapMat (Fin (n + 1)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, swapMat_mul_self, mul_one]
      _ = kron A A * swapMat (Fin (n + 1)) := by rw [swapMat_mul_kron]
  rw [casimirS2_eq_heisH]
  unfold heisH
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hS]

noncomputable def hwVec (n : ℕ) (a : Fin (n + 1)) : TwoCopyIdx n → ℂ :=
  fun p =>
    if p.1.1 + p.2.1 = n - a.1 then
      ((-1 : ℂ) ^ p.1.1) *
        (Real.sqrt (((Nat.factorial (a.1 + p.1.1) * Nat.factorial (n - p.1.1) : ℕ) : ℝ) /
          ((Nat.factorial p.1.1 * Nat.factorial (n - a.1 - p.1.1) : ℕ) : ℝ)) : ℂ)
    else 0

lemma hwVec_ne_zero (n : ℕ) (a : Fin (n + 1)) : hwVec n a ≠ 0 := by
  intro h
  have h0 := congrFun h (⟨0, Nat.zero_lt_succ n⟩, ⟨n - a.1, by omega⟩)
  unfold hwVec at h0
  simp only [zero_add, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, Pi.zero_apply] at h0
  have hnum : (0 : ℝ) < ((Nat.factorial (a.1 + 0) * Nat.factorial n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hden : (0 : ℝ) < ((Nat.factorial 0 * Nat.factorial (n - a.1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hpos : (0 : ℝ) < Real.sqrt (((Nat.factorial (a.1 + 0) * Nat.factorial n : ℕ) : ℝ) /
      ((Nat.factorial 0 * Nat.factorial (n - a.1) : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hnum hden)
  have h0R : Real.sqrt (((Nat.factorial (a.1 + 0) * Nat.factorial n : ℕ) : ℝ) /
      ((Nat.factorial 0 * Nat.factorial (n - a.1) : ℕ) : ℝ)) = 0 := by
    exact_mod_cast h0
  linarith

lemma Sz_mulVec_hwVec (n : ℕ) (a : Fin (n + 1)) :
    (Sz n).mulVec (hwVec n a) = (a.1 : ℂ) • hwVec n a := by
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, Sz, J1z, Kz, Matrix.add_apply, kron, dickeJz,
    Matrix.of_apply, Matrix.one_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hsum :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if u = x then (n : ℂ) / 2 - (u.1 : ℂ) else 0) * (if v = y then 1 else 0) +
         (if u = x then 1 else 0) * (if v = y then (n : ℂ) / 2 - (v.1 : ℂ) else 0)) *
        hwVec n a (x, y)) =
      ((n : ℂ) - (u.1 : ℂ) - (v.1 : ℂ)) * hwVec n a (u, v) := by
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1),
          ((if u = x then (n : ℂ) / 2 - (u.1 : ℂ) else 0) * (if v = y then 1 else 0) +
           (if u = x then 1 else 0) * (if v = y then (n : ℂ) / 2 - (v.1 : ℂ) else 0)) *
          hwVec n a (x, y)) =
        if u = x then ((n : ℂ) - (u.1 : ℂ) - (v.1 : ℂ)) * hwVec n a (x, v) else 0 := by
      intro x
      by_cases hx : u = x
      · subst hx
        have hstep : ∀ y : Fin (n + 1),
            (((n : ℂ) / 2 - (u.1 : ℂ)) * (if v = y then 1 else 0) +
             1 * (if v = y then (n : ℂ) / 2 - (v.1 : ℂ) else 0)) * hwVec n a (u, y) =
            if y = v then ((n : ℂ) - (u.1 : ℂ) - (v.1 : ℂ)) * hwVec n a (u, y) else 0 := by
          intro y; by_cases hy : y = v
          · subst hy; simp only [↓reduceIte]; ring
          · have hy' : v ≠ y := Ne.symm hy; simp only [hy, hy', ↓reduceIte]; ring
        simp only [↓reduceIte]
        simp_rw [hstep]; simp
      · simp [hx]
    simp_rw [hin]; simp
  rw [hsum]
  unfold hwVec
  by_cases huv : u.1 + v.1 = n - a.1
  · rw [if_pos huv]
    have hEq : (n : ℂ) - (u.1 : ℂ) - (v.1 : ℂ) = (a.1 : ℂ) := by
      have hnat : u.1 + v.1 + a.1 = n := by omega
      have hC : ((u.1 + v.1 + a.1 : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hnat
      push_cast at hC; linear_combination -hC
    rw [hEq]
  · rw [if_neg huv, mul_zero, mul_zero]

lemma swapMat_mulVec_hwVec (n : ℕ) (a : Fin (n + 1)) :
    (swapMat (Fin (n + 1))).mulVec (hwVec n a) =
      (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) • hwVec n a := by
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, swapMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  have hsum : (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
      (if u = y ∧ v = x then (1 : ℂ) else 0) * hwVec n a (x, y)) = hwVec n a (v, u) := by
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1), (if u = y ∧ v = x then (1 : ℂ) else 0) * hwVec n a (x, y)) =
          if x = v then hwVec n a (x, u) else 0 := by
      intro x; by_cases hx : x = v
      · subst hx; simp
      · have hx' : v ≠ x := Ne.symm hx; simp [hx, hx']
    simp_rw [hin]; simp
  rw [hsum]
  unfold hwVec
  dsimp only
  by_cases huv : u.1 + v.1 = n - a.1
  · have hvu : v.1 + u.1 = n - a.1 := by omega
    rw [if_pos hvu, if_pos huv]
    have h1 : a.1 + v.1 = n - u.1 := by omega
    have h2 : n - v.1 = a.1 + u.1 := by omega
    have h3 : n - a.1 - v.1 = u.1 := by omega
    have h4 : n - a.1 - u.1 = v.1 := by omega
    have hfac_num : Nat.factorial (a.1 + v.1) * Nat.factorial (n - v.1) =
        Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) := by rw [h1, h2, mul_comm]
    have hfac_den : Nat.factorial v.1 * Nat.factorial (n - a.1 - v.1) =
        Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) := by rw [h3, h4, mul_comm]
    rw [hfac_num, hfac_den]
    have hsign : (-1 : ℂ) ^ v.1 = (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) * (-1 : ℂ) ^ u.1 := by
      have hsum_pow : (-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ v.1 = (-1 : ℂ) ^ (n - a.1) := by
        rw [← pow_add, huv]
      have hsq : (-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ u.1 = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hparity : (-1 : ℂ) ^ (n - a.1) = if (n - a.1) % 2 = 0 then 1 else -1 := by
        rcases Nat.even_or_odd (n - a.1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hev : (n - a.1) % 2 = 0 := by omega
          rw [if_pos hev, hk, ← two_mul, pow_mul]; norm_num
        · have hodd : (n - a.1) % 2 ≠ 0 := by omega
          rw [if_neg hodd, hk, pow_add, pow_mul]; norm_num
      rw [← hparity]
      calc (-1 : ℂ) ^ v.1 = ((-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ u.1) * (-1 : ℂ) ^ v.1 := by rw [hsq, one_mul]
        _ = ((-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ v.1) * (-1 : ℂ) ^ u.1 := by ring
        _ = (-1 : ℂ) ^ (n - a.1) * (-1 : ℂ) ^ u.1 := by rw [hsum_pow]
    rw [hsign]; ring
  · have hvu : ¬ (v.1 + u.1 = n - a.1) := by omega
    rw [if_neg hvu, if_neg huv, mul_zero]

lemma Sp_mulVec_hwVec (n : ℕ) (a : Fin (n + 1)) :
    (Sp n).mulVec (hwVec n a) = 0 := by
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, Sp, Matrix.add_apply, kron, dickeJp, Matrix.of_apply,
    Matrix.one_apply, Pi.zero_apply, Fintype.sum_prod_type]
  have hsum1 :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
         (if v = y then 1 else 0)) * hwVec n a (x, y)) =
      if hu : u.1 < n then
        (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (⟨u.1 + 1, by omega⟩, v)
      else 0 := by
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1),
          ((if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
           (if v = y then 1 else 0)) * hwVec n a (x, y)) =
        if x.1 = u.1 + 1 then
          (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (x, v)
        else 0 := by
      intro x
      by_cases hx : x.1 = u.1 + 1
      · simp only [hx, ↓reduceIte]
        have : ∀ y : Fin (n + 1),
            (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * (if v = y then 1 else 0) * hwVec n a (x, y) =
            if y = v then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (x, y) else 0 := by
          intro y; by_cases hy : y = v
          · subst hy; simp
          · have hy' : v ≠ y := Ne.symm hy; simp [hy, hy']
        simp_rw [this]; simp
      · simp [hx]
    simp_rw [hin]
    by_cases hu : u.1 < n
    · rw [dif_pos hu]
      let x₀ : Fin (n + 1) := ⟨u.1 + 1, by omega⟩
      have hcongr : ∀ x : Fin (n + 1),
          (if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (x, v) else 0) =
          if x = x₀ then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (x, v) else 0 := by
        intro x; by_cases hx : x = x₀
        · subst hx; simp [x₀]
        · have hx' : x.1 ≠ u.1 + 1 := fun h => hx (Fin.ext h)
          simp [hx, hx']
      simp_rw [hcongr]; simp [x₀]
    · rw [dif_neg hu]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hne : x.1 ≠ u.1 + 1 := by omega
      rw [if_neg hne]
  have hsum2 :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if u = x then 1 else 0) *
         (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) *
        hwVec n a (x, y)) =
      if hv : v.1 < n then
        (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, ⟨v.1 + 1, by omega⟩)
      else 0 := by
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1),
          ((if u = x then 1 else 0) *
           (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) *
          hwVec n a (x, y)) =
        if x = u then
          ∑ y : Fin (n + 1),
            if y.1 = v.1 + 1 then
              (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, y)
            else 0
        else 0 := by
      intro x; by_cases hx : x = u
      · subst hx; simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp)
      · have hx' : u ≠ x := Ne.symm hx; simp [hx, hx']
    simp_rw [hin]
    rw [Finset.sum_ite_eq' Finset.univ u, if_pos (Finset.mem_univ u)]
    by_cases hv : v.1 < n
    · rw [dif_pos hv]
      let y₀ : Fin (n + 1) := ⟨v.1 + 1, by omega⟩
      have hcongr : ∀ y : Fin (n + 1),
          (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, y) else 0) =
          if y = y₀ then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, y) else 0 := by
        intro y; by_cases hy : y = y₀
        · subst hy; simp [y₀]
        · have hy' : y.1 ≠ v.1 + 1 := fun h => hy (Fin.ext h)
          simp [hy, hy']
      simp_rw [hcongr]; simp [y₀]
    · rw [dif_neg hv]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have hne : y.1 ≠ v.1 + 1 := by omega
      rw [if_neg hne]
  have hsplit :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) * (if v = y then 1 else 0) +
         (if u = x then 1 else 0) * (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) *
        hwVec n a (x, y)) =
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) * (if v = y then 1 else 0)) *
        hwVec n a (x, y)) +
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if u = x then 1 else 0) * (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) *
        hwVec n a (x, y)) := by
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hsplit, hsum1, hsum2]
  by_cases huv : u.1 + v.1 + 1 = n - a.1
  · have hu : u.1 < n := by omega
    have hv : v.1 < n := by omega
    rw [dif_pos hu, dif_pos hv]
    unfold hwVec
    have h1 : (u.1 + 1) + v.1 = n - a.1 := by omega
    have h2 : u.1 + (v.1 + 1) = n - a.1 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hfac1 : Nat.factorial (a.1 + (u.1 + 1)) = (a.1 + u.1 + 1) * Nat.factorial (a.1 + u.1) := by
      have : a.1 + (u.1 + 1) = (a.1 + u.1) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hfac2 : Nat.factorial (n - u.1) = (n - u.1) * Nat.factorial (n - (u.1 + 1)) := by
      have hsub : n - u.1 = (n - (u.1 + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have hfac3 : Nat.factorial (u.1 + 1) = (u.1 + 1) * Nat.factorial u.1 := Nat.factorial_succ u.1
    have hfac4 : Nat.factorial (n - a.1 - u.1) = (n - a.1 - u.1) * Nat.factorial (n - a.1 - (u.1 + 1)) := by
      have hsub : n - a.1 - u.1 = (n - a.1 - (u.1 + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have hrel1 : n - v.1 = a.1 + u.1 + 1 := by omega
    have hrel2 : v.1 + 1 = n - a.1 - u.1 := by omega
    have hsqrt_eq :
        Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) *
          Real.sqrt (((Nat.factorial (a.1 + (u.1 + 1)) * Nat.factorial (n - (u.1 + 1)) : ℕ) : ℝ) /
            ((Nat.factorial (u.1 + 1) * Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ)) =
        Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) *
          Real.sqrt (((Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) : ℕ) : ℝ) /
            ((Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
      congr 1
      rw [hfac1, hfac2, hfac3, hfac4, hrel1, hrel2]
      have hne1 : ((Nat.factorial u.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hne2 : ((Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hne3 : (((u.1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hne4 : (((n - a.1 - u.1 : ℕ) : ℝ)) ≠ 0 := by
        have : 0 < n - a.1 - u.1 := by omega
        exact_mod_cast this.ne'
      push_cast
      field_simp [hne1, hne2, hne3, hne4]
    have hsqrtC :
        (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) *
          (Real.sqrt (((Nat.factorial (a.1 + (u.1 + 1)) * Nat.factorial (n - (u.1 + 1)) : ℕ) : ℝ) /
            ((Nat.factorial (u.1 + 1) * Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ)) : ℂ) =
        (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) *
          (Real.sqrt (((Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) : ℕ) : ℝ) /
            ((Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) : ℕ) : ℝ)) : ℂ) := by
      exact_mod_cast hsqrt_eq
    rw [pow_succ]
    calc (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) *
            (((-1 : ℂ) ^ u.1 * -1) *
              (Real.sqrt (((Nat.factorial (a.1 + (u.1 + 1)) * Nat.factorial (n - (u.1 + 1)) : ℕ) : ℝ) /
                ((Nat.factorial (u.1 + 1) * Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ)) : ℂ)) +
          (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ u.1 *
              (Real.sqrt (((Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) : ℕ) : ℝ) /
                ((Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) : ℕ) : ℝ)) : ℂ))
        = -((-1 : ℂ) ^ u.1) *
            ((Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) *
              (Real.sqrt (((Nat.factorial (a.1 + (u.1 + 1)) * Nat.factorial (n - (u.1 + 1)) : ℕ) : ℝ) /
                ((Nat.factorial (u.1 + 1) * Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ)) : ℂ)) +
          ((-1 : ℂ) ^ u.1) *
            ((Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) *
              (Real.sqrt (((Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) : ℕ) : ℝ) /
                ((Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) : ℕ) : ℝ)) : ℂ)) := by ring
      _ = 0 := by rw [hsqrtC]; ring
  · have hz1 : (if hu : u.1 < n then
        (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (⟨u.1 + 1, by omega⟩, v)
        else 0) = 0 := by
      by_cases hu : u.1 < n
      · rw [dif_pos hu]; unfold hwVec; simp [show u.1 + 1 + v.1 ≠ n - a.1 by omega]
      · rw [dif_neg hu]
    have hz2 : (if hv : v.1 < n then
        (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, ⟨v.1 + 1, by omega⟩)
        else 0) = 0 := by
      by_cases hv : v.1 < n
      · rw [dif_pos hv]; unfold hwVec; simp [show u.1 + (v.1 + 1) ≠ n - a.1 by omega]
      · rw [dif_neg hv]
    rw [hz1, hz2, add_zero]

noncomputable def ladderVec (n : ℕ) (a : Fin (n + 1)) (r : ℕ) : TwoCopyIdx n → ℂ :=
  ((Sm n) ^ r).mulVec (hwVec n a)

lemma Sz_mulVec_ladderVec (n : ℕ) (a : Fin (n + 1)) (r : ℕ) :
    (Sz n).mulVec (ladderVec n a r) = ((a.1 : ℂ) - (r : ℂ)) • ladderVec n a r := by
  induction r with
  | zero => simpa [ladderVec] using Sz_mulVec_hwVec n a
  | succ r ih =>
    have hstep : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hcomm : Sz n * Sm n = Sm n * Sz n - Sm n := by
      calc Sz n * Sm n = Sm n * Sz n + (Sz n * Sm n - Sm n * Sz n) := by abel
        _ = Sm n * Sz n - Sm n := by rw [comm_Sz_Sm n]; abel
    rw [hstep, Matrix.mulVec_mulVec, hcomm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul]
    ext p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma Sp_mulVec_ladderVec_succ (n : ℕ) (a : Fin (n + 1)) (r : ℕ) :
    (Sp n).mulVec (ladderVec n a (r + 1)) =
      (((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) • ladderVec n a r) := by
  have hpm : Sp n * Sm n = Sm n * Sp n + (2 : ℂ) • Sz n := by
    calc Sp n * Sm n = Sm n * Sp n + (Sp n * Sm n - Sm n * Sp n) := by abel
      _ = Sm n * Sp n + (2 : ℂ) • Sz n := by rw [comm_Sp_Sm n]
  induction r with
  | zero =>
    unfold ladderVec
    simp only [pow_one, pow_zero, Matrix.one_mulVec, Nat.cast_zero, zero_add, sub_zero, one_mul]
    rw [Matrix.mulVec_mulVec, hpm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Sp_mulVec_hwVec,
      Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, Sz_mulVec_hwVec, smul_smul]
  | succ r ih =>
    have hstep1 : ladderVec n a (r + 2) = (Sm n).mulVec (ladderVec n a (r + 1)) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep0 : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep1, Matrix.mulVec_mulVec, hpm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ih, Matrix.mulVec_smul, ← hstep0, Matrix.smul_mulVec, Sz_mulVec_ladderVec, smul_smul]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma casimirS2_mulVec_ladderVec (n : ℕ) (a : Fin (n + 1)) (r : ℕ) :
    (casimirS2 n).mulVec (ladderVec n a r) = ((a.1 * (a.1 + 1) : ℕ) : ℂ) • ladderVec n a r := by
  induction r with
  | zero =>
    unfold ladderVec
    simp only [pow_zero, Matrix.one_mulVec]
    rw [casimirS2_eq_Sz_Sm_Sp, Matrix.add_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Sp_mulVec_hwVec, Matrix.mulVec_zero,
      add_zero, Sz_mulVec_hwVec, Matrix.mulVec_smul, Sz_mulVec_hwVec, smul_smul]
    ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  | succ r ih =>
    have hstep : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec_mulVec, comm_casimirS2_Sm, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul]

lemma swapMat_mulVec_ladderVec (n : ℕ) (a : Fin (n + 1)) (r : ℕ) :
    (swapMat (Fin (n + 1))).mulVec (ladderVec n a r) =
      (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) • ladderVec n a r := by
  induction r with
  | zero => simpa [ladderVec] using swapMat_mulVec_hwVec n a
  | succ r ih =>
    have hstep : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec_mulVec, comm_swapMat_Sm, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul]

def vecInner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i : ι, star (u i) * v i

lemma vecInner_self_eq_zero {ι : Type*} [Fintype ι] {u : ι → ℂ}
    (h : vecInner u u = 0) : u = 0 := by
  have hre : (∑ i : ι, Complex.normSq (u i)) = 0 := by
    have h0 := congrArg Complex.reAddGroupHom h
    unfold vecInner at h0
    rw [map_sum] at h0
    have hterm : ∀ i : ι, Complex.reAddGroupHom (star (u i) * u i) = Complex.normSq (u i) := by
      intro i
      change Complex.re (star (u i) * u i) = Complex.normSq (u i)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hterm] at h0
    simpa using h0
  funext i
  have hi : Complex.normSq (u i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hre i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi

lemma vecInner_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    vecInner u (A.mulVec v) = vecInner (Aᴴ.mulVec u) v := by
  unfold vecInner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma ladderVec_ne_zero (n : ℕ) (a : Fin (n + 1)) (r : ℕ) (hr : r ≤ 2 * a.1) :
    ladderVec n a r ≠ 0 := by
  induction r with
  | zero => simpa [ladderVec] using hwVec_ne_zero n a
  | succ r ih =>
    intro h0
    have hinner : vecInner (ladderVec n a (r + 1)) (ladderVec n a (r + 1)) = 0 := by
      simp [vecInner, h0]
    have hstep : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    conv_lhs at hinner => rw [hstep]
    rw [vecInner_mulVec, Sm_conjTranspose, ← hstep, Sp_mulVec_ladderVec_succ] at hinner
    have hpull : vecInner ((((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) • ladderVec n a r)) (ladderVec n a r) =
        star ((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) * vecInner (ladderVec n a r) (ladderVec n a r) := by
      unfold vecInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => by simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring)
    rw [hpull] at hinner
    have hcoef_ne : star ((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) ≠ 0 := by
      intro hc
      have hc' : ((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) = 0 := by
        have := congrArg star hc; simpa using this
      rcases mul_eq_zero.mp hc' with h1 | h2
      · have h1' : ((r + 1 : ℕ) : ℂ) = 0 := by push_cast; exact h1
        exact Nat.succ_ne_zero r (Nat.cast_eq_zero.mp h1')
      · have h2' : ((2 * a.1 : ℕ) : ℂ) = (r : ℂ) := by push_cast; linear_combination h2
        have : 2 * a.1 = r := Nat.cast_injective h2'
        omega
    have hprev0 : vecInner (ladderVec n a r) (ladderVec n a r) = 0 :=
      (mul_eq_zero.mp hinner).resolve_left hcoef_ne
    exact ih (by omega) (vecInner_self_eq_zero hprev0)

abbrev LadderIdx (n : ℕ) := Σ a : Fin (n + 1), Fin (2 * a.1 + 1)

instance (n : ℕ) : Nonempty (LadderIdx n) := ⟨⟨⟨0, Nat.zero_lt_succ n⟩, ⟨0, by omega⟩⟩⟩

lemma card_ladderIdx (n : ℕ) : Fintype.card (LadderIdx n) = (n + 1) * (n + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m, (2 * k + 1)) = m * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 * k + 1) (n + 1), hsum]

lemma ladderVec_orthogonal (n : ℕ) (p q : LadderIdx n) (hne : p ≠ q) :
    vecInner (ladderVec n p.1 p.2.1) (ladderVec n q.1 q.2.1) = 0 := by
  rcases p with ⟨pa, pr⟩
  rcases q with ⟨qa, qr⟩
  dsimp only
  by_cases ha : pa = qa
  · subst ha
    have hr : pr.1 ≠ qr.1 := fun h => hne (by congr; exact Fin.ext h)
    have h1 := vecInner_mulVec (Sz n) (ladderVec n pa pr.1) (ladderVec n pa qr.1)
    rw [Sz_conjTranspose, Sz_mulVec_ladderVec, Sz_mulVec_ladderVec] at h1
    have hL : vecInner (ladderVec n pa pr.1) (((pa.1 : ℂ) - (qr.1 : ℂ)) • ladderVec n pa qr.1) =
        ((pa.1 : ℂ) - (qr.1 : ℂ)) * vecInner (ladderVec n pa pr.1) (ladderVec n pa qr.1) := by
      unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
    have hR : vecInner (((pa.1 : ℂ) - (pr.1 : ℂ)) • ladderVec n pa pr.1) (ladderVec n pa qr.1) =
        ((pa.1 : ℂ) - (pr.1 : ℂ)) * vecInner (ladderVec n pa pr.1) (ladderVec n pa qr.1) := by
      unfold vecInner; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by simp [star_sub]; ring)
    rw [hL, hR] at h1
    have hdiff : ((pa.1 : ℂ) - (qr.1 : ℂ)) - ((pa.1 : ℂ) - (pr.1 : ℂ)) ≠ 0 := by
      intro hc
      have : (pr.1 : ℂ) = (qr.1 : ℂ) := by linear_combination hc
      exact hr (Nat.cast_injective this)
    have h0 : (((pa.1 : ℂ) - (qr.1 : ℂ)) - ((pa.1 : ℂ) - (pr.1 : ℂ))) *
        vecInner (ladderVec n pa pr.1) (ladderVec n pa qr.1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h0).resolve_left hdiff
  · have h1 := vecInner_mulVec (casimirS2 n) (ladderVec n pa pr.1) (ladderVec n qa qr.1)
    rw [casimirS2_conjTranspose, casimirS2_mulVec_ladderVec, casimirS2_mulVec_ladderVec] at h1
    have hL : vecInner (ladderVec n pa pr.1) (((qa.1 * (qa.1 + 1) : ℕ) : ℂ) • ladderVec n qa qr.1) =
        ((qa.1 * (qa.1 + 1) : ℕ) : ℂ) * vecInner (ladderVec n pa pr.1) (ladderVec n qa qr.1) := by
      unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
    have hR : vecInner (((pa.1 * (pa.1 + 1) : ℕ) : ℂ) • ladderVec n pa pr.1) (ladderVec n qa qr.1) =
        ((pa.1 * (pa.1 + 1) : ℕ) : ℂ) * vecInner (ladderVec n pa pr.1) (ladderVec n qa qr.1) := by
      unfold vecInner; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
    rw [hL, hR] at h1
    have hdiff : ((qa.1 * (qa.1 + 1) : ℕ) : ℂ) - ((pa.1 * (pa.1 + 1) : ℕ) : ℂ) ≠ 0 := by
      intro hc
      have hnat : qa.1 * (qa.1 + 1) = pa.1 * (pa.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
      exact ha (Fin.ext (by nlinarith))
    have h0 : (((qa.1 * (qa.1 + 1) : ℕ) : ℂ) - ((pa.1 * (pa.1 + 1) : ℕ) : ℂ)) *
        vecInner (ladderVec n pa pr.1) (ladderVec n qa qr.1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h0).resolve_left hdiff

lemma ladderVec_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (fun idx : LadderIdx n => ladderVec n idx.1 idx.2.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg idx
  have hinner : vecInner (ladderVec n idx.1 idx.2.1) (∑ j : LadderIdx n, g j • ladderVec n j.1 j.2.1) = 0 := by
    rw [hg]; simp [vecInner]
  have hexp : vecInner (ladderVec n idx.1 idx.2.1) (∑ j : LadderIdx n, g j • ladderVec n j.1 j.2.1) =
      ∑ j : LadderIdx n, g j * vecInner (ladderVec n idx.1 idx.2.1) (ladderVec n j.1 j.2.1) := by
    unfold vecInner
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hexp] at hinner
  have hcollapse : (∑ j : LadderIdx n, g j * vecInner (ladderVec n idx.1 idx.2.1) (ladderVec n j.1 j.2.1)) =
      g idx * vecInner (ladderVec n idx.1 idx.2.1) (ladderVec n idx.1 idx.2.1) := by
    rw [Finset.sum_eq_single idx]
    · intro j _ hne; rw [ladderVec_orthogonal n idx j (Ne.symm hne), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ idx)).elim
  rw [hcollapse] at hinner
  have hne0 : vecInner (ladderVec n idx.1 idx.2.1) (ladderVec n idx.1 idx.2.1) ≠ 0 :=
    fun hz => ladderVec_ne_zero n idx.1 idx.2.1 (by omega) (vecInner_self_eq_zero hz)
  exact (mul_eq_zero.mp hinner).resolve_right hne0

noncomputable def ladderBasis (n : ℕ) : Module.Basis (LadderIdx n) ℂ (TwoCopyIdx n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (ladderVec_linearIndependent n) (by
    rw [card_ladderIdx, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin])

lemma ladderBasis_apply (n : ℕ) (idx : LadderIdx n) :
    ladderBasis n idx = ladderVec n idx.1 idx.2.1 := by
  simp [ladderBasis]

lemma eq_of_mulVec_ladderVec {n : ℕ} (A B : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (h : ∀ (a : Fin (n + 1)) (r : Fin (2 * a.1 + 1)),
      A.mulVec (ladderVec n a r.1) = B.mulVec (ladderVec n a r.1)) :
    A = B := by
  have hlin : Matrix.mulVecLin A = Matrix.mulVecLin B := by
    refine (ladderBasis n).ext (fun idx => ?_)
    rw [ladderBasis_apply]
    exact h idx.1 idx.2
  ext i j
  have hsingle := congrFun (congrArg (fun f => f (Pi.single j (1 : ℂ))) hlin) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hsingle

private lemma commute_casimir_factor (n : ℕ) (c₁ c₂ d₁ d₂ : ℂ) :
    Commute (c₁ • (casimirS2 n - d₁ • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)))
      (c₂ • (casimirS2 n - d₂ • 1)) := by
  simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul,
    mul_one, smul_sub, smul_smul]
  ext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable def spinProj (n : ℕ) (a : Fin (n + 1)) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  (Finset.univ.erase a).noncommProd
    (fun b => (((a.1 * (a.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ •
      (casimirS2 n - ((b.1 * (b.1 + 1) : ℕ) : ℂ) • 1))
    (fun b₁ _ b₂ _ _ => commute_casimir_factor n _ _ _ _)

lemma spinProj_mulVec_ladderVec (n : ℕ) (a c : Fin (n + 1)) (r : Fin (2 * c.1 + 1)) :
    (spinProj n a).mulVec (ladderVec n c r.1) =
      if c = a then ladderVec n c r.1 else 0 := by
  have hprod : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
      (hcomm : (s : Set (Fin (n + 1))).Pairwise fun x y => Commute (f x) (f y))
      (lam : Fin (n + 1) → ℂ) (v : TwoCopyIdx n → ℂ)
      (heig : ∀ b ∈ s, (f b).mulVec v = lam b • v),
      (s.noncommProd f hcomm).mulVec v = (∏ b ∈ s, lam b) • v := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _ _ _ _; simp
    | cons x s hx ih =>
      intro f hcomm lam v heig
      rw [Finset.noncommProd_cons, Finset.prod_cons, ← Matrix.mulVec_mulVec,
        ih f (hcomm.mono (by intro y hy; exact Finset.mem_cons_of_mem hy)) lam v
          (fun b hb => heig b (Finset.mem_cons_of_mem hb)),
        Matrix.mulVec_smul, heig x (Finset.mem_cons_self x s), smul_smul, mul_comm]
  unfold spinProj
  rw [hprod (Finset.univ.erase a)
      (fun b => (((a.1 * (a.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ •
        (casimirS2 n - ((b.1 * (b.1 + 1) : ℕ) : ℂ) • 1))
      (fun b₁ _ b₂ _ _ => commute_casimir_factor n _ _ _ _)
      (fun b =>
        (((a.1 * (a.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ *
          (((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ)))
      (ladderVec n c r.1) (fun b _ => by
        rw [Matrix.smul_mulVec, Matrix.sub_mulVec, casimirS2_mulVec_ladderVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, smul_smul])]
  by_cases hca : c = a
  · subst hca
    rw [if_pos rfl]
    have h1 : (∏ b ∈ Finset.univ.erase c,
        (((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ *
          (((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))) = 1 := by
      refine Finset.prod_eq_one (fun b hb => ?_)
      have hne : b ≠ c := (Finset.mem_erase.mp hb).1
      have hdiff : ((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ) ≠ 0 := by
        intro hc
        have hnat : c.1 * (c.1 + 1) = b.1 * (b.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
        exact hne (Fin.ext (by nlinarith))
      exact inv_mul_cancel₀ hdiff
    rw [h1, one_smul]
  · rw [if_neg hca]
    have hmem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩
    have h0 : (∏ b ∈ Finset.univ.erase a,
        (((a.1 * (a.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ *
          (((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))) = 0 :=
      Finset.prod_eq_zero hmem (by simp)
    rw [h0, zero_smul]

lemma spinProj_mul_spinProj (n : ℕ) (a b : Fin (n + 1)) :
    spinProj n a * spinProj n b = if a = b then spinProj n a else 0 := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, spinProj_mulVec_ladderVec]
  by_cases hcb : c = b
  · subst hcb
    rw [if_pos rfl, spinProj_mulVec_ladderVec]
    by_cases hab : a = c
    · subst hab; simp [spinProj_mulVec_ladderVec]
    · have hca : c ≠ a := Ne.symm hab; simp [hab, hca]
  · rw [if_neg hcb, Matrix.mulVec_zero]
    by_cases hab : a = b
    · subst hab; simp [spinProj_mulVec_ladderVec, hcb]
    · simp [hab]

lemma sum_spinProj (n : ℕ) : (∑ a : Fin (n + 1), spinProj n a) = 1 := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  have hsum : (∑ a : Fin (n + 1), spinProj n a).mulVec (ladderVec n c r.1) =
      ∑ a : Fin (n + 1), (spinProj n a).mulVec (ladderVec n c r.1) := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum, Matrix.one_mulVec]
  simp_rw [spinProj_mulVec_ladderVec]
  simp

lemma spinProj_conjTranspose (n : ℕ) (a : Fin (n + 1)) : (spinProj n a)ᴴ = spinProj n a := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  have hinner : ∀ idx : LadderIdx n,
      vecInner (ladderVec n idx.1 idx.2.1) ((spinProj n a)ᴴ.mulVec (ladderVec n c r.1)) =
      vecInner (ladderVec n idx.1 idx.2.1) ((spinProj n a).mulVec (ladderVec n c r.1)) := by
    rintro ⟨ia, ir⟩
    rw [vecInner_mulVec, Matrix.conjTranspose_conjTranspose,
      spinProj_mulVec_ladderVec, spinProj_mulVec_ladderVec]
    by_cases h1 : ia = a <;> by_cases h2 : c = a
    · simp [h1, h2]
    · rw [if_pos h1, if_neg h2]
      have hne : (⟨ia, ir⟩ : LadderIdx n) ≠ ⟨c, r⟩ := by
        intro he; cases he; exact h2 h1
      rw [ladderVec_orthogonal n ⟨ia, ir⟩ ⟨c, r⟩ hne]; simp [vecInner]
    · rw [if_neg h1, if_pos h2]
      have hne : (⟨ia, ir⟩ : LadderIdx n) ≠ ⟨c, r⟩ := by
        intro he; cases he; exact h1 h2
      rw [ladderVec_orthogonal n ⟨ia, ir⟩ ⟨c, r⟩ hne]; simp [vecInner]
    · simp [h1, h2, vecInner]
  have hdiff0 : ∀ idx : LadderIdx n,
      vecInner (ladderVec n idx.1 idx.2.1)
        (((spinProj n a)ᴴ - spinProj n a).mulVec (ladderVec n c r.1)) = 0 := by
    intro idx
    rw [Matrix.sub_mulVec]
    have hsub : vecInner (ladderVec n idx.1 idx.2.1)
        ((spinProj n a)ᴴ.mulVec (ladderVec n c r.1) - (spinProj n a).mulVec (ladderVec n c r.1)) =
      vecInner (ladderVec n idx.1 idx.2.1) ((spinProj n a)ᴴ.mulVec (ladderVec n c r.1)) -
      vecInner (ladderVec n idx.1 idx.2.1) ((spinProj n a).mulVec (ladderVec n c r.1)) := by
      unfold vecInner; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hinner idx, sub_self]
  let w := ((spinProj n a)ᴴ - spinProj n a).mulVec (ladderVec n c r.1)
  have hw_rep : w = ∑ idx : LadderIdx n, (ladderBasis n).repr w idx • ladderVec n idx.1 idx.2.1 := by
    simpa [ladderBasis_apply] using ((ladderBasis n).sum_repr w).symm
  have hww : vecInner w w = 0 := by
    conv_lhs => arg 1; rw [hw_rep]
    unfold vecInner
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun idx _ => ?_)
    have ho := hdiff0 idx
    unfold vecInner at ho
    calc ∑ x, star ((ladderBasis n).repr w idx) * star (ladderVec n idx.1 idx.2.1 x) * w x
        = star ((ladderBasis n).repr w idx) * ∑ x, star (ladderVec n idx.1 idx.2.1 x) * w x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [ho, mul_zero]
  have hv0 : w = 0 := vecInner_self_eq_zero hww
  dsimp only [w] at hv0
  rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
  exact hv0

lemma casimirS2_mul_spinProj (n : ℕ) (a : Fin (n + 1)) :
    casimirS2 n * spinProj n a = ((a.1 * (a.1 + 1) : ℕ) : ℂ) • spinProj n a := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, spinProj_mulVec_ladderVec]
  by_cases hca : c = a
  · subst hca; simp [casimirS2_mulVec_ladderVec]
  · simp [hca]

lemma spinProj_mul_casimirS2 (n : ℕ) (a : Fin (n + 1)) :
    spinProj n a * casimirS2 n = ((a.1 * (a.1 + 1) : ℕ) : ℂ) • spinProj n a := by
  have h := congrArg Matrix.conjTranspose (casimirS2_mul_spinProj n a)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, casimirS2_conjTranspose,
    spinProj_conjTranspose] at h
  simpa using h

lemma swapMat_mul_spinProj (n : ℕ) (a : Fin (n + 1)) :
    swapMat (Fin (n + 1)) * spinProj n a =
      (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) • spinProj n a := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, spinProj_mulVec_ladderVec]
  by_cases hca : c = a
  · subst hca; simp [swapMat_mulVec_ladderVec]
  · simp [hca]

lemma spinProj_mul_swapMat (n : ℕ) (a : Fin (n + 1)) :
    spinProj n a * swapMat (Fin (n + 1)) =
      (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) • spinProj n a := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, swapMat_mulVec_ladderVec,
    Matrix.mulVec_smul, spinProj_mulVec_ladderVec]
  by_cases hca : c = a
  · subst hca; simp
  · simp [hca]

lemma casimirS2_pow_eq_sum_spinProj (n k : ℕ) :
    (casimirS2 n) ^ k = ∑ a : Fin (n + 1), (((a.1 * (a.1 + 1) : ℕ) : ℂ) ^ k) • spinProj n a := by
  induction k with
  | zero => simp [sum_spinProj]
  | succ k ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_smul_comm, casimirS2_mul_spinProj, smul_smul, pow_succ']
    rw [mul_comm]

def pauliMulOp : Pauli → Pauli → Pauli
  | Pauli.I, q => q
  | p, Pauli.I => p
  | Pauli.X, Pauli.X => Pauli.I
  | Pauli.Y, Pauli.Y => Pauli.I
  | Pauli.Z, Pauli.Z => Pauli.I
  | Pauli.X, Pauli.Y => Pauli.Z
  | Pauli.Y, Pauli.X => Pauli.Z
  | Pauli.Y, Pauli.Z => Pauli.X
  | Pauli.Z, Pauli.Y => Pauli.X
  | Pauli.Z, Pauli.X => Pauli.Y
  | Pauli.X, Pauli.Z => Pauli.Y

def pauliMulPhase : Pauli → Pauli → ℂ
  | Pauli.I, _ => 1
  | _, Pauli.I => 1
  | Pauli.X, Pauli.X => 1
  | Pauli.Y, Pauli.Y => 1
  | Pauli.Z, Pauli.Z => 1
  | Pauli.X, Pauli.Y => Complex.I
  | Pauli.Y, Pauli.X => -Complex.I
  | Pauli.Y, Pauli.Z => Complex.I
  | Pauli.Z, Pauli.Y => -Complex.I
  | Pauli.Z, Pauli.X => Complex.I
  | Pauli.X, Pauli.Z => -Complex.I

lemma pauliMul_spec (p q : Pauli) (b : Bool) :
    pauliFlip p (pauliFlip q b) = pauliFlip (pauliMulOp p q) b ∧
    pauliPhase p (pauliFlip q b) * pauliPhase q b = pauliMulPhase p q * pauliPhase (pauliMulOp p q) b := by
  cases p <;> cases q <;> cases b <;>
    simp [pauliFlip, pauliPhase, pauliMulOp, pauliMulPhase] <;> ring

lemma applyPauli_comp {n : ℕ} (P Q : Fin n → Pauli) (c : (Fin n → Bool) → ℂ) :
    applyPauli P (applyPauli Q c) =
      fun x => (∏ i : Fin n, pauliMulPhase (P i) (Q i)) * applyPauli (fun i => pauliMulOp (P i) (Q i)) c x := by
  funext y
  unfold applyPauli applyPauliFlip applyPauliPhase
  have hflip : (fun i => pauliFlip (Q i) (pauliFlip (P i) (y i))) =
      fun i => pauliFlip (pauliMulOp (P i) (Q i)) (y i) := by
    funext i
    have h1 := (pauliMul_spec (P i) (Q i) (pauliFlip (pauliMulOp (P i) (Q i)) (y i))).1
    have h2 : pauliFlip (P i) (pauliFlip (Q i) (pauliFlip (pauliMulOp (P i) (Q i)) (y i))) = y i := by
      rw [h1, pauliFlip_involutive]
    calc pauliFlip (Q i) (pauliFlip (P i) (y i))
        = pauliFlip (Q i) (pauliFlip (P i) (pauliFlip (P i) (pauliFlip (Q i) (pauliFlip (pauliMulOp (P i) (Q i)) (y i))))) := by
            rw [h2]
      _ = pauliFlip (pauliMulOp (P i) (Q i)) (y i) := by
            rw [pauliFlip_involutive, pauliFlip_involutive]
  have hprod :
      (∏ i : Fin n, pauliPhase (P i) (pauliFlip (P i) (y i))) *
        (∏ i : Fin n, pauliPhase (Q i) (pauliFlip (Q i) (pauliFlip (P i) (y i)))) =
      (∏ i : Fin n, pauliMulPhase (P i) (Q i)) *
        ∏ i : Fin n, pauliPhase (pauliMulOp (P i) (Q i)) (pauliFlip (pauliMulOp (P i) (Q i)) (y i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    let x := pauliFlip (pauliMulOp (P i) (Q i)) (y i)
    have hspec := pauliMul_spec (P i) (Q i) x
    have hqx : pauliFlip (Q i) (pauliFlip (P i) (y i)) = x := congrFun hflip i
    have hpx : pauliFlip (P i) (y i) = pauliFlip (Q i) x := by
      rw [← hqx, pauliFlip_involutive]
    rw [hpx, pauliFlip_involutive]
    exact hspec.2
  rw [← mul_assoc]
  change ((∏ i : Fin n, pauliPhase (P i) (pauliFlip (P i) (y i))) *
      (∏ i : Fin n, pauliPhase (Q i) (pauliFlip (Q i) (pauliFlip (P i) (y i))))) *
      c (fun i => pauliFlip (Q i) (pauliFlip (P i) (y i))) = _
  rw [hprod, hflip, mul_assoc]

lemma pauliWeight_mul_le {n : ℕ} (P Q : Fin n → Pauli) :
    pauliWeight (fun i => pauliMulOp (P i) (Q i)) ≤ pauliWeight P + pauliWeight Q := by
  unfold pauliWeight
  calc (Finset.univ.filter (fun i : Fin n => pauliMulOp (P i) (Q i) ≠ Pauli.I)).card
      ≤ ((Finset.univ.filter (fun i : Fin n => P i ≠ Pauli.I)) ∪
          (Finset.univ.filter (fun i : Fin n => Q i ≠ Pauli.I))).card := by
        refine Finset.card_le_card (fun i hi => ?_)
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi ⊢
        by_contra h
        have hP : P i = Pauli.I := by by_contra hp; exact h (Or.inl hp)
        have hQ : Q i = Pauli.I := by by_contra hq; exact h (Or.inr hq)
        rw [hP, hQ] at hi
        exact hi rfl
    _ ≤ _ := Finset.card_union_le _ _

def HasPauliWeightLe {n : ℕ} (w : ℕ) (T : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)) : Prop :=
  ∃ (l : List (ℂ × (Fin n → Pauli))),
    (∀ p ∈ l, pauliWeight p.2 ≤ w) ∧
    ∀ c x, T c x = (l.map (fun p => p.1 * applyPauli p.2 c x)).sum

lemma hasPauliWeightLe_single {n : ℕ} (p : Pauli) :
    HasPauliWeightLe 1 (collectiveSpin (n := n) p) := by
  refine ⟨(List.finRange n).map (fun i => (((1 : ℂ) / 2), singlePauli i p)), ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
    calc pauliWeight (singlePauli i p)
        ≤ ({i} : Finset (Fin n)).card := by
          refine Finset.card_le_card (fun j hj => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, singlePauli] at hj
          by_cases hji : j = i
          · simp [hji]
          · simp [hji] at hj
      _ = 1 := Finset.card_singleton i
  · intro c x
    unfold collectiveSpin
    rw [List.map_map]
    change ((1 : ℂ) / 2) * ∑ i : Fin n, applyPauli (singlePauli i p) c x =
      ((List.finRange n).map (fun i => ((1 : ℂ) / 2) * applyPauli (singlePauli i p) c x)).sum
    have hsum : ((List.finRange n).map (fun i => ((1 : ℂ) / 2) * applyPauli (singlePauli i p) c x)).sum =
        ∑ i : Fin n, ((1 : ℂ) / 2) * applyPauli (singlePauli i p) c x := by
      change ((List.finRange n : Multiset (Fin n)).map _).sum = _; rfl
    rw [hsum, ← Finset.mul_sum]

lemma hasPauliWeightLe_id {n : ℕ} :
    HasPauliWeightLe 0 (id : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)) := by
  refine ⟨[(1, fun _ => Pauli.I)], ?_, ?_⟩
  · intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp [pauliWeight]
  · intro c x
    have hfl : applyPauliFlip (fun _ : Fin n => Pauli.I) x = x := by funext i; rfl
    simp [applyPauli, applyPauliPhase, pauliPhase, hfl]

lemma hasPauliWeightLe_comp {n w₁ w₂ : ℕ}
    {T₁ T₂ : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)}
    (h₁ : HasPauliWeightLe w₁ T₁) (h₂ : HasPauliWeightLe w₂ T₂) :
    HasPauliWeightLe (w₁ + w₂) (T₁ ∘ T₂) := by
  rcases h₁ with ⟨l₁, hl₁, hT₁⟩
  rcases h₂ with ⟨l₂, hl₂, hT₂⟩
  refine ⟨l₁.flatMap (fun p₁ => l₂.map (fun p₂ =>
      (p₁.1 * p₂.1 * (∏ i : Fin n, pauliMulPhase (p₁.2 i) (p₂.2 i)),
        fun i => pauliMulOp (p₁.2 i) (p₂.2 i)))), ?_, ?_⟩
  · intro q hq
    rcases List.mem_flatMap.mp hq with ⟨p₁, hp₁, hq₂⟩
    rcases List.mem_map.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    exact le_trans (pauliWeight_mul_le p₁.2 p₂.2) (Nat.add_le_add (hl₁ p₁ hp₁) (hl₂ p₂ hp₂))
  · intro c x
    simp only [Function.comp_apply, hT₁]
    have hmap_flat : ∀ (xs : List (ℂ × (Fin n → Pauli))),
        (xs.map (fun p₁ => p₁.1 * applyPauli p₁.2 (T₂ c) x)).sum =
        ((xs.flatMap (fun p₁ => l₂.map (fun p₂ =>
            (p₁.1 * p₂.1 * (∏ i : Fin n, pauliMulPhase (p₁.2 i) (p₂.2 i)),
              fun i => pauliMulOp (p₁.2 i) (p₂.2 i))))).map (fun p => p.1 * applyPauli p.2 c x)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons p₁ xs ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
        congr 1
        have hlin : ∀ (ys : List (ℂ × (Fin n → Pauli))) (y : Fin n → Bool),
            applyPauli p₁.2 (fun z => (ys.map (fun p₂ => p₂.1 * applyPauli p₂.2 c z)).sum) y =
            (ys.map (fun p₂ => p₂.1 * applyPauli p₁.2 (applyPauli p₂.2 c) y)).sum := by
          intro ys y
          induction ys with
          | nil => simp [applyPauli]
          | cons p₂ ys ihy =>
            simp only [List.map_cons, List.sum_cons, applyPauli] at ihy ⊢
            rw [mul_add, ihy]; ring
        have hT₂_fun : T₂ c = fun z => (l₂.map (fun p₂ => p₂.1 * applyPauli p₂.2 c z)).sum :=
          funext (hT₂ c)
        rw [hT₂_fun, hlin l₂ x, List.map_map]
        have hmul_sum : ∀ (ys : List (ℂ × (Fin n → Pauli))),
            p₁.1 * (ys.map (fun p₂ => p₂.1 * applyPauli p₁.2 (applyPauli p₂.2 c) x)).sum =
            (ys.map (fun p₂ => (p₁.1 * p₂.1 * (∏ i : Fin n, pauliMulPhase (p₁.2 i) (p₂.2 i))) *
              applyPauli (fun i => pauliMulOp (p₁.2 i) (p₂.2 i)) c x)).sum := by
          intro ys
          induction ys with
          | nil => simp
          | cons p₂ ys ihy =>
            simp only [List.map_cons, List.sum_cons, mul_add, ihy]
            congr 1
            rw [applyPauli_comp]; ring
        exact hmul_sum l₂
    exact hmap_flat l₁

lemma kl_of_hasPauliWeightLe {n t w : ℕ} (code : IsAdmissiblePICode n t)
    (hw : w ≤ 2 * t) {T : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)}
    (hT : HasPauliWeightLe w T) :
    ∃ lam : ℂ, ∀ a b : Fin 2, innerProd (code.c a) (T (code.c b)) = if a = b then lam else 0 := by
  rcases hT with ⟨l, hl, hTeq⟩
  have hstep : ∀ (ys : List (ℂ × (Fin n → Pauli))),
      (∀ p ∈ ys, pauliWeight p.2 ≤ 2 * t) →
      ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd (code.c a) (fun x => (ys.map (fun p => p.1 * applyPauli p.2 (code.c b) x)).sum) =
          if a = b then lam else 0 := by
    intro ys hys
    induction ys with
    | nil => refine ⟨0, fun a b => by simp [innerProd]⟩
    | cons p ys ih =>
      obtain ⟨lam₁, hlam₁⟩ := code.kl p.2 (hys p List.mem_cons_self)
      obtain ⟨lam₂, hlam₂⟩ := ih (fun q hq => hys q (List.mem_cons_of_mem _ hq))
      refine ⟨p.1 * lam₁ + lam₂, fun a b => ?_⟩
      have hsplit :
          innerProd (code.c a) (fun x => p.1 * applyPauli p.2 (code.c b) x +
              (ys.map (fun q => q.1 * applyPauli q.2 (code.c b) x)).sum) =
          p.1 * innerProd (code.c a) (applyPauli p.2 (code.c b)) +
            innerProd (code.c a) (fun x => (ys.map (fun q => q.1 * applyPauli q.2 (code.c b) x)).sum) := by
        unfold innerProd
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun _ _ => by ring)
      simp only [List.map_cons, List.sum_cons]
      rw [hsplit, hlam₁ a b, hlam₂ a b]
      by_cases hab : a = b <;> simp [hab]
  obtain ⟨lam, hlam⟩ := hstep l (fun p hp => le_trans (hl p hp) hw)
  refine ⟨lam, fun a b => ?_⟩
  have hfun : T (code.c b) = fun x => (l.map (fun p => p.1 * applyPauli p.2 (code.c b) x)).sum :=
    funext (hTeq (code.c b))
  rw [hfun, hlam a b]

private lemma trace_rank1_mul_rank1 {ι : Type*} [Fintype ι] (u w : ι → ℂ) (M : Matrix ι ι ℂ) :
    let Ru : Matrix ι ι ℂ := Matrix.of fun i j => u i * star (u j)
    let Rw : Matrix ι ι ℂ := Matrix.of fun i j => w i * star (w j)
    Matrix.trace (Ru * M * Rw * M) = vecInner u (M.mulVec w) * vecInner w (M.mulVec u) := by
  intro Ru Rw
  have hRuM : ∀ i k, (Ru * M) i k = u i * ∑ l, star (u l) * M l k := by
    intro i k
    simp only [Matrix.mul_apply, Ru, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => by ring)
  have hRwM : ∀ k i, (Rw * M) k i = w k * ∑ j, star (w j) * M j i := by
    intro k i
    simp only [Matrix.mul_apply, Rw, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have htr : Matrix.trace (Ru * M * Rw * M) = Matrix.trace ((Ru * M) * (Rw * M)) := by
    simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hRuM, hRwM]
  unfold vecInner Matrix.mulVec dotProduct
  calc ∑ i, ∑ k, (u i * ∑ l, star (u l) * M l k) * (w k * ∑ j, star (w j) * M j i)
      = (∑ k, w k * ∑ l, star (u l) * M l k) * (∑ i, u i * ∑ j, star (w j) * M j i) := by
          rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ l, star (u l) * ∑ k, M l k * w k) * (∑ j, star (w j) * ∑ i, M j i * u i) := by
          congr 1
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by ring))
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem trace_swap_mul_casimirS2_pow {n t : ℕ} (code : IsAdmissiblePICode n t)
    (v : Fin 2 → Fin (n + 1) → ℂ) (hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a)
    (k : ℕ) (hk : k ≤ 2 * t) :
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
    Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * (casimirS2 n) ^ k)) =
      ((1 : ℂ) / 2) * Matrix.trace (kron P P * (casimirS2 n) ^ k) := by
  intro P
  have hH_pow : ∀ r : ℕ, r ≤ 2 * t →
      Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * (heisH n) ^ r)) =
        ((1 : ℂ) / 2) * Matrix.trace (kron P P * (heisH n) ^ r) := by
    intro r hr
    let Jop : Fin 3 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun idx => if idx = 0 then dickeJx n else if idx = 1 then dickeJy n else dickeJz n
    let Pop : Fin 3 → Pauli :=
      fun idx => if idx = 0 then Pauli.X else if idx = 1 then Pauli.Y else Pauli.Z
    have hJ_inter : ∀ (idx : Fin 3) (u : Fin (n + 1) → ℂ),
        collectiveSpin (Pop idx) (dickeEmbed u) = dickeEmbed ((Jop idx).mulVec u) := by
      intro idx u
      fin_cases idx
      · simpa [Jop, Pop] using collectiveSpin_X_dickeEmbed u
      · simpa [Jop, Pop] using collectiveSpin_Y_dickeEmbed u
      · simpa [Jop, Pop] using collectiveSpin_Z_dickeEmbed u
    have hexp : ∀ m : ℕ,
        ∃ (ls : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)),
          (heisH n) ^ m = (ls.map (fun M => kron M M)).sum ∧
          ∀ M ∈ ls, ∃ T, HasPauliWeightLe m T ∧ ∀ u, T (dickeEmbed u) = dickeEmbed (M.mulVec u) := by
      intro m
      induction m with
      | zero =>
        refine ⟨[1], by simp [kron_one], ?_⟩
        intro M hM; simp only [List.mem_singleton] at hM; subst hM
        exact ⟨id, hasPauliWeightLe_id, fun u => by simp⟩
      | succ m ih =>
        rcases ih with ⟨ls, hls, hT⟩
        refine ⟨(List.finRange 3).flatMap (fun idx => ls.map (fun M => Jop idx * M)), ?_, ?_⟩
        · rw [pow_succ', hls]
          have hH_eq : heisH n = ((List.finRange 3).map (fun idx => kron (Jop idx) (Jop idx))).sum := by
            unfold heisH Jop
            simp [List.finRange, Fin.mk_zero, Fin.mk_one]
            abel
          rw [hH_eq]
          have hmul_sum : ∀ (xs : List (Fin 3)),
              (xs.map (fun idx => kron (Jop idx) (Jop idx))).sum * (ls.map (fun M => kron M M)).sum =
              ((xs.flatMap (fun idx => ls.map (fun M => Jop idx * M))).map (fun N => kron N N)).sum := by
            intro xs
            induction xs with
            | nil => simp
            | cons idx xs ihx =>
              simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.map_append,
                List.sum_append, ihx]
              congr 1
              have hls_mul : ∀ (ys : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)),
                  kron (Jop idx) (Jop idx) * (ys.map (fun M => kron M M)).sum =
                  ((ys.map (fun M => Jop idx * M)).map (fun N => kron N N)).sum := by
                intro ys
                induction ys with
                | nil => simp
                | cons M ys ihy =>
                  simp only [List.map_cons, List.sum_cons, mul_add, ihy, kron_mul]
              exact hls_mul ls
          exact hmul_sum (List.finRange 3)
        · intro N hN
          rcases List.mem_flatMap.mp hN with ⟨idx, _, hN'⟩
          rcases List.mem_map.mp hN' with ⟨M, hM, rfl⟩
          obtain ⟨T, hTw, hTint⟩ := hT M hM
          refine ⟨collectiveSpin (Pop idx) ∘ T, ?_, ?_⟩
          · rw [Nat.add_comm]
            exact hasPauliWeightLe_comp (hasPauliWeightLe_single (Pop idx)) hTw
          · intro u
            simp only [Function.comp_apply, hTint, hJ_inter, Matrix.mulVec_mulVec]
    obtain ⟨ls, hls, hT⟩ := hexp r
    have hsingle : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        (∃ lam : ℂ, ∀ a b : Fin 2, vecInner (v a) (M.mulVec (v b)) = if a = b then lam else 0) →
        Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * kron M M)) =
          ((1 : ℂ) / 2) * Matrix.trace (kron P P * kron M M) := by
      rintro M ⟨lam, hlam⟩
      let R0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => v 0 i * star (v 0 j)
      let R1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => v 1 i * star (v 1 j)
      have hP_eq : P = R0 + R1 := by ext i j; rfl
      have hPM : Matrix.trace (P * M) = vecInner (v 0) (M.mulVec (v 0)) + vecInner (v 1) (M.mulVec (v 1)) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.of_apply, vecInner,
          Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      have hPMPM : Matrix.trace (P * M * P * M) =
          vecInner (v 0) (M.mulVec (v 0)) * vecInner (v 0) (M.mulVec (v 0)) +
          vecInner (v 0) (M.mulVec (v 1)) * vecInner (v 1) (M.mulVec (v 0)) +
          vecInner (v 1) (M.mulVec (v 0)) * vecInner (v 0) (M.mulVec (v 1)) +
          vecInner (v 1) (M.mulVec (v 1)) * vecInner (v 1) (M.mulVec (v 1)) := by
        rw [hP_eq]
        simp only [add_mul, mul_add, Matrix.trace_add]
        dsimp only [R0, R1]
        simp only [trace_rank1_mul_rank1]
        ring
      have hLHS : Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * kron M M)) =
          Matrix.trace (P * M * P * M) := by
        calc Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * kron M M))
            = Matrix.trace ((kron M M * kron P P) * swapMat (Fin (n + 1))) := by
                rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = Matrix.trace (swapMat (Fin (n + 1)) * kron (M * P) (M * P)) := by
                rw [kron_mul, Matrix.trace_mul_comm]
          _ = Matrix.trace ((M * P) * (M * P)) := trace_swapMat_mul_kron (M * P) (M * P)
          _ = Matrix.trace (M * (P * M * P)) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (P * M * P * M) := Matrix.trace_mul_comm M (P * M * P)
      have hRHS : Matrix.trace (kron P P * kron M M) = (Matrix.trace (P * M)) * (Matrix.trace (P * M)) := by
        rw [kron_mul, kron_trace]
      rw [hLHS, hRHS, hPMPM, hPM, hlam 0 0, hlam 0 1, hlam 1 0, hlam 1 1]
      simp only [↓reduceIte, Fin.reduceEq]
      ring
    rw [hls]
    have hsum_step : ∀ (ys : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)),
        (∀ M ∈ ys, ∃ lam : ℂ, ∀ a b : Fin 2, vecInner (v a) (M.mulVec (v b)) = if a = b then lam else 0) →
        Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * (ys.map (fun M => kron M M)).sum)) =
          ((1 : ℂ) / 2) * Matrix.trace (kron P P * (ys.map (fun M => kron M M)).sum) := by
      intro ys hys
      induction ys with
      | nil => simp
      | cons M ys ihy =>
        simp only [List.map_cons, List.sum_cons, mul_add, Matrix.trace_add]
        rw [hsingle M (hys M List.mem_cons_self),
          ihy (fun N hN => hys N (List.mem_cons_of_mem _ hN))]
    refine hsum_step ls (fun M hM => ?_)
    obtain ⟨T, hTw, hTint⟩ := hT M hM
    obtain ⟨lam, hlam⟩ := kl_of_hasPauliWeightLe code hr hTw
    refine ⟨lam, fun a b => ?_⟩
    unfold vecInner
    rw [← dickeEmbed_innerProd, ← hTint, hv a, hv b, hlam a b]
  have hcomm : Commute ((((n * (n + 2) : ℕ) : ℂ) / 2) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ))
      ((2 : ℂ) • heisH n) := by
    simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      mul_comm]
  rw [casimirS2_eq_heisH, hcomm.add_pow]
  have hterm : ∀ x ∈ Finset.range (k + 1),
      Matrix.trace (kron P P * (swapMat (Fin (n + 1)) *
        (((((n * (n + 2) : ℕ) : ℂ) / 2) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)) ^ x *
          ((2 : ℂ) • heisH n) ^ (k - x) * ((k.choose x : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)))) =
      ((1 : ℂ) / 2) * Matrix.trace (kron P P *
        (((((n * (n + 2) : ℕ) : ℂ) / 2) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)) ^ x *
          ((2 : ℂ) • heisH n) ^ (k - x) * ((k.choose x : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ))) := by
    intro x hx
    have hkx : k - x ≤ 2 * t := by omega
    have hnat : ∀ (A : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) (m : ℕ),
        A * (m : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) = (m : ℂ) • A := by
      intro A m
      have hm : (m : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) = (m : ℂ) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) := by
        ext p q
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        change (Matrix.diagonal (fun _ => (m : ℂ))) p q = _
        simp [Matrix.diagonal]
      rw [hm, mul_smul_comm, mul_one]
    simp only [smul_pow, one_pow, mul_smul_comm, smul_mul_assoc, one_mul, hnat,
      Matrix.trace_smul, smul_eq_mul]
    rw [hH_pow (k - x) hkx]
    ring
  simp only [Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl hterm

end PIQEC.Lower

-- === TwoCopyAdjoint.lean ===

namespace PIQEC.Lower

open Matrix

private lemma comm_Kx_Ky (n : ℕ) : Kx n * Ky n - Ky n * Kx n = Complex.I • Kz n := by
  unfold Kx Ky Kz
  rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJx_dickeJy, kron_smul_right]

private lemma comm_Ky_Kz (n : ℕ) : Ky n * Kz n - Kz n * Ky n = Complex.I • Kx n := by
  unfold Kx Ky Kz
  rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJy_dickeJz, kron_smul_right]

private lemma comm_Kz_Kx (n : ℕ) : Kz n * Kx n - Kx n * Kz n = Complex.I • Ky n := by
  unfold Kx Ky Kz
  rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJz_dickeJx, kron_smul_right]

private lemma comm_Sx_Ky (n : ℕ) : Sx n * Ky n - Ky n * Sx n = Complex.I • Kz n := by
  unfold Sx J1x Ky
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJx n) (dickeJy n)]
  have h := comm_Kx_Ky n; unfold Kx Ky at h
  calc kron 1 (dickeJy n) * kron (dickeJx n) 1 + kron 1 (dickeJx n) * kron 1 (dickeJy n) -
        (kron 1 (dickeJy n) * kron (dickeJx n) 1 + kron 1 (dickeJy n) * kron 1 (dickeJx n))
      = kron 1 (dickeJx n) * kron 1 (dickeJy n) - kron 1 (dickeJy n) * kron 1 (dickeJx n) := by abel
    _ = Complex.I • Kz n := h

private lemma comm_Sy_Kx (n : ℕ) : Sy n * Kx n - Kx n * Sy n = -Complex.I • Kz n := by
  unfold Sy J1y Kx
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJy n) (dickeJx n)]
  have h := comm_Kx_Ky n; unfold Kx Ky at h
  calc kron 1 (dickeJx n) * kron (dickeJy n) 1 + kron 1 (dickeJy n) * kron 1 (dickeJx n) -
        (kron 1 (dickeJx n) * kron (dickeJy n) 1 + kron 1 (dickeJx n) * kron 1 (dickeJy n))
      = -(kron 1 (dickeJx n) * kron 1 (dickeJy n) - kron 1 (dickeJy n) * kron 1 (dickeJx n)) := by abel
    _ = -Complex.I • Kz n := by rw [h, neg_smul]

private lemma comm_Sy_Kz (n : ℕ) : Sy n * Kz n - Kz n * Sy n = Complex.I • Kx n := by
  unfold Sy J1y Kz
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJy n) (dickeJz n)]
  have h := comm_Ky_Kz n; unfold Ky Kz at h
  calc kron 1 (dickeJz n) * kron (dickeJy n) 1 + kron 1 (dickeJy n) * kron 1 (dickeJz n) -
        (kron 1 (dickeJz n) * kron (dickeJy n) 1 + kron 1 (dickeJz n) * kron 1 (dickeJy n))
      = kron 1 (dickeJy n) * kron 1 (dickeJz n) - kron 1 (dickeJz n) * kron 1 (dickeJy n) := by abel
    _ = Complex.I • Kx n := h

private lemma comm_Sz_Ky (n : ℕ) : Sz n * Ky n - Ky n * Sz n = -Complex.I • Kx n := by
  unfold Sz J1z Ky
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJz n) (dickeJy n)]
  have h := comm_Ky_Kz n; unfold Ky Kz at h
  calc kron 1 (dickeJy n) * kron (dickeJz n) 1 + kron 1 (dickeJz n) * kron 1 (dickeJy n) -
        (kron 1 (dickeJy n) * kron (dickeJz n) 1 + kron 1 (dickeJy n) * kron 1 (dickeJz n))
      = -(kron 1 (dickeJy n) * kron 1 (dickeJz n) - kron 1 (dickeJz n) * kron 1 (dickeJy n)) := by abel
    _ = -Complex.I • Kx n := by rw [h, neg_smul]

private lemma comm_Sz_Kx (n : ℕ) : Sz n * Kx n - Kx n * Sz n = Complex.I • Ky n := by
  unfold Sz J1z Kx
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJz n) (dickeJx n)]
  have h := comm_Kz_Kx n; unfold Kz Kx at h
  calc kron 1 (dickeJx n) * kron (dickeJz n) 1 + kron 1 (dickeJz n) * kron 1 (dickeJx n) -
        (kron 1 (dickeJx n) * kron (dickeJz n) 1 + kron 1 (dickeJx n) * kron 1 (dickeJz n))
      = kron 1 (dickeJz n) * kron 1 (dickeJx n) - kron 1 (dickeJx n) * kron 1 (dickeJz n) := by abel
    _ = Complex.I • Ky n := h

private lemma comm_Sx_Kz (n : ℕ) : Sx n * Kz n - Kz n * Sx n = -Complex.I • Ky n := by
  unfold Sx J1x Kz
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJx n) (dickeJz n)]
  have h := comm_Kz_Kx n; unfold Kz Kx at h
  calc kron 1 (dickeJz n) * kron (dickeJx n) 1 + kron 1 (dickeJx n) * kron 1 (dickeJz n) -
        (kron 1 (dickeJz n) * kron (dickeJx n) 1 + kron 1 (dickeJz n) * kron 1 (dickeJx n))
      = -(kron 1 (dickeJz n) * kron 1 (dickeJx n) - kron 1 (dickeJx n) * kron 1 (dickeJz n)) := by abel
    _ = -Complex.I • Ky n := by rw [h, neg_smul]

private lemma comm_Sx_Kx (n : ℕ) : Sx n * Kx n = Kx n * Sx n := by
  unfold Sx J1x Kx; rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K]

private lemma comm_Sy_Ky (n : ℕ) : Sy n * Ky n = Ky n * Sy n := by
  unfold Sy J1y Ky; rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K]

private lemma comm_Sz_Kz (n : ℕ) : Sz n * Kz n = Kz n * Sz n := by
  unfold Sz J1z Kz; rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K]

private lemma comm_Sx_Sy (n : ℕ) : Sx n * Sy n - Sy n * Sx n = Complex.I • Sz n := by
  unfold Sx Sy Sz J1x J1y J1z Kx Ky Kz
  have h1 : kron (dickeJx n) 1 * kron (dickeJy n) 1 - kron (dickeJy n) 1 * kron (dickeJx n) 1 =
      Complex.I • kron (dickeJz n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJx_dickeJy, kron_smul_left]
  have h2 := comm_Kx_Ky n; unfold Kx Ky Kz at h2
  have hc1 := comm_J1_K (dickeJx n) (dickeJy n)
  have hc2 := comm_J1_K (dickeJy n) (dickeJx n)
  calc (kron (dickeJx n) 1 + kron 1 (dickeJx n)) * (kron (dickeJy n) 1 + kron 1 (dickeJy n)) -
        (kron (dickeJy n) 1 + kron 1 (dickeJy n)) * (kron (dickeJx n) 1 + kron 1 (dickeJx n))
      = (kron (dickeJx n) 1 * kron (dickeJy n) 1 - kron (dickeJy n) 1 * kron (dickeJx n) 1) +
        (kron 1 (dickeJx n) * kron 1 (dickeJy n) - kron 1 (dickeJy n) * kron 1 (dickeJx n)) +
        (kron (dickeJx n) 1 * kron 1 (dickeJy n) - kron 1 (dickeJy n) * kron (dickeJx n) 1) +
        (kron 1 (dickeJx n) * kron (dickeJy n) 1 - kron (dickeJy n) 1 * kron 1 (dickeJx n)) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = Complex.I • (kron (dickeJz n) 1 + kron 1 (dickeJz n)) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero, smul_add]

private lemma comm_Sy_Sz (n : ℕ) : Sy n * Sz n - Sz n * Sy n = Complex.I • Sx n := by
  unfold Sx Sy Sz J1x J1y J1z Kx Ky Kz
  have h1 : kron (dickeJy n) 1 * kron (dickeJz n) 1 - kron (dickeJz n) 1 * kron (dickeJy n) 1 =
      Complex.I • kron (dickeJx n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJy_dickeJz, kron_smul_left]
  have h2 := comm_Ky_Kz n; unfold Ky Kz Kx at h2
  have hc1 := comm_J1_K (dickeJy n) (dickeJz n)
  have hc2 := comm_J1_K (dickeJz n) (dickeJy n)
  calc (kron (dickeJy n) 1 + kron 1 (dickeJy n)) * (kron (dickeJz n) 1 + kron 1 (dickeJz n)) -
        (kron (dickeJz n) 1 + kron 1 (dickeJz n)) * (kron (dickeJy n) 1 + kron 1 (dickeJy n))
      = (kron (dickeJy n) 1 * kron (dickeJz n) 1 - kron (dickeJz n) 1 * kron (dickeJy n) 1) +
        (kron 1 (dickeJy n) * kron 1 (dickeJz n) - kron 1 (dickeJz n) * kron 1 (dickeJy n)) +
        (kron (dickeJy n) 1 * kron 1 (dickeJz n) - kron 1 (dickeJz n) * kron (dickeJy n) 1) +
        (kron 1 (dickeJy n) * kron (dickeJz n) 1 - kron (dickeJz n) 1 * kron 1 (dickeJy n)) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = Complex.I • (kron (dickeJx n) 1 + kron 1 (dickeJx n)) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero, smul_add]

private lemma comm_Sz_Sx (n : ℕ) : Sz n * Sx n - Sx n * Sz n = Complex.I • Sy n := by
  unfold Sx Sy Sz J1x J1y J1z Kx Ky Kz
  have h1 : kron (dickeJz n) 1 * kron (dickeJx n) 1 - kron (dickeJx n) 1 * kron (dickeJz n) 1 =
      Complex.I • kron (dickeJy n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJz_dickeJx, kron_smul_left]
  have h2 := comm_Kz_Kx n; unfold Kz Kx Ky at h2
  have hc1 := comm_J1_K (dickeJz n) (dickeJx n)
  have hc2 := comm_J1_K (dickeJx n) (dickeJz n)
  calc (kron (dickeJz n) 1 + kron 1 (dickeJz n)) * (kron (dickeJx n) 1 + kron 1 (dickeJx n)) -
        (kron (dickeJx n) 1 + kron 1 (dickeJx n)) * (kron (dickeJz n) 1 + kron 1 (dickeJz n))
      = (kron (dickeJz n) 1 * kron (dickeJx n) 1 - kron (dickeJx n) 1 * kron (dickeJz n) 1) +
        (kron 1 (dickeJz n) * kron 1 (dickeJx n) - kron 1 (dickeJx n) * kron 1 (dickeJz n)) +
        (kron (dickeJz n) 1 * kron 1 (dickeJx n) - kron 1 (dickeJx n) * kron (dickeJz n) 1) +
        (kron 1 (dickeJz n) * kron (dickeJx n) 1 - kron (dickeJx n) 1 * kron 1 (dickeJz n)) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = Complex.I • (kron (dickeJy n) 1 + kron 1 (dickeJy n)) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero, smul_add]

private lemma sum_K_sq (n : ℕ) :
    Kx n * Kx n + Ky n * Ky n + Kz n * Kz n = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
  unfold Kx Ky Kz
  rw [kron_mul, kron_mul, kron_mul, mul_one, ← kron_add_right, ← kron_add_right,
    dickeJ_casimir, kron_smul_right, kron_one]

private lemma S_dot_K (n : ℕ) :
    Sx n * Kx n + Sy n * Ky n + Sz n * Kz n = ((1 : ℂ) / 2) • casimirS2 n := by
  rw [casimirS2_eq_heisH]
  have hK := sum_K_sq n
  unfold Kx Ky Kz at hK
  unfold Sx Sy Sz J1x J1y J1z Kx Ky Kz heisH
  simp only [Matrix.add_mul, kron_mul, mul_one, one_mul]
  calc kron (dickeJx n) (dickeJx n) + kron 1 (dickeJx n * dickeJx n) +
        (kron (dickeJy n) (dickeJy n) + kron 1 (dickeJy n * dickeJy n)) +
        (kron (dickeJz n) (dickeJz n) + kron 1 (dickeJz n * dickeJz n))
      = (kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) + kron (dickeJz n) (dickeJz n)) +
        (kron 1 (dickeJx n) * kron 1 (dickeJx n) + kron 1 (dickeJy n) * kron 1 (dickeJy n) +
          kron 1 (dickeJz n) * kron 1 (dickeJz n)) := by
          simp only [kron_mul, mul_one]; abel
    _ = (kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) + kron (dickeJz n) (dickeJz n)) +
        (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by rw [hK]
    _ = ((1 : ℂ) / 2) • ((((n * (n + 2) : ℕ) : ℂ) / 2) • 1 +
          (2 : ℂ) • (kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) +
            kron (dickeJz n) (dickeJz n))) := by
          rw [smul_add, smul_smul, smul_smul]
          have h1 : ((1 : ℂ) / 2) * (((n * (n + 2) : ℕ) : ℂ) / 2) = (((n * (n + 2) : ℕ) : ℂ) / 4) := by ring
          have h2 : ((1 : ℂ) / 2) * 2 = 1 := by norm_num
          rw [h1, h2, one_smul]; abel

private lemma sum_K_mul_K_mul_K {n : ℕ} (A B C : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hcas : A * A + B * B + C * C = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1)
    (hBC : B * C - C * B = Complex.I • A)
    (hCA : C * A - A * C = Complex.I • B)
    (hAB : A * B - B * A = Complex.I • C) :
    A * A * A + B * A * B + C * A * C = ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • A := by
  have hBA : B * A = A * B - Complex.I • C := by
    calc B * A = A * B - (A * B - B * A) := by abel
      _ = A * B - Complex.I • C := by rw [hAB]
  have hCA' : C * A = A * C + Complex.I • B := by
    calc C * A = A * C + (C * A - A * C) := by abel
      _ = A * C + Complex.I • B := by rw [hCA]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc A * A * A + B * A * B + C * A * C
      = A * A * A + (A * B - Complex.I • C) * B + (A * C + Complex.I • B) * C := by rw [hBA, hCA']
    _ = A * (A * A + B * B + C * C) + Complex.I • (B * C - C * B) := by
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc,
            Matrix.mul_assoc, smul_sub]; abel
    _ = A * ((((n * (n + 2) : ℕ) : ℂ) / 4) • 1) + Complex.I • (Complex.I • A) := by rw [hcas, hBC]
    _ = ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • A := by
          rw [mul_smul_comm, mul_one, smul_smul, hI2, sub_smul, neg_one_smul, one_smul]; abel

lemma sum_K_S2_K (n : ℕ) :
    Kx n * casimirS2 n * Kx n + Ky n * casimirS2 n * Ky n + Kz n * casimirS2 n * Kz n =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • casimirS2 n +
        (((n * (n + 2) : ℕ) : ℂ) / 2) • 1 := by
  have hcas := sum_K_sq n
  have hKx := sum_K_mul_K_mul_K (Kx n) (Ky n) (Kz n) hcas (comm_Ky_Kz n) (comm_Kz_Kx n) (comm_Kx_Ky n)
  have hKy := sum_K_mul_K_mul_K (Ky n) (Kz n) (Kx n) (by rw [← hcas]; abel)
    (comm_Kz_Kx n) (comm_Kx_Ky n) (comm_Ky_Kz n)
  have hKz := sum_K_mul_K_mul_K (Kz n) (Kx n) (Ky n) (by rw [← hcas]; abel)
    (comm_Kx_Ky n) (comm_Ky_Kz n) (comm_Kz_Kx n)
  have hH : heisH n = J1x n * Kx n + J1y n * Ky n + J1z n * Kz n := by
    unfold heisH J1x J1y J1z Kx Ky Kz
    simp only [kron_mul, mul_one, one_mul]
  have hKHK : Kx n * heisH n * Kx n + Ky n * heisH n * Ky n + Kz n * heisH n * Kz n =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • heisH n := by
    rw [hH]
    have hpull : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (M : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ),
        Kx n * (kron A 1 * M) * Kx n + Ky n * (kron A 1 * M) * Ky n + Kz n * (kron A 1 * M) * Kz n =
        kron A 1 * (Kx n * M * Kx n + Ky n * M * Ky n + Kz n * M * Kz n) := by
      intro A M
      have c1 : Kx n * kron A 1 = kron A 1 * Kx n := (comm_J1_K A (dickeJx n)).symm
      have c2 : Ky n * kron A 1 = kron A 1 * Ky n := (comm_J1_K A (dickeJy n)).symm
      have c3 : Kz n * kron A 1 = kron A 1 * Kz n := (comm_J1_K A (dickeJz n)).symm
      calc Kx n * (kron A 1 * M) * Kx n + Ky n * (kron A 1 * M) * Ky n + Kz n * (kron A 1 * M) * Kz n
          = (Kx n * kron A 1) * M * Kx n + (Ky n * kron A 1) * M * Ky n + (Kz n * kron A 1) * M * Kz n := by
              simp only [Matrix.mul_assoc]
        _ = (kron A 1 * Kx n) * M * Kx n + (kron A 1 * Ky n) * M * Ky n + (kron A 1 * Kz n) * M * Kz n := by
              rw [c1, c2, c3]
        _ = kron A 1 * (Kx n * M * Kx n + Ky n * M * Ky n + Kz n * M * Kz n) := by
              simp only [Matrix.mul_add, Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul]
    have hrearr :
        Kx n * (J1x n * Kx n) * Kx n + Kx n * (J1y n * Ky n) * Kx n + Kx n * (J1z n * Kz n) * Kx n +
        (Ky n * (J1x n * Kx n) * Ky n + Ky n * (J1y n * Ky n) * Ky n + Ky n * (J1z n * Kz n) * Ky n) +
        (Kz n * (J1x n * Kx n) * Kz n + Kz n * (J1y n * Ky n) * Kz n + Kz n * (J1z n * Kz n) * Kz n) =
        (Kx n * (J1x n * Kx n) * Kx n + Ky n * (J1x n * Kx n) * Ky n + Kz n * (J1x n * Kx n) * Kz n) +
        (Kx n * (J1y n * Ky n) * Kx n + Ky n * (J1y n * Ky n) * Ky n + Kz n * (J1y n * Ky n) * Kz n) +
        (Kx n * (J1z n * Kz n) * Kx n + Ky n * (J1z n * Kz n) * Ky n + Kz n * (J1z n * Kz n) * Kz n) := by abel
    rw [hrearr]
    unfold J1x J1y J1z
    rw [hpull, hpull, hpull]
    have hKy' : Kx n * Ky n * Kx n + Ky n * Ky n * Ky n + Kz n * Ky n * Kz n =
        ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • Ky n := by rw [← hKy]; abel
    have hKz' : Kx n * Kz n * Kx n + Ky n * Kz n * Ky n + Kz n * Kz n * Kz n =
        ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • Kz n := by rw [← hKz]; abel
    rw [hKx, hKy', hKz', mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_add]
  rw [casimirS2_eq_heisH]
  simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have h1 :
      ((((n * (n + 2) : ℕ) : ℂ) / 2) • (Kx n * Kx n) + (2 : ℂ) • (Kx n * heisH n * Kx n)) +
      ((((n * (n + 2) : ℕ) : ℂ) / 2) • (Ky n * Ky n) + (2 : ℂ) • (Ky n * heisH n * Ky n)) +
      ((((n * (n + 2) : ℕ) : ℂ) / 2) • (Kz n * Kz n) + (2 : ℂ) • (Kz n * heisH n * Kz n)) =
      (((n * (n + 2) : ℕ) : ℂ) / 2) • (Kx n * Kx n + Ky n * Ky n + Kz n * Kz n) +
      (2 : ℂ) • (Kx n * heisH n * Kx n + Ky n * heisH n * Ky n + Kz n * heisH n * Kz n) := by
    simp only [smul_add]; abel
  rw [h1, hcas, hKHK]
  simp only [smul_add, smul_smul]
  have hc1 : (((n * (n + 2) : ℕ) : ℂ) / 2) * (((n * (n + 2) : ℕ) : ℂ) / 4) =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * (((n * (n + 2) : ℕ) : ℂ) / 2) +
      (((n * (n + 2) : ℕ) : ℂ) / 2) := by ring
  have hc2 : (2 : ℂ) * ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * 2 := by ring
  rw [hc1, hc2, add_smul]
  abel

private lemma comm_S2_K_aux {n : ℕ}
    (S1 S2 S3 K1 K2 K3 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hS2_def : casimirS2 n = S1 * S1 + S2 * S2 + S3 * S3)
    (hS1K1 : S1 * K1 = K1 * S1)
    (hS2K1 : S2 * K1 - K1 * S2 = -Complex.I • K3)
    (hS3K1 : S3 * K1 - K1 * S3 = Complex.I • K2)
    (hS2K3 : S2 * K3 - K3 * S2 = Complex.I • K1)
    (hS3K2 : S3 * K2 - K2 * S3 = -Complex.I • K1) :
    casimirS2 n * K1 - K1 * casimirS2 n =
      (2 * Complex.I) • (S3 * K2 - S2 * K3) - (2 : ℂ) • K1 := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h2 : S2 * S2 * K1 - K1 * (S2 * S2) = -Complex.I • (S2 * K3 + K3 * S2) := by
    calc S2 * S2 * K1 - K1 * (S2 * S2)
        = S2 * (S2 * K1 - K1 * S2) + (S2 * K1 - K1 * S2) * S2 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = S2 * (-Complex.I • K3) + (-Complex.I • K3) * S2 := by rw [hS2K1]
      _ = -Complex.I • (S2 * K3 + K3 * S2) := by simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  have h3 : S3 * S3 * K1 - K1 * (S3 * S3) = Complex.I • (S3 * K2 + K2 * S3) := by
    calc S3 * S3 * K1 - K1 * (S3 * S3)
        = S3 * (S3 * K1 - K1 * S3) + (S3 * K1 - K1 * S3) * S3 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = S3 * (Complex.I • K2) + (Complex.I • K2) * S3 := by rw [hS3K1]
      _ = Complex.I • (S3 * K2 + K2 * S3) := by simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  have h1 : S1 * S1 * K1 - K1 * (S1 * S1) = 0 := by
    rw [Matrix.mul_assoc, hS1K1, ← Matrix.mul_assoc, hS1K1, Matrix.mul_assoc, sub_self]
  have hK3S2 : K3 * S2 = S2 * K3 - Complex.I • K1 := by
    calc K3 * S2 = S2 * K3 - (S2 * K3 - K3 * S2) := by abel
      _ = S2 * K3 - Complex.I • K1 := by rw [hS2K3]
  have hK2S3 : K2 * S3 = S3 * K2 + Complex.I • K1 := by
    calc K2 * S3 = S3 * K2 - (S3 * K2 - K2 * S3) := by abel
      _ = S3 * K2 + Complex.I • K1 := by rw [hS3K2, neg_smul, sub_neg_eq_add]
  rw [hS2_def]
  calc (S1 * S1 + S2 * S2 + S3 * S3) * K1 - K1 * (S1 * S1 + S2 * S2 + S3 * S3)
      = (S1 * S1 * K1 - K1 * (S1 * S1)) + (S2 * S2 * K1 - K1 * (S2 * S2)) +
        (S3 * S3 * K1 - K1 * (S3 * S3)) := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = -(Complex.I • (S2 * K3 + (S2 * K3 - Complex.I • K1))) +
        Complex.I • (S3 * K2 + (S3 * K2 + Complex.I • K1)) := by
          rw [h1, zero_add, h2, h3, hK3S2, hK2S3, neg_smul]
    _ = -(Complex.I • (S2 * K3) + (Complex.I • (S2 * K3) - (Complex.I * Complex.I) • K1)) +
        (Complex.I • (S3 * K2) + (Complex.I • (S3 * K2) + (Complex.I * Complex.I) • K1)) := by
          simp only [smul_add, smul_sub, smul_smul]
    _ = (2 * Complex.I) • (S3 * K2 - S2 * K3) - (2 : ℂ) • K1 := by
          rw [hI2, neg_one_smul, smul_sub, two_mul, add_smul, add_smul, two_smul]
          abel

private lemma comm_S2_S_aux {n : ℕ}
    (S1 S2 S3 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hS2_def : casimirS2 n = S1 * S1 + S2 * S2 + S3 * S3)
    (hS1S2 : S1 * S2 - S2 * S1 = Complex.I • S3)
    (hS3S1 : S3 * S1 - S1 * S3 = Complex.I • S2) :
    casimirS2 n * S1 = S1 * casimirS2 n := by
  have h2 : S2 * S2 * S1 - S1 * (S2 * S2) = -(Complex.I • (S2 * S3 + S3 * S2)) := by
    calc S2 * S2 * S1 - S1 * (S2 * S2)
        = -(S2 * (S1 * S2 - S2 * S1) + (S1 * S2 - S2 * S1) * S2) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = -(Complex.I • (S2 * S3 + S3 * S2)) := by
            rw [hS1S2]; simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  have h3 : S3 * S3 * S1 - S1 * (S3 * S3) = Complex.I • (S3 * S2 + S2 * S3) := by
    calc S3 * S3 * S1 - S1 * (S3 * S3)
        = S3 * (S3 * S1 - S1 * S3) + (S3 * S1 - S1 * S3) * S3 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = Complex.I • (S3 * S2 + S2 * S3) := by
            rw [hS3S1]; simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  rw [hS2_def]; apply sub_eq_zero.mp
  calc (S1 * S1 + S2 * S2 + S3 * S3) * S1 - S1 * (S1 * S1 + S2 * S2 + S3 * S3)
      = (S2 * S2 * S1 - S1 * (S2 * S2)) + (S3 * S3 * S1 - S1 * (S3 * S3)) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = 0 := by rw [h2, h3, add_comm (S3 * S2)]; abel

private lemma double_comm_S2_K_aux {n : ℕ}
    (S1 S2 S3 K1 K2 K3 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hS2_def : casimirS2 n = S1 * S1 + S2 * S2 + S3 * S3)
    (hSdotK : S1 * K1 + S2 * K2 + S3 * K3 = ((1 : ℂ) / 2) • casimirS2 n)
    (hS1K1 : S1 * K1 = K1 * S1) (hS2K2 : S2 * K2 = K2 * S2) (hS3K3 : S3 * K3 = K3 * S3)
    (hS1K2 : S1 * K2 - K2 * S1 = Complex.I • K3) (hS2K1 : S2 * K1 - K1 * S2 = -Complex.I • K3)
    (hS2K3 : S2 * K3 - K3 * S2 = Complex.I • K1) (hS3K2 : S3 * K2 - K2 * S3 = -Complex.I • K1)
    (hS3K1 : S3 * K1 - K1 * S3 = Complex.I • K2) (hS1K3 : S1 * K3 - K3 * S1 = -Complex.I • K2)
    (hS1S2 : S1 * S2 - S2 * S1 = Complex.I • S3)
    (hS2S3 : S2 * S3 - S3 * S2 = Complex.I • S1)
    (hS3S1 : S3 * S1 - S1 * S3 = Complex.I • S2) :
    casimirS2 n * (casimirS2 n * K1 - K1 * casimirS2 n) -
      (casimirS2 n * K1 - K1 * casimirS2 n) * casimirS2 n =
    (2 : ℂ) • (casimirS2 n * K1 + K1 * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S1) := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hS2_def2 : casimirS2 n = S2 * S2 + S3 * S3 + S1 * S1 := by rw [hS2_def]; abel
  have hS2_def3 : casimirS2 n = S3 * S3 + S1 * S1 + S2 * S2 := by rw [hS2_def]; abel
  have hc1 := comm_S2_K_aux S1 S2 S3 K1 K2 K3 hS2_def hS1K1 hS2K1 hS3K1 hS2K3 hS3K2
  have hc2 := comm_S2_K_aux S2 S3 S1 K2 K3 K1 hS2_def2 hS2K2 hS3K2 hS1K2 hS3K1 hS1K3
  have hc3 := comm_S2_K_aux S3 S1 S2 K3 K1 K2 hS2_def3 hS3K3 hS1K3 hS2K3 hS1K2 hS2K1
  have hS2S1_c := comm_S2_S_aux S1 S2 S3 hS2_def hS1S2 hS3S1
  have hS2S2_c := comm_S2_S_aux S2 S3 S1 hS2_def2 hS2S3 hS1S2
  have hS2S3_c := comm_S2_S_aux S3 S1 S2 hS2_def3 hS3S1 hS2S3
  have hstep1 :
      casimirS2 n * (S3 * K2 - S2 * K3) - (S3 * K2 - S2 * K3) * casimirS2 n =
        S3 * (casimirS2 n * K2 - K2 * casimirS2 n) - S2 * (casimirS2 n * K3 - K3 * casimirS2 n) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [← Matrix.mul_assoc (casimirS2 n) S3 K2, hS2S3_c, Matrix.mul_assoc,
        ← Matrix.mul_assoc (casimirS2 n) S2 K3, hS2S2_c, Matrix.mul_assoc,
        Matrix.mul_assoc S3 K2 (casimirS2 n), Matrix.mul_assoc S2 K3 (casimirS2 n)]
    abel
  have hS3S1' : S3 * S1 = S1 * S3 + Complex.I • S2 := by
    calc S3 * S1 = S1 * S3 + (S3 * S1 - S1 * S3) := by abel
      _ = S1 * S3 + Complex.I • S2 := by rw [hS3S1]
  have hS2S1' : S2 * S1 = S1 * S2 - Complex.I • S3 := by
    calc S2 * S1 = S1 * S2 - (S1 * S2 - S2 * S1) := by abel
      _ = S1 * S2 - Complex.I • S3 := by rw [hS1S2]
  have hS23K : S2 * K2 + S3 * K3 = ((1 : ℂ) / 2) • casimirS2 n - S1 * K1 := by
    calc S2 * K2 + S3 * K3 = (S1 * K1 + S2 * K2 + S3 * K3) - S1 * K1 := by abel
      _ = ((1 : ℂ) / 2) • casimirS2 n - S1 * K1 := by rw [hSdotK]
  have hcross : S3 * (S1 * K3 - S3 * K1) - S2 * (S2 * K1 - S1 * K2) =
      ((1 : ℂ) / 2) • (casimirS2 n * S1) - casimirS2 n * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
    calc S3 * (S1 * K3 - S3 * K1) - S2 * (S2 * K1 - S1 * K2)
        = (S3 * S1) * K3 + (S2 * S1) * K2 - (S2 * S2 + S3 * S3) * K1 := by
            simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = (S1 * S3 + Complex.I • S2) * K3 + (S1 * S2 - Complex.I • S3) * K2 - (S2 * S2 + S3 * S3) * K1 := by
            rw [hS3S1', hS2S1']
      _ = S1 * (S2 * K2 + S3 * K3) - (S2 * S2 + S3 * S3) * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, smul_mul_assoc, smul_sub,
              Matrix.mul_assoc]; abel
      _ = S1 * (((1 : ℂ) / 2) • casimirS2 n - S1 * K1) - (S2 * S2 + S3 * S3) * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
            rw [hS23K]
      _ = ((1 : ℂ) / 2) • (casimirS2 n * S1) - (S1 * S1 + S2 * S2 + S3 * S3) * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
            rw [Matrix.mul_sub, mul_smul_comm, ← hS2S1_c]
            simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = ((1 : ℂ) / 2) • (casimirS2 n * S1) - casimirS2 n * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
            rw [← hS2_def]
  have h4I2 : (2 * Complex.I) * (2 * Complex.I) = (-4 : ℂ) := by linear_combination 4 * hI2
  have h4I : (-4 : ℂ) * Complex.I = -(4 * Complex.I) := by ring
  have h4half : (-4 : ℂ) * ((1 : ℂ) / 2) = -2 := by norm_num
  have h22 : (2 * Complex.I) * (2 : ℂ) = 4 * Complex.I := by ring
  have h4eq : (4 : ℂ) • (casimirS2 n * K1) - (2 : ℂ) • (casimirS2 n * K1) = (2 : ℂ) • (casimirS2 n * K1) := by
    rw [← sub_smul]; norm_num
  let W := S3 * K2 - S2 * K3
  calc casimirS2 n * (casimirS2 n * K1 - K1 * casimirS2 n) -
        (casimirS2 n * K1 - K1 * casimirS2 n) * casimirS2 n
      = casimirS2 n * ((2 * Complex.I) • W - (2 : ℂ) • K1) -
        ((2 * Complex.I) • W - (2 : ℂ) • K1) * casimirS2 n := by rw [hc1]
    _ = (2 * Complex.I) • (casimirS2 n * W - W * casimirS2 n) -
        (2 : ℂ) • (casimirS2 n * K1 - K1 * casimirS2 n) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    _ = (2 * Complex.I) • (S3 * ((2 * Complex.I) • (S1 * K3 - S3 * K1) - (2 : ℂ) • K2) -
          S2 * ((2 * Complex.I) • (S2 * K1 - S1 * K2) - (2 : ℂ) • K3)) -
        (2 : ℂ) • (casimirS2 n * K1 - K1 * casimirS2 n) := by rw [hstep1, hc2, hc3]
    _ = ((2 * Complex.I) * (2 * Complex.I)) • (S3 * (S1 * K3 - S3 * K1) - S2 * (S2 * K1 - S1 * K2)) -
        ((2 * Complex.I) * 2) • W - (2 : ℂ) • (casimirS2 n * K1 - K1 * casimirS2 n) := by
          dsimp only [W]
          simp only [Matrix.mul_sub, mul_smul_comm, smul_sub, smul_smul]; abel
    _ = (-4 : ℂ) • (((1 : ℂ) / 2) • (casimirS2 n * S1) - casimirS2 n * K1 - Complex.I • W) -
        (4 * Complex.I) • W - (2 : ℂ) • (casimirS2 n * K1 - K1 * casimirS2 n) := by
          rw [h4I2, h22, hcross]
    _ = (-2 : ℂ) • (casimirS2 n * S1) - (-4 : ℂ) • (casimirS2 n * K1) - (-(4 * Complex.I)) • W -
        (4 * Complex.I) • W - ((2 : ℂ) • (casimirS2 n * K1) - (2 : ℂ) • (K1 * casimirS2 n)) := by
          rw [smul_sub, smul_sub, smul_smul, h4half, smul_smul, h4I]
          congr 1
          rw [smul_sub]
    _ = ((4 : ℂ) • (casimirS2 n * K1) - (2 : ℂ) • (casimirS2 n * K1)) +
        (2 : ℂ) • (K1 * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S1) := by
          simp only [neg_smul]; abel
    _ = (2 : ℂ) • (casimirS2 n * K1 + K1 * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S1) := by
          rw [h4eq, smul_add]

private lemma comm_spinProj_of_comm_S2 {n : ℕ} (M : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hM : casimirS2 n * M = M * casimirS2 n) (a : Fin (n + 1)) :
    M * spinProj n a = spinProj n a * M := by
  unfold spinProj
  have hprod : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
      (hc : (s : Set (Fin (n + 1))).Pairwise fun x y => Commute (f x) (f y))
      (hf : ∀ x ∈ s, M * f x = f x * M),
      M * s.noncommProd f hc = s.noncommProd f hc * M := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _ _; simp
    | cons x s hx ih =>
      intro f hc hf
      rw [Finset.noncommProd_cons, ← Matrix.mul_assoc, hf x (Finset.mem_cons_self x s),
        Matrix.mul_assoc, ih f (hc.mono (by intro y hy; exact Finset.mem_cons_of_mem hy))
          (fun y hy => hf y (Finset.mem_cons_of_mem hy)), ← Matrix.mul_assoc]
  exact hprod _ _ _ (fun x _ => by
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul, mul_one, one_mul, hM])

private lemma spinProj_mul_K_mul_spinProj_eq_zero {n : ℕ}
    (K_op S_op : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hS2_S : casimirS2 n * S_op = S_op * casimirS2 n)
    (hdc : casimirS2 n * (casimirS2 n * K_op - K_op * casimirS2 n) -
        (casimirS2 n * K_op - K_op * casimirS2 n) * casimirS2 n =
      (2 : ℂ) • (casimirS2 n * K_op + K_op * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S_op))
    (b a : Fin (n + 1)) (hba : b ≠ a) (hfar : ¬ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) :
    spinProj n b * K_op * spinProj n a = 0 := by
  have hS_orth : spinProj n b * S_op * spinProj n a = 0 := by
    rw [Matrix.mul_assoc, comm_spinProj_of_comm_S2 S_op hS2_S a, ← Matrix.mul_assoc,
      spinProj_mul_spinProj, if_neg hba, zero_mul]
  let la : ℂ := ((a.1 * (a.1 + 1) : ℕ) : ℂ)
  let lb : ℂ := ((b.1 * (b.1 + 1) : ℕ) : ℂ)
  have hsand := congrArg (fun M => spinProj n b * M * spinProj n a) hdc
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, mul_smul_comm,
    smul_mul_assoc, smul_add, Matrix.mul_assoc] at hsand
  have hLb : spinProj n b * casimirS2 n = lb • spinProj n b := spinProj_mul_casimirS2 n b
  have hRa : casimirS2 n * spinProj n a = la • spinProj n a := casimirS2_mul_spinProj n a
  have hL :
      spinProj n b * (casimirS2 n * (casimirS2 n * (K_op * spinProj n a))) -
      spinProj n b * (casimirS2 n * (K_op * (casimirS2 n * spinProj n a))) -
      (spinProj n b * (casimirS2 n * (K_op * (casimirS2 n * spinProj n a))) -
       spinProj n b * (K_op * (casimirS2 n * (casimirS2 n * spinProj n a)))) =
      ((lb - la) ^ 2) • (spinProj n b * (K_op * spinProj n a)) := by
    have t1 : spinProj n b * (casimirS2 n * (casimirS2 n * (K_op * spinProj n a))) =
        (lb * lb) • (spinProj n b * (K_op * spinProj n a)) := by
      rw [← Matrix.mul_assoc, hLb, smul_mul_assoc, ← Matrix.mul_assoc, hLb, smul_mul_assoc, smul_smul]
    have t2 : spinProj n b * (casimirS2 n * (K_op * (casimirS2 n * spinProj n a))) =
        (lb * la) • (spinProj n b * (K_op * spinProj n a)) := by
      rw [hRa, mul_smul_comm, mul_smul_comm, mul_smul_comm, ← Matrix.mul_assoc, hLb, smul_mul_assoc, smul_smul, mul_comm]
    have t3 : spinProj n b * (K_op * (casimirS2 n * (casimirS2 n * spinProj n a))) =
        (la * la) • (spinProj n b * (K_op * spinProj n a)) := by
      rw [hRa, mul_smul_comm, hRa, smul_smul, mul_smul_comm, mul_smul_comm]
    rw [t1, t2, t3]
    have hsq : (lb - la) ^ 2 = lb * lb - lb * la - (lb * la - la * la) := by ring
    rw [hsq, sub_smul, sub_smul, sub_smul]
  have hR :
      (2 : ℂ) • (spinProj n b * (casimirS2 n * (K_op * spinProj n a))) +
      (2 : ℂ) • (spinProj n b * (K_op * (casimirS2 n * spinProj n a))) -
      (2 : ℂ) • (spinProj n b * (casimirS2 n * (S_op * spinProj n a))) =
      (2 * (lb + la)) • (spinProj n b * (K_op * spinProj n a)) := by
    have hS0 : spinProj n b * (casimirS2 n * (S_op * spinProj n a)) = 0 := by
      rw [← Matrix.mul_assoc, hLb, smul_mul_assoc, ← Matrix.mul_assoc, hS_orth, smul_zero]
    rw [hS0, smul_zero, sub_zero, ← Matrix.mul_assoc, hLb, smul_mul_assoc,
      hRa, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  rw [hL, hR] at hsand
  have hfac : (((lb - la) ^ 2) - 2 * (lb + la)) • (spinProj n b * (K_op * spinProj n a)) = 0 := by
    rw [sub_smul, hsand, sub_self]
  have hcoef_ne : (lb - la) ^ 2 - 2 * (lb + la) ≠ 0 := by
    intro hc
    have hZ : (((b.1 : ℤ) - a.1) ^ 2 - 1) * (((b.1 : ℤ) + a.1 + 1) ^ 2 - 1) = 0 := by
      have hC : ((((b.1 : ℤ) - a.1) ^ 2 - 1) * (((b.1 : ℤ) + a.1 + 1) ^ 2 - 1) : ℂ) = 0 := by
        dsimp only [la, lb] at hc
        push_cast at hc ⊢
        linear_combination hc
      exact_mod_cast hC
    rcases mul_eq_zero.mp hZ with h1 | h2
    · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h1) with h | h <;> exact hfar (by omega)
    · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h2) with h | h
      · exact hba (Fin.ext (by omega))
      · omega
  rw [Matrix.mul_assoc]
  exact (smul_eq_zero.mp hfac).resolve_left hcoef_ne

private lemma comm_KPK_of_comm_S {n : ℕ}
    (P S1 K1 K2 K3 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hP : S1 * P = P * S1)
    (h1 : S1 * K1 = K1 * S1)
    (h2 : S1 * K2 - K2 * S1 = Complex.I • K3)
    (h3 : S1 * K3 - K3 * S1 = -Complex.I • K2) :
    S1 * (K1 * P * K1 + K2 * P * K2 + K3 * P * K3) =
      (K1 * P * K1 + K2 * P * K2 + K3 * P * K3) * S1 := by
  have h2' : S1 * K2 = K2 * S1 + Complex.I • K3 := by
    calc S1 * K2 = K2 * S1 + (S1 * K2 - K2 * S1) := by abel
      _ = K2 * S1 + Complex.I • K3 := by rw [h2]
  have h2'' : K2 * S1 = S1 * K2 - Complex.I • K3 := by rw [h2']; abel
  have h3' : S1 * K3 = K3 * S1 - Complex.I • K2 := by
    calc S1 * K3 = K3 * S1 + (S1 * K3 - K3 * S1) := by abel
      _ = K3 * S1 - Complex.I • K2 := by rw [h3, neg_smul]; abel
  have h3'' : K3 * S1 = S1 * K3 + Complex.I • K2 := by rw [h3']; abel
  have hK2 : S1 * (K2 * P * K2) - (K2 * P * K2) * S1 =
      Complex.I • (K3 * P * K2 + K2 * P * K3) := by
    have hA : (S1 * K2) * P * K2 = (K2 * S1 + Complex.I • K3) * P * K2 := by rw [h2']
    have hB : K2 * P * (K2 * S1) = K2 * P * (S1 * K2 - Complex.I • K3) := by rw [h2'']
    calc S1 * (K2 * P * K2) - (K2 * P * K2) * S1
        = (S1 * K2) * P * K2 - K2 * P * (K2 * S1) := by simp only [Matrix.mul_assoc]
      _ = (K2 * S1 + Complex.I • K3) * P * K2 - K2 * P * (S1 * K2 - Complex.I • K3) := by rw [hA, hB]
      _ = K2 * (S1 * P - P * S1) * K2 + Complex.I • (K3 * P * K2 + K2 * P * K3) := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc,
              mul_smul_comm, smul_add, Matrix.mul_assoc]; abel
      _ = Complex.I • (K3 * P * K2 + K2 * P * K3) := by
            rw [hP, sub_self, mul_zero, zero_mul, zero_add]
  have hK3 : S1 * (K3 * P * K3) - (K3 * P * K3) * S1 =
      -(Complex.I • (K2 * P * K3 + K3 * P * K2)) := by
    have hA : (S1 * K3) * P * K3 = (K3 * S1 - Complex.I • K2) * P * K3 := by rw [h3']
    have hB : K3 * P * (K3 * S1) = K3 * P * (S1 * K3 + Complex.I • K2) := by rw [h3'']
    calc S1 * (K3 * P * K3) - (K3 * P * K3) * S1
        = (S1 * K3) * P * K3 - K3 * P * (K3 * S1) := by simp only [Matrix.mul_assoc]
      _ = (K3 * S1 - Complex.I • K2) * P * K3 - K3 * P * (S1 * K3 + Complex.I • K2) := by rw [hA, hB]
      _ = K3 * (S1 * P - P * S1) * K3 - Complex.I • (K2 * P * K3 + K3 * P * K2) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, smul_mul_assoc,
              mul_smul_comm, smul_add, Matrix.mul_assoc]; abel
      _ = -(Complex.I • (K2 * P * K3 + K3 * P * K2)) := by
            rw [hP, sub_self, mul_zero, zero_mul, zero_sub]
  have hK1 : S1 * (K1 * P * K1) = (K1 * P * K1) * S1 := by
    calc S1 * (K1 * P * K1)
        = (S1 * K1) * P * K1 := by simp only [Matrix.mul_assoc]
      _ = K1 * (S1 * P) * K1 := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = K1 * P * (S1 * K1) := by rw [hP]; simp only [Matrix.mul_assoc]
      _ = (K1 * P * K1) * S1 := by rw [h1]; simp only [Matrix.mul_assoc]
  apply sub_eq_zero.mp
  calc S1 * (K1 * P * K1 + K2 * P * K2 + K3 * P * K3) -
        (K1 * P * K1 + K2 * P * K2 + K3 * P * K3) * S1
      = (S1 * (K1 * P * K1) - (K1 * P * K1) * S1) +
        (S1 * (K2 * P * K2) - (K2 * P * K2) * S1) +
        (S1 * (K3 * P * K3) - (K3 * P * K3) * S1) := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
    _ = 0 := by
          rw [hK1, sub_self, zero_add, hK2, hK3]
          rw [add_comm (K3 * P * K2) (K2 * P * K3), add_neg_cancel]

private lemma comm_casimirS2_of_comm_Sxyz {n : ℕ} (M : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hx : Sx n * M = M * Sx n) (hy : Sy n * M = M * Sy n) (hz : Sz n * M = M * Sz n) :
    casimirS2 n * M = M * casimirS2 n := by
  have h1 : Sx n * Sx n * M = M * (Sx n * Sx n) := by
    rw [Matrix.mul_assoc, hx, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]
  have h2 : Sy n * Sy n * M = M * (Sy n * Sy n) := by
    rw [Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hy, Matrix.mul_assoc]
  have h3 : Sz n * Sz n * M = M * (Sz n * Sz n) := by
    rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc, hz, Matrix.mul_assoc]
  unfold casimirS2
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3]

private lemma sum_K_spinProj_K_comm_S2 (n : ℕ) (a : Fin (n + 1)) :
    casimirS2 n * (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) =
      (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) * casimirS2 n := by
  have hS2_Sx := comm_S2_S_aux (Sx n) (Sy n) (Sz n) rfl (comm_Sx_Sy n) (comm_Sz_Sx n)
  have hS2_Sy := comm_S2_S_aux (Sy n) (Sz n) (Sx n) (by unfold casimirS2; abel) (comm_Sy_Sz n) (comm_Sx_Sy n)
  have hS2_Sz := comm_S2_S_aux (Sz n) (Sx n) (Sy n) (by unfold casimirS2; abel) (comm_Sz_Sx n) (comm_Sy_Sz n)
  have hSxX := comm_KPK_of_comm_S (spinProj n a) (Sx n) (Kx n) (Ky n) (Kz n)
    (comm_spinProj_of_comm_S2 _ hS2_Sx a) (comm_Sx_Kx n) (comm_Sx_Ky n) (comm_Sx_Kz n)
  have hSyX : Sy n * (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) =
      (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) * Sy n := by
    have h := comm_KPK_of_comm_S (spinProj n a) (Sy n) (Ky n) (Kz n) (Kx n)
      (comm_spinProj_of_comm_S2 _ hS2_Sy a) (comm_Sy_Ky n) (comm_Sy_Kz n) (comm_Sy_Kx n)
    have hX : Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n + Kx n * spinProj n a * Kx n =
        Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n := by abel
    rwa [hX] at h
  have hSzX : Sz n * (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) =
      (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) * Sz n := by
    have h := comm_KPK_of_comm_S (spinProj n a) (Sz n) (Kz n) (Kx n) (Ky n)
      (comm_spinProj_of_comm_S2 _ hS2_Sz a) (comm_Sz_Kz n) (comm_Sz_Kx n) (comm_Sz_Ky n)
    have hX : Kz n * spinProj n a * Kz n + Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n =
        Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n := by abel
    rwa [hX] at h
  exact comm_casimirS2_of_comm_Sxyz _ hSxX hSyX hSzX

theorem adjL_spinProj (n : ℕ) (a : Fin (n + 1)) :
    adjL n (spinProj n a) = ∑ b : Fin (n + 1), ((tridiagL n b a : ℚ) : ℂ) • spinProj n b := by
  let X (c : Fin (n + 1)) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
    Kx n * spinProj n c * Kx n + Ky n * spinProj n c * Ky n + Kz n * spinProj n c * Kz n
  have hS2_Sx := comm_S2_S_aux (Sx n) (Sy n) (Sz n) rfl (comm_Sx_Sy n) (comm_Sz_Sx n)
  have hS2_Sy := comm_S2_S_aux (Sy n) (Sz n) (Sx n) (by unfold casimirS2; abel) (comm_Sy_Sz n) (comm_Sx_Sy n)
  have hS2_Sz := comm_S2_S_aux (Sz n) (Sx n) (Sy n) (by unfold casimirS2; abel) (comm_Sz_Sx n) (comm_Sy_Sz n)
  have hdc_x := double_comm_S2_K_aux (Sx n) (Sy n) (Sz n) (Kx n) (Ky n) (Kz n) rfl (S_dot_K n)
    (comm_Sx_Kx n) (comm_Sy_Ky n) (comm_Sz_Kz n) (comm_Sx_Ky n) (comm_Sy_Kx n)
    (comm_Sy_Kz n) (comm_Sz_Ky n) (comm_Sz_Kx n) (comm_Sx_Kz n)
    (comm_Sx_Sy n) (comm_Sy_Sz n) (comm_Sz_Sx n)
  have hdc_y := double_comm_S2_K_aux (Sy n) (Sz n) (Sx n) (Ky n) (Kz n) (Kx n)
    (by unfold casimirS2; abel) (by rw [← S_dot_K n]; abel)
    (comm_Sy_Ky n) (comm_Sz_Kz n) (comm_Sx_Kx n) (comm_Sy_Kz n) (comm_Sz_Ky n)
    (comm_Sz_Kx n) (comm_Sx_Kz n) (comm_Sx_Ky n) (comm_Sy_Kx n)
    (comm_Sy_Sz n) (comm_Sz_Sx n) (comm_Sx_Sy n)
  have hdc_z := double_comm_S2_K_aux (Sz n) (Sx n) (Sy n) (Kz n) (Kx n) (Ky n)
    (by unfold casimirS2; abel) (by rw [← S_dot_K n]; abel)
    (comm_Sz_Kz n) (comm_Sx_Kx n) (comm_Sy_Ky n) (comm_Sz_Kx n) (comm_Sx_Kz n)
    (comm_Sx_Ky n) (comm_Sy_Kx n) (comm_Sy_Kz n) (comm_Sz_Ky n)
    (comm_Sz_Sx n) (comm_Sx_Sy n) (comm_Sy_Sz n)

  have hdiag : ∀ b : Fin (n + 1),
      spinProj n b * X b * spinProj n b = (((b.1 * (b.1 + 1) : ℕ) : ℂ) / 4) • spinProj n b := by
    intro b
    have hK_half : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        spinProj n b * kron 1 A * spinProj n b =
          ((1 : ℂ) / 2) • (spinProj n b * (kron A 1 + kron 1 A) * spinProj n b) := by
      intro A
      have hswap : spinProj n b * kron A 1 * spinProj n b = spinProj n b * kron 1 A * spinProj n b := by
        have hs1 := spinProj_mul_swapMat n b
        have hs2 := swapMat_mul_spinProj n b
        let sgn : ℂ := if (n - b.1) % 2 = 0 then 1 else -1
        have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
        calc spinProj n b * kron A 1 * spinProj n b
            = (sgn * sgn) • (spinProj n b * kron A 1 * spinProj n b) := by rw [hsgn2, one_smul]
          _ = (sgn • spinProj n b) * kron A 1 * (sgn • spinProj n b) := by
                simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = (spinProj n b * swapMat (Fin (n + 1))) * kron A 1 * (swapMat (Fin (n + 1)) * spinProj n b) := by
                conv_lhs => arg 1; arg 1; rw [← hs1]
                conv_lhs => arg 2; rw [← hs2]
          _ = spinProj n b * (swapMat (Fin (n + 1)) * kron A 1 * swapMat (Fin (n + 1))) * spinProj n b := by
                simp only [Matrix.mul_assoc]
          _ = spinProj n b * kron 1 A * spinProj n b := by rw [swapMat_mul_kron]
      rw [Matrix.mul_add, Matrix.add_mul, hswap, ← two_smul ℂ, smul_smul]
      norm_num
    have hPi2 : spinProj n b * spinProj n b = spinProj n b := by rw [spinProj_mul_spinProj, if_pos rfl]
    have hterm : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (S_op : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ),
        S_op = kron A 1 + kron 1 A → casimirS2 n * S_op = S_op * casimirS2 n →
        spinProj n b * (kron 1 A * spinProj n b * kron 1 A) * spinProj n b =
          ((1 : ℂ) / 4) • (S_op * S_op * spinProj n b) := by
      intro A S_op hSdef hScomm
      have hc := comm_spinProj_of_comm_S2 S_op hScomm b
      have hkh := hK_half A
      rw [← hSdef] at hkh
      have hsq : (spinProj n b * kron 1 A * spinProj n b) * (spinProj n b * kron 1 A * spinProj n b) =
          spinProj n b * (kron 1 A * spinProj n b * kron 1 A) * spinProj n b := by
        calc (spinProj n b * kron 1 A * spinProj n b) * (spinProj n b * kron 1 A * spinProj n b)
            = spinProj n b * kron 1 A * (spinProj n b * spinProj n b) * kron 1 A * spinProj n b := by
                simp only [Matrix.mul_assoc]
          _ = spinProj n b * (kron 1 A * spinProj n b * kron 1 A) * spinProj n b := by
                rw [hPi2]; simp only [Matrix.mul_assoc]
      rw [← hsq, hkh]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hcol : spinProj n b * S_op * spinProj n b * (spinProj n b * S_op * spinProj n b) =
          S_op * S_op * spinProj n b := by
        calc spinProj n b * S_op * spinProj n b * (spinProj n b * S_op * spinProj n b)
            = (spinProj n b * S_op) * (spinProj n b * spinProj n b) * (S_op * spinProj n b) := by
                simp only [Matrix.mul_assoc]
          _ = (S_op * spinProj n b) * spinProj n b * (S_op * spinProj n b) := by rw [← hc, hPi2]
          _ = S_op * (spinProj n b * spinProj n b) * S_op * spinProj n b := by simp only [Matrix.mul_assoc]
          _ = S_op * (spinProj n b * S_op) * spinProj n b := by rw [hPi2]; simp only [Matrix.mul_assoc]
          _ = S_op * (S_op * spinProj n b) * spinProj n b := by rw [← hc]
          _ = S_op * S_op * (spinProj n b * spinProj n b) := by simp only [Matrix.mul_assoc]
          _ = S_op * S_op * spinProj n b := by rw [hPi2]
      rw [hcol]
      norm_num
    dsimp only [X]
    unfold Kx Ky Kz
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hterm (dickeJx n) (Sx n) rfl hS2_Sx, hterm (dickeJy n) (Sy n) rfl hS2_Sy,
      hterm (dickeJz n) (Sz n) rfl hS2_Sz, ← smul_add, ← smul_add, ← Matrix.add_mul, ← Matrix.add_mul]
    change ((1 : ℂ) / 4) • (casimirS2 n * spinProj n b) = _
    rw [casimirS2_mul_spinProj, smul_smul]
    congr 1; ring

  have hfar0 : ∀ b c : Fin (n + 1), b ≠ c → ¬ (b.1 = c.1 + 1 ∨ c.1 = b.1 + 1) →
      spinProj n b * X c * spinProj n b = 0 := by
    intro b c hbc hfar
    have hkill : ∀ (K_op S_op : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ),
        casimirS2 n * S_op = S_op * casimirS2 n →
        (casimirS2 n * (casimirS2 n * K_op - K_op * casimirS2 n) -
          (casimirS2 n * K_op - K_op * casimirS2 n) * casimirS2 n =
          (2 : ℂ) • (casimirS2 n * K_op + K_op * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S_op)) →
        spinProj n b * (K_op * spinProj n c * K_op) * spinProj n b = 0 := by
      intro K_op S_op hS hdc
      have h0 := spinProj_mul_K_mul_spinProj_eq_zero K_op S_op hS hdc b c hbc hfar
      calc spinProj n b * (K_op * spinProj n c * K_op) * spinProj n b
          = (spinProj n b * K_op * spinProj n c) * (K_op * spinProj n b) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, zero_mul]
    dsimp only [X]
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hkill _ _ hS2_Sx hdc_x, hkill _ _ hS2_Sy hdc_y, hkill _ _ hS2_Sz hdc_z, add_zero, add_zero]

  have hblock : ∀ b c : Fin (n + 1),
      spinProj n b * X c * spinProj n b =
        (if c.1 = b.1 then (((b.1 * (b.1 + 1) : ℕ) : ℂ) / 4)
         else if c.1 + 1 = b.1 then
           ((b.1 : ℂ) * (((n + 1 : ℂ) ^ 2) - (b.1 : ℂ) ^ 2)) / (4 * (2 * (b.1 : ℂ) + 1))
         else if c.1 = b.1 + 1 then
           (((b.1 + 1 : ℂ)) * (((n + 1 : ℂ) ^ 2) - ((b.1 + 1 : ℂ)) ^ 2)) / (4 * (2 * (b.1 : ℂ) + 1))
         else 0) • spinProj n b := by
    intro b
    have hPi2 : spinProj n b * spinProj n b = spinProj n b := by rw [spinProj_mul_spinProj, if_pos rfl]
    have hsum1 : (∑ c : Fin (n + 1), spinProj n b * X c * spinProj n b) =
        (((n * (n + 2) : ℕ) : ℂ) / 4) • spinProj n b := by
      have hXsum : (∑ c : Fin (n + 1), X c) = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
        dsimp only [X]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_spinProj, mul_one]
        exact sum_K_sq n
      rw [← Finset.sum_mul, ← Finset.mul_sum, hXsum, mul_smul_comm, mul_one, smul_mul_assoc, hPi2]
    have hsum2 : (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b)) =
        ((((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * ((b.1 * (b.1 + 1) : ℕ) : ℂ) +
          (((n * (n + 2) : ℕ) : ℂ) / 2))) • spinProj n b := by
      have hS2sum : (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • spinProj n c) = casimirS2 n := by
        simpa using (casimirS2_pow_eq_sum_spinProj n 1).symm
      have hXsum2 : (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • X c) =
          ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • casimirS2 n + (((n * (n + 2) : ℕ) : ℂ) / 2) • 1 := by
        dsimp only [X]
        have h1 : ∀ K_op : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ,
            (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (K_op * spinProj n c * K_op)) =
              K_op * casimirS2 n * K_op := by
          intro K_op
          rw [← hS2sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun c _ => by simp only [mul_smul_comm, smul_mul_assoc])
        simp only [smul_add, Finset.sum_add_distrib, h1]
        exact sum_K_S2_K n
      calc (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b))
          = spinProj n b * (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • X c) * spinProj n b := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun c _ => by simp only [mul_smul_comm, smul_mul_assoc])
        _ = spinProj n b * (((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • casimirS2 n +
              (((n * (n + 2) : ℕ) : ℂ) / 2) • 1) * spinProj n b := by rw [hXsum2]
        _ = (((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * ((b.1 * (b.1 + 1) : ℕ) : ℂ) +
              (((n * (n + 2) : ℕ) : ℂ) / 2)) • spinProj n b := by
              simp only [Matrix.mul_add, mul_smul_comm, smul_mul_assoc, mul_one,
                spinProj_mul_casimirS2, hPi2, smul_smul, ← add_smul]
    let prev : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
      if h : 0 < b.1 then spinProj n b * X ⟨b.1 - 1, by omega⟩ * spinProj n b else 0
    let next : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
      if h : b.1 < n then spinProj n b * X ⟨b.1 + 1, by omega⟩ * spinProj n b else 0
    have hcol1 : (∑ c : Fin (n + 1), spinProj n b * X c * spinProj n b) =
        prev + spinProj n b * X b * spinProj n b + next := by
      have hterm : ∀ c : Fin (n + 1),
          spinProj n b * X c * spinProj n b =
            (if c.1 + 1 = b.1 then spinProj n b * X c * spinProj n b else 0) +
            (if c = b then spinProj n b * X c * spinProj n b else 0) +
            (if c.1 = b.1 + 1 then spinProj n b * X c * spinProj n b else 0) := by
        intro c
        by_cases h1 : c.1 + 1 = b.1
        · have h2 : c ≠ b := fun h => by subst h; omega
          have h3 : c.1 ≠ b.1 + 1 := by omega
          rw [if_pos h1, if_neg h2, if_neg h3, add_zero, add_zero]
        · by_cases h2 : c = b
          · subst h2; have h3 : c.1 ≠ c.1 + 1 := by omega
            rw [if_neg h1, if_pos rfl, if_neg h3, zero_add, add_zero]
          · by_cases h3 : c.1 = b.1 + 1
            · rw [if_neg h1, if_neg h2, if_pos h3, zero_add, zero_add]
            · rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
              exact hfar0 b c (Ne.symm h2) (by omega)
      rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · dsimp only [prev]
          by_cases hb0 : 0 < b.1
          · rw [dif_pos hb0]
            let c₀ : Fin (n + 1) := ⟨b.1 - 1, by omega⟩
            have hcongr : ∀ c : Fin (n + 1),
                (if c.1 + 1 = b.1 then spinProj n b * X c * spinProj n b else 0) =
                if c = c₀ then spinProj n b * X c * spinProj n b else 0 := by
              intro c; refine if_congr ⟨fun h => Fin.ext (by dsimp [c₀]; omega), fun h => by subst h; dsimp [c₀]; omega⟩ rfl rfl
            rw [Finset.sum_congr rfl (fun c _ => hcongr c), Finset.sum_ite_eq', if_pos (Finset.mem_univ c₀)]
          · rw [dif_neg hb0]
            refine Finset.sum_eq_zero (fun c _ => ?_)
            have hne : c.1 + 1 ≠ b.1 := by omega
            rw [if_neg hne]
        · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ b)]
      · dsimp only [next]
        by_cases hbn : b.1 < n
        · rw [dif_pos hbn]
          let c₀ : Fin (n + 1) := ⟨b.1 + 1, by omega⟩
          have hcongr : ∀ c : Fin (n + 1),
              (if c.1 = b.1 + 1 then spinProj n b * X c * spinProj n b else 0) =
              if c = c₀ then spinProj n b * X c * spinProj n b else 0 := by
            intro c; refine if_congr ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩ rfl rfl
          rw [Finset.sum_congr rfl (fun c _ => hcongr c), Finset.sum_ite_eq', if_pos (Finset.mem_univ c₀)]
        · rw [dif_neg hbn]
          refine Finset.sum_eq_zero (fun c _ => ?_)
          have hne : c.1 ≠ b.1 + 1 := by omega
          rw [if_neg hne]
    have hcol2 : (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b)) =
        (((b.1 : ℂ) - 1) * (b.1 : ℂ)) • prev +
        ((b.1 * (b.1 + 1) : ℕ) : ℂ) • (spinProj n b * X b * spinProj n b) +
        (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2)) • next := by
      have hterm : ∀ c : Fin (n + 1),
          ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b) =
            (if c.1 + 1 = b.1 then (((b.1 : ℂ) - 1) * (b.1 : ℂ)) • (spinProj n b * X c * spinProj n b) else 0) +
            (if c = b then ((b.1 * (b.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b) else 0) +
            (if c.1 = b.1 + 1 then (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2)) • (spinProj n b * X c * spinProj n b) else 0) := by
        intro c
        by_cases h1 : c.1 + 1 = b.1
        · have h2 : c ≠ b := fun h => by subst h; omega
          have h3 : c.1 ≠ b.1 + 1 := by omega
          rw [if_pos h1, if_neg h2, if_neg h3, add_zero, add_zero]
          congr 1
          have hb_eq : (b.1 : ℂ) = (c.1 : ℂ) + 1 := by exact_mod_cast h1.symm
          rw [hb_eq]; push_cast; ring
        · by_cases h2 : c = b
          · subst h2; have h3 : c.1 ≠ c.1 + 1 := by omega
            rw [if_neg h1, if_pos rfl, if_neg h3, zero_add, add_zero]
          · by_cases h3 : c.1 = b.1 + 1
            · rw [if_neg h1, if_neg h2, if_pos h3, zero_add, zero_add]
              congr 1
              have hc_eq : (c.1 : ℂ) = (b.1 : ℂ) + 1 := by exact_mod_cast h3
              push_cast; rw [hc_eq]; ring
            · rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
              rw [hfar0 b c (Ne.symm h2) (by omega), smul_zero]
      rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · dsimp only [prev]
          by_cases hb0 : 0 < b.1
          · rw [dif_pos hb0]
            let c₀ : Fin (n + 1) := ⟨b.1 - 1, by omega⟩
            have hcongr : ∀ c : Fin (n + 1),
                (if c.1 + 1 = b.1 then (((b.1 : ℂ) - 1) * (b.1 : ℂ)) • (spinProj n b * X c * spinProj n b) else 0) =
                if c = c₀ then (((b.1 : ℂ) - 1) * (b.1 : ℂ)) • (spinProj n b * X c * spinProj n b) else 0 := by
              intro c; refine if_congr ⟨fun h => Fin.ext (by dsimp [c₀]; omega), fun h => by subst h; dsimp [c₀]; omega⟩ rfl rfl
            rw [Finset.sum_congr rfl (fun c _ => hcongr c), Finset.sum_ite_eq', if_pos (Finset.mem_univ c₀)]
          · rw [dif_neg hb0, smul_zero]
            refine Finset.sum_eq_zero (fun c _ => ?_)
            have hne : c.1 + 1 ≠ b.1 := by omega
            rw [if_neg hne]
        · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ b)]
      · dsimp only [next]
        by_cases hbn : b.1 < n
        · rw [dif_pos hbn]
          let c₀ : Fin (n + 1) := ⟨b.1 + 1, by omega⟩
          have hcongr : ∀ c : Fin (n + 1),
              (if c.1 = b.1 + 1 then (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2)) • (spinProj n b * X c * spinProj n b) else 0) =
              if c = c₀ then (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2)) • (spinProj n b * X c * spinProj n b) else 0 := by
            intro c; refine if_congr ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩ rfl rfl
          rw [Finset.sum_congr rfl (fun c _ => hcongr c), Finset.sum_ite_eq', if_pos (Finset.mem_univ c₀)]
        · rw [dif_neg hbn, smul_zero]
          refine Finset.sum_eq_zero (fun c _ => ?_)
          have hne : c.1 ≠ b.1 + 1 := by omega
          rw [if_neg hne]
    rw [hcol1, hdiag b] at hsum1
    rw [hcol2, hdiag b] at hsum2
    have hdenom_ne : (4 * (2 * (b.1 : ℂ) + 1)) ≠ 0 := by
      have : (2 * b.1 + 1 : ℕ) ≠ 0 := by omega
      have hC : ((2 * b.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr this
      push_cast at hC
      exact mul_ne_zero (by norm_num) hC
    have hprev : prev = (((b.1 : ℂ) * (((n + 1 : ℂ) ^ 2) - (b.1 : ℂ) ^ 2)) /
        (4 * (2 * (b.1 : ℂ) + 1))) • spinProj n b := by
      ext p q
      have e1 := congrFun (congrFun hsum1 p) q
      have e2 := congrFun (congrFun hsum2 p) q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat] at e1 e2 ⊢
      have hlin : (4 * (2 * (b.1 : ℂ) + 1)) * prev p q =
          ((b.1 : ℂ) * (((n + 1 : ℂ) ^ 2) - (b.1 : ℂ) ^ 2)) * spinProj n b p q := by
        linear_combination 2 * (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2) * e1 - e2)
      rw [div_mul_eq_mul_div, eq_div_iff hdenom_ne]
      linear_combination hlin
    have hnext : next = ((((b.1 + 1 : ℂ)) * (((n + 1 : ℂ) ^ 2) - ((b.1 + 1 : ℂ)) ^ 2)) /
        (4 * (2 * (b.1 : ℂ) + 1))) • spinProj n b := by
      ext p q
      have e1 := congrFun (congrFun hsum1 p) q
      have e2 := congrFun (congrFun hsum2 p) q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat] at e1 e2 ⊢
      have hlin : (4 * (2 * (b.1 : ℂ) + 1)) * next p q =
          (((b.1 + 1 : ℂ)) * (((n + 1 : ℂ) ^ 2) - ((b.1 + 1 : ℂ)) ^ 2)) * spinProj n b p q := by
        linear_combination 2 * (e2 - ((b.1 : ℂ) - 1) * (b.1 : ℂ) * e1)
      rw [div_mul_eq_mul_div, eq_div_iff hdenom_ne]
      linear_combination hlin
    intro c
    by_cases hcb : c.1 = b.1
    · rw [if_pos hcb, show c = b from Fin.ext hcb]; exact hdiag b
    · rw [if_neg hcb]
      by_cases h1 : c.1 + 1 = b.1
      · rw [if_pos h1]
        have hb0 : 0 < b.1 := by omega
        have hc_eq : c = ⟨b.1 - 1, by omega⟩ := Fin.ext (show c.1 = b.1 - 1 by omega)
        rw [hc_eq]
        simpa [prev, hb0] using hprev
      · rw [if_neg h1]
        by_cases h2 : c.1 = b.1 + 1
        · rw [if_pos h2]
          have hbn : b.1 < n := by have := c.2; omega
          have hc_eq : c = ⟨b.1 + 1, by omega⟩ := Fin.ext (show c.1 = b.1 + 1 by omega)
          rw [hc_eq]
          simpa [next, hbn] using hnext
        · rw [if_neg h2, zero_smul]
          exact hfar0 b c (fun h => hcb (congrArg Fin.val h).symm) (by omega)

  have hXa_decomp : X a = ∑ b : Fin (n + 1), spinProj n b * X a * spinProj n b := by
    have hcomm_pi : ∀ b : Fin (n + 1), X a * spinProj n b = spinProj n b * X a :=
      fun b => comm_spinProj_of_comm_S2 (X a) (sum_K_spinProj_K_comm_S2 n a) b
    calc X a = (∑ b : Fin (n + 1), spinProj n b) * X a := by rw [sum_spinProj, one_mul]
      _ = ∑ b : Fin (n + 1), spinProj n b * X a := Finset.sum_mul _ _ _
      _ = ∑ b : Fin (n + 1), spinProj n b * X a * spinProj n b := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            have hPi2 : spinProj n b * spinProj n b = spinProj n b := by rw [spinProj_mul_spinProj, if_pos rfl]
            rw [Matrix.mul_assoc, hcomm_pi b, ← Matrix.mul_assoc, hPi2]

  unfold adjL
  have hPa_sum : (((n * (n + 2) : ℕ) : ℂ) / 2) • spinProj n a =
      ∑ b : Fin (n + 1), (if a.1 = b.1 then (((n * (n + 2) : ℕ) : ℂ) / 2) else 0) • spinProj n b := by
    have hcongr : ∀ b : Fin (n + 1),
        (if a.1 = b.1 then (((n * (n + 2) : ℕ) : ℂ) / 2) else 0) • spinProj n b =
        if b = a then (((n * (n + 2) : ℕ) : ℂ) / 2) • spinProj n b else 0 := by
      intro b; by_cases h : b = a
      · subst h; simp
      · have h' : a.1 ≠ b.1 := fun he => h (Fin.ext he.symm)
        simp [h, h']
    rw [Finset.sum_congr rfl (fun b _ => hcongr b), Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]
  rw [hPa_sum]
  change (∑ b : Fin (n + 1), (if a.1 = b.1 then (((n * (n + 2) : ℕ) : ℂ) / 2) else 0) • spinProj n b) -
      (2 : ℂ) • X a = _
  rw [hXa_decomp, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [hblock b a, smul_smul, ← sub_smul]
  congr 1
  unfold tridiagL
  by_cases h0 : a.1 = b.1
  · simp only [h0, ↓reduceIte]; push_cast; ring
  · simp only [h0, ↓reduceIte]
    by_cases h1 : a.1 + 1 = b.1
    · simp only [h1, ↓reduceIte, Rat.cast_div, Rat.cast_inv, Rat.cast_neg, Rat.cast_mul, Rat.cast_sub,
        Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, div_eq_mul_inv,
        mul_inv]
      ring
    · simp only [h1, ↓reduceIte]
      by_cases h2 : a.1 = b.1 + 1
      · simp only [h2, ↓reduceIte, Rat.cast_div, Rat.cast_inv, Rat.cast_neg, Rat.cast_mul, Rat.cast_sub,
          Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, div_eq_mul_inv,
          mul_inv]
        ring
      · simp only [h2, ↓reduceIte]; push_cast; ring

end PIQEC.Lower

-- === ScalarLP.lean ===

namespace PIQEC.Lower

def farkasCoeff {n : ℕ} (t : ℕ) (M : Fin (n + 1) → Fin (n + 1) → ℚ)
    (y0 y1 : ℚ) (y_det : Fin (n + 1) → ℚ) (lam_B : Fin (n + 1) → ℚ) (lam_sh : Fin (n + 1) → ℚ)
    (a : Fin (n + 1)) : ℚ :=
  (if a.1 = 0 then y0 else 0) + y1 +
    (∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 2 * t then
        y_det l * (M l a - if l = a then (1 / 2 : ℚ) else 0) else 0) -
    (∑ l : Fin (n + 1), if 2 * t < l.1 then
        lam_B l * (M l a - if l = a then (1 / 2 : ℚ) else 0) else 0) -
    (∑ l : Fin (n + 1), lam_sh l * M l a * (if a.1 % 2 = 0 then 1 else -1))

private lemma rat_cast_sum {α : Type*} (s : Finset α) (f : α → ℚ) :
    ((∑ a ∈ s, f a : ℚ) : ℝ) = ∑ a ∈ s, (f a : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, ih]

theorem scalar_lp_infeasible {n t : ℕ} (M : Fin (n + 1) → Fin (n + 1) → ℚ)
    (A : Fin (n + 1) → ℝ)
    (hA_nn : ∀ a, 0 ≤ A a)
    (hA0 : A ⟨0, Nat.zero_lt_succ n⟩ = 4 / ((n + 1 : ℕ) : ℝ))
    (hAsum : (∑ a : Fin (n + 1), A a) = 2)
    (hdet : ∀ l : Fin (n + 1), 1 ≤ l.1 → l.1 ≤ 2 * t →
      (∑ a : Fin (n + 1), (M l a : ℝ) * A a) = A l / 2)
    (hB : ∀ l : Fin (n + 1), 2 * t < l.1 →
      A l / 2 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * A a)
    (hsh : ∀ l : Fin (n + 1),
      0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a)
    (y0 y1 : ℚ) (y_det lam_B lam_sh : Fin (n + 1) → ℚ)
    (hlamB : ∀ l, 0 ≤ lam_B l)
    (hlamsh : ∀ l, 0 ≤ lam_sh l)
    (hrhs : y0 * (4 / ((n + 1 : ℕ) : ℚ)) + y1 * 2 < 0)
    (hcoeff : ∀ a, 0 ≤ farkasCoeff t M y0 y1 y_det lam_B lam_sh a) :
    False := by
  have hLHS_nn : 0 ≤ ∑ a : Fin (n + 1), (farkasCoeff t M y0 y1 y_det lam_B lam_sh a : ℝ) * A a :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (by exact_mod_cast hcoeff a) (hA_nn a))
  have hT0 : (∑ a : Fin (n + 1), ((if a.1 = 0 then y0 else 0 : ℚ) : ℝ) * A a) =
      (y0 : ℝ) * (4 / ((n + 1 : ℕ) : ℝ)) := by
    have heq : ∀ a : Fin (n + 1),
        ((if a.1 = 0 then y0 else 0 : ℚ) : ℝ) * A a =
          if a = ⟨0, Nat.zero_lt_succ n⟩ then (y0 : ℝ) * A a else 0 := by
      intro a
      by_cases h0 : a = ⟨0, Nat.zero_lt_succ n⟩
      · subst h0; simp
      · have hne : a.1 ≠ 0 := fun h => h0 (Fin.ext h)
        rw [if_neg hne, if_neg h0]
        simp
    simp_rw [heq]
    rw [Finset.sum_ite_eq' Finset.univ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)),
      if_pos (Finset.mem_univ _), hA0]
  have hT1 : (∑ a : Fin (n + 1), (y1 : ℝ) * A a) = (y1 : ℝ) * 2 := by
    rw [← Finset.mul_sum, hAsum]
  have hTdet :
      (∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 2 * t then
          (y_det l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    by_cases hl : 1 ≤ l.1 ∧ l.1 ≤ 2 * t
    · simp only [hl, and_self, ↓reduceIte]
      have hfactor :
          (∑ a : Fin (n + 1), (y_det l : ℝ) * ((M l a : ℝ) - if l = a then 1 / 2 else 0) * A a) =
          (y_det l : ℝ) * ((∑ a : Fin (n + 1), (M l a : ℝ) * A a) - A l / 2) := by
        have hsub :
            (∑ a : Fin (n + 1), (M l a : ℝ) * A a) - A l / 2 =
              ∑ a : Fin (n + 1), ((M l a : ℝ) - if l = a then 1 / 2 else 0) * A a := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
          rw [Finset.sum_ite_eq Finset.univ l]
          simp [div_eq_mul_inv, mul_comm]
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [hfactor, hdet l hl.1 hl.2, sub_self, mul_zero]
    · simp [hl]
  have hTB_nn :
      0 ≤ ∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1), if 2 * t < l.1 then
          (lam_B l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg (fun l _ => ?_)
    by_cases hl : 2 * t < l.1
    · simp only [hl, ↓reduceIte]
      have hfactor :
          (∑ a : Fin (n + 1), (lam_B l : ℝ) * ((M l a : ℝ) - if l = a then 1 / 2 else 0) * A a) =
          (lam_B l : ℝ) * ((∑ a : Fin (n + 1), (M l a : ℝ) * A a) - A l / 2) := by
        have hsub :
            (∑ a : Fin (n + 1), (M l a : ℝ) * A a) - A l / 2 =
              ∑ a : Fin (n + 1), ((M l a : ℝ) - if l = a then 1 / 2 else 0) * A a := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
          rw [Finset.sum_ite_eq Finset.univ l]
          simp [div_eq_mul_inv, mul_comm]
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [hfactor]
      exact mul_nonneg (by exact_mod_cast hlamB l) (sub_nonneg.mpr (hB l hl))
    · simp [hl]
  have hTsh_nn :
      0 ≤ ∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1),
          (lam_sh l : ℝ) * (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1)) * A a := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg (fun l _ => ?_)
    have hfactor :
        (∑ a : Fin (n + 1),
          (lam_sh l : ℝ) * (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a) =
        (lam_sh l : ℝ) *
          (∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [hfactor]
    exact mul_nonneg (by exact_mod_cast hlamsh l) (hsh l)
  have hexpand :
      (∑ a : Fin (n + 1), (farkasCoeff t M y0 y1 y_det lam_B lam_sh a : ℝ) * A a) =
      (y0 : ℝ) * (4 / ((n + 1 : ℕ) : ℝ)) + (y1 : ℝ) * 2 -
      (∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1), if 2 * t < l.1 then
          (lam_B l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a) -
      (∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1),
          (lam_sh l : ℝ) * (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1)) * A a) := by
    have hsplit :
        (∑ a : Fin (n + 1), (farkasCoeff t M y0 y1 y_det lam_B lam_sh a : ℝ) * A a) =
        (∑ a : Fin (n + 1), ((if a.1 = 0 then y0 else 0 : ℚ) : ℝ) * A a) +
        (∑ a : Fin (n + 1), (y1 : ℝ) * A a) +
        (∑ a : Fin (n + 1),
          (∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 2 * t then
            (y_det l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a) -
        (∑ a : Fin (n + 1),
          (∑ l : Fin (n + 1), if 2 * t < l.1 then
            (lam_B l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a) -
        (∑ a : Fin (n + 1),
          (∑ l : Fin (n + 1),
            (lam_sh l : ℝ) * (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1)) * A a) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      unfold farkasCoeff
      simp only [Rat.cast_add, Rat.cast_sub, rat_cast_sum, Rat.cast_mul]
      have hcast1 :
          ∑ x : Fin (n + 1),
            (((if 1 ≤ x.1 ∧ x.1 ≤ 2 * t then y_det x * (M x a - if x = a then 1 / 2 else 0) else 0 : ℚ) : ℝ)) =
          ∑ x : Fin (n + 1),
            if 1 ≤ x.1 ∧ x.1 ≤ 2 * t then (y_det x : ℝ) * ((M x a : ℝ) - if x = a then 1 / 2 else 0) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs <;> push_cast <;> rfl
      have hcast2 :
          ∑ x : Fin (n + 1),
            (((if 2 * t < x.1 then lam_B x * (M x a - if x = a then 1 / 2 else 0) else 0 : ℚ) : ℝ)) =
          ∑ x : Fin (n + 1),
            if 2 * t < x.1 then (lam_B x : ℝ) * ((M x a : ℝ) - if x = a then 1 / 2 else 0) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs <;> push_cast <;> rfl
      have hcast3 :
          ∑ x : Fin (n + 1),
            (lam_sh x : ℝ) * (M x a : ℝ) * (((if a.1 % 2 = 0 then (1 : ℚ) else -1 : ℚ) : ℝ)) =
          ∑ x : Fin (n + 1),
            (lam_sh x : ℝ) * (M x a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs <;> push_cast <;> rfl
      rw [hcast1, hcast2, hcast3]
      ring
    rw [hsplit, hT0, hT1, hTdet, add_zero]
  have hrhsR : (y0 : ℝ) * (4 / ((n + 1 : ℕ) : ℝ)) + (y1 : ℝ) * 2 < 0 := by
    have h : ((y0 * (4 / ((n + 1 : ℕ) : ℚ)) + y1 * 2 : ℚ) : ℝ) < 0 := by exact_mod_cast hrhs
    simpa using h
  linarith

end PIQEC.Lower

-- === SU2Enumerators.lean ===

namespace PIQEC.Lower

open Matrix

private lemma re_sum_c {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re :=
  map_sum Complex.reAddGroupHom f s

private lemma im_sum_c {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).im = ∑ a ∈ s, (f a).im :=
  map_sum Complex.imAddGroupHom f s

def hsInner {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℂ :=
  Matrix.trace (Xᴴ * Y)

lemma hsInner_self_re_nonneg {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    0 ≤ (hsInner X X).re ∧ (hsInner X X).im = 0 := by
  have h : hsInner X X = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((Complex.normSq (X j i) : ℝ) : ℂ) := by
    unfold hsInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [h]
  constructor
  · rw [re_sum_c]
    refine Finset.sum_nonneg (fun i _ => ?_)
    rw [re_sum_c]
    refine Finset.sum_nonneg (fun j _ => by simp [Complex.normSq_nonneg])
  · rw [im_sum_c]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [im_sum_c]
    exact Finset.sum_eq_zero (fun j _ => Complex.ofReal_im _)

def reshuffleOp {n : ℕ} (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun u v => ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), Ω (r, u) (s, v) * X s r

noncomputable def adjCasimir (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (((n * (n + 2) : ℕ) : ℂ) / 2) • X -
    (2 : ℂ) • (dickeJx n * X * dickeJx n + dickeJy n * X * dickeJy n + dickeJz n * X * dickeJz n)

lemma reshuffleOp_swapMat {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (swapMat (Fin (n + 1))) X = X := by
  ext u v
  simp only [reshuffleOp, swapMat, Matrix.of_apply]
  have hin : ∀ r : Fin (n + 1),
      (∑ s : Fin (n + 1), (if r = v ∧ u = s then (1 : ℂ) else 0) * X s r) =
        if r = v then X u r else 0 := by
    intro r; by_cases hr : r = v
    · subst hr; simp
    · simp [hr]
  simp_rw [hin]; simp

lemma reshuffleOp_add {n : ℕ} (Ω₁ Ω₂ : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (Ω₁ + Ω₂) X = reshuffleOp Ω₁ X + reshuffleOp Ω₂ X := by
  ext u v
  simp only [reshuffleOp, Matrix.add_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]

lemma reshuffleOp_sub {n : ℕ} (Ω₁ Ω₂ : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (Ω₁ - Ω₂) X = reshuffleOp Ω₁ X - reshuffleOp Ω₂ X := by
  ext u v
  simp only [reshuffleOp, Matrix.sub_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]

lemma reshuffleOp_smul {n : ℕ} (c : ℂ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (c • Ω) X = c • reshuffleOp Ω X := by
  ext u v
  simp only [reshuffleOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma reshuffleOp_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (∑ i ∈ s, f i) X = ∑ i ∈ s, reshuffleOp (f i) X := by
  induction s using Finset.cons_induction with
  | empty => ext u v; simp [reshuffleOp]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, reshuffleOp_add, ih]

lemma reshuffleOp_X_add {n : ℕ} (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp Ω (X + Y) = reshuffleOp Ω X + reshuffleOp Ω Y := by
  ext u v
  simp only [reshuffleOp, Matrix.add_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]

lemma reshuffleOp_kron1_conj {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A * reshuffleOp Ω X * A = reshuffleOp (kron 1 A * Ω * kron 1 A) X := by
  ext u v
  simp only [Matrix.mul_apply, reshuffleOp, kron, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hK : ∀ r s : Fin (n + 1),
      (∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1),
        (∑ y₁ : Fin (n + 1), ∑ y₂ : Fin (n + 1),
          ((if r = y₁ then (1 : ℂ) else 0) * A u y₂) * Ω (y₁, y₂) (x₁, x₂)) *
        ((if x₁ = s then (1 : ℂ) else 0) * A x₂ v)) =
      ∑ k₁ : Fin (n + 1), ∑ k₂ : Fin (n + 1), A u k₁ * Ω (r, k₁) (s, k₂) * A k₂ v := by
    intro r s
    have hinner1 : ∀ x₁ x₂ : Fin (n + 1),
        (∑ y₁ : Fin (n + 1), ∑ y₂ : Fin (n + 1),
          ((if r = y₁ then (1 : ℂ) else 0) * A u y₂) * Ω (y₁, y₂) (x₁, x₂)) =
        ∑ y₂ : Fin (n + 1), A u y₂ * Ω (r, y₂) (x₁, x₂) := by
      intro x₁ x₂
      have h0 : ∀ y₁ : Fin (n + 1),
          (∑ y₂ : Fin (n + 1), ((if r = y₁ then (1 : ℂ) else 0) * A u y₂) * Ω (y₁, y₂) (x₁, x₂)) =
          if r = y₁ then ∑ y₂ : Fin (n + 1), A u y₂ * Ω (r, y₂) (x₁, x₂) else 0 := by
        intro y₁; by_cases hy : r = y₁
        · subst hy; simp
        · simp [hy]
      simp_rw [h0]; simp
    simp_rw [hinner1]
    have hinner2 : ∀ x₁ : Fin (n + 1),
        (∑ x₂ : Fin (n + 1), (∑ y₂ : Fin (n + 1), A u y₂ * Ω (r, y₂) (x₁, x₂)) *
          ((if x₁ = s then (1 : ℂ) else 0) * A x₂ v)) =
        if x₁ = s then ∑ x₂ : Fin (n + 1), (∑ y₂ : Fin (n + 1), A u y₂ * Ω (r, y₂) (s, x₂)) * A x₂ v else 0 := by
      intro x₁; by_cases hx : x₁ = s
      · subst hx; simp
      · simp [hx]
    simp_rw [hinner2]
    rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hK]
  simp only [Finset.sum_mul, Finset.mul_sum]

  calc ∑ k₂, ∑ k₁, ∑ r, ∑ s, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v
      = ∑ k₂, ∑ r, ∑ k₁, ∑ s, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v :=
          Finset.sum_congr rfl (fun k₂ _ => Finset.sum_comm)
    _ = ∑ r, ∑ k₂, ∑ k₁, ∑ s, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v := Finset.sum_comm
    _ = ∑ r, ∑ k₂, ∑ s, ∑ k₁, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun k₂ _ => Finset.sum_comm))
    _ = ∑ r, ∑ s, ∑ k₂, ∑ k₁, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    _ = ∑ r, ∑ s, ∑ k₁, ∑ k₂, A u k₁ * Ω (r, k₁) (s, k₂) * A k₂ v * X s r :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => by ring))))

lemma adjCasimir_reshuffleOp {n : ℕ} (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adjCasimir n (reshuffleOp Ω X) = reshuffleOp (adjL n Ω) X := by
  unfold adjCasimir adjL Kx Ky Kz
  rw [reshuffleOp_sub, reshuffleOp_smul, reshuffleOp_smul, reshuffleOp_add, reshuffleOp_add,
    ← reshuffleOp_kron1_conj, ← reshuffleOp_kron1_conj, ← reshuffleOp_kron1_conj]

private lemma hsInner_adjCasimir_symm_aux {n : ℕ}
    (J1 J2 J3 X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (c : ℝ)
    (h1 : J1ᴴ = J1) (h2 : J2ᴴ = J2) (h3 : J3ᴴ = J3) :
    let op := fun Z => (c : ℂ) • Z - (2 : ℂ) • (J1 * Z * J1 + J2 * Z * J2 + J3 * Z * J3)
    hsInner X (op Y) = hsInner (op X) Y := by
  have hterm : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Aᴴ = A →
      Matrix.trace (Xᴴ * (A * Y * A)) = Matrix.trace ((A * X * A)ᴴ * Y) := by
    intro A hA
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA]
    have h1 : Xᴴ * (A * Y * A) = (Xᴴ * A * Y) * A := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have h2 : A * (Xᴴ * A * Y) = A * (Xᴴ * A) * Y := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  intro op
  dsimp only [op, hsInner]
  have hc : star ((c : ℂ)) = (c : ℂ) := by simp
  have h2s : star (2 : ℂ) = 2 := by simp
  rw [Matrix.mul_sub, mul_smul_comm, mul_smul_comm, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
    hterm J1 h1, hterm J2 h2, hterm J3 h3,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, hc, h2s,
    Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.add_mul, Matrix.add_mul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add]

lemma hsInner_adjCasimir_symm {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    hsInner X (adjCasimir n Y) = hsInner (adjCasimir n X) Y := by
  have h := hsInner_adjCasimir_symm_aux (dickeJx n) (dickeJy n) (dickeJz n) X Y
    (((n * (n + 2) : ℕ) : ℝ) / 2)
    (dickeJx_conjTranspose n) (dickeJy_conjTranspose n) (dickeJz_conjTranspose n)
  simpa [adjCasimir] using h

private lemma adjL_add {n : ℕ} (Ω₁ Ω₂ : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    adjL n (Ω₁ + Ω₂) = adjL n Ω₁ + adjL n Ω₂ := by
  unfold adjL
  simp only [smul_add, Matrix.mul_add, Matrix.add_mul]
  abel

private lemma adjL_smul {n : ℕ} (c : ℂ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    adjL n (c • Ω) = c • adjL n Ω := by
  unfold adjL
  simp only [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm c]

private lemma adjL_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    adjL n (∑ i ∈ s, f i) = ∑ i ∈ s, adjL n (f i) := by
  induction s using Finset.cons_induction with
  | empty => unfold adjL; simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, adjL_add, ih]

lemma hsInner_reshuffleOp {n : ℕ} (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    hsInner X (reshuffleOp Ω Y) = Matrix.trace (kron Y Xᴴ * Ω) := by
  unfold hsInner reshuffleOp
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, kron,
    Matrix.of_apply, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  calc ∑ u, ∑ v, ∑ r, ∑ s, star (X v u) * (Ω (r, v) (s, u) * Y s r)
      = ∑ u, ∑ v, ∑ s, ∑ r, star (X v u) * (Ω (r, v) (s, u) * Y s r) :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => Finset.sum_comm))
    _ = ∑ u, ∑ s, ∑ v, ∑ r, star (X v u) * (Ω (r, v) (s, u) * Y s r) :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = ∑ s, ∑ u, ∑ v, ∑ r, star (X v u) * (Ω (r, v) (s, u) * Y s r) := Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ r, ∑ v, Y s r * star (X v u) * Ω (r, v) (s, u) :=
          Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun u _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun v _ => by ring))))

theorem su2_scalar_lp_soundness {n t : ℕ} (code : IsAdmissiblePICode n t)
    (F M : Fin (n + 1) → Fin (n + 1) → ℚ)
    (polyC : Fin (n + 1) → Fin (2 * t + 1) → ℚ)
    (hF0 : ∀ a : Fin (n + 1), F ⟨0, Nat.zero_lt_succ n⟩ a = 1 / ((n + 1 : ℕ) : ℚ))
    (hFsum : ∀ a : Fin (n + 1), (∑ l : Fin (n + 1), F l a) = if (n - a.1) % 2 = 0 then 1 else -1)
    (hFeig : ∀ l b : Fin (n + 1),
      (∑ a : Fin (n + 1), F l a * tridiagL n b a) = ((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b)
    (hMdef : ∀ l a : Fin (n + 1), M l a = (if l.1 % 2 = 0 then 1 else -1) * F l a)
    (hMsq : ∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M l k * M k a) = if l = a then 1 else 0)
    (hMF : ∀ l a : Fin (n + 1),
      (∑ k : Fin (n + 1), M l k * F k a) = F l a * (if (n - a.1) % 2 = 0 then 1 else -1))
    (hpoly : ∀ l : Fin (n + 1), l.1 ≤ 2 * t → ∀ a : Fin (n + 1),
      F l a = ∑ k : Fin (2 * t + 1), polyC l k * (((a.1 * (a.1 + 1) : ℕ) : ℚ) ^ k.1)) :
    ∃ A : Fin (n + 1) → ℝ,
      (∀ a, 0 ≤ A a) ∧
      A ⟨0, Nat.zero_lt_succ n⟩ = 4 / ((n + 1 : ℕ) : ℝ) ∧
      (∑ a : Fin (n + 1), A a) = 2 ∧
      (∀ l : Fin (n + 1), 1 ≤ l.1 → l.1 ≤ 2 * t →
        (∑ a : Fin (n + 1), (M l a : ℝ) * A a) = A l / 2) ∧
      (∀ l : Fin (n + 1), 2 * t < l.1 →
        A l / 2 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * A a) ∧
      (∀ l : Fin (n + 1),
        0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a) := by
  obtain ⟨v₀, hv₀⟩ := exists_dickeEmbed_of_isSymmetric (code.sym 0)
  obtain ⟨v₁, hv₁⟩ := exists_dickeEmbed_of_isSymmetric (code.sym 1)
  let v : Fin 2 → Fin (n + 1) → ℂ := fun a => if a = 0 then v₀ else v₁
  have hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a := by
    intro a; fin_cases a <;> simpa [v] using ‹_›
  have hv_orth : ∀ a b : Fin 2, vecInner (v a) (v b) = if a = b then 1 else 0 := by
    intro a b
    unfold vecInner
    rw [← dickeEmbed_innerProd, hv a, hv b, code.orthonormal a b]
  let R (a b : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j => v a i * star (v b j)
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := R 0 0 + R 1 1
  have hP_herm : Pᴴ = P := by
    ext i j
    simp only [Matrix.conjTranspose_apply, P, R, Matrix.add_apply, Matrix.of_apply, star_add,
      star_mul', star_star]
    ring
  have hP_tr : Matrix.trace P = 2 := by
    have htrR : ∀ a : Fin 2, Matrix.trace (R a a) = 1 := by
      intro a
      have h := hv_orth a a
      simp only [↓reduceIte, vecInner] at h
      simp only [Matrix.trace, Matrix.diag, R, Matrix.of_apply]
      rw [← h]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    simp only [P, Matrix.trace_add, htrR]; norm_num
  have hP_sq : P * P = P := by
    have hRR : ∀ a b : Fin 2, R a a * R b b = if a = b then R a a else 0 := by
      intro a b
      ext i j
      simp only [Matrix.mul_apply, R, Matrix.of_apply]
      have hpull : (∑ k : Fin (n + 1), v a i * star (v a k) * (v b k * star (v b j))) =
          v a i * star (v b j) * vecInner (v a) (v b) := by
        unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hpull, hv_orth a b]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    simp only [P, Matrix.add_mul, Matrix.mul_add, hRR, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  let Ω (l : Fin (n + 1)) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
    ∑ a : Fin (n + 1), ((F l a : ℚ) : ℂ) • spinProj n a
  have hΩ_sum : (∑ l : Fin (n + 1), Ω l) = swapMat (Fin (n + 1)) := by
    dsimp only [Ω]
    rw [Finset.sum_comm]
    have hcol : ∀ a : Fin (n + 1),
        (∑ l : Fin (n + 1), ((F l a : ℚ) : ℂ) • spinProj n a) =
        swapMat (Fin (n + 1)) * spinProj n a := by
      intro a
      rw [← Finset.sum_smul, swapMat_mul_spinProj]
      congr 1
      have hF : (((∑ l : Fin (n + 1), F l a : ℚ) : ℂ)) =
          ((if (n - a.1) % 2 = 0 then (1 : ℚ) else -1 : ℚ) : ℂ) := by rw [hFsum a]
      have hcast : (((∑ l : Fin (n + 1), F l a : ℚ) : ℂ)) = ∑ l : Fin (n + 1), ((F l a : ℚ) : ℂ) := by
        simp [map_sum]
      rw [← hcast, hF]
      split_ifs <;> simp
    simp_rw [hcol, ← Finset.mul_sum, sum_spinProj, mul_one]
  have hΩ_eig : ∀ (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      adjCasimir n (reshuffleOp (Ω l) X) = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l) X := by
    intro l X
    rw [adjCasimir_reshuffleOp, ← reshuffleOp_smul]
    congr 1
    dsimp only [Ω]
    rw [adjL_sum]
    simp_rw [adjL_smul, adjL_spinProj, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_smul]
    congr 1
    have hq : (((∑ a : Fin (n + 1), F l a * tridiagL n b a : ℚ) : ℂ)) =
        ((((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b : ℚ) : ℂ) := by rw [hFeig l b]
    have hcast : (((∑ a : Fin (n + 1), F l a * tridiagL n b a : ℚ) : ℂ)) =
        ∑ a : Fin (n + 1), ((F l a : ℚ) : ℂ) * ((tridiagL n b a : ℚ) : ℂ) := by
      simp [map_sum]
    rw [← hcast, hq]
    simp
  have hT_sum : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      (∑ l : Fin (n + 1), reshuffleOp (Ω l) X) = X := by
    intro X
    rw [← reshuffleOp_sum, hΩ_sum, reshuffleOp_swapMat]
  have hT_orth : ∀ (l l' : Fin (n + 1)) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      l ≠ l' → hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) = 0 := by
    intro l l' X Y hne
    have h1 := hsInner_adjCasimir_symm (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y)
    rw [hΩ_eig l X, hΩ_eig l' Y] at h1
    have hL : hsInner (reshuffleOp (Ω l) X) (((l'.1 * (l'.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l') Y) =
        ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) * hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) := by
      unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hR : hsInner (((l.1 * (l.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) =
        ((l.1 * (l.1 + 1) : ℕ) : ℂ) * hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) := by
      unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      simp
    rw [hL, hR] at h1
    have hdiff : ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ) ≠ 0 := by
      intro hc
      have hnat : l'.1 * (l'.1 + 1) = l.1 * (l.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
      exact hne (Fin.ext (by nlinarith))
    have h0 : (((l'.1 * (l'.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)) *
        hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h0).resolve_left hdiff
  have hT_proj_inner : ∀ (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      hsInner X (reshuffleOp (Ω l) X) = hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l) X) := by
    intro l X
    have hsplit : hsInner X (reshuffleOp (Ω l) X) =
        ∑ l' : Fin (n + 1), hsInner (reshuffleOp (Ω l') X) (reshuffleOp (Ω l) X) := by
      have h1 : Xᴴ * reshuffleOp (Ω l) X =
          ∑ l' : Fin (n + 1), (reshuffleOp (Ω l') X)ᴴ * reshuffleOp (Ω l) X := by
        conv_lhs => arg 1; arg 1; rw [← hT_sum X]
        rw [Matrix.conjTranspose_sum, Finset.sum_mul]
      unfold hsInner
      rw [h1, Matrix.trace_sum]
    rw [hsplit]
    exact Finset.sum_eq_single l (fun l' _ hne => hT_orth l' l X X hne)
      (fun hm => (hm (Finset.mem_univ l)).elim)
  let A_c (l : Fin (n + 1)) : ℂ := Matrix.trace (kron P P * Ω l)
  let B_c (l : Fin (n + 1)) : ℂ := Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * Ω l))
  let A (l : Fin (n + 1)) : ℝ := (A_c l).re
  have hA_im : ∀ l : Fin (n + 1), (A_c l).im = 0 ∧ 0 ≤ A l := by
    intro l
    have heq : A_c l = hsInner (reshuffleOp (Ω l) P) (reshuffleOp (Ω l) P) := by
      dsimp only [A_c]
      rw [← hT_proj_inner l P, hsInner_reshuffleOp, hP_herm]
    dsimp only [A]
    rw [heq]
    exact ⟨(hsInner_self_re_nonneg _).2, (hsInner_self_re_nonneg _).1⟩
  have hA_eq : ∀ l : Fin (n + 1), A_c l = ((A l : ℝ) : ℂ) := by
    intro l
    apply Complex.ext
    · rfl
    · simp [(hA_im l).1]
  have hB_decomp : ∀ l : Fin (n + 1),
      B_c l =
        hsInner (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 0 0)) +
        hsInner (reshuffleOp (Ω l) (R 1 1)) (reshuffleOp (Ω l) (R 1 1)) +
        hsInner (reshuffleOp (Ω l) (R 0 1)) (reshuffleOp (Ω l) (R 0 1)) +
        hsInner (reshuffleOp (Ω l) (R 1 0)) (reshuffleOp (Ω l) (R 1 0)) := by
    intro l
    have hswap_R : ∀ a b : Fin 2, kron (R a b) (R a b)ᴴ = kron (R a a) (R b b) * swapMat (Fin (n + 1)) := by
      intro a b
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [kron, Matrix.mul_apply, Matrix.conjTranspose_apply, swapMat, R, Matrix.of_apply,
        Fintype.sum_prod_type, star_mul', star_star]
      have hin : ∀ k₁ : Fin (n + 1),
          (∑ k₂ : Fin (n + 1), (v a i₁ * star (v a k₁)) * (v b i₂ * star (v b k₂)) *
            (if k₁ = j₂ ∧ k₂ = j₁ then 1 else 0)) =
          if k₁ = j₂ then (v a i₁ * star (v a j₂)) * (v b i₂ * star (v b j₁)) else 0 := by
        intro k₁; by_cases hk : k₁ = j₂
        · subst hk; simp
        · simp [hk]
      simp_rw [hin]; simp; ring
    have hkron_sum : kron P P * swapMat (Fin (n + 1)) =
        kron (R 0 0) (R 0 0)ᴴ + kron (R 1 1) (R 1 1)ᴴ + kron (R 0 1) (R 0 1)ᴴ + kron (R 1 0) (R 1 0)ᴴ := by
      rw [hswap_R 0 0, hswap_R 1 1, hswap_R 0 1, hswap_R 1 0]
      dsimp only [P]
      simp only [kron_add_left, kron_add_right, Matrix.add_mul]; abel
    dsimp only [B_c]
    rw [← Matrix.mul_assoc, hkron_sum]
    simp only [Matrix.add_mul, Matrix.trace_add, ← hsInner_reshuffleOp, hT_proj_inner]
  have hB_ge_halfA : ∀ l : Fin (n + 1), A l / 2 ≤ (B_c l).re ∧ (B_c l).im = 0 := by
    intro l
    have hA_par : A_c l = hsInner (reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1))
        (reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1)) := by
      dsimp only [A_c]
      rw [← hP_herm, ← hsInner_reshuffleOp, hP_herm, hT_proj_inner l P]
      dsimp only [P]; rw [reshuffleOp_X_add]
    have hpar_id : ∀ U W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        hsInner U U + hsInner W W - ((1 : ℂ) / 2) * hsInner (U + W) (U + W) =
          ((1 : ℂ) / 2) * hsInner (U - W) (U - W) := by
      intro U W
      unfold hsInner
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul,
        Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
      ring
    have hdiff : B_c l - ((1 : ℂ) / 2) * A_c l =
        ((1 : ℂ) / 2) * hsInner (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1))
            (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1)) +
        hsInner (reshuffleOp (Ω l) (R 0 1)) (reshuffleOp (Ω l) (R 0 1)) +
        hsInner (reshuffleOp (Ω l) (R 1 0)) (reshuffleOp (Ω l) (R 1 0)) := by
      rw [hB_decomp l, hA_par]
      have hp := hpar_id (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 1 1))
      linear_combination hp
    have h1 := hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1))
    have h2 := hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 1))
    have h3 := hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 1 0))
    have hre_diff : 0 ≤ (B_c l - ((1 : ℂ) / 2) * A_c l).re := by
      rw [hdiff]
      simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero]
      linarith [h1.1, h2.1, h3.1]
    have him_B : (B_c l).im = 0 := by
      rw [hB_decomp l]
      simp only [Complex.add_im, (hsInner_self_re_nonneg _).2, add_zero]
    constructor
    · simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero] at hre_diff
      dsimp only [A]; linarith
    · exact him_B
  have hMA : ∀ l : Fin (n + 1), (∑ a : Fin (n + 1), (M l a : ℝ) * A a) = (B_c l).re := by
    intro l
    have hC : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * A_c a) = B_c l := by
      dsimp only [A_c, B_c, Ω]
      have hL : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * Matrix.trace (kron P P * ∑ b : Fin (n + 1), ((F a b : ℚ) : ℂ) • spinProj n b)) =
          Matrix.trace (kron P P * ∑ b : Fin (n + 1), (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * ((F a b : ℚ) : ℂ)) • spinProj n b) := by
        simp only [Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul,
          smul_eq_mul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by ring))
      rw [hL]
      congr 1; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [mul_smul_comm, swapMat_mul_spinProj, smul_smul]
      congr 1
      have hq : (((∑ a : Fin (n + 1), M l a * F a b : ℚ) : ℂ)) =
          ((F l b * (if (n - b.1) % 2 = 0 then (1 : ℚ) else -1) : ℚ) : ℂ) := by rw [hMF l b]
      have hcast : (((∑ a : Fin (n + 1), M l a * F a b : ℚ) : ℂ)) =
          ∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * ((F a b : ℚ) : ℂ) := by simp [map_sum]
      rw [← hcast, hq]
      split_ifs <;> simp
    have hre := congrArg Complex.re hC
    rw [re_sum_c] at hre
    have hterm : ∀ a : Fin (n + 1), (((M l a : ℚ) : ℂ) * A_c a).re = (M l a : ℝ) * A a := by
      intro a
      rw [hA_eq a]
      have hcast : ((M l a : ℚ) : ℂ) = (((M l a : ℝ) : ℂ)) := by simp
      rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hterm] at hre
    exact hre
  have hsh : ∀ l : Fin (n + 1),
      0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a := by
    intro l
    have hC : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * A_c a) =
        Matrix.trace (kron P P * spinProj n l) := by
      dsimp only [A_c, Ω]
      have hL :
          (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) *
            Matrix.trace (kron P P * ∑ b : Fin (n + 1), ((F a b : ℚ) : ℂ) • spinProj n b)) =
          Matrix.trace (kron P P * ∑ b : Fin (n + 1),
            (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (((if a.1 % 2 = 0 then (1 : ℚ) else -1) * F a b : ℚ) : ℂ)) • spinProj n b) := by
        simp only [Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul,
          smul_eq_mul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by split_ifs <;> simp <;> ring))
      rw [hL]
      congr 1; congr 1
      have hcol : ∀ b : Fin (n + 1),
          (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (((if a.1 % 2 = 0 then (1 : ℚ) else -1) * F a b : ℚ) : ℂ)) =
            if l = b then 1 else 0 := by
        intro b
        have h1 : ∀ a : Fin (n + 1), ((if a.1 % 2 = 0 then (1 : ℚ) else -1) * F a b) = M a b :=
          fun a => (hMdef a b).symm
        simp_rw [h1]
        have hq : (((∑ a : Fin (n + 1), M l a * M a b : ℚ) : ℂ)) =
            ((if l = b then (1 : ℚ) else 0 : ℚ) : ℂ) := by rw [hMsq l b]
        have hcast : (((∑ a : Fin (n + 1), M l a * M a b : ℚ) : ℂ)) =
            ∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * ((M a b : ℚ) : ℂ) := by simp [map_sum]
        rw [← hcast, hq]
        split_ifs <;> simp
      simp_rw [hcol, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ l)]
    have hPi_nn : 0 ≤ (Matrix.trace (kron P P * spinProj n l)).re := by
      have hPi_eq : Matrix.trace (kron P P * spinProj n l) =
          ∑ a : Fin 2, ∑ b : Fin 2,
            vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
              ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
        have hPi2 : spinProj n l * spinProj n l = spinProj n l := by rw [spinProj_mul_spinProj, if_pos rfl]
        have hsingle : ∀ a b : Fin 2,
            Matrix.trace (kron (R a a) (R b b) * spinProj n l) =
              vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
          intro a b
          have hgen : ∀ (Q : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ),
              Matrix.trace (kron (R a a) (R b b) * Q) =
                vecInner (fun p => v a p.1 * v b p.2) (Q.mulVec (fun p => v a p.1 * v b p.2)) := by
            intro Q
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron, R, Matrix.of_apply,
              vecInner, Matrix.mulVec, dotProduct, star_mul']
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
          have hmv : vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
              ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) =
              vecInner (fun p => v a p.1 * v b p.2) ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
            calc vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                    ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                = vecInner ((spinProj n l)ᴴ.mulVec (fun p => v a p.1 * v b p.2))
                    ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by rw [spinProj_conjTranspose]
              _ = vecInner (fun p => v a p.1 * v b p.2)
                    ((spinProj n l).mulVec ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))) :=
                    (vecInner_mulVec (spinProj n l) _ _).symm
              _ = vecInner (fun p => v a p.1 * v b p.2) ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
                    rw [Matrix.mulVec_mulVec, hPi2]
          rw [hmv]
          exact hgen (spinProj n l)
        have hP_kron : kron P P =
            kron (R 0 0) (R 0 0) + kron (R 0 0) (R 1 1) + kron (R 1 1) (R 0 0) + kron (R 1 1) (R 1 1) := by
          dsimp only [P]; simp only [kron_add_left, kron_add_right]; abel
        rw [hP_kron]
        simp only [Matrix.add_mul, Matrix.trace_add, hsingle]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
      rw [hPi_eq, re_sum_c]
      refine Finset.sum_nonneg (fun a _ => ?_)
      rw [re_sum_c]
      refine Finset.sum_nonneg (fun b _ => ?_)
      unfold vecInner
      rw [re_sum_c]
      refine Finset.sum_nonneg (fun p _ => ?_)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hre := congrArg Complex.re hC
    rw [re_sum_c] at hre
    have hterm : ∀ a : Fin (n + 1),
        (((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * A_c a).re =
          (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a := by
      intro a
      rw [hA_eq a]
      have hcast : ((M l a : ℚ) : ℂ) = (((M l a : ℝ) : ℂ)) := by simp
      rw [hcast]
      split_ifs <;> simp [← Complex.ofReal_mul]
    simp_rw [hterm] at hre
    linarith
  refine ⟨A, fun a => (hA_im a).2, ?_, ?_, ?_, ?_, hsh⟩
  · have hΩ0 : Ω ⟨0, Nat.zero_lt_succ n⟩ = (1 / ((n + 1 : ℕ) : ℂ)) • 1 := by
      dsimp only [Ω]
      have h1 : ∀ a : Fin (n + 1), ((F ⟨0, Nat.zero_lt_succ n⟩ a : ℚ) : ℂ) = 1 / ((n + 1 : ℕ) : ℂ) := by
        intro a; rw [hF0 a]; simp
      simp_rw [h1, ← Finset.smul_sum, sum_spinProj]
    have hA0_c : A_c ⟨0, Nat.zero_lt_succ n⟩ = 4 / ((n + 1 : ℕ) : ℂ) := by
      dsimp only [A_c]
      rw [hΩ0, mul_smul_comm, mul_one, Matrix.trace_smul, kron_trace, hP_tr, smul_eq_mul]
      ring
    have hre := congrArg Complex.re hA0_c
    dsimp only [A]
    rw [hre]
    have hcast : (4 / ((n + 1 : ℕ) : ℂ)) = ((4 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by simp
    rw [hcast, Complex.ofReal_re]
  · have hsum_c : (∑ l : Fin (n + 1), A_c l) = 2 := by
      dsimp only [A_c]
      rw [← Matrix.trace_sum, ← Finset.mul_sum, hΩ_sum, Matrix.trace_mul_comm,
        trace_swapMat_mul_kron, hP_sq, hP_tr]
    have hre := congrArg Complex.re hsum_c
    rw [re_sum_c] at hre
    simpa [A] using hre
  · intro l _ hl
    rw [hMA l]
    have hΩ_poly : Ω l = ∑ k : Fin (2 * t + 1), ((polyC l k : ℚ) : ℂ) • (casimirS2 n) ^ k.1 := by
      dsimp only [Ω]
      simp_rw [casimirS2_pow_eq_sum_spinProj, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_smul]
      congr 1
      have hq := congrArg (Rat.cast (K := ℂ)) (hpoly l hl a)
      simpa [map_sum] using hq
    have hB_eq : B_c l = ((1 : ℂ) / 2) * A_c l := by
      dsimp only [B_c, A_c]
      rw [hΩ_poly]
      simp only [Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hk_le : k.1 ≤ 2 * t := Nat.lt_succ_iff.mp k.2
      have hcomp := trace_swap_mul_casimirS2_pow code v hv k.1 hk_le
      have hP_def : P = Matrix.of fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j) := by
        ext i j; rfl
      rw [← hP_def] at hcomp
      rw [hcomp]; ring
    have hre := congrArg Complex.re hB_eq
    rw [hre, hA_eq l]
    have hcast : ((1 : ℂ) / 2) * ((A l : ℝ) : ℂ) = ((A l / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  · intro l _
    rw [hMA l]
    exact (hB_ge_halfA l).1

theorem su2_scalar_ineqs_of_P {n t : ℕ} (code : IsAdmissiblePICode n t)
    (v : Fin 2 → Fin (n + 1) → ℂ) (hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a)
    (F M : Fin (n + 1) → Fin (n + 1) → ℚ)
    (hFsum : ∀ a : Fin (n + 1), (∑ l : Fin (n + 1), F l a) = if (n - a.1) % 2 = 0 then 1 else -1)
    (hFeig : ∀ l b : Fin (n + 1),
      (∑ a : Fin (n + 1), F l a * tridiagL n b a) = ((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b)
    (hMdef : ∀ l a : Fin (n + 1), M l a = (if l.1 % 2 = 0 then 1 else -1) * F l a)
    (hMsq : ∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M l k * M k a) = if l = a then 1 else 0)
    (hMF : ∀ l a : Fin (n + 1),
      (∑ k : Fin (n + 1), M l k * F k a) = F l a * (if (n - a.1) % 2 = 0 then 1 else -1)) :
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
    let A : Fin (n + 1) → ℝ := fun l =>
      ∑ a : Fin (n + 1), (F l a : ℝ) * (Matrix.trace (kron P P * spinProj n a)).re
    (∀ l, 0 ≤ A l) ∧
    (∀ l, A l / 2 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * A a) ∧
    (∀ l, 0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a) := by
  intro P A
  have hv_orth : ∀ a b : Fin 2, vecInner (v a) (v b) = if a = b then 1 else 0 := by
    intro a b
    unfold vecInner
    rw [← dickeEmbed_innerProd, hv a, hv b, code.orthonormal a b]
  let R (a b : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j => v a i * star (v b j)
  have hP_eq : P = R 0 0 + R 1 1 := by ext i j; rfl
  have hP_herm : Pᴴ = P := by
    ext i j; simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, star_add, star_mul',
      star_star]; ring
  let Ω (l : Fin (n + 1)) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
    ∑ a : Fin (n + 1), ((F l a : ℚ) : ℂ) • spinProj n a
  have hΩ_sum : (∑ l : Fin (n + 1), Ω l) = swapMat (Fin (n + 1)) := by
    dsimp only [Ω]; rw [Finset.sum_comm]
    have hcol : ∀ a : Fin (n + 1),
        (∑ l : Fin (n + 1), ((F l a : ℚ) : ℂ) • spinProj n a) =
        swapMat (Fin (n + 1)) * spinProj n a := by
      intro a
      rw [← Finset.sum_smul, swapMat_mul_spinProj]; congr 1
      have hF : (((∑ l : Fin (n + 1), F l a : ℚ) : ℂ)) =
          ((if (n - a.1) % 2 = 0 then (1 : ℚ) else -1 : ℚ) : ℂ) := by rw [hFsum a]
      have hcast : (((∑ l : Fin (n + 1), F l a : ℚ) : ℂ)) = ∑ l : Fin (n + 1), ((F l a : ℚ) : ℂ) := by
        simp
      rw [← hcast, hF]; split_ifs <;> simp
    simp_rw [hcol, ← Finset.mul_sum, sum_spinProj, mul_one]
  have hΩ_eig : ∀ (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      adjCasimir n (reshuffleOp (Ω l) X) = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l) X := by
    intro l X
    rw [adjCasimir_reshuffleOp, ← reshuffleOp_smul]; congr 1
    dsimp only [Ω]; rw [adjL_sum]
    simp_rw [adjL_smul, adjL_spinProj, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_smul]; congr 1
    have hq : (((∑ a : Fin (n + 1), F l a * tridiagL n b a : ℚ) : ℂ)) =
        ((((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b : ℚ) : ℂ) := by rw [hFeig l b]
    have hcast : (((∑ a : Fin (n + 1), F l a * tridiagL n b a : ℚ) : ℂ)) =
        ∑ a : Fin (n + 1), ((F l a : ℚ) : ℂ) * ((tridiagL n b a : ℚ) : ℂ) := by simp
    rw [← hcast, hq]; simp
  have hT_sum : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      (∑ l : Fin (n + 1), reshuffleOp (Ω l) X) = X := by
    intro X; rw [← reshuffleOp_sum, hΩ_sum, reshuffleOp_swapMat]
  have hT_orth : ∀ (l l' : Fin (n + 1)) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      l ≠ l' → hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) = 0 := by
    intro l l' X Y hne
    have h1 := hsInner_adjCasimir_symm (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y)
    rw [hΩ_eig l X, hΩ_eig l' Y] at h1
    have hL : hsInner (reshuffleOp (Ω l) X) (((l'.1 * (l'.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l') Y) =
        ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) * hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) := by
      unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hR : hsInner (((l.1 * (l.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) =
        ((l.1 * (l.1 + 1) : ℕ) : ℂ) * hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) := by
      unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; simp
    rw [hL, hR] at h1
    have hdiff : ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ) ≠ 0 := by
      intro h0
      have heq : l'.1 * (l'.1 + 1) = l.1 * (l.1 + 1) := Nat.cast_injective (sub_eq_zero.mp h0)
      exact hne (Fin.ext (by nlinarith))
    exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hdiff
  have hT_quad : ∀ (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      hsInner X (reshuffleOp (Ω l) X) = hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l) X) := by
    intro l X
    have hsplit : hsInner X (reshuffleOp (Ω l) X) =
        ∑ l' : Fin (n + 1), hsInner (reshuffleOp (Ω l') X) (reshuffleOp (Ω l) X) := by
      have h1 : Xᴴ * reshuffleOp (Ω l) X =
          ∑ l' : Fin (n + 1), (reshuffleOp (Ω l') X)ᴴ * reshuffleOp (Ω l) X := by
        conv_lhs => arg 1; arg 1; rw [← hT_sum X]
        rw [Matrix.conjTranspose_sum, Finset.sum_mul]
      unfold hsInner; rw [h1, Matrix.trace_sum]
    rw [hsplit]
    exact Finset.sum_eq_single l (fun l' _ hne => hT_orth l' l X X hne)
      (fun hm => (hm (Finset.mem_univ l)).elim)
  let A_c (l : Fin (n + 1)) : ℂ := Matrix.trace (kron P P * Ω l)
  let B_c (l : Fin (n + 1)) : ℂ := Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * Ω l))
  have hA_eq_re : ∀ l : Fin (n + 1), A l = (A_c l).re := by
    intro l; dsimp only [A, A_c, Ω]
    rw [Matrix.mul_sum, Matrix.trace_sum, re_sum_c]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hcast : ((F l a : ℚ) : ℂ) = (((F l a : ℝ) : ℂ)) := by simp
    rw [hcast, Complex.re_ofReal_mul]
  have hA_quad : ∀ l : Fin (n + 1), A_c l = hsInner (reshuffleOp (Ω l) P) (reshuffleOp (Ω l) P) := by
    intro l; dsimp only [A_c]
    rw [← hT_quad l P, hsInner_reshuffleOp, hP_herm]
  have hA_im : ∀ l : Fin (n + 1), (A_c l).im = 0 ∧ 0 ≤ (A_c l).re := by
    intro l; rw [hA_quad l]
    exact ⟨(hsInner_self_re_nonneg _).2, (hsInner_self_re_nonneg _).1⟩
  have hB_quad : ∀ l : Fin (n + 1), B_c l =
      hsInner (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 0 0)) +
      hsInner (reshuffleOp (Ω l) (R 0 1)) (reshuffleOp (Ω l) (R 0 1)) +
      hsInner (reshuffleOp (Ω l) (R 1 0)) (reshuffleOp (Ω l) (R 1 0)) +
      hsInner (reshuffleOp (Ω l) (R 1 1)) (reshuffleOp (Ω l) (R 1 1)) := by
    intro l; dsimp only [B_c]
    have hkron : kron P P =
        kron (R 0 0) (R 0 0) + kron (R 0 0) (R 1 1) + kron (R 1 1) (R 0 0) + kron (R 1 1) (R 1 1) := by
      rw [hP_eq]; simp only [kron_add_left, kron_add_right]; abel
    have hterm : ∀ a b : Fin 2,
        Matrix.trace (kron (R a a) (R b b) * (swapMat (Fin (n + 1)) * Ω l)) =
        hsInner (R a b) (reshuffleOp (Ω l) (R a b)) := by
      intro a b
      have h1 : (R a b)ᴴ = R b a := by
        ext i j; simp [R, Matrix.conjTranspose_apply, mul_comm]
      have h2 : kron (R a a) (R b b) * swapMat (Fin (n + 1)) = kron (R a b) (R b a) := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        rw [Matrix.mul_apply]
        let k₀ : TwoCopyIdx n := (j2, j1)
        rw [Finset.sum_eq_single k₀]
        · simp only [kron, swapMat, R, Matrix.of_apply, k₀, and_self, ↓reduceIte, mul_one]; ring
        · intro ⟨x, y⟩ _ hne
          have : ¬ (x = j2 ∧ y = j1) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          simp only [swapMat, Matrix.of_apply, this, ↓reduceIte, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [← Matrix.mul_assoc, h2, ← h1, hsInner_reshuffleOp]
    rw [hkron]
    simp only [Matrix.add_mul, Matrix.trace_add, hterm, hT_quad]
  have hB_ge_halfA : ∀ l : Fin (n + 1), A l / 2 ≤ (B_c l).re ∧ (B_c l).im = 0 := by
    intro l
    have hlin : reshuffleOp (Ω l) P = reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1) := by
      ext u v; simp only [reshuffleOp, Matrix.of_apply, hP_eq, Matrix.add_apply, mul_add,
        Finset.sum_add_distrib]
    have hcs : (hsInner (reshuffleOp (Ω l) P) (reshuffleOp (Ω l) P)).re ≤
        2 * ((hsInner (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 0 0))).re +
             (hsInner (reshuffleOp (Ω l) (R 1 1)) (reshuffleOp (Ω l) (R 1 1))).re) := by
      have hdiff : hsInner (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1))
          (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1)) +
          hsInner (reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1))
          (reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1)) =
          (2 : ℂ) * (hsInner (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 0 0)) +
                     hsInner (reshuffleOp (Ω l) (R 1 1)) (reshuffleOp (Ω l) (R 1 1))) := by
        unfold hsInner
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
        ring
      have hre := congrArg Complex.re hdiff
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
      have hnn := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1))).1
      rw [hlin]; linarith
    have hnn01 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 1))).1
    have hnn10 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 1 0))).1
    have him00 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 0))).2
    have him01 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 1))).2
    have him10 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 1 0))).2
    have him11 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 1 1))).2
    rw [hB_quad l, hA_eq_re l, hA_quad l]
    constructor
    · simp only [Complex.add_re]; linarith
    · simp only [Complex.add_im, him00, him01, him10, him11, add_zero]
  have hA_eq : ∀ l : Fin (n + 1), A_c l = ((A l : ℝ) : ℂ) := fun l =>
    Complex.ext (hA_eq_re l).symm (hA_im l).1
  have hMA : ∀ l : Fin (n + 1), (∑ a : Fin (n + 1), (M l a : ℝ) * A a) = (B_c l).re := by
    intro l
    have hΩ_swap : swapMat (Fin (n + 1)) * Ω l = ∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) • Ω a := by
      dsimp only [Ω]
      rw [Matrix.mul_sum]
      simp_rw [mul_smul_comm, swapMat_mul_spinProj, smul_smul, Finset.smul_sum, smul_smul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.sum_smul]; congr 1
      have hq : (((∑ k : Fin (n + 1), M l k * F k b : ℚ) : ℂ)) =
          ((F l b * (if (n - b.1) % 2 = 0 then (1 : ℚ) else -1) : ℚ) : ℂ) := by rw [hMF l b]
      have hcast : (((∑ k : Fin (n + 1), M l k * F k b : ℚ) : ℂ)) =
          ∑ k : Fin (n + 1), ((M l k : ℚ) : ℂ) * ((F k b : ℚ) : ℂ) := by simp
      rw [hcast] at hq
      rw [hq]; push_cast; split_ifs <;> simp [mul_comm]
    have hC : B_c l = ∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * A_c a := by
      dsimp only [B_c, A_c]
      rw [hΩ_swap, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hre := congrArg Complex.re hC
    rw [re_sum_c] at hre
    rw [hre]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hA_eq a]
    have hcast : ((M l a : ℚ) : ℂ) = (((M l a : ℝ) : ℂ)) := by simp
    rw [hcast, Complex.re_ofReal_mul]; simp
  have hsh : ∀ l : Fin (n + 1),
      0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a := by
    intro l
    have hΩ_inv : (∑ a : Fin (n + 1), (((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1)) • Ω a) =
        spinProj n l := by
      dsimp only [Ω]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single l]
      · rw [← Finset.sum_smul]
        have h1 : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) *
            ((F a l : ℚ) : ℂ)) = 1 := by
          have hterm : ∀ a : Fin (n + 1),
              ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * ((F a l : ℚ) : ℂ) =
              ((M l a * M a l : ℚ) : ℂ) := by
            intro a; rw [hMdef a l]; push_cast; split_ifs <;> ring
          simp_rw [hterm]
          have hsum : (∑ a : Fin (n + 1), ((M l a * M a l : ℚ) : ℂ)) =
              (((∑ a : Fin (n + 1), M l a * M a l : ℚ) : ℂ)) := by simp [map_sum]
          rw [hsum, hMsq l l]; simp
        rw [h1, one_smul]
      · intro b _ hne
        rw [← Finset.sum_smul]
        have h0 : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) *
            ((F a b : ℚ) : ℂ)) = 0 := by
          have hterm : ∀ a : Fin (n + 1),
              ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * ((F a b : ℚ) : ℂ) =
              ((M l a * M a b : ℚ) : ℂ) := by
            intro a; rw [hMdef a b]; push_cast; split_ifs <;> ring
          simp_rw [hterm]
          have hsum : (∑ a : Fin (n + 1), ((M l a * M a b : ℚ) : ℂ)) =
              (((∑ a : Fin (n + 1), M l a * M a b : ℚ) : ℂ)) := by simp [map_sum]
          rw [hsum, hMsq l b, if_neg hne.symm]; simp
        rw [h0, zero_smul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hC : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * A_c a) =
        Matrix.trace (kron P P * spinProj n l) := by
      dsimp only [A_c]
      rw [← hΩ_inv, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hPi_nn : 0 ≤ (Matrix.trace (kron P P * spinProj n l)).re := by
      have hPi_eq : Matrix.trace (kron P P * spinProj n l) =
          ∑ a : Fin 2, ∑ b : Fin 2,
            vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
              ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
        have hPi2 : spinProj n l * spinProj n l = spinProj n l := by rw [spinProj_mul_spinProj]; simp
        have hsingle : ∀ a b : Fin 2,
            Matrix.trace (kron (R a a) (R b b) * spinProj n l) =
              vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
          intro a b
          have hgen : ∀ Q : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ,
              Matrix.trace (kron (R a a) (R b b) * Q) =
                vecInner (fun p => v a p.1 * v b p.2) (Q.mulVec (fun p => v a p.1 * v b p.2)) := by
            intro Q
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron, R, Matrix.of_apply,
              vecInner, Matrix.mulVec, dotProduct, star_mul']
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
          have hmv : vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
              ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) =
              vecInner (fun p => v a p.1 * v b p.2) ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
            calc vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                    ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                = vecInner ((spinProj n l)ᴴ.mulVec (fun p => v a p.1 * v b p.2))
                    ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by rw [spinProj_conjTranspose]
              _ = vecInner (fun p => v a p.1 * v b p.2)
                    ((spinProj n l).mulVec ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))) :=
                    (vecInner_mulVec (spinProj n l) _ _).symm
              _ = vecInner (fun p => v a p.1 * v b p.2) ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
                    rw [Matrix.mulVec_mulVec, hPi2]
          rw [hmv]
          exact hgen (spinProj n l)
        have hP_kron : kron P P =
            kron (R 0 0) (R 0 0) + kron (R 0 0) (R 1 1) + kron (R 1 1) (R 0 0) + kron (R 1 1) (R 1 1) := by
          rw [hP_eq]; simp only [kron_add_left, kron_add_right]; abel
        rw [hP_kron]
        simp only [Matrix.add_mul, Matrix.trace_add, hsingle]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
      rw [hPi_eq, re_sum_c]
      refine Finset.sum_nonneg (fun a _ => ?_)
      rw [re_sum_c]
      refine Finset.sum_nonneg (fun b _ => ?_)
      unfold vecInner; rw [re_sum_c]
      refine Finset.sum_nonneg (fun p _ => ?_)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hre := congrArg Complex.re hC
    rw [re_sum_c] at hre
    have hterm : ∀ a : Fin (n + 1),
        (((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * A_c a).re =
          (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a := by
      intro a; rw [hA_eq a]
      have hcast : ((M l a : ℚ) : ℂ) = (((M l a : ℝ) : ℂ)) := by simp
      rw [hcast]; split_ifs <;> simp [← Complex.ofReal_mul]
    simp_rw [hterm] at hre
    linarith
  exact ⟨fun l => by rw [hA_eq_re l]; exact (hA_im l).2,
    fun l => by rw [hMA l]; exact (hB_ge_halfA l).1, hsh⟩

end PIQEC.Lower

-- === ScalarLPCheck.lean ===

namespace PIQEC.Lower

def sumFinZ (m : ℕ) (f : Fin m → ℤ) : ℤ :=
  (List.finRange m).foldl (fun acc x => acc + f x) 0

lemma sumFinZ_eq (m : ℕ) (f : Fin m → ℤ) : sumFinZ m f = ∑ x : Fin m, f x := by
  unfold sumFinZ
  have hfold : ∀ (l : List (Fin m)) (init : ℤ),
      l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [hfold, zero_add]
  change ((List.finRange m : Multiset (Fin m)).map f).sum = _
  rfl

def MIntOfF {n : ℕ} (FInt : Fin (n + 1) → Fin (n + 1) → ℤ) (l a : Fin (n + 1)) : ℤ :=
  if l.1 % 2 = 0 then FInt l a else -FInt l a

def farkasCoeffZ {n : ℕ} (DF Dy : ℤ)
    (FInt : Fin (n + 1) → Fin (n + 1) → ℤ)
    (y0Z y1Z : ℤ) (yDetZ lamBZ lamShZ : Fin (n + 1) → ℤ)
    (a : Fin (n + 1)) : ℤ :=
  let MInt := MIntOfF FInt
  2 * DF * ((if a.1 = 0 then y0Z else 0) + y1Z) +
    sumFinZ (n + 1) (fun l =>
      if 1 ≤ l.1 ∧ l.1 ≤ 6 then yDetZ l * (2 * MInt l a - if l = a then DF else 0) else 0) -
    sumFinZ (n + 1) (fun l =>
      if 6 < l.1 then lamBZ l * (2 * MInt l a - if l = a then DF else 0) else 0) -
    2 * sumFinZ (n + 1) (fun l =>
      lamShZ l * MInt l a * (if a.1 % 2 = 0 then 1 else -1))

theorem no_pi_code_of_scalar_lp_certZ {n : ℕ} (hn6 : 6 ≤ n)
    (DF DP Dy : ℤ)
    (FInt : Fin (n + 1) → Fin (n + 1) → ℤ)
    (PInt : Fin 7 → Fin 7 → ℤ)
    (y0Z y1Z : ℤ) (yDetZ lamBZ lamShZ : Fin (n + 1) → ℤ)
    (hDF : 0 < DF) (hDP : 0 < DP) (hDy : 0 < Dy)
    (hF0Z : ∀ a : Fin (n + 1), FInt ⟨0, Nat.zero_lt_succ n⟩ a * (n + 1 : ℤ) = DF)
    (hFsumZ : ∀ a : Fin (n + 1), sumFinZ (n + 1) (fun l => FInt l a) = if (n - a.1) % 2 = 0 then DF else -DF)
    (hFeigZ : ∀ l b : Fin (n + 1),
      (2 * (b.1 : ℤ) + 1) * (((n * (n + 2) : ℤ) - (b.1 * (b.1 + 1) : ℤ)) * FInt l b) -
      (if h : 0 < b.1 then (b.1 : ℤ) * (((n + 1 : ℤ) ^ 2) - (b.1 : ℤ) ^ 2) * FInt l ⟨b.1 - 1, by omega⟩ else 0) -
      (if h : b.1 < n then ((b.1 : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((b.1 : ℤ) + 1) ^ 2) * FInt l ⟨b.1 + 1, by omega⟩ else 0) =
      2 * (2 * (b.1 : ℤ) + 1) * ((l.1 * (l.1 + 1) : ℤ)) * FInt l b)
    (hMsqZ : ∀ l a : Fin (n + 1),
      sumFinZ (n + 1) (fun k => MIntOfF FInt l k * MIntOfF FInt k a) = if l = a then DF * DF else 0)
    (hMFZ : ∀ l a : Fin (n + 1),
      sumFinZ (n + 1) (fun k => MIntOfF FInt l k * FInt k a) =
        FInt l a * (if (n - a.1) % 2 = 0 then DF else -DF))
    (hpolyZ : ∀ (l : Fin 7) (a : Fin (n + 1)),
      FInt ⟨l.1, by omega⟩ a * DP =
        DF * sumFinZ 7 (fun k => PInt l k * (((a.1 * (a.1 + 1) : ℕ) : ℤ) ^ k.1)))
    (hlamBZ : ∀ l : Fin (n + 1), 0 ≤ lamBZ l)
    (hlamShZ : ∀ l : Fin (n + 1), 0 ≤ lamShZ l)
    (hrhsZ : 4 * y0Z + 2 * (n + 1 : ℤ) * y1Z < 0)
    (hcoeffZ : ∀ a : Fin (n + 1), 0 ≤ farkasCoeffZ DF Dy FInt y0Z y1Z yDetZ lamBZ lamShZ a) :
    ¬ piCodeExists n 3 := by
  rintro ⟨code⟩
  have hDFq : (0 : ℚ) < (DF : ℚ) := by exact_mod_cast hDF
  have hDPq : (0 : ℚ) < (DP : ℚ) := by exact_mod_cast hDP
  have hDyq : (0 : ℚ) < (Dy : ℚ) := by exact_mod_cast hDy
  have hDFne : (DF : ℚ) ≠ 0 := hDFq.ne'
  have hDPne : (DP : ℚ) ≠ 0 := hDPq.ne'
  have hDyne : (Dy : ℚ) ≠ 0 := hDyq.ne'
  have hn1ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  let F : Fin (n + 1) → Fin (n + 1) → ℚ := fun l a => (FInt l a : ℚ) / (DF : ℚ)
  let M : Fin (n + 1) → Fin (n + 1) → ℚ := fun l a => (MIntOfF FInt l a : ℚ) / (DF : ℚ)
  let polyC : Fin (n + 1) → Fin 7 → ℚ := fun l k =>
    if h : l.1 < 7 then (PInt ⟨l.1, h⟩ k : ℚ) / (DP : ℚ) else 0
  have hF0 : ∀ a : Fin (n + 1), F ⟨0, Nat.zero_lt_succ n⟩ a = 1 / ((n + 1 : ℕ) : ℚ) := by
    intro a
    dsimp only [F]
    rw [div_eq_div_iff hDFne hn1ne, one_mul]
    have hq : ((FInt ⟨0, Nat.zero_lt_succ n⟩ a * (n + 1 : ℤ) : ℤ) : ℚ) = (DF : ℚ) := by
      exact_mod_cast hF0Z a
    simpa using hq
  have hFsum : ∀ a : Fin (n + 1), (∑ l : Fin (n + 1), F l a) = if (n - a.1) % 2 = 0 then 1 else -1 := by
    intro a
    dsimp only [F]
    have hsum_div : (∑ l : Fin (n + 1), (FInt l a : ℚ) / (DF : ℚ)) =
        ((∑ l : Fin (n + 1), FInt l a : ℤ) : ℚ) / (DF : ℚ) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [hsum_div]
    have hz := hFsumZ a
    rw [sumFinZ_eq] at hz
    have hq : ((∑ l : Fin (n + 1), FInt l a : ℤ) : ℚ) =
        ((if (n - a.1) % 2 = 0 then DF else -DF : ℤ) : ℚ) := by exact_mod_cast hz
    rw [hq]
    split_ifs <;> simp [div_self hDFne, neg_div]
  have hFeig : ∀ l b : Fin (n + 1),
      (∑ a : Fin (n + 1), F l a * tridiagL n b a) = ((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b := by
    intro l b
    have hsum_collapse :
        (∑ a : Fin (n + 1), F l a * tridiagL n b a) =
        F l b * tridiagL n b b +
        (if h : 0 < b.1 then F l ⟨b.1 - 1, by omega⟩ * tridiagL n b ⟨b.1 - 1, by omega⟩ else 0) +
        (if h : b.1 < n then F l ⟨b.1 + 1, by omega⟩ * tridiagL n b ⟨b.1 + 1, by omega⟩ else 0) := by
      have hterm : ∀ a : Fin (n + 1),
          F l a * tridiagL n b a =
            (if a = b then F l a * tridiagL n b a else 0) +
            (if a.1 + 1 = b.1 then F l a * tridiagL n b a else 0) +
            (if a.1 = b.1 + 1 then F l a * tridiagL n b a else 0) := by
        intro a
        by_cases h0 : a = b
        · subst h0
          have h1 : a.1 + 1 ≠ a.1 := by omega
          have h2 : a.1 ≠ a.1 + 1 := by omega
          rw [if_pos rfl, if_neg h1, if_neg h2, add_zero, add_zero]
        · by_cases h1 : a.1 + 1 = b.1
          · have h2 : a.1 ≠ b.1 + 1 := by omega
            rw [if_neg h0, if_pos h1, if_neg h2, zero_add, add_zero]
          · by_cases h2 : a.1 = b.1 + 1
            · rw [if_neg h0, if_neg h1, if_pos h2, zero_add, zero_add]
            · rw [if_neg h0, if_neg h1, if_neg h2, add_zero, add_zero]
              unfold tridiagL
              have h0' : a.1 ≠ b.1 := fun he => h0 (Fin.ext he)
              rw [if_neg h0', if_neg h1, if_neg h2, mul_zero]
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · simp
        · by_cases hb0 : 0 < b.1
          · rw [dif_pos hb0]
            let a₀ : Fin (n + 1) := ⟨b.1 - 1, by omega⟩
            have hcongr : ∀ a : Fin (n + 1),
                (if a.1 + 1 = b.1 then F l a * tridiagL n b a else 0) =
                if a = a₀ then F l a * tridiagL n b a else 0 := by
              intro a; refine if_congr ⟨fun h => Fin.ext (by dsimp [a₀]; omega), fun h => by subst h; dsimp [a₀]; omega⟩ rfl rfl
            rw [Finset.sum_congr rfl (fun a _ => hcongr a), Finset.sum_ite_eq', if_pos (Finset.mem_univ a₀)]
          · rw [dif_neg hb0]
            refine Finset.sum_eq_zero (fun a _ => ?_)
            have hne : a.1 + 1 ≠ b.1 := by omega
            rw [if_neg hne]
      · by_cases hbn : b.1 < n
        · rw [dif_pos hbn]
          let a₀ : Fin (n + 1) := ⟨b.1 + 1, by omega⟩
          have hcongr : ∀ a : Fin (n + 1),
              (if a.1 = b.1 + 1 then F l a * tridiagL n b a else 0) =
              if a = a₀ then F l a * tridiagL n b a else 0 := by
            intro a; refine if_congr ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩ rfl rfl
          rw [Finset.sum_congr rfl (fun a _ => hcongr a), Finset.sum_ite_eq', if_pos (Finset.mem_univ a₀)]
        · rw [dif_neg hbn]
          refine Finset.sum_eq_zero (fun a _ => ?_)
          have hne : a.1 ≠ b.1 + 1 := by omega
          rw [if_neg hne]
    rw [hsum_collapse]
    have h2b1ne : (2 * (b.1 : ℚ) + 1) ≠ 0 := by positivity
    have hLdiag : tridiagL n b b = ((n * (n + 2) : ℚ) - (b.1 * (b.1 + 1) : ℚ)) / 2 := by
      unfold tridiagL; simp
    have hLprev : ∀ hb0 : 0 < b.1, tridiagL n b ⟨b.1 - 1, by omega⟩ =
        -((b.1 : ℚ) * (((n + 1 : ℚ) ^ 2) - (b.1 : ℚ) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1)) := by
      intro hb0; unfold tridiagL
      have h0 : b.1 - 1 ≠ b.1 := by omega
      have h1 : b.1 - 1 + 1 = b.1 := by omega
      simp [h0, h1]
    have hLnext : ∀ hbn : b.1 < n, tridiagL n b ⟨b.1 + 1, by omega⟩ =
        -(((b.1 + 1 : ℚ)) * (((n + 1 : ℚ) ^ 2) - ((b.1 + 1 : ℚ)) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1)) := by
      intro hbn; unfold tridiagL
      have h0 : b.1 + 1 ≠ b.1 := by omega
      have h1 : b.1 + 1 + 1 ≠ b.1 := by omega
      simp [h0, h1]
    have hzq : ((
        (2 * (b.1 : ℤ) + 1) * (((n * (n + 2) : ℤ) - (b.1 * (b.1 + 1) : ℤ)) * FInt l b) -
        (if h : 0 < b.1 then (b.1 : ℤ) * (((n + 1 : ℤ) ^ 2) - (b.1 : ℤ) ^ 2) * FInt l ⟨b.1 - 1, by omega⟩ else 0) -
        (if h : b.1 < n then ((b.1 : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((b.1 : ℤ) + 1) ^ 2) * FInt l ⟨b.1 + 1, by omega⟩ else 0) : ℤ) : ℚ) =
        ((2 * (2 * (b.1 : ℤ) + 1) * ((l.1 * (l.1 + 1) : ℤ)) * FInt l b : ℤ) : ℚ) := by
      exact_mod_cast hFeigZ l b
    dsimp only [F]
    rw [hLdiag]
    have hprev_rw : (if h : 0 < b.1 then (FInt l ⟨b.1 - 1, by omega⟩ : ℚ) / (DF : ℚ) * tridiagL n b ⟨b.1 - 1, by omega⟩ else 0) =
        -(((if h : 0 < b.1 then (b.1 : ℤ) * (((n + 1 : ℤ) ^ 2) - (b.1 : ℤ) ^ 2) * FInt l ⟨b.1 - 1, by omega⟩ else 0 : ℤ) : ℚ)) /
          (2 * (2 * (b.1 : ℚ) + 1) * (DF : ℚ)) := by
      by_cases hb0 : 0 < b.1
      · rw [dif_pos hb0, dif_pos hb0, hLprev hb0]; push_cast; field_simp [hDFne, h2b1ne]
      · rw [dif_neg hb0, dif_neg hb0]; simp
    have hnext_rw : (if h : b.1 < n then (FInt l ⟨b.1 + 1, by omega⟩ : ℚ) / (DF : ℚ) * tridiagL n b ⟨b.1 + 1, by omega⟩ else 0) =
        -(((if h : b.1 < n then ((b.1 : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((b.1 : ℤ) + 1) ^ 2) * FInt l ⟨b.1 + 1, by omega⟩ else 0 : ℤ) : ℚ)) /
          (2 * (2 * (b.1 : ℚ) + 1) * (DF : ℚ)) := by
      by_cases hbn : b.1 < n
      · rw [dif_pos hbn, dif_pos hbn, hLnext hbn]; push_cast; field_simp [hDFne, h2b1ne]
      · rw [dif_neg hbn, dif_neg hbn]; simp
    rw [hprev_rw, hnext_rw]
    push_cast at hzq ⊢
    field_simp [hDFne, h2b1ne]
    linear_combination hzq
  have hMdef : ∀ l a : Fin (n + 1), M l a = (if l.1 % 2 = 0 then 1 else -1) * F l a := by
    intro l a
    dsimp only [M, F, MIntOfF]
    split_ifs <;> simp [neg_div]
  have hMsq : ∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M l k * M k a) = if l = a then 1 else 0 := by
    intro l a
    dsimp only [M]
    have hsum_div : (∑ k : Fin (n + 1), ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((MIntOfF FInt k a : ℚ) / (DF : ℚ))) =
        ((∑ k : Fin (n + 1), MIntOfF FInt l k * MIntOfF FInt k a : ℤ) : ℚ) / ((DF : ℚ) * (DF : ℚ)) := by
      have hterm : ∀ k : Fin (n + 1),
          ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((MIntOfF FInt k a : ℚ) / (DF : ℚ)) =
          ((MIntOfF FInt l k * MIntOfF FInt k a : ℤ) : ℚ) * ((DF : ℚ) * (DF : ℚ))⁻¹ := by
        intro k; push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv, Int.cast_sum]
    rw [hsum_div]
    have hz := hMsqZ l a
    rw [sumFinZ_eq] at hz
    have hq : ((∑ k : Fin (n + 1), MIntOfF FInt l k * MIntOfF FInt k a : ℤ) : ℚ) =
        ((if l = a then DF * DF else 0 : ℤ) : ℚ) := by exact_mod_cast hz
    rw [hq]
    by_cases hla : l = a
    · simp [hla, mul_ne_zero hDFne hDFne]
    · simp [hla]
  have hMF : ∀ l a : Fin (n + 1),
      (∑ k : Fin (n + 1), M l k * F k a) = F l a * (if (n - a.1) % 2 = 0 then 1 else -1) := by
    intro l a
    dsimp only [M, F]
    have hsum_div : (∑ k : Fin (n + 1), ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((FInt k a : ℚ) / (DF : ℚ))) =
        ((∑ k : Fin (n + 1), MIntOfF FInt l k * FInt k a : ℤ) : ℚ) / ((DF : ℚ) * (DF : ℚ)) := by
      have hterm : ∀ k : Fin (n + 1),
          ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((FInt k a : ℚ) / (DF : ℚ)) =
          ((MIntOfF FInt l k * FInt k a : ℤ) : ℚ) * ((DF : ℚ) * (DF : ℚ))⁻¹ := by
        intro k; push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv, Int.cast_sum]
    rw [hsum_div]
    have hz := hMFZ l a
    rw [sumFinZ_eq] at hz
    have hq : ((∑ k : Fin (n + 1), MIntOfF FInt l k * FInt k a : ℤ) : ℚ) =
        ((FInt l a * (if (n - a.1) % 2 = 0 then DF else -DF) : ℤ) : ℚ) := by exact_mod_cast hz
    rw [hq]
    split_ifs <;> push_cast <;> field_simp [hDFne]
  have hpoly : ∀ l : Fin (n + 1), l.1 ≤ 6 → ∀ a : Fin (n + 1),
      F l a = ∑ k : Fin 7, polyC l k * (((a.1 * (a.1 + 1) : ℕ) : ℚ) ^ k.1) := by
    intro l hl a
    have hl7 : l.1 < 7 := by omega
    dsimp only [F, polyC]
    simp_rw [dif_pos hl7]
    have hsum_div : (∑ k : Fin 7, ((PInt ⟨l.1, hl7⟩ k : ℚ) / (DP : ℚ)) * (((a.1 * (a.1 + 1) : ℕ) : ℚ) ^ k.1)) =
        ((∑ k : Fin 7, PInt ⟨l.1, hl7⟩ k * (((a.1 * (a.1 + 1) : ℕ) : ℤ) ^ k.1) : ℤ) : ℚ) / (DP : ℚ) := by
      have hterm : ∀ k : Fin 7,
          ((PInt ⟨l.1, hl7⟩ k : ℚ) / (DP : ℚ)) * (((a.1 * (a.1 + 1) : ℕ) : ℚ) ^ k.1) =
          ((PInt ⟨l.1, hl7⟩ k * (((a.1 * (a.1 + 1) : ℕ) : ℤ) ^ k.1) : ℤ) : ℚ) * (DP : ℚ)⁻¹ := by
        intro k; push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv, Int.cast_sum]
    rw [hsum_div, div_eq_div_iff hDFne hDPne]
    have hz := hpolyZ ⟨l.1, hl7⟩ a
    rw [sumFinZ_eq] at hz
    have hfin : (⟨(⟨l.1, hl7⟩ : Fin 7).1, by omega⟩ : Fin (n + 1)) = l := Fin.ext rfl
    rw [hfin] at hz
    have hq : ((FInt l a * DP : ℤ) : ℚ) =
        ((DF * ∑ k : Fin 7, PInt ⟨l.1, hl7⟩ k * (((a.1 * (a.1 + 1) : ℕ) : ℤ) ^ k.1) : ℤ) : ℚ) := by
      exact_mod_cast hz
    simpa [mul_comm] using hq
  obtain ⟨A, hAnn, hA0, hAsum, hdet, hB, hsh⟩ :=
    su2_scalar_lp_soundness code F M polyC hF0 hFsum hFeig hMdef hMsq hMF hpoly
  let y0 : ℚ := (y0Z : ℚ) / (Dy : ℚ)
  let y1 : ℚ := (y1Z : ℚ) / (Dy : ℚ)
  let y_det : Fin (n + 1) → ℚ := fun l => (yDetZ l : ℚ) / (Dy : ℚ)
  let lam_B : Fin (n + 1) → ℚ := fun l => (lamBZ l : ℚ) / (Dy : ℚ)
  let lam_sh : Fin (n + 1) → ℚ := fun l => (lamShZ l : ℚ) / (Dy : ℚ)
  have hlamB : ∀ l, 0 ≤ lam_B l := fun l => div_nonneg (by exact_mod_cast hlamBZ l) (le_of_lt hDyq)
  have hlamsh : ∀ l, 0 ≤ lam_sh l := fun l => div_nonneg (by exact_mod_cast hlamShZ l) (le_of_lt hDyq)
  have hrhs : y0 * (4 / ((n + 1 : ℕ) : ℚ)) + y1 * 2 < 0 := by
    dsimp only [y0, y1]
    have hq : ((4 * y0Z + 2 * (n + 1 : ℤ) * y1Z : ℤ) : ℚ) < 0 := by exact_mod_cast hrhsZ
    have heq : (y0Z : ℚ) / (Dy : ℚ) * (4 / ((n + 1 : ℕ) : ℚ)) + (y1Z : ℚ) / (Dy : ℚ) * 2 =
        ((4 * y0Z + 2 * (n + 1 : ℤ) * y1Z : ℤ) : ℚ) / ((Dy : ℚ) * ((n + 1 : ℕ) : ℚ)) := by
      push_cast; field_simp [hDyne, hn1ne]
    rw [heq]
    exact div_neg_of_neg_of_pos hq (mul_pos hDyq (by positivity))
  have hcoeff : ∀ a : Fin (n + 1), 0 ≤ farkasCoeff 3 M y0 y1 y_det lam_B lam_sh a := by
    intro a
    have heq : farkasCoeff 3 M y0 y1 y_det lam_B lam_sh a =
        (farkasCoeffZ DF Dy FInt y0Z y1Z yDetZ lamBZ lamShZ a : ℚ) / (2 * (DF : ℚ) * (Dy : ℚ)) := by
      unfold farkasCoeff farkasCoeffZ
      simp only [sumFinZ_eq]
      dsimp only [M, y0, y1, y_det, lam_B, lam_sh]
      have h1 : (∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 2 * 3 then
            ((yDetZ l : ℚ) / (Dy : ℚ)) * ((MIntOfF FInt l a : ℚ) / (DF : ℚ) - if l = a then 1 / 2 else 0) else 0) =
          ((∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 6 then
            yDetZ l * (2 * MIntOfF FInt l a - if l = a then DF else 0) else 0 : ℤ) : ℚ) / (2 * (DF : ℚ) * (Dy : ℚ)) := by
        conv_rhs => rw [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        by_cases hl : 1 ≤ l.1 ∧ l.1 ≤ 6
        · rw [if_pos hl, if_pos hl]
          by_cases hla : l = a
          · rw [if_pos hla, if_pos hla]; push_cast; field_simp [hDFne, hDyne]
          · rw [if_neg hla, if_neg hla]; push_cast; field_simp [hDFne, hDyne]; ring
        · rw [if_neg hl, if_neg hl]; simp
      have h2 : (∑ l : Fin (n + 1), if 2 * 3 < l.1 then
            ((lamBZ l : ℚ) / (Dy : ℚ)) * ((MIntOfF FInt l a : ℚ) / (DF : ℚ) - if l = a then 1 / 2 else 0) else 0) =
          ((∑ l : Fin (n + 1), if 6 < l.1 then
            lamBZ l * (2 * MIntOfF FInt l a - if l = a then DF else 0) else 0 : ℤ) : ℚ) / (2 * (DF : ℚ) * (Dy : ℚ)) := by
        conv_rhs => rw [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        by_cases hl : 6 < l.1
        · rw [if_pos hl, if_pos hl]
          by_cases hla : l = a
          · rw [if_pos hla, if_pos hla]; push_cast; field_simp [hDFne, hDyne]
          · rw [if_neg hla, if_neg hla]; push_cast; field_simp [hDFne, hDyne]; ring
        · rw [if_neg hl, if_neg hl]; simp
      have h3 : (∑ l : Fin (n + 1), ((lamShZ l : ℚ) / (Dy : ℚ)) * ((MIntOfF FInt l a : ℚ) / (DF : ℚ)) *
            (if a.1 % 2 = 0 then 1 else -1)) =
          (2 * ((∑ l : Fin (n + 1), lamShZ l * MIntOfF FInt l a * (if a.1 % 2 = 0 then 1 else -1) : ℤ) : ℚ)) /
            (2 * (DF : ℚ) * (Dy : ℚ)) := by
        conv_rhs => rw [Int.cast_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        by_cases ha : a.1 % 2 = 0
        · rw [if_pos ha, if_pos ha]; push_cast; field_simp [hDFne, hDyne]
        · rw [if_neg ha, if_neg ha]; push_cast; field_simp [hDFne, hDyne]
      rw [h1, h2, h3]
      by_cases ha0 : a.1 = 0
      · simp only [ha0, ↓reduceIte]; push_cast; field_simp [hDFne, hDyne]
      · simp only [ha0, ↓reduceIte, zero_add]; push_cast; field_simp [hDFne, hDyne]
        congr 2
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [heq]
    exact div_nonneg (by exact_mod_cast hcoeffZ a) (by positivity)
  exact scalar_lp_infeasible M A hAnn hA0 hAsum hdet hB hsh y0 y1 y_det lam_B lam_sh hlamB hlamsh hrhs hcoeff

end PIQEC.Lower

namespace PIQEC.Lower.CompactCert

def buildFRowGo (n l : ℕ) : ℕ → ℤ → ℤ → ℤ → List ℤ → List ℤ
  | 0, _, _, _, acc => acc.reverse
  | k + 1, b, prev, cur, acc =>
    let num : ℤ := (2 * b + 1) * (((n * (n + 2) : ℕ) : ℤ) - b * (b + 1) - 2 * ((l * (l + 1) : ℕ) : ℤ)) * cur
      - (if b = 0 then 0 else b * (((n + 1 : ℤ) ^ 2) - b ^ 2) * prev)
    let den : ℤ := (b + 1) * (((n + 1 : ℤ) ^ 2) - (b + 1) ^ 2)
    let nxt : ℤ := num / den
    buildFRowGo n l k (b + 1) cur nxt (nxt :: acc)

def buildFRow (n : ℕ) (DF : ℤ) (l : ℕ) : List ℤ :=
  let f0 : ℤ := (if l % 2 = 0 then (2 * (l : ℤ) + 1) else -(2 * (l : ℤ) + 1)) * (DF / (n + 1 : ℤ))
  buildFRowGo n l n 0 0 f0 [f0]

def buildFTable (n : ℕ) (DF : ℤ) : List (List ℤ) :=
  (List.range (n + 1)).map (buildFRow n DF)

def buildPRowGo (c0 cx cm : ℤ) (prev cur curShift : List ℤ) (den : ℤ) : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, acc => acc.reverse
  | rem + 1, k, acc =>
    let v : ℤ := c0 * cur.getD k 0 + cx * curShift.getD k 0 + cm * prev.getD k 0
    buildPRowGo c0 cx cm prev cur curShift den rem (k + 1) ((v / den) :: acc)

def buildPRowAdd (c0 cx cm : ℤ) (prev cur : List ℤ) (den : ℤ) : List ℤ :=
  buildPRowGo c0 cx cm prev cur (0 :: cur) den 7 0 []

def buildPTableGo (n : ℕ) : ℕ → ℕ → List ℤ → List ℤ → List (List ℤ) → List (List ℤ)
  | 0, _, _, _, acc => acc.reverse
  | rem + 1, l, prev, cur, acc =>
    let c0 : ℤ := (2 * (l : ℤ) + 1) * (((n * (n + 2) : ℕ) : ℤ) - ((l * (l + 1) : ℕ) : ℤ))
    let cx : ℤ := -2 * (2 * (l : ℤ) + 1)
    let cm : ℤ := -((l : ℤ) * (((n + 1 : ℤ) ^ 2) - (l : ℤ) ^ 2))
    let den : ℤ := ((l : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((l : ℤ) + 1) ^ 2)
    let nxt := buildPRowAdd c0 cx cm prev cur den
    buildPTableGo n rem (l + 1) cur nxt (nxt :: acc)

def buildPTable (n : ℕ) (DP : ℤ) : List (List ℤ) :=
  let g0 : List ℤ := (DP / (n + 1 : ℤ)) :: List.replicate 6 0
  let gs := buildPTableGo n 6 0 (List.replicate 7 0) g0 [g0]
  (List.range 7).map (fun (l : ℕ) =>
    let sgn : ℤ := if l % 2 = 0 then (2 * (l : ℤ) + 1) else -(2 * (l : ℤ) + 1)
    (gs.getD l []).map (fun v => sgn * v))

def mkSparse (pairs : List (ℕ × ℤ)) (i : ℕ) : ℤ :=
  match pairs.find? (fun p => p.1 == i) with
  | some p => p.2
  | none => 0

def expandSparse (m : ℕ) (pairs : List (ℕ × ℤ)) : List ℤ :=
  (List.range m).map (mkSparse pairs)

def dotL : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

def sumL : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + sumL xs

def getMat (t : List (List ℤ)) (r c : ℕ) : ℤ := (t.getD r []).getD c 0

def buildMTableGo : ℕ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | l, r :: rs => (if l % 2 = 0 then r else r.map (fun x => -x)) :: buildMTableGo (l + 1) rs

def buildMTable (ft : List (List ℤ)) : List (List ℤ) := buildMTableGo 0 ft

def colOf (t : List (List ℤ)) (c : ℕ) : List ℤ := t.map (fun r => r.getD c 0)
def colsOf (t : List (List ℤ)) (m : ℕ) : List (List ℤ) := (List.range m).map (colOf t)

private lemma buildMTableGo_getD (start : ℕ) (rows : List (List ℤ)) (i c : ℕ) (hi : i < rows.length) :
    ((buildMTableGo start rows).getD i []).getD c 0 =
      if (start + i) % 2 = 0 then (rows.getD i []).getD c 0 else -((rows.getD i []).getD c 0) := by
  induction rows generalizing start i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [buildMTableGo, List.getD_cons_zero, Nat.add_zero]
      split_ifs with h
      · rfl
      · by_cases hc : c < r.length
        · rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_map, List.getD_eq_getElem _ _ hc]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]; simp
    | succ i =>
      simp only [buildMTableGo, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff] at hi ⊢
      have := ih (start + 1) i hi
      have heq : start + 1 + i = start + (i + 1) := by omega
      rwa [heq] at this

private lemma buildMTableGo_len (start : ℕ) (rows : List (List ℤ)) :
    (buildMTableGo start rows).length = rows.length := by
  induction rows generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [buildMTableGo, ih]

private lemma buildMTableGo_row_len (start : ℕ) (rows : List (List ℤ)) (i : ℕ) (hi : i < rows.length) :
    ((buildMTableGo start rows).getD i []).length = (rows.getD i []).length := by
  induction rows generalizing start i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero => simp only [buildMTableGo, List.getD_cons_zero]; split_ifs <;> simp
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [buildMTableGo, List.getD_cons_succ]
      exact ih (start + 1) i hi

private lemma sumFinZ_eq_dot (m : ℕ) (u v : List ℤ) (hu : u.length = m) (hv : v.length = m) :
    sumFinZ m (fun k => u.getD k.1 0 * v.getD k.1 0) = dotL u v := by
  rw [sumFinZ_eq]
  induction m generalizing u v with
  | zero =>
    cases u with
    | nil => cases v with | nil => simp [dotL] | cons _ _ => simp at hv
    | cons _ _ => simp at hu
  | succ m ih =>
    cases u with
    | nil => simp at hu
    | cons a us =>
      cases v with
      | nil => simp at hv
      | cons b vs =>
        simp only [List.length_cons, Nat.succ.injEq] at hu hv
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, dotL]
        congr 1; exact ih us vs hu hv

private lemma sumFinZ_eq_sumL (m : ℕ) (u : List ℤ) (hu : u.length = m) :
    sumFinZ m (fun k => u.getD k.1 0) = sumL u := by
  rw [sumFinZ_eq]
  induction m generalizing u with
  | zero => cases u with | nil => simp [sumL] | cons _ _ => simp at hu
  | succ m ih =>
    cases u with
    | nil => simp at hu
    | cons a us =>
      simp only [List.length_cons, Nat.succ.injEq] at hu
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, sumL]
      congr 1; exact ih us hu

private lemma foldl_range_eq_sumFinZ (m : ℕ) (f : ℕ → ℤ) :
    (List.range m).foldl (fun acc l => acc + f l) 0 = sumFinZ m (fun l => f l.1) := by
  rw [sumFinZ_eq]
  have hf : ∀ (xs : List ℕ) (init : ℤ), xs.foldl (fun acc l => acc + f l) init = init + (xs.map f).sum := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [hf, zero_add]
  have hm : (List.range m).map f = (List.finRange m).map (fun l : Fin m => f l.1) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [hm]
  change ((List.finRange m : Multiset (Fin m)).map (fun l : Fin m => f l.1)).sum = _
  rfl

def checkDotRows (rows cols : List (List ℤ)) (target : List ℤ → ℕ → ℕ → ℤ) (l : ℕ) : Bool :=
  match rows with
  | [] => true
  | r :: rs =>
    let rec go (cs : List (List ℤ)) (a : ℕ) : Bool :=
      match cs with
      | [] => true
      | c :: css => (dotL r c == target r l a) && go css (a + 1)
    go cols 0 && checkDotRows rs cols target (l + 1)

private lemma checkDotRows_spec (rows cols : List (List ℤ)) (target : List ℤ → ℕ → ℕ → ℤ) (l0 : ℕ)
    (h : checkDotRows rows cols target l0 = true)
    (i j : ℕ) (hi : i < rows.length) (hj : j < cols.length) :
    dotL (rows.getD i []) (cols.getD j []) = target (rows.getD i []) (l0 + i) j := by
  have hgo : ∀ (ll : ℕ) (r : List ℤ) (cs : List (List ℤ)) (a0 jj : ℕ),
      checkDotRows.go target ll r cs a0 = true → jj < cs.length →
      dotL r (cs.getD jj []) = target r ll (a0 + jj) := by
    intro ll r cs
    induction cs with
    | nil => intro _ _ _ hjj; simp at hjj
    | cons c css ih =>
      intro a0 jj hg hjj
      unfold checkDotRows.go at hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      cases jj with
      | zero => simpa using hg.1
      | succ jj =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hjj
        have := ih (a0 + 1) jj hg.2 hjj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  induction rows generalizing l0 i with
  | nil => simp at hi
  | cons r rs ih =>
    unfold checkDotRows at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => simpa using hgo l0 r cols 0 j h.1 hj
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      have := ih (l0 + 1) h.2 i hi
      have heq : l0 + 1 + i = l0 + (i + 1) := by omega
      simpa only [List.getD_cons_succ, heq] using this

def checkAllB (n : ℕ) (DF DP Dy y0Z y1Z : ℤ)
    (yd lb ls : List ℤ)
    (ft pt : List (List ℤ)) : Bool :=
  let m := n + 1
  let mt := buildMTable ft
  let ftCols := colsOf ft m
  let mtCols := colsOf mt m
  let cDF := decide (0 < DF ∧ 0 < DP ∧ 0 < Dy ∧ 4 * y0Z + 2 * (m : ℤ) * y1Z < 0)
  let cLen := (ft.length == m) && ft.all (fun r => r.length == m) &&
              (pt.length == 7) && pt.all (fun r => r.length == 7) &&
              (yd.length == m) && (lb.length == m) && (ls.length == m)
  let cF0 := (List.range m).all (fun a => getMat ft 0 a * (m : ℤ) == DF)
  let cFsum := (List.range m).all (fun a =>
    sumL (ftCols.getD a []) == (if (n - a) % 2 = 0 then DF else -DF))
  let cFeig := (List.range m).all (fun l =>
    let row := ft.getD l []
    (List.range m).all (fun b =>
      let cur := row.getD b 0
      let prev := if 0 < b then (b : ℤ) * (((m : ℤ) ^ 2) - (b : ℤ) ^ 2) * row.getD (b - 1) 0 else 0
      let next := if b < n then ((b : ℤ) + 1) * (((m : ℤ) ^ 2) - ((b : ℤ) + 1) ^ 2) * row.getD (b + 1) 0 else 0
      (2 * (b : ℤ) + 1) * (((n * (n + 2) : ℕ) : ℤ) - ((b * (b + 1) : ℕ) : ℤ)) * cur - prev - next ==
        2 * (2 * (b : ℤ) + 1) * ((l * (l + 1) : ℕ) : ℤ) * cur))
  let cMsq := checkDotRows mt mtCols (fun _ l a => if l == a then DF * DF else 0) 0
  let cMF := checkDotRows mt ftCols (fun r l a =>
    let mv := r.getD a 0
    (if l % 2 = 0 then mv else -mv) * (if (n - a) % 2 = 0 then DF else -DF)) 0
  let cPoly := (List.range 7).all (fun l =>
    let fRow := ft.getD l []
    let pRow := pt.getD l []
    (List.range m).all (fun a =>
      let x : ℤ := ((a * (a + 1) : ℕ) : ℤ)
      let x2 := x * x; let x3 := x2 * x; let x4 := x3 * x; let x5 := x4 * x; let x6 := x5 * x
      let pval := pRow.getD 0 0 + pRow.getD 1 0 * x + pRow.getD 2 0 * x2 + pRow.getD 3 0 * x3 +
                  pRow.getD 4 0 * x4 + pRow.getD 5 0 * x5 + pRow.getD 6 0 * x6
      fRow.getD a 0 * DP == DF * pval))
  let cLam := lb.all (fun v => decide (0 ≤ v)) && ls.all (fun v => decide (0 ≤ v))
  let cCoeff := (List.range m).all (fun a =>
    let mc := mtCols.getD a []
    let sDet := (List.range m).foldl (fun acc l =>
      acc + (if 1 ≤ l ∧ l ≤ 6 then yd.getD l 0 * (2 * mc.getD l 0 - (if l == a then DF else 0)) else 0)) 0
    let sB := (List.range m).foldl (fun acc l =>
      acc + (if 6 < l then lb.getD l 0 * (2 * mc.getD l 0 - (if l == a then DF else 0)) else 0)) 0
    let sSh := (List.range m).foldl (fun acc l =>
      acc + ls.getD l 0 * mc.getD l 0 * (if a % 2 = 0 then 1 else -1)) 0
    let tot := 2 * DF * ((if a == 0 then y0Z else 0) + y1Z) + sDet - sB - 2 * sSh
    decide (0 ≤ tot))
  cDF && cLen && cF0 && cFsum && cFeig && cMsq && cMF && cPoly && cLam && cCoeff


private lemma expandSparse_len (m : ℕ) (pairs : List (ℕ × ℤ)) : (expandSparse m pairs).length = m := by
  simp [expandSparse]

private lemma all_range_iff {m : ℕ} {p : ℕ → Bool} :
    (List.range m).all p = true ↔ ∀ i : Fin m, p i.1 = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i; exact h i.1 (List.mem_range.mpr i.2)
  · intro h i hi; exact h ⟨i, List.mem_range.mp hi⟩

private lemma colOf_len' {t : List (List ℤ)} {m c : ℕ} (h : t.length = m) :
    (colOf t c).length = m := by simp [colOf, h]

private lemma colOf_getD' {t : List (List ℤ)} {m c r : ℕ} (h : t.length = m) (hr : r < m) :
    (colOf t c).getD r 0 = getMat t r c := by
  unfold colOf getMat
  have hr' : r < t.length := h ▸ hr
  rw [List.getD_eq_getElem _ _ (by simp [hr']), List.getElem_map, List.getD_eq_getElem _ _ hr']

private lemma colsOf_getD' {t : List (List ℤ)} {m c : ℕ} (hc : c < m) :
    (colsOf t m).getD c [] = colOf t c := by
  unfold colsOf
  rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_map, List.getElem_range]

private lemma row_len_of_all {m : ℕ} {t : List (List ℤ)} (ht : t.length = m)
    (hr : t.all (fun r => r.length == m) = true) (i : ℕ) (hi : i < m) :
    (t.getD i []).length = m := by
  rw [List.all_eq_true] at hr
  have hi' : i < t.length := ht ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  exact beq_iff_eq.mp (hr t[i] (List.getElem_mem hi'))

private lemma list_get_of_all {xs : List ℤ} {p : ℤ → Bool} (h : xs.all p = true) {i : ℕ} (hi : i < xs.length) :
    p (xs.getD i 0) = true := by
  rw [List.all_eq_true] at h
  rw [List.getD_eq_getElem _ _ hi]
  exact h xs[i] (List.getElem_mem hi)

theorem no_pi_code_of_checkAllB {n : ℕ} (hn6 : 6 ≤ n) (DF DP Dy y0Z y1Z : ℤ)
    (yd lb ls : List ℤ) (ft pt : List (List ℤ))
    (hchk : checkAllB n DF DP Dy y0Z y1Z yd lb ls ft pt = true) :
    ¬ piCodeExists n 3 := by
  unfold checkAllB at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDF, hDP, hDy, hrhs⟩, ⟨⟨⟨⟨⟨⟨hftLen, hftRowLen⟩, hptLen⟩, hptRowLen⟩, hydLen⟩, hlbLen⟩, hlsLen⟩⟩,
    hcF0⟩, hcFsum⟩, hcFeig⟩, hcMsq⟩, hcMF⟩, hcPoly⟩, ⟨hcLb, hcLs⟩⟩, hcCoeff⟩
  have hmtLen : (buildMTable ft).length = n + 1 := by
    rw [buildMTable, buildMTableGo_len, hftLen]
  have hMget : ∀ (l c : Fin (n + 1)),
      getMat (buildMTable ft) l.1 c.1 = MIntOfF (fun r k => getMat ft r.1 k.1) l c := by
    intro l c
    have hl' : l.1 < ft.length := lt_of_lt_of_eq l.2 hftLen.symm
    unfold getMat buildMTable MIntOfF
    simpa only [Nat.zero_add] using buildMTableGo_getD 0 ft l.1 c.1 hl'
  have hMget' : ∀ (l c : ℕ), l < n + 1 →
      ((buildMTable ft).getD l []).getD c 0 =
        if l % 2 = 0 then (ft.getD l []).getD c 0 else -((ft.getD l []).getD c 0) := by
    intro l c hl
    unfold buildMTable
    simpa only [Nat.zero_add] using buildMTableGo_getD 0 ft l c (lt_of_lt_of_eq hl hftLen.symm)
  refine no_pi_code_of_scalar_lp_certZ (n := n) hn6 DF DP Dy
    (fun r c => getMat ft r.1 c.1)
    (fun r c => getMat pt r.1 c.1)
    y0Z y1Z (fun l => yd.getD l.1 0) (fun l => lb.getD l.1 0) (fun l => ls.getD l.1 0)
    hDF hDP hDy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a
    exact beq_iff_eq.mp (all_range_iff.mp hcF0 a)
  · intro a
    have h1 := beq_iff_eq.mp (all_range_iff.mp hcFsum a)
    rw [colsOf_getD' a.2] at h1
    rw [← h1, ← sumFinZ_eq_sumL (n + 1) (colOf ft a.1) (colOf_len' hftLen)]
    congr 1; funext l; exact (colOf_getD' hftLen l.2).symm
  · intro l b
    have h1 := beq_iff_eq.mp (all_range_iff.mp (all_range_iff.mp hcFeig l) b)
    have hprev : (if h : 0 < b.1 then (b.1 : ℤ) * (((n + 1 : ℤ) ^ 2) - (b.1 : ℤ) ^ 2) * getMat ft l.1 (b.1 - 1) else 0) =
        (if 0 < b.1 then (b.1 : ℤ) * (((n + 1 : ℤ) ^ 2) - (b.1 : ℤ) ^ 2) * (ft.getD l.1 []).getD (b.1 - 1) 0 else 0) := by
      split_ifs <;> rfl
    have hnext : (if h : b.1 < n then ((b.1 : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((b.1 : ℤ) + 1) ^ 2) * getMat ft l.1 (b.1 + 1) else 0) =
        (if b.1 < n then ((b.1 : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((b.1 : ℤ) + 1) ^ 2) * (ft.getD l.1 []).getD (b.1 + 1) 0 else 0) := by
      split_ifs <;> rfl
    rw [hprev, hnext]
    unfold getMat
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h1 ⊢
    linear_combination h1
  · intro l a
    have hmtColsLen : (colsOf (buildMTable ft) (n + 1)).length = n + 1 := by simp [colsOf]
    have h1 := checkDotRows_spec (buildMTable ft) (colsOf (buildMTable ft) (n + 1)) _ 0 hcMsq l.1 a.1
      (lt_of_lt_of_eq l.2 hmtLen.symm) (lt_of_lt_of_eq a.2 hmtColsLen.symm)
    simp only [Nat.zero_add, colsOf_getD' a.2] at h1
    have hrl : ((buildMTable ft).getD l.1 []).length = n + 1 := by
      rw [buildMTable, buildMTableGo_row_len 0 ft l.1 (lt_of_lt_of_eq l.2 hftLen.symm)]
      exact row_len_of_all hftLen hftRowLen l.1 l.2
    have hdot := sumFinZ_eq_dot (n + 1) ((buildMTable ft).getD l.1 []) (colOf (buildMTable ft) a.1)
      hrl (colOf_len' hmtLen)
    rw [← hdot] at h1
    have heq_rhs : (if l.1 = a.1 then DF * DF else 0) = (if l = a then DF * DF else 0) := by
      by_cases h : l = a
      · subst h; simp
      · have : l.1 ≠ a.1 := fun hv => h (Fin.ext hv)
        simp [h, this]
    rw [heq_rhs] at h1
    rw [← h1]; congr 1; funext k
    rw [colOf_getD' hmtLen k.2]
    exact congrArg₂ (· * ·) (hMget l k).symm (hMget k a).symm
  · intro l a
    have hftColsLen : (colsOf ft (n + 1)).length = n + 1 := by simp [colsOf]
    have h1 := checkDotRows_spec (buildMTable ft) (colsOf ft (n + 1)) _ 0 hcMF l.1 a.1
      (lt_of_lt_of_eq l.2 hmtLen.symm) (lt_of_lt_of_eq a.2 hftColsLen.symm)
    simp only [Nat.zero_add, colsOf_getD' a.2] at h1
    have hrl : ((buildMTable ft).getD l.1 []).length = n + 1 := by
      rw [buildMTable, buildMTableGo_row_len 0 ft l.1 (lt_of_lt_of_eq l.2 hftLen.symm)]
      exact row_len_of_all hftLen hftRowLen l.1 l.2
    have hdot := sumFinZ_eq_dot (n + 1) ((buildMTable ft).getD l.1 []) (colOf ft a.1)
      hrl (colOf_len' hftLen)
    rw [← hdot] at h1
    have hsign_cancel : (if l.1 % 2 = 0 then ((buildMTable ft).getD l.1 []).getD a.1 0 else -(((buildMTable ft).getD l.1 []).getD a.1 0)) =
        getMat ft l.1 a.1 := by
      rw [hMget' l.1 a.1 l.2]; unfold getMat; split_ifs <;> ring
    rw [hsign_cancel] at h1
    rw [← h1]; congr 1; funext k
    rw [colOf_getD' hftLen k.2]
    exact congrArg (· * _) (hMget l k).symm
  · intro l a
    have h1 := beq_iff_eq.mp (all_range_iff.mp (all_range_iff.mp hcPoly l) a)
    have hsum7 : sumFinZ 7 (fun k => getMat pt l.1 k.1 * (((a.1 * (a.1 + 1) : ℕ) : ℤ) ^ k.1)) =
        (pt.getD l.1 []).getD 0 0 +
        (pt.getD l.1 []).getD 1 0 * ((a.1 * (a.1 + 1) : ℕ) : ℤ) +
        (pt.getD l.1 []).getD 2 0 * (((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ)) +
        (pt.getD l.1 []).getD 3 0 * (((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ)) +
        (pt.getD l.1 []).getD 4 0 * (((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ)) +
        (pt.getD l.1 []).getD 5 0 * (((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ)) +
        (pt.getD l.1 []).getD 6 0 * (((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ) * ((a.1 * (a.1 + 1) : ℕ) : ℤ)) := by
      rw [sumFinZ_eq]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, getMat]
      ring
    rw [hsum7]; exact h1
  · intro l
    exact of_decide_eq_true (list_get_of_all hcLb (lt_of_lt_of_eq l.2 hlbLen.symm))
  · intro l
    exact of_decide_eq_true (list_get_of_all hcLs (lt_of_lt_of_eq l.2 hlsLen.symm))
  · simpa only [Nat.cast_add, Nat.cast_one] using hrhs
  · intro a
    have h1 := all_range_iff.mp hcCoeff a
    simp only [colsOf_getD' a.2, decide_eq_true_eq] at h1
    have hfold : ∀ (f : ℕ → ℤ),
        (List.range (n + 1)).foldl (fun acc l => acc + f l) 0 = sumFinZ (n + 1) (fun l => f l.1) :=
      foldl_range_eq_sumFinZ (n + 1)
    rw [hfold, hfold, hfold] at h1
    unfold farkasCoeffZ
    have hd1 : sumFinZ (n + 1) (fun l => if 1 ≤ l.1 ∧ l.1 ≤ 6 then yd.getD l.1 0 * (2 * (colOf (buildMTable ft) a.1).getD l.1 0 - if l.1 = a.1 then DF else 0) else 0) =
        sumFinZ (n + 1) (fun l => if 1 ≤ l.1 ∧ l.1 ≤ 6 then yd.getD l.1 0 * (2 * MIntOfF (fun r c => getMat ft r.1 c.1) l a - if l = a then DF else 0) else 0) := by
      congr 1; funext l
      rw [colOf_getD' hmtLen l.2, hMget l a]
      by_cases h : l = a
      · subst h; simp
      · have hv : l.1 ≠ a.1 := fun hv => h (Fin.ext hv); simp [h, hv]
    have hd2 : sumFinZ (n + 1) (fun l => if 6 < l.1 then lb.getD l.1 0 * (2 * (colOf (buildMTable ft) a.1).getD l.1 0 - if l.1 = a.1 then DF else 0) else 0) =
        sumFinZ (n + 1) (fun l => if 6 < l.1 then lb.getD l.1 0 * (2 * MIntOfF (fun r c => getMat ft r.1 c.1) l a - if l = a then DF else 0) else 0) := by
      congr 1; funext l
      rw [colOf_getD' hmtLen l.2, hMget l a]
      by_cases h : l = a
      · subst h; simp
      · have hv : l.1 ≠ a.1 := fun hv => h (Fin.ext hv); simp [h, hv]
    have hd3 : sumFinZ (n + 1) (fun l => ls.getD l.1 0 * (colOf (buildMTable ft) a.1).getD l.1 0 * (if a.1 % 2 = 0 then 1 else -1)) =
        sumFinZ (n + 1) (fun l => ls.getD l.1 0 * MIntOfF (fun r c => getMat ft r.1 c.1) l a * (if a.1 % 2 = 0 then 1 else -1)) := by
      congr 1; funext l; rw [colOf_getD' hmtLen l.2, hMget l a]
    rw [hd1, hd2, hd3] at h1
    by_cases h0 : a.1 = 0 <;> simpa [h0] using h1

theorem proveN (n : ℕ) (hn6 : 6 ≤ n) (DF DP Dy y0Z y1Z : ℤ)
    (yDetPairs lamBPairs lamShPairs : List (ℕ × ℤ))
    (h : checkAllB n DF DP Dy y0Z y1Z
      (expandSparse (n + 1) yDetPairs)
      (expandSparse (n + 1) lamBPairs)
      (expandSparse (n + 1) lamShPairs)
      (buildFTable n DF) (buildPTable n DP) = true := by decide) :
    ¬ piCodeExists n 3 :=
  no_pi_code_of_checkAllB hn6 DF DP Dy y0Z y1Z _ _ _ _ _ h

end PIQEC.Lower.CompactCert

namespace PIQEC.Lower.CompactCert
set_option maxHeartbeats 1600000 in
theorem no_pi_code_13 : ¬ piCodeExists 13 3 :=
  proveN 13 (by omega) 1487285800 40226554368000 1000000000 (-568814275496535) (81258682213791) [(1,1000000000000000),(2,933957716705881),(3,1000000000000000),(4,1000000000000000),(5,712666616747431),(6,260324869944863)] [] [(12,908925998393409)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_14 : ¬ piCodeExists 14 3 :=
  proveN 14 (by omega) 40156716600 15084957888000 1000000000 (-587285727122244) (78304263616299) [(1,1000000000000000),(2,917978916727134),(3,1000000000000000),(4,1000000000000000),(5,687828053636018),(6,235591272556288)] [] [(13,756353955951019)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_15 : ¬ piCodeExists 15 3 :=
  proveN 15 (by omega) 70578471600 3352212864000 1000000000 (-700848168096604) (87605521012075) [(1,1000000000000000),(2,864845576543641),(3,1000000000000000),(4,1000000000000000),(5,838173838861081),(6,465208680548232)] [] [(14,887921807997836)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_16 : ¬ piCodeExists 16 3 :=
  proveN 16 (by omega) 31256180280 7710089587200 1000000000 (-821835861655044) (96686071959417) [(1,1000000000000000),(2,793347577783545),(3,1000000000000000),(4,1000000000000000),(5,864059164482008),(6,518398063411708)] [] [(15,866645712830527)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_17 : ¬ piCodeExists 17 3 :=
  proveN 17 (by omega) 1031453949240 185042150092800 1000000000 (-646452667436484) (71827574159609) [(1,1000000000000000),(2,894229116392189),(3,1000000000000000),(4,1000000000000000),(5,759817322334709),(6,331834067400706)] [] [(16,564696780484611)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_18 : ¬ piCodeExists 18 3 :=
  proveN 18 (by omega) 462831900300 385504479360000 1000000000 (-848749547501026) (89341557631687) [(1,1000000000000000),(2,568031884478482),(3,731296808681742),(4,1000000000000000),(5,903421642089458),(6,409359891302395)] [] [(17,593451483587496)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_19 : ¬ piCodeExists 19 3 :=
  proveN 19 (by omega) 34249560622200 771008958720000 1000000000 (-938470858787374) (93846585878737) [(1,1000000000000000),(2,763427798409716),(3,1000000000000000),(4,987270467415628),(5,953532746771852),(6,598037891448156)] [] [(18,650092987673862)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_20 : ¬ piCodeExists 20 3 :=
  proveN 20 (by omega) 667866432132900 10408620942720000 1000000000 (-202530427584848) (19288112150938) [(1,699382372980320),(2,1000000000000000),(3,1000000000000000),(4,708297450280481),(5,335720576074982),(6,82232579807147)] [(16,6461510032168),(17,6475480312695)] [(17,331521356887677),(19,232539670100442)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_21 : ¬ piCodeExists 21 3 :=
  proveN 21 (by omega) 1217001054108840 2775632251392000 1000000000 (-657159371756241) (59741261068749) [(1,1000000000000000),(2,872252817021059),(3,1000000000000000),(4,956621561460018),(5,557985969273132),(6,147772577168247)] [] [(18,192821953239604),(20,261710648742609)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_22 : ¬ piCodeExists 22 3 :=
  proveN 22 (by omega) 52331045326680120 5030833455648000 1000000000 (-653597342910164) (56834051557406) [(1,1000000000000000),(2,875507700647343),(3,1000000000000000),(4,1000000000000000),(5,662288027269399),(6,216476745539239)] [] [(18,93527705235630),(19,233455563367573),(21,166582714628910)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_23 : ¬ piCodeExists 23 3 :=
  proveN 23 (by omega) 672827725628744400 8877941392320000 1000000000 (-664292532932883) (55357211077740) [(1,1000000000000000),(2,908601604393801),(3,1000000000000000),(4,952185653910978),(5,697712299633155),(6,283067055742981)] [] [(20,213566145612773),(22,246060582958759)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_24 : ¬ piCodeExists 24 3 :=
  proveN 24 (by omega) 310028461809323400 15289787953440000 1000000000 (-650290235610833) (52022718848867) [(1,1000000000000000),(2,913854692346443),(3,1000000000000000),(4,948387746769553),(5,671015129536138),(6,255978230483565)] [] [(21,187300237521497),(23,229320180241884)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_25 : ¬ piCodeExists 25 3 :=
  proveN 25 (by omega) 15191394628656846600 25751221816320000 1000000000 (-683976513629965) (52613077971536) [(1,1000000000000000),(2,1000000000000000),(3,1000000000000000),(4,1000000000000000),(5,650484283130844),(6,256114222438091)] [] [(21,33933837534114),(22,225758806650267),(24,91152540402919)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_26 : ¬ piCodeExists 26 3 :=
  proveN 26 (by omega) 14086565928390894120 3862683272448000 1000000000 (-741548687861545) (54929032434188) [(1,1000000000000000),(2,900409341376621),(3,1000000000000000),(4,920386968012148),(5,732157205755311),(6,334368057147704)] [] [(22,51773301059759),(23,214848329433057),(25,82208680345873)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_27 : ¬ piCodeExists 27 3 :=
  proveN 27 (by omega) 26196069972095346960 43777077087744000 1000000000 (-754079167452385) (53862297675170) [(1,1000000000000000),(2,1000000000000000),(3,1000000000000000),(4,1000000000000000),(5,713723926885928),(6,328651274054994)] [] [(23,37897685282567),(24,234248607259740),(26,50686721636177)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_28 : ¬ piCodeExists 28 3 :=
  proveN 28 (by omega) 720391924232622041400 109442692719360000 1000000000 (-727717344739338) (50186903085472) [(1,1000000000000000),(2,883049802102393),(3,1000000000000000),(4,973082675183967),(5,746936655988906),(6,307460603528355)] [] [(24,1740986687018),(25,212005263748830),(27,87478628038145)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_29 : ¬ piCodeExists 29 3 :=
  proveN 29 (by omega) 82124679362518912719600 171301605995520000 1000000000 (-708773501223828) (47251066748255) [(1,1000000000000000),(2,1000000000000000),(3,1000000000000000),(4,1000000000000000),(5,671285237086895),(6,282440450657313)] [] [(26,230136176403688),(28,7570657069953)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_30 : ¬ piCodeExists 30 3 :=
  proveN 30 (by omega) 76910414006168505562800 264089975909760000 1000000000 (-718137845776397) (46330973921058) [(1,1000000000000000),(2,1000000000000000),(3,1000000000000000),(4,1000000000000000),(5,721916963598345),(6,321434893467246)] [(24,11110855400403)] [(27,239572899792085),(29,4343791463210)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_31 : ¬ piCodeExists 31 3 :=
  proveN 31 (by omega) 144354930903885502748640 401416763382835200 1000000000 (-552859067219379) (34553191701211) [(1,1000000000000000),(2,977823301583122),(3,1000000000000000),(4,924238595502356),(5,654996415689382),(6,267885123977699)] [(8,36780137114399),(15,2906721305887),(24,11768579410704),(25,11561590636714),(26,2148718094960)] [(28,268094539843713)]
set_option maxHeartbeats 1600000 in
theorem no_pi_code_32 : ¬ piCodeExists 32 3 :=
  proveN 32 (by omega) 4547180323472393336582160 602125145074252800 1000000000 (-247649469442892) (15008558754115) [(1,786084073930839),(2,863999195565848),(3,1000000000000000),(4,849469979162180),(5,595339292954105),(6,376664523425030)] [(15,55242087681815),(16,34615769006938)] [(0,25803267034415),(2,70947549558565),(3,12883550319000),(4,53625003011809),(5,75892070521723),(7,81618637088327),(9,55013820645202),(11,43009127336644),(21,57959429148714),(29,248656419013167)]

theorem no_pi_code_le_32 : ∀ n : ℕ, n ≤ 32 → ¬ piCodeExists n 3 := by
  intro n hn
  by_cases h12 : n ≤ 12
  · exact no_pi_code_le_four_t (t := 3) (by omega)
  · interval_cases n
    · exact no_pi_code_13
    · exact no_pi_code_14
    · exact no_pi_code_15
    · exact no_pi_code_16
    · exact no_pi_code_17
    · exact no_pi_code_18
    · exact no_pi_code_19
    · exact no_pi_code_20
    · exact no_pi_code_21
    · exact no_pi_code_22
    · exact no_pi_code_23
    · exact no_pi_code_24
    · exact no_pi_code_25
    · exact no_pi_code_26
    · exact no_pi_code_27
    · exact no_pi_code_28
    · exact no_pi_code_29
    · exact no_pi_code_30
    · exact no_pi_code_31
    · exact no_pi_code_32
end PIQEC.Lower.CompactCert

namespace PIQEC.Bridge

private abbrev OSym := OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli

private def toPauli : OSym → PIQEC.Pauli
  | OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli.I => PIQEC.Pauli.I
  | OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli.X => PIQEC.Pauli.X
  | OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli.Y => PIQEC.Pauli.Y
  | OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli.Z => PIQEC.Pauli.Z

private lemma pauliFlip_eq (p : OSym) (b : Bool) :
    PIQEC.pauliFlip (toPauli p) b = OMA.S_minimum_symmetric_qubit_code_three_errors.pauliFlip p b := by
  cases p <;> rfl

private lemma pauliPhase_eq (p : OSym) (b : Bool) :
    PIQEC.pauliPhase (toPauli p) b = OMA.S_minimum_symmetric_qubit_code_three_errors.pauliPhase p b := by
  cases p <;> cases b <;> rfl

private lemma applyPauli_eq {n : ℕ} (P : Fin n → OSym) (c : (Fin n → Bool) → ℂ) :
    PIQEC.applyPauli (fun i => toPauli (P i)) c =
      OMA.S_minimum_symmetric_qubit_code_three_errors.applyPauli P c := by
  funext y
  change (∏ i, PIQEC.pauliPhase (toPauli (P i)) (PIQEC.pauliFlip (toPauli (P i)) (y i))) *
      c (fun i => PIQEC.pauliFlip (toPauli (P i)) (y i)) =
    (∏ i, OMA.S_minimum_symmetric_qubit_code_three_errors.pauliPhase (P i)
      (OMA.S_minimum_symmetric_qubit_code_three_errors.pauliFlip (P i) (y i))) *
      c (fun i => OMA.S_minimum_symmetric_qubit_code_three_errors.pauliFlip (P i) (y i))
  simp only [pauliFlip_eq, pauliPhase_eq]

private lemma pauliWeight_eq {n : ℕ} (P : Fin n → OSym) :
    PIQEC.pauliWeight (fun i => toPauli (P i)) =
      OMA.S_minimum_symmetric_qubit_code_three_errors.pauliWeight P := by
  change (Finset.univ.filter (fun i : Fin n => toPauli (P i) ≠ PIQEC.Pauli.I)).card =
    (Finset.univ.filter (fun i : Fin n => P i ≠ OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli.I)).card
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases P i <;> simp [toPauli]

theorem admissible_imp_piCodeExists {n : ℕ}
    (h : OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible n) :
    PIQEC.piCodeExists n 3 := by
  rcases h with ⟨c, horth, hsym, hkl⟩
  refine ⟨⟨c, hsym, horth, fun P hwt => ?_⟩⟩
  let P' : Fin n → OSym := fun i =>
    match P i with
    | PIQEC.Pauli.I => OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli.I
    | PIQEC.Pauli.X => OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli.X
    | PIQEC.Pauli.Y => OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli.Y
    | PIQEC.Pauli.Z => OMA.S_minimum_symmetric_qubit_code_three_errors.Pauli.Z
  have hP : (fun i => toPauli (P' i)) = P := by
    funext i; dsimp [P']; cases P i <;> rfl
  rw [← hP] at hwt ⊢
  rw [pauliWeight_eq] at hwt
  rcases hkl P' (by omega) with ⟨lam, hlam⟩
  refine ⟨lam, fun a b => ?_⟩
  rw [applyPauli_eq]
  exact hlam a b

theorem no_admissible_le_32 :
    ∀ n : ℕ, n ≤ 32 → ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible n := by
  intro n hn hadm
  exact PIQEC.Lower.CompactCert.no_pi_code_le_32 n hn (admissible_imp_piCodeExists hadm)

end PIQEC.Bridge

theorem OMA.solution : OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1.H1 :=
  PIQEC.Bridge.no_admissible_le_32
