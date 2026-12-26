import OMAStatements.S_mo_370828
import Mathlib

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_370828
open Matrix

namespace OMA.P_mo_370828

theorem finSum_eq : ∀ {n : Nat} (f : Fin n → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [finSum]
    rw [finSum_eq]
    rfl

theorem finSumNat_eq : ∀ {n : Nat} (f : Fin n → Nat), finSumNat f = ∑ i, f i
  | 0, f => by simp [finSumNat]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [finSumNat]
    rw [finSumNat_eq]
    rfl

def toM {n : Nat} (A : Mat n) : Matrix (Fin n) (Fin n) ℤ := A

theorem toM_inj {n : Nat} {A B : Mat n} : A = B ↔ toM A = toM B := Iff.rfl

theorem tm {n : Nat} (A B : Mat n) : toM (matMul A B) = toM A * toM B := by
  ext i j
  rw [Matrix.mul_apply]
  simp [toM, matMul, finSum_eq]

theorem ti (n : Nat) : toM (matId n) = 1 := by
  ext i j
  simp [toM, matId, Matrix.one_apply]

theorem tt {n : Nat} (A : Mat n) : toM (matTrans A) = (toM A)ᵀ := by
  ext i j
  rfl

theorem tn {n : Nat} (A : Mat n) : toM (matNeg A) = -(toM A) := by
  ext i j
  rfl

theorem tp {n : Nat} (A : Mat n) : ∀ k : Nat, toM (matPow A k) = (toM A) ^ k
  | 0 => by simp only [matPow, ti, pow_zero]
  | k + 1 => by
    simp only [matPow]
    rw [tm, tp A k, pow_succ]

theorem tf {n : Nat} (E : Mat n) (x : Fin n → ℤ) :
    titsForm E x = x ⬝ᵥ (toM E *ᵥ x) := by
  simp [titsForm, finSum_eq, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, toM]

theorem ec_refl {n : Nat} (E : Mat n) : IsEulerCongruent E E := by
  refine ⟨matId n, matId n, ?_, ?_, ?_⟩
  · rw [toM_inj, tm, ti]; simp
  · rw [toM_inj, tm, ti]; simp
  · rw [toM_inj, tm, tm, tt, ti]; simp

theorem ec_symm {n : Nat} {E1 E2 : Mat n} (h : IsEulerCongruent E1 E2) :
    IsEulerCongruent E2 E1 := by
  obtain ⟨D, Dinv, h1, h2, h3⟩ := h
  subst h3
  refine ⟨Dinv, D, h2, h1, ?_⟩
  rw [toM_inj, tm, ti] at h1
  rw [toM_inj]
  simp only [tm, tt]
  generalize toM D = d at *
  generalize toM Dinv = di at *
  have e : diᵀ * (dᵀ * (toM E1 * d) * di) = (d * di)ᵀ * toM E1 * (d * di) := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e, h1]; simp

theorem ec_trans {n : Nat} {E1 E2 E3 : Mat n} (h12 : IsEulerCongruent E1 E2)
    (h23 : IsEulerCongruent E2 E3) : IsEulerCongruent E1 E3 := by
  obtain ⟨D, Di, h1, h2, h3⟩ := h12
  obtain ⟨F, Fi, g1, g2, g3⟩ := h23
  subst h3 g3
  refine ⟨matMul D F, matMul Fi Di, ?_, ?_, ?_⟩
  · rw [toM_inj, tm, ti] at h1 g1
    rw [toM_inj, tm, tm, tm, ti]
    calc toM D * toM F * (toM Fi * toM Di) = toM D * (toM F * toM Fi) * toM Di := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [g1, Matrix.mul_one, h1]
  · rw [toM_inj, tm, ti] at h2 g2
    rw [toM_inj, tm, tm, tm, ti]
    calc toM Fi * toM Di * (toM D * toM F) = toM Fi * (toM Di * toM D) * toM F := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, g2]
  · rw [toM_inj]
    simp only [tm, tt, Matrix.transpose_mul, Matrix.mul_assoc]

theorem pd_pres {n : Nat} {E1 E2 : Mat n} (h : IsEulerCongruent E1 E2) (hp : IsPosDef E1) :
    IsPosDef E2 := by
  obtain ⟨D, Dinv, h1, h2, h3⟩ := h
  subst h3
  rw [toM_inj, tm, ti] at h2
  intro x hx
  rw [tf, tm, tm, tt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  have hp' := hp (toM D *ᵥ x)
  rw [tf] at hp'
  apply hp'
  by_contra hc
  push Not at hc
  have h0 : toM D *ᵥ x = 0 := funext hc
  have hx0 : x = 0 := by
    have : x = toM Dinv *ᵥ (toM D *ᵥ x) := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [this, h0, Matrix.mulVec_zero]
  obtain ⟨i, hi⟩ := hx
  exact hi (by rw [hx0]; rfl)

theorem cox {n : Nat} {E1 E1inv E2 E2inv : Mat n} (h : IsEulerCongruent E1 E2)
    (a : matMul E1 E1inv = matId n) (_b : matMul E1inv E1 = matId n)
    (_c : matMul E2 E2inv = matId n) (d : matMul E2inv E2 = matId n) (k : Nat) :
    matPow (matNeg (matMul E1inv (matTrans E1))) k = matId n ↔
    matPow (matNeg (matMul E2inv (matTrans E2))) k = matId n := by
  obtain ⟨D, Dinv, h1, h2, h3⟩ := h
  subst h3
  rw [toM_inj, tm, ti] at h1 h2 a
  rw [toM_inj, tm, tm, tm, tt, ti] at d
  rw [toM_inj, toM_inj, tp, tp, tn, tn, tm, tm, tt, tt, tm, tm, tt, ti]
  generalize toM D = D at *
  generalize toM Dinv = Dinv at *
  generalize toM E1 = E1 at *
  generalize toM E1inv = E1inv at *
  generalize toM E2inv = E2inv at *
  have key : Dᵀ * (E1 * D) * (Dinv * E1inv * Dinvᵀ) = 1 := by
    calc Dᵀ * (E1 * D) * (Dinv * E1inv * Dinvᵀ) = Dᵀ * (E1 * (D * Dinv) * E1inv) * Dinvᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (Dinv * D)ᵀ := by rw [h1, Matrix.mul_one, a, Matrix.mul_one, Matrix.transpose_mul]
      _ = 1 := by rw [h2, Matrix.transpose_one]
  have hinv : E2inv = Dinv * E1inv * Dinvᵀ := by
    calc E2inv = E2inv * (Dᵀ * (E1 * D) * (Dinv * E1inv * Dinvᵀ)) := by rw [key, Matrix.mul_one]
      _ = (E2inv * (Dᵀ * (E1 * D))) * (Dinv * E1inv * Dinvᵀ) := by simp only [Matrix.mul_assoc]
      _ = Dinv * E1inv * Dinvᵀ := by rw [d, Matrix.one_mul]
  have hDD : Dinvᵀ * Dᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have hphi : -(E2inv * (Dᵀ * (E1 * D))ᵀ) = Dinv * (-(E1inv * E1ᵀ)) * D := by
    rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc -(Dinv * E1inv * Dinvᵀ * (Dᵀ * E1ᵀ * D))
        = -(Dinv * E1inv * (Dinvᵀ * Dᵀ) * E1ᵀ * D) := by simp only [Matrix.mul_assoc]
      _ = Dinv * (-(E1inv * E1ᵀ)) * D := by
          rw [hDD, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
  have hp : ∀ (P : Matrix (Fin n) (Fin n) ℤ) (m : Nat), (Dinv * P * D) ^ m = Dinv * P ^ m * D := by
    intro P m
    induction m with
    | zero => simp [h2]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc Dinv * P ^ m * D * (Dinv * P * D) = Dinv * P ^ m * (D * Dinv) * P * D := by
            simp only [Matrix.mul_assoc]
        _ = Dinv * (P ^ m * P) * D := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hphi, hp]
  constructor
  · intro hk; rw [hk, Matrix.mul_one, h2]
  · intro hk
    calc (-(E1inv * E1ᵀ)) ^ k = D * (Dinv * (-(E1inv * E1ᵀ)) ^ k * D) * Dinv := by
          simp only [← Matrix.mul_assoc]; rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = 1 := by rw [hk, Matrix.mul_one, h1]

theorem bgp_inv {n : Nat} (Q : Quiver n) (v : Fin n) (x : Fin n → Int) :
    bgpReflectionMap Q v (bgpReflectionMap Q v x) = x := by
  funext i
  by_cases hi : i = v
  · subst hi
    simp only [bgpReflectionMap, if_true, finSum_eq]
    have : ∑ k, Int.ofNat (Q.arrows k i) * (if k = i then (∑ k, Int.ofNat (Q.arrows k i) * x k) - x i else x k)
        = ∑ k, Int.ofNat (Q.arrows k i) * x k := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i
      · subst hk; simp [Q.no_loops]
      · simp [hk]
    rw [this]; ring
  · simp [bgpReflectionMap, hi]

theorem split2 {n : Nat} (v : Fin n) (F : Fin n → Fin n → ℤ) :
    ∑ i, ∑ j, F i j = F v v + ∑ j ∈ Finset.univ.erase v, F v j + ∑ i ∈ Finset.univ.erase v, F i v
      + ∑ i ∈ Finset.univ.erase v, ∑ j ∈ Finset.univ.erase v, F i j := by
  have h : ∀ i, ∑ j, F i j = F i v + ∑ j ∈ Finset.univ.erase v, F i j := fun i =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [h, Finset.sum_add_distrib]
  ring

theorem bgp_iso {n : Nat} (Q : Quiver n) (v : Fin n) (hv : IsSink Q v) (x y : Fin n → Int) :
    ringelForm (bgpReflect Q v) (bgpReflectionMap Q v x) (bgpReflectionMap Q v y) =
      ringelForm Q x y := by
  have hu : ∀ (z : Fin n → ℤ) i, i ≠ v → bgpReflectionMap Q v z i = z i := by
    intro z i h; simp [bgpReflectionMap, h]
  have hsum : ∀ z : Fin n → ℤ, ∑ k, (Q.arrows k v : ℤ) * z k =
      ∑ k ∈ Finset.univ.erase v, (Q.arrows k v : ℤ) * z k := by
    intro z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp [Q.no_loops]
  have huv : ∀ z : Fin n → ℤ, bgpReflectionMap Q v z v =
      (∑ k ∈ Finset.univ.erase v, (Q.arrows k v : ℤ) * z k) - z v := by
    intro z; rw [← hsum]; simp [bgpReflectionMap, finSum_eq]
  have hR : ∀ i j, i ≠ v → j ≠ v → ringelMat (bgpReflect Q v) i j = ringelMat Q i j := by
    intro i j hi hj; simp [ringelMat, bgpReflect, hi, hj]
  have hRvv : ringelMat (bgpReflect Q v) v v = 1 := by simp [ringelMat, bgpReflect, Q.no_loops]
  have hRvj : ∀ j, j ≠ v → ringelMat (bgpReflect Q v) v j = -(Q.arrows j v : ℤ) := by
    intro j hj; simp [ringelMat, bgpReflect, Ne.symm hj]
  have hRiv : ∀ i, i ≠ v → ringelMat (bgpReflect Q v) i v = 0 := by
    intro i hi; simp [ringelMat, bgpReflect, hi]
  have hQvv : ringelMat Q v v = 1 := by simp [ringelMat, Q.no_loops]
  have hQvj : ∀ j, j ≠ v → ringelMat Q v j = 0 := by
    intro j hj; simp [ringelMat, Ne.symm hj, hv j]
  have hQiv : ∀ i, i ≠ v → ringelMat Q i v = -(Q.arrows i v : ℤ) := by
    intro i hi; simp [ringelMat, hi]
  simp only [ringelForm, finSum_eq]
  rw [split2 v, split2 v]
  have e2 : ∑ j ∈ Finset.univ.erase v, bgpReflectionMap Q v x v * ringelMat (bgpReflect Q v) v j *
      bgpReflectionMap Q v y j = -(bgpReflectionMap Q v x v) *
      ∑ j ∈ Finset.univ.erase v, (Q.arrows j v : ℤ) * y j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_erase] at hj
    rw [hRvj j hj.1, hu y j hj.1]; ring
  have e3 : ∑ i ∈ Finset.univ.erase v, bgpReflectionMap Q v x i * ringelMat (bgpReflect Q v) i v *
      bgpReflectionMap Q v y v = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_erase] at hi
    rw [hRiv i hi.1]; ring
  have e4 : ∑ i ∈ Finset.univ.erase v, ∑ j ∈ Finset.univ.erase v,
      bgpReflectionMap Q v x i * ringelMat (bgpReflect Q v) i j * bgpReflectionMap Q v y j =
      ∑ i ∈ Finset.univ.erase v, ∑ j ∈ Finset.univ.erase v, x i * ringelMat Q i j * y j := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_erase] at hi hj
    rw [hR i j hi.1 hj.1, hu x i hi.1, hu y j hj.1]
  have f2 : ∑ j ∈ Finset.univ.erase v, x v * ringelMat Q v j * y j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_erase] at hj
    rw [hQvj j hj.1]; ring
  have f3 : ∑ i ∈ Finset.univ.erase v, x i * ringelMat Q i v * y v =
      -(∑ i ∈ Finset.univ.erase v, (Q.arrows i v : ℤ) * x i) * y v := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_erase] at hi
    rw [hQiv i hi.1]; ring
  rw [e2, e3, e4, f2, f3, hRvv, hQvv, huv x, huv y]
  ring



def permList : List ((Fin 3 → Fin 3) × (Fin 3 → Fin 3)) :=
  [(![0, 1, 2], ![0, 1, 2]), (![1, 0, 2], ![1, 0, 2]), (![2, 1, 0], ![2, 1, 0]),
   (![0, 2, 1], ![0, 2, 1]), (![1, 2, 0], ![2, 0, 1]), (![2, 0, 1], ![1, 2, 0])]

abbrev PE (A B : Mat 3) : Prop :=
  ∃ p ∈ permList, (∀ i, p.2 (p.1 i) = i) ∧ (∀ i, p.1 (p.2 i) = i) ∧ ∀ i j, A (p.1 i) (p.1 j) = B i j

theorem PE_imp {A B : Mat 3} (h : PE A B) : IsPermEquiv A B := by
  obtain ⟨p, _, h1, h2, h3⟩ := h
  exact ⟨p.1, p.2, h1, h2, h3⟩

theorem notPE (A B : Mat 3) (h : ∀ a b c : Fin 3, ¬ ∀ i j, A (![a, b, c] i) (![a, b, c] j) = B i j) :
    ¬ IsPermEquiv A B := by
  rintro ⟨σ, τ, _, _, h3⟩
  apply h (σ 0) (σ 1) (σ 2)
  intro i j
  have e : ∀ k, ![σ 0, σ 1, σ 2] k = σ k := by intro k; fin_cases k <;> rfl
  rw [e, e]; exact h3 i j

def aF (a01 a02 a10 a12 a20 a21 : Nat) : Fin 3 → Fin 3 → Nat := fun i j =>
  if i = 0 ∧ j = 1 then a01 else if i = 0 ∧ j = 2 then a02 else
  if i = 1 ∧ j = 0 then a10 else if i = 1 ∧ j = 2 then a12 else
  if i = 2 ∧ j = 0 then a20 else if i = 2 ∧ j = 1 then a21 else 0

def rF (r012 r021 r102 r120 r201 r210 : Bool) : Fin 3 → Fin 3 → Fin 3 → Bool := fun i k j =>
  if i = 0 ∧ k = 1 ∧ j = 2 then r012 else if i = 0 ∧ k = 2 ∧ j = 1 then r021 else
  if i = 1 ∧ k = 0 ∧ j = 2 then r102 else if i = 1 ∧ k = 2 ∧ j = 0 then r120 else
  if i = 2 ∧ k = 0 ∧ j = 1 then r201 else if i = 2 ∧ k = 1 ∧ j = 0 then r210 else false

def cartG (A : Fin 3 → Fin 3 → Nat) (R : Fin 3 → Fin 3 → Fin 3 → Bool) : Mat 3 :=
  fun i j =>
    if i = j then 1
    else if A i j = 1 then 1
    else if (A i 0 = 1 ∧ A 0 j = 1 ∧ R i 0 j = false) ∨
            (A i 1 = 1 ∧ A 1 j = 1 ∧ R i 1 j = false) ∨
            (A i 2 = 1 ∧ A 2 j = 1 ∧ R i 2 j = false) then 1
    else 0

abbrev Goal4 (C : Mat 3) : Prop :=
  PE C (cartanTree3 a3Linear) ∨ PE C (cartanTree3 a3Sink) ∨ PE C (cartanTree3 a3Source) ∨
    PE C (cartanTree3 a3RadSqZero)

def P2 (a01 a02 a10 a12 a20 a21 : Nat) : Prop :=
  ∀ r012 r021 r102 r120 r201 r210 : Bool,
    Goal4 (cartG (aF a01 a02 a10 a12 a20 a21) (rF r012 r021 r102 r120 r201 r210))

instance (a01 a02 a10 a12 a20 a21 : Nat) : Decidable (P2 a01 a02 a10 a12 a20 a21) := by
  unfold P2; infer_instance

def P1 (a01 a02 a10 a12 a20 a21 : Nat) : Prop :=
  a01 + a10 ≤ 1 → a02 + a20 ≤ 1 → a12 + a21 ≤ 1 → a01 + a02 + a10 + a12 + a20 + a21 = 2 →
    P2 a01 a02 a10 a12 a20 a21

instance (a01 a02 a10 a12 a20 a21 : Nat) : Decidable (P1 a01 a02 a10 a12 a20 a21) := by
  unfold P1; infer_instance

theorem dec_class : ∀ a01, a01 < 2 → ∀ a02, a02 < 2 → ∀ a10, a10 < 2 → ∀ a12, a12 < 2 →
    ∀ a20, a20 < 2 → ∀ a21, a21 < 2 → P1 a01 a02 a10 a12 a20 a21 := by
  decide +kernel

theorem classify (B : TreeBoundQuiver3) :
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Linear) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Sink) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Source) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3RadSqZero) := by
  have hC : cartanTree3 B = cartG (aF (B.adj 0 1) (B.adj 0 2) (B.adj 1 0) (B.adj 1 2) (B.adj 2 0)
      (B.adj 2 1)) (rF (B.rel 0 1 2) (B.rel 0 2 1) (B.rel 1 0 2) (B.rel 1 2 0) (B.rel 2 0 1)
      (B.rel 2 1 0)) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [cartanTree3, cartG, aF, rF, B.no_loops]
  have s01 := B.simple_asym 0 1
  have s02 := B.simple_asym 0 2
  have s12 := B.simple_asym 1 2
  have te := B.two_edges
  simp only [finSumNat_eq, Fin.sum_univ_three, B.no_loops] at te
  have h := dec_class (B.adj 0 1) (by omega) (B.adj 0 2) (by omega) (B.adj 1 0) (by omega)
    (B.adj 1 2) (by omega) (B.adj 2 0) (by omega) (B.adj 2 1) (by omega)
  unfold P1 P2 at h
  have h := h (by omega) (by omega) (by omega) (by omega) (B.rel 0 1 2) (B.rel 0 2 1) (B.rel 1 0 2)
    (B.rel 1 2 0) (B.rel 2 0 1) (B.rel 2 1 0)
  rw [hC]
  rcases h with h | h | h | h
  · exact Or.inl (PE_imp h)
  · exact Or.inr (Or.inl (PE_imp h))
  · exact Or.inr (Or.inr (Or.inl (PE_imp h)))
  · exact Or.inr (Or.inr (Or.inr (PE_imp h)))

theorem cL : cartanTree3 a3Linear = ![![1, 1, 1], ![0, 1, 1], ![0, 0, 1]] := by decide +kernel
theorem cS : cartanTree3 a3Sink = ![![1, 1, 0], ![0, 1, 0], ![0, 1, 1]] := by decide +kernel
theorem cSo : cartanTree3 a3Source = ![![1, 0, 0], ![1, 1, 1], ![0, 0, 1]] := by decide +kernel
theorem cR : cartanTree3 a3RadSqZero = ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] := by decide +kernel

theorem tf3 (E : Mat 3) (x : Fin 3 → Int) : titsForm E x =
    x 0 * E 0 0 * x 0 + x 0 * E 0 1 * x 1 + x 0 * E 0 2 * x 2 +
    (x 1 * E 1 0 * x 0 + x 1 * E 1 1 * x 1 + x 1 * E 1 2 * x 2) +
    (x 2 * E 2 0 * x 0 + x 2 * E 2 1 * x 1 + x 2 * E 2 2 * x 2) := by
  simp only [titsForm, finSum_eq, Fin.sum_univ_three]

theorem tf2 (E : Mat 2) (x : Fin 2 → Int) : titsForm E x =
    x 0 * E 0 0 * x 0 + x 0 * E 0 1 * x 1 + (x 1 * E 1 0 * x 0 + x 1 * E 1 1 * x 1) := by
  simp only [titsForm, finSum_eq, Fin.sum_univ_two]

theorem pdL : IsPosDef (cartanTree3 a3Linear) := by
  intro x hx
  rw [cL, tf3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  obtain ⟨i, hi⟩ := hx
  fin_cases i <;> simp at hi <;>
    nlinarith [mul_self_pos.mpr hi, sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem pd2 (E : Mat 3) (hE : E = ![![1, 1, 0], ![0, 1, 0], ![0, 1, 1]] ∨
    E = ![![1, 0, 0], ![1, 1, 1], ![0, 0, 1]] ∨ E = ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]) :
    IsPosDef E := by
  intro x hx
  obtain ⟨i, hi⟩ := hx
  rcases hE with rfl | rfl | rfl <;> rw [tf3] <;>
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;>
  fin_cases i <;> simp at hi <;>
    nlinarith [mul_self_pos.mpr hi, sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg (x 2)]

theorem part3d : ∀ B ∈ [a3Linear, a3Sink, a3Source, a3RadSqZero],
       IsPosDef (cartanTree3 B) ∧
       ∃ Cinv : Mat 3,
         matMul (cartanTree3 B) Cinv = matId 3 ∧
         matMul Cinv (cartanTree3 B) = matId 3 ∧
         let Φ := matNeg (matMul Cinv (matTrans (cartanTree3 B)))
         matPow Φ 4 = matId 3 ∧
         matPow Φ 1 ≠ matId 3 ∧
         matPow Φ 2 ≠ matId 3 ∧
         matPow Φ 3 ≠ matId 3 := by
  intro B hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl
  · exact ⟨pdL, ![![1, -1, 0], ![0, 1, -1], ![0, 0, 1]], by decide +kernel, by decide +kernel,
      by dsimp only; decide +kernel⟩
  · exact ⟨by rw [cS]; exact pd2 _ (Or.inl rfl), ![![1, -1, 0], ![0, 1, 0], ![0, -1, 1]],
      by decide +kernel, by decide +kernel, by dsimp only; decide +kernel⟩
  · exact ⟨by rw [cSo]; exact pd2 _ (Or.inr (Or.inl rfl)), ![![1, 0, 0], ![-1, 1, -1], ![0, 0, 1]],
      by decide +kernel, by decide +kernel, by dsimp only; decide +kernel⟩
  · exact ⟨by rw [cR]; exact pd2 _ (Or.inr (Or.inr rfl)), ![![1, -1, 1], ![0, 1, -1], ![0, 0, 1]],
      by decide +kernel, by decide +kernel, by dsimp only; decide +kernel⟩

theorem rA2 : ringelMat a2Quiver = ![![1, -1], ![0, 1]] := by decide +kernel
theorem rK : ringelMat kroneckerQuiver = ![![1, -2], ![0, 1]] := by decide +kernel

theorem pdA2 : IsPosDef (ringelMat a2Quiver) := by
  intro x hx
  rw [rA2, tf2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  obtain ⟨i, hi⟩ := hx
  fin_cases i <;> simp at hi <;>
    nlinarith [mul_self_pos.mpr hi, sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

theorem npdK : ¬ IsPosDef (ringelMat kroneckerQuiver) := by
  intro h
  have := h ![1, 1] ⟨0, by decide⟩
  rw [rK] at this
  revert this
  decide +kernel

end OMA.P_mo_370828

open OMA.P_mo_370828
theorem OMA.solution : type_of% @OMA.S_mo_370828.main := by
  refine ⟨⟨fun E => ec_refl E, fun h => ec_symm h, fun h1 h2 => ec_trans h1 h2,
    fun h hp => pd_pres h hp, fun h a b c d k => cox h a b c d k⟩,
    fun Q v hv => ⟨bgp_inv Q v, bgp_iso Q v hv⟩, ⟨?_, classify, ?_, part3d⟩,
    ⟨pdA2, npdK, fun h => npdK (pd_pres h pdA2)⟩⟩
  · exact ⟨notPE _ _ (by decide +kernel), notPE _ _ (by decide +kernel),
      notPE _ _ (by decide +kernel), notPE _ _ (by decide +kernel),
      notPE _ _ (by decide +kernel), notPE _ _ (by decide +kernel)⟩
  · refine ⟨⟨![![-1, -1, 0], ![1, 0, 0], ![0, 1, 1]], ![![0, 1, 0], ![-1, -1, 0], ![1, 1, 1]],
      by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨![![-1, -1, 0], ![0, 0, -1], ![0, 1, 1]], ![![-1, -1, -1], ![0, 1, 1], ![0, -1, 0]],
      by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨![![-1, -1, 0], ![1, 0, 0], ![0, 0, -1]], ![![0, 1, 0], ![-1, -1, 0], ![0, 0, -1]],
      by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
