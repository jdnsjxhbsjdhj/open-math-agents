import OMAStatements.S_mo_81129
import Mathlib

open OMA.S_mo_81129 Finset

namespace OMA_Helpers

variable {n : Nat} {M : IntMatrix n} {Z : Cycle n}

lemma sums (f : Fin n → ℤ) : intSumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [intSumFin]
  | succ n ih => rw [intSumFin, Fin.sum_univ_succ, ih]; rfl

lemma conn (h : ∀ i : Fin n, i.val ≠ 0 → ∃ j : Fin n, j.val < i.val ∧ Adj M j i) :
    IsConnected M := by
  intro u v
  let R := fun i => ∃ k, ReachableIn M k u i
  have step : ∀ i j, Adj M i j → R i → R j := by
    rintro i j a ⟨k,hk⟩
    exact ⟨k+1, Or.inr ⟨i,hk,a⟩⟩
  have aux (P : Fin n → Prop) (s : ∀ i j, Adj M i j → P i → P j)
      (b : ∀ i : Fin n, i.val = 0 → P i) (i : Fin n) : P i := by
    induction i using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
    | h i ih =>
      by_cases e : i.val = 0
      · exact b i e
      obtain ⟨j,l,a⟩ := h i e
      exact s j i a (ih j l)
  apply aux R step _ v
  intro i e
  by_contra hn
  apply aux (fun j => ¬ R j) _ _ u ⟨0,rfl⟩
  · intro j k a hj hk
    exact hj (step k j ⟨a.1.symm, by rw [M.symm]; exact a.2⟩ hk)
  · intro j ej
    rwa [show j = i from Fin.ext (ej.trans e.symm)]

lemma positive (c : IsConnected M) (p : IsPosCycle Z) (a : IsAntinef M Z)
    (i : Fin n) : 1 ≤ Z i := by
  obtain ⟨u,hu⟩ := p
  obtain ⟨k,hk⟩ := c u i
  induction k generalizing i with
  | zero => exact (show u = i from hk) ▸ hu
  | succ k ih =>
    rcases (show ReachableIn M k u i ∨ ∃ w, ReachableIn M k u w ∧ Adj M w i from hk) with h|⟨w,h,hw⟩
    · exact ih i h
    by_contra! h0
    have H := a i
    rw [cycleDot, sums] at H
    have L := single_le_sum (f := fun j => (Z j : ℤ) * M.entry j i)
      (s := univ) (by
        intro j _
        by_cases e : j = i
        · simp [e, show Z i = 0 by omega]
        exact mul_nonneg (by positivity) (M.off_nonneg j i e)) (mem_univ w)
    have := ih w h
    exact (not_lt_of_ge (L.trans H)) (mul_pos (by omega) (by have := hw.2; omega))

lemma crit (hn : 1 ≤ n) (c : IsConnected M) :
    IsFundamentalCycle M (onesCycle n) ↔ ∀ i, offDiagSum M i ≤ -M.entry i i := by
  have eq (i : Fin n) : cycleDot M (onesCycle n) i = offDiagSum M i + M.entry i i := by
    simp only [cycleDot, onesCycle, offDiagSum, sums, Nat.cast_one, one_mul]
    rw [← sum_ite_eq' univ i (fun j => M.entry j i) |>.trans (if_pos (mem_univ i))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp_all
  constructor
  · intro h i
    have := h.2.1 i
    rw [eq] at this
    omega
  · intro h
    refine ⟨⟨⟨0,hn⟩,le_rfl⟩, ?_, fun _ p a => positive c p a⟩
    intro i
    rw [eq]
    specialize h i
    omega

lemma part1 : Part1ArtinFundamentalCycleCriterion := by
  refine ⟨fun _ _ c _ => positive c, ?_, fun _ hn _ => crit hn, ?_⟩
  · intro n M Z W h g i
    exact le_antisymm (h.2.2 W g.1 g.2.1 i) (g.2.2 Z h.1 h.2.1 i)
  · intro n hn M c g
    simp [crit hn c, g.1]

def spike (k : ℕ) (x : ℤ) (j : Fin n) : ℤ := if j.val = k then x else 0

lemma total (k : ℕ) (x : ℤ) (h : k < n) :
    ∑ j : Fin n, spike k x j = x := by
  rw [sum_eq_single (⟨k,h⟩ : Fin n)]
  · simp [spike]
  · intro j _ hj
    exact if_neg (fun e => hj (Fin.ext e))
  · simp

lemma part4 : Part4StarGraphThreshold := by
  intro d k hk
  have c : IsConnected (matStar d k hk) := by
    apply conn
    intro i hi
    refine ⟨⟨0,by omega⟩, by change 0 < i.val; omega, ?_⟩
    have ne : (0 : Fin (d+1)) ≠ i := fun e => hi (by rw [← e]; rfl)
    exact ⟨ne, by change 1 ≤ (matStar d k hk).entry 0 i; simp [matStar, ne]⟩
  refine ⟨c, (crit (by omega) c).trans ?_⟩
  have center : offDiagSum (matStar d k hk) 0 = d := by
    simp [offDiagSum, sums, Fin.sum_univ_succ, matStar]
  constructor
  · intro h
    specialize h 0
    rw [center] at h
    simpa [matStar] using h
  · intro h i
    by_cases e : i.val = 0
    · rw [show i = 0 from Fin.ext e, center]
      simp [matStar,h]
    have eq : offDiagSum (matStar d k hk) i = 1 := by
      rw [offDiagSum,sums, ← total (n := d+1) 0 1 (by omega)]
      apply sum_congr rfl
      intro j _
      simp only [spike, matStar, Fin.ext_iff]
      split_ifs <;> omega
    rw [eq]
    simp only [matStar, ite_true, if_neg e]; decide

lemma typeA (hn : 1 ≤ n) : IsConnected (matA n) ∧ IsCrepant (matA n) ∧
    IsFundamentalCycle (matA n) (onesCycle n) ∧
    cycleSelfInt (matA n) (onesCycle n) = -2 := by
  have c : IsConnected (matA n) := by
    apply conn
    intro i hi
    refine ⟨⟨i.val-1,by omega⟩, ?_, ?_, ?_⟩
    · simp only; omega
    · simp only [ne_eq, Fin.ext_iff]; omega
    · simp only [matA, Fin.ext_iff]; split_ifs <;> omega
  have dot (i : Fin n) : cycleDot (matA n) (onesCycle n) i =
      spike 0 (-1) i + spike (n-1) (-1) i := by
    rw [cycleDot,sums]
    calc
      _ = ∑ j : Fin n, (spike i.val (-2) j +
          spike (i.val-1) (if i.val = 0 then 0 else 1) j +
          spike (min (i.val+1) (n-1)) (if i.val = n-1 then 0 else 1) j) := by
        apply sum_congr rfl
        intro j _
        simp only [onesCycle,Nat.cast_one,one_mul,matA,Fin.ext_iff,spike]
        split_ifs <;> omega
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,total _ _ i.isLt,total _ _ (by omega),total _ _ (by omega)]
        unfold spike
        split_ifs <;> omega
  refine ⟨c, ⟨by simp [matA], ?_⟩, ⟨⟨⟨0,hn⟩,le_rfl⟩, ?_, fun _ p a => positive c p a⟩, ?_⟩
  · intro i j h
    simp [matA,h]; tauto
  · intro i
    rw [dot]
    unfold spike
    split_ifs <;> omega
  · simp only [cycleSelfInt,sums,dot,onesCycle,Nat.cast_one,one_mul,sum_add_distrib,
      total 0 (-1) hn,total (n-1) (-1) (by omega : n-1 < n)]
    decide

lemma weighted (k : ℕ) (x : ℤ) (h : k < n) :
    (∑ j : Fin n, (Z j : ℤ) * spike k x j) = Z ⟨k,h⟩ * x := by
  rw [sum_eq_single (⟨k,h⟩ : Fin n)]
  · simp [spike]
  · intro j _ hj
    rw [spike,if_neg (fun e => hj (Fin.ext e)),mul_zero]
  · simp

def prevD (i : Fin n) : Fin n :=
  ⟨if i.val = n-1 then n-3 else i.val-1, by split <;> omega⟩

def nextD (i : Fin n) : Fin n := ⟨min (i.val+1) (n-1),by omega⟩

lemma dotD (hn : 4 ≤ n) (i : Fin n) : cycleDot (matD n) Z i =
    (Z i : ℤ) * (-2) +
    Z (prevD i) * (if i.val = 0 then 0 else 1) +
    Z (nextD i) * (if i.val < n-2 then 1 else 0) +
    Z ⟨n-1,by omega⟩ * (if i.val = n-3 then 1 else 0) := by
  have E (j : Fin n) : (matD n).entry j i =
      spike i.val (-2) j +
      spike (prevD i).val (if i.val = 0 then 0 else 1) j +
      spike (nextD i).val (if i.val < n-2 then 1 else 0) j +
      spike (n-1) (if i.val = n-3 then 1 else 0) j := by
    simp only [matD,spike,prevD,nextD,Fin.ext_iff]
    split_ifs <;> omega
  simp only [cycleDot,sums,E,mul_add,sum_add_distrib]
  rw [weighted _ _ i.isLt, weighted _ _ (prevD i).isLt, weighted _ _ (nextD i).isLt,
    weighted _ _ (by omega)]

lemma typeD (hn : 4 ≤ n) : IsConnected (matD n) ∧ IsCrepant (matD n) ∧
    IsFundamentalCycle (matD n) (zFundD n) ∧
    cycleSelfInt (matD n) (zFundD n) = -2 ∧
    ¬ IsFundamentalCycle (matD n) (onesCycle n) := by
  have c : IsConnected (matD n) := by
    apply conn
    intro i hi
    refine ⟨prevD i, ?_, ?_, ?_⟩
    · simp only [prevD]; split <;> omega
    · simp only [ne_eq, Fin.ext_iff,prevD]; split <;> omega
    · simp only [matD, Fin.ext_iff,prevD]; split_ifs <;> omega
  have dot (i : Fin n) : cycleDot (matD n) (zFundD n) i = spike 1 (-1) i := by
    rw [dotD hn]
    simp only [zFundD,prevD,nextD,spike]
    split_ifs <;> norm_num <;> omega
  refine ⟨c, ⟨by simp [matD], ?_⟩, ⟨⟨⟨0,by omega⟩,by simp [zFundD]⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro i j h
    simp [matD,h]; tauto
  · intro i
    rw [dot,spike]
    split <;> omega
  · intro W p a i
    have H := positive c p a
    have B (j : Fin n) (hj : 0 < j.val) (hk : j.val ≤ n-3) : 2 ≤ W j := by
      induction j using WellFounded.induction (measure (fun j : Fin n => n-j.val)).wf with
      | h j ih =>
        have A := a j
        rw [dotD hn, if_neg (by omega : j.val ≠ 0), if_pos (by omega : j.val < n-2)] at A
        have L := H (prevD j)
        split at A
        · have := H (nextD j)
          have := H (⟨n-1,by omega⟩)
          omega
        · have N : (nextD j).val = j.val+1 := by simp only [nextD]; omega
          have := ih (nextD j) (show n-(nextD j).val < n-j.val by omega) (by omega) (by omega)
          omega
    unfold zFundD
    split
    · exact H i
    · exact B i (by omega) (by omega)
  · simp only [cycleSelfInt,sums,dot]
    rw [weighted _ _ (by omega)]
    simp only [zFundD]
    split <;> norm_num
    omega
  · intro h
    have A := h.2.1 ⟨n-3,by omega⟩
    rw [dotD hn] at A
    simp only [onesCycle,Nat.cast_one,one_mul] at A
    split_ifs at A <;> omega

lemma e6 : IsConnected matE6 ∧ IsCrepant matE6 ∧
    IsFundamentalCycle matE6 zFundE6 ∧ cycleSelfInt matE6 zFundE6 = -2 ∧
    zFundE6 ⟨2, by omega⟩ = 3 ∧ ¬ IsFundamentalCycle matE6 (onesCycle 6) := by
  have c : IsConnected matE6 := by
    apply conn
    unfold Adj
    decide
  refine ⟨c, by unfold IsCrepant; decide, ⟨⟨0, by decide⟩, by unfold IsAntinef; decide, ?_⟩,
    by decide, rfl, fun h => ?_⟩
  · intro W p a i
    have H := positive c p a
    simp only [IsAntinef, Fin.forall_fin_succ, cycleDot, intSumFin] at a H
    norm_num [matE6, Fin.ext_iff] at a H
    revert i
    simp only [Fin.forall_fin_succ]
    norm_num [zFundE6]
    grind
  · have := h.2.1 2
    exact absurd this (by decide)

lemma e7 : IsConnected matE7 ∧ IsCrepant matE7 ∧
    IsFundamentalCycle matE7 zFundE7 ∧ cycleSelfInt matE7 zFundE7 = -2 ∧
    zFundE7 ⟨3, by omega⟩ = 4 ∧ ¬ IsFundamentalCycle matE7 (onesCycle 7) := by
  have c : IsConnected matE7 := by
    apply conn
    unfold Adj
    decide
  refine ⟨c, by unfold IsCrepant; decide, ⟨⟨0, by decide⟩, by unfold IsAntinef; decide, ?_⟩,
    by decide, rfl, fun h => ?_⟩
  · intro W p a i
    have H := positive c p a
    simp only [IsAntinef, Fin.forall_fin_succ, cycleDot, intSumFin] at a H
    norm_num [matE7, Fin.ext_iff] at a H
    revert i
    simp only [Fin.forall_fin_succ]
    norm_num [zFundE7]
    grind
  · have := h.2.1 3
    exact absurd this (by decide)

lemma e8 : IsConnected matE8 ∧ IsCrepant matE8 ∧
    IsFundamentalCycle matE8 zFundE8 ∧ cycleSelfInt matE8 zFundE8 = -2 ∧
    zFundE8 ⟨2, by omega⟩ = 6 ∧ ¬ IsFundamentalCycle matE8 (onesCycle 8) := by
  have c : IsConnected matE8 := by
    apply conn
    unfold Adj
    decide
  refine ⟨c, by unfold IsCrepant; decide, ⟨⟨0, by decide⟩, by unfold IsAntinef; decide, ?_⟩,
    by decide, rfl, fun h => ?_⟩
  · intro W p a i
    have H := positive c p a
    simp only [IsAntinef, Fin.forall_fin_succ, cycleDot, intSumFin] at a H
    norm_num [matE8, Fin.ext_iff] at a H
    revert i
    simp only [Fin.forall_fin_succ]
    norm_num [zFundE8]
    grind
  · have := h.2.1 2
    exact absurd this (by decide)

noncomputable def toPoly : IntPoly → Polynomial Int
  | [] => 0
  | a :: ps => Polynomial.C a + Polynomial.X * toPoly ps

theorem coeff_toPoly (p : IntPoly) (k : Nat) : polyCoeff p k = (toPoly p).coeff k := by
  induction p generalizing k with
  | nil => simp [polyCoeff, toPoly]
  | cons a ps ih =>
    cases k with
    | zero => simp [polyCoeff, toPoly]
    | succ k =>
      show polyCoeff ps k = (Polynomial.C a + Polynomial.X * toPoly ps).coeff (k+1)
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, ih, zero_add]

theorem polyEq_iff (p q : IntPoly) : polyEq p q ↔ toPoly p = toPoly q := by
  constructor
  · intro h; ext k; rw [← coeff_toPoly, ← coeff_toPoly]; exact h k
  · intro h k; rw [coeff_toPoly, coeff_toPoly, h]

theorem toPoly_add (p q : IntPoly) : toPoly (polyAdd p q) = toPoly p + toPoly q := by
  induction p generalizing q with
  | nil => simp [polyAdd, toPoly]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, toPoly]
    | cons b qs => simp [polyAdd, toPoly, ih]; ring

theorem toPoly_scale (c : Int) (p : IntPoly) : toPoly (polyScale c p) = Polynomial.C c * toPoly p := by
  induction p with
  | nil => simp [polyScale, toPoly]
  | cons a ps ih => simp [polyScale, toPoly, ih]; ring

theorem toPoly_mul (p q : IntPoly) : toPoly (polyMul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [polyMul, toPoly]
  | cons a ps ih => simp [polyMul, toPoly_add, toPoly_scale, toPoly, ih]; ring

theorem part3 : Part3ExplicitBlowupRings := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    simp only [d4Eq, d4Mul, polyEq_iff, toPoly_add, toPoly_mul]
    constructor <;> ring
  · intro a b c
    simp only [d4Eq, d4Mul, polyEq_iff, toPoly_add, toPoly_mul]
    constructor <;> ring
  · intro ⟨_, h⟩
    have := h 0
    simp [polyCoeff, d4X1] at this
  · simp only [d4Eq, d4Mul, d4X1, polyEq_iff, toPoly_add, toPoly_mul]
    simp [toPoly]
  · intro p q h
    simp only [polyEq_iff, toPoly_mul] at *
    simpa [toPoly] using h
  · intro p h
    simp only [polyEq_iff, toPoly_mul] at *
    simpa [toPoly] using h

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_81129.main := by
  exact ⟨part1, ⟨fun _ => typeA, fun _ => typeD, e6, e7, e8⟩, part3, part4⟩
