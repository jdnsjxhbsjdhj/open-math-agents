import OMAStatements.S_mo_426724
import Mathlib

/-!
# From the intersection determinant to the TOP two-field question

The fixed-point obstruction, Poincaré duality data, and the topological
obstruction on the zero Euler characteristic slice are kept separate.
Real diagonalization and the passage from a determinant sign to a
signature congruence are proved here.
-/

-- Credit: @erubboli
namespace OMA.R_mo_426724_R1
open OMA.S_mo_426724 Finset
open scoped Classical

/-- The fixed-point-free homotopy case of the Lefschetz principle. -/
def H1 : Prop := ∀ (k : ℕ), 1 < k →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Fin (4*k) → ℝ) M],
      betti M (4*k) = 1 → ∀ F : C(ℝ × M, M),
      (∀ x, F (0,x) = x) → (∀ x, F (1,x) ≠ x) → euler M (4*k) = 0

/-- Betti number symmetry and a nonsingular real middle pairing with
cocycle representatives; no diagonal basis or signs are prescribed. -/
def H2 : Prop := ∀ (k : ℕ), 1 < k →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Fin (4*k) → ℝ) M],
      betti M (4*k) = 1 →
      (∀ i ≤ 4*k, betti M i = betti M (4*k-i)) ∧
      ∃ (u : Cochain M (2*k+2*k)) (Q : QuadraticForm ℝ (Fin (betti M (2*k)) → ℝ))
        (a : (Fin (betti M (2*k)) → ℝ) → Cochain M (2*k)),
        δ u = 0 ∧ ¬ IsExact u ∧ (QuadraticMap.associated Q).SeparatingLeft ∧
        (∀ x, δ (a x) = 0) ∧ ∀ x y,
          IsExact (cup (a x) (a y) - QuadraticMap.associated Q x y • u)

/-- The remaining TOP obstruction on the zero Euler characteristic slice,
expressed in terms of any nonsingular real cup matrix. -/
def H3 : Prop := ∀ (k : ℕ), 1 < k →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Fin (4*k) → ℝ) M],
      betti M (4*k) = 1 → euler M (4*k) = 0 →
      ∀ (u : Cochain M (2*k+2*k)) (a : Fin (betti M (2*k)) → Cochain M (2*k))
        (A : Matrix (Fin (betti M (2*k))) (Fin (betti M (2*k))) ℝ),
        δ u = 0 → ¬ IsExact u → (∀ i, δ (a i) = 0) →
        (∀ i j, IsExact (cup (a i) (a j) - A i j • u)) → A.det ≠ 0 →
        (HasTopTwoField M (4*k) ↔ 0 < (-1:ℝ)^(betti M (2*k)/2) * A.det)

lemma fixed_point_free {M : Type} [TopologicalSpace M] {n : ℕ} (field : HasTopTwoField M n) :
    ∃ F : C(ℝ × M,M), (∀ x, F (0,x) = x) ∧ ∀ x, F (1,x) ≠ x := by
  obtain ⟨f,h⟩ := field
  let F : C(ℝ × M,M) := ⟨fun p => f p.2 (fun _ => p.1), by fun_prop⟩
  refine ⟨F, fun x => (h x).1, fun x eq => ?_⟩
  have same : f x (fun _ => 1) = f x 0 := eq.trans (h x).1.symm
  have one := (h x).2.1.injective same
  exact one_ne_zero (congrFun one 0)

lemma middle_even {M : Type} [TopologicalSpace M] (k : ℕ)
    (sym : ∀ i ≤ 4*k, betti M i = betti M (4*k-i)) (zero : euler M (4*k) = 0) :
    Even (betti M (2*k)) := by
  let f := fun i => (-1:ℤ)^i * betti M i
  have pair (i : ℕ) (hi : i ∈ range (2*k)) : f (2*k+1+i) = f (2*k-1-i) := by
    have lt := mem_range.mp hi
    have eq : 4*k-(2*k+1+i) = 2*k-1-i := by omega
    have par : 2*k+1+i = (2*k-1-i) + 2*(i+1) := by omega
    unfold f
    rw [sym _ (by omega), eq]
    congr 1
    rw [par,pow_add,pow_mul]
    simp
  have same : (∑ i ∈ range (2*k), f (2*k+1+i)) = ∑ i ∈ range (2*k), f i := by
    rw [sum_congr rfl pair]
    simpa only [Nat.sub_sub, Nat.add_comm] using Finset.sum_range_reflect f (2*k)
  change ∑ i ∈ range (4*k+1), f i = 0 at zero
  rw [show 4*k+1 = (2*k+1)+2*k by omega, sum_range_add, same, sum_range_succ] at zero
  have mid : f (2*k) = (betti M (2*k) : ℤ) := by simp [f,pow_mul]
  rw [mid] at zero
  rw [even_iff_two_dvd]
  omega

lemma signs_det {n : ℕ} (s : Fin n → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hn : Even n) :
    (Matrix.diagonal (fun i => (s i : ℝ))).det ≠ 0 ∧
    (4 ∣ ∑ i, s i ↔ 0 < (-1:ℝ)^(n/2) * (Matrix.diagonal (fun i => (s i : ℝ))).det) := by
  let N := (univ.filter fun i => s i = -1).card
  have sum : ∑ i, s i = (n:ℤ) - 2*N := by
    have e (i) : s i = 1 - 2*(if s i = -1 then 1 else 0) := by
      rcases hs i with h|h <;> simp [h]
    calc
      _ = ∑ i, (1 - 2*(if s i = -1 then 1 else 0) : ℤ) := sum_congr rfl fun i _ => e i
      _ = _ := by rw [sum_sub_distrib,← mul_sum,sum_boole]; simp [N]
  have prod : (Matrix.diagonal (fun i => (s i : ℝ))).det = (-1:ℝ)^N := by
    rw [Matrix.det_diagonal]
    have e (i) : (s i:ℝ) = if s i = -1 then -1 else 1 := by
      rcases hs i with h|h <;> simp [h]
    simp_rw [e]
    rw [← prod_filter, prod_const]
  rw [prod,sum,← pow_add]
  refine ⟨by positivity, ?_⟩
  rcases Nat.even_or_odd (n/2+N) with he|ho
  · rw [he.neg_one_pow]
    simp only [zero_lt_one, iff_true]
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb⟩ := he
    omega
  · rw [ho.neg_one_pow]
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb⟩ := ho
    norm_num
    omega

lemma real_diagonal (n : ℕ) (Q : QuadraticForm ℝ (Fin n → ℝ))
    (nd : (QuadraticMap.associated Q).SeparatingLeft) :
    ∃ (v : Fin n → Fin n → ℝ) (s : Fin n → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i j, QuadraticMap.associated Q (v i) (v j) = if i = j then (s i : ℝ) else 0 := by
  have sylv : ∃ w : Fin n → ℝ, (∀ i, w i = -1 ∨ w i = 1) ∧
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ w) := by
    have h := Q.equivalent_one_neg_one_weighted_sum_squared nd
    have dim : Module.finrank ℝ (Fin n → ℝ) = n := by rw [Module.finrank_pi,Fintype.card_fin]
    rw [dim] at h
    exact h
  obtain ⟨w,hw,⟨e⟩⟩ := sylv
  let s := fun i => if w i = 1 then (1:ℤ) else -1
  let b := fun i : Fin n => (Pi.single i (1:ℝ) : Fin n → ℝ)
  let v := fun i => e.symm (b i)
  have cast (i) : (s i:ℝ) = w i := by rcases hw i with h|h <;> norm_num [s,h]
  have value (i) : Q (v i) = w i := by
    unfold v
    rw [e.symm.map_app, QuadraticMap.weightedSumSquares_apply]
    simp [b,Pi.single_apply]
  refine ⟨v,s,fun i => by unfold s; split <;> simp, fun i j => ?_⟩
  by_cases eq : i = j
  · subst j
    rw [if_pos rfl, cast, QuadraticMap.associated_eq_self_apply, value]
  · have add : Q (v i + v j) = Q (v i) + Q (v j) := by
      unfold v
      rw [← map_add, e.symm.map_app, e.symm.map_app, e.symm.map_app]
      simp only [QuadraticMap.weightedSumSquares_apply, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      by_cases ki : k = i
      · subst k; simp [b,eq]
      · simp [b,Pi.single_apply,ki]
    rw [if_neg eq, QuadraticMap.associated_apply, add]
    simp

lemma translate {M : Type} [TopologicalSpace M] {d : ℕ} (u : Cochain M (d+d))
    (a : Fin (betti M d) → Cochain M d) (s : Fin (betti M d) → ℤ)
    (i j : Fin (betti M d)) :
    IsExact (cup (a i) (a j) - (Matrix.diagonal (fun k => (s k : ℝ))) i j • u) ↔
      IsExact (cup (a i) (a j) - if i = j then s i • u else 0) := by
  rw [Matrix.diagonal_apply]
  split <;> simp [Int.cast_smul_eq_zsmul]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_426724.main := by
  intro lefschetz duality obstruction k hk M _ _ _ _ _ _ orient
  obtain ⟨sym,u,Q,a,closed,nonzero,nd,cocycles,cups⟩ := duality k hk M orient
  constructor
  · intro field
    obtain ⟨F,atZero,atOne⟩ := fixed_point_free field
    have zero := lefschetz k hk M orient F atZero atOne
    obtain ⟨v,s,signs,diag⟩ := real_diagonal _ Q nd
    let b := fun i => a (v i)
    have matrix (i j) : IsExact (cup (b i) (b j) -
        (Matrix.diagonal (fun l => (s l : ℝ))) i j • u) := by
      rw [Matrix.diagonal_apply, ← diag]
      exact cups _ _
    obtain ⟨det,criterion⟩ := signs_det s signs (middle_even k sym zero)
    have positive := (obstruction k hk M orient zero u b _ closed nonzero
      (fun i => cocycles _) matrix det).mp field
    exact ⟨zero,u,b,s,closed,nonzero,fun i => ⟨cocycles _,signs i⟩,
      fun i j => (translate u b s i j).mp (matrix i j),criterion.mpr positive⟩
  · rintro ⟨zero,U,b,s,closed',nz,signs,cupEq,div⟩
    obtain ⟨det,criterion⟩ := signs_det s (fun i => (signs i).2) (middle_even k sym zero)
    exact (obstruction k hk M orient zero U b _ closed' nz (fun i => (signs i).1)
      (fun i j => (translate U b s i j).mpr (cupEq i j)) det).mpr (criterion.mp div)

end OMA.R_mo_426724_R1
