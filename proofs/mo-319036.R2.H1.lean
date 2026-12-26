import OMAReductions.R_mo_319036_R2

/-!
# Computing a rational conjugator of integral matrices

For each fixed dimension, solve the homogeneous linear system UC = MU by
successively projecting onto its equations. The projection constructed here
preserves integral input and acts on the full solution space by a nonzero
scalar. The determinant is nonzero somewhere in that space precisely when
an integral point of the finite grid {0,...,n}^(n²) projects to an invertible
matrix. A recursive height estimate makes this a bounded test for existence.
On a positive input, total search then returns a conjugator, an integral
numerator of its inverse and a common positive denominator.

Source: https://mathoverflow.net/questions/319036

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
SPDX-License-Identifier: Apache-2.0
-/

namespace RationalConjugacy
open Matrix Polynomial
variable {n : ℕ}

/-- A rational matrix pencil having one invertible value has one at a
nonnegative integer parameter at most the dimension. -/
theorem pencil (A B : Matrix (Fin n) (Fin n) ℚ) (r : ℚ)
    (h : IsUnit (r • A + B)) :
    ∃ t : ℕ, t ≤ n ∧ IsUnit ((t : ℚ) • A + B) := by
  let Q := (X : ℚ[X]) • A.map C + B.map C
  have he (s : ℚ) : Q.det.eval s = (s • A + B).det := by
    change evalRingHom s Q.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change eval s ((X : ℚ[X]) * C (A i j) + C (B i j)) = s * A i j + B i j
    simp only [eval_add,eval_mul,eval_X,eval_C]
  have hd : Q.det.natDegree < Fintype.card (Fin (n+1)) := by
    simpa using Nat.lt_succ_of_le (natDegree_det_X_add_C_le A B)
  have hi : Function.Injective (fun j : Fin (n+1) => (j.val : ℚ)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  by_contra! ht
  have hz : Q.det = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q.det hi
    (fun j => by
      rw [he]
      simpa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using ht j (Nat.le_of_lt_succ j.isLt)) hd
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [← he, hz, eval_zero] at hu
  exact hu.ne_zero rfl

/-- Round the coordinates one at a time in a linear family. -/
theorem grid (P : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ)
    (x : Matrix (Fin n) (Fin n) ℚ) (h : IsUnit (P x)) :
    ∃ y : Matrix (Fin n) (Fin n) ℤ, (∀ i j, (y i j).natAbs ≤ n) ∧
      IsUnit (P ((Int.castRingHom ℚ).mapMatrix y)) := by
  have hi (s : Finset (Fin n × Fin n)) :
      ∃ z : Matrix (Fin n) (Fin n) ℚ, IsUnit (P z) ∧
        ∀ i j, (i,j) ∈ s → ∃ t : ℕ, t ≤ n ∧ z i j = (t : ℚ) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,h,by simp⟩
    | @insert p s hps ih =>
      obtain ⟨z,hz,hs⟩ := ih
      let e := Matrix.single p.1 p.2 (1 : ℚ)
      let y := z - z p.1 p.2 • e
      have hu : IsUnit (z p.1 p.2 • P e + P y) := by
        simpa [y] using hz
      obtain ⟨t,ht,hunit⟩ := pencil (P e) (P y) _ hu
      refine ⟨(t : ℚ) • e + y,by simpa using hunit,?_⟩
      intro i j hij
      rcases Finset.mem_insert.mp hij with h₁ | h₂
      · subst p
        exact ⟨t,ht,by simp [y,e]⟩
      · have he : e i j = 0 := by
          by_cases h' : i = p.1
          · have hne : j ≠ p.2 := by
              intro h''
              exact hps (by simpa [h',h''] using h₂)
            simp [e,hne.symm]
          · simp [e,Ne.symm h']
        simpa [y,he] using hs i j h₂
  obtain ⟨z,hz,hs⟩ := hi Finset.univ
  choose t ht he using fun i j => hs i j (Finset.mem_univ _)
  let y := Matrix.of (fun i j => (t i j : ℤ))
  refine ⟨y,fun i j => by simpa [y] using ht i j,?_⟩
  have hm : (Int.castRingHom ℚ).mapMatrix y = z := by
    ext i j
    change ((t i j : ℤ) : ℚ) = z i j
    rw [he]
    simp
  rwa [hm]

/-- Integer height for a one-step elimination in the intertwiner space. -/
theorem mulBound {b a : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (ha : ∀ i j, (A i j).natAbs ≤ a) (hb : ∀ i j, (B i j).natAbs ≤ b)
    (i j : Fin n) :
    ((A * B) i j).natAbs ≤ n * (a * b) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, (A i k * B k j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _k : Fin n, a * b := by
      apply Finset.sum_le_sum
      intro k _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (ha i k) (hb k j)
    _ = _ := by simp

theorem intertwineBound {b a : ℕ} {M C A : Matrix (Fin n) (Fin n) ℤ}
    (hm : ∀ i j, (M i j).natAbs ≤ b) (hc : ∀ i j, (C i j).natAbs ≤ b)
    (ha : ∀ i j, (A i j).natAbs ≤ a) (i j : Fin n) :
    (((A * C) i j - (M * A) i j)).natAbs ≤ 2 * (n * (a * b)) := by
  have h := mulBound ha hc i j
  have k := mulBound hm ha i j
  rw [Nat.mul_comm b a] at k
  omega

theorem elimBound {e a : ℕ} {r s : ℤ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (ha : ∀ i j, (A i j).natAbs ≤ a) (hb : ∀ i j, (B i j).natAbs ≤ a)
    (hr : r.natAbs ≤ e) (hs : s.natAbs ≤ e) (i j : Fin n) :
    ((r • A - s • B) i j).natAbs ≤ 2 * (e * a) := by
  have h := Nat.mul_le_mul hr (ha i j)
  have k := Nat.mul_le_mul hs (hb i j)
  rw [← Int.natAbs_mul] at h k
  change (r * A i j - s * B i j).natAbs ≤ _
  omega

theorem basicPivot {F : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] ℚ}
    (h : ∃ x, F x ≠ 0) :
    ∃ w : Matrix (Fin n) (Fin n) ℤ, (∀ i j, (w i j).natAbs ≤ n) ∧
      F ((Int.castRingHom ℚ).mapMatrix w) ≠ 0 := by
  have he : ∃ i j, F (Matrix.single i j 1) ≠ 0 := by
    by_contra! hu
    obtain ⟨x,hx⟩ := h
    apply hx
    rw [Matrix.matrix_eq_sum_single x,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [show Matrix.single i j (x i j) = x i j • Matrix.single i j 1 from by
        rw [Matrix.smul_single,smul_eq_mul,mul_one], map_smul, hu, smul_zero]
  obtain ⟨i,j,hh⟩ := he
  refine ⟨Matrix.single i j 1,?_,?_⟩
  · intro a b
    rw [Matrix.single_apply]
    split
    · exact Nat.zero_lt_of_lt i.isLt
    · exact Nat.zero_le _
  · have he : (Int.castRingHom ℚ).mapMatrix (Matrix.single i j 1) =
        Matrix.single i j 1 := by
      ext a b
      change ((Matrix.single i j (1 : ℤ) a b : ℤ) : ℚ) = _
      simp [Matrix.single_apply]
    rwa [he]

/-- The map P is integral on the input grid, takes values in the kernel of
the specified equations and acts by a nonzero scalar on the full kernel.
Each new equation costs one elimination using a single matrix unit. -/
theorem projection (s : Finset (Fin n × Fin n)) :
    ∃ D : ℕ → ℕ, Computable D ∧
      ∀ (M C : Matrix (Fin n) (Fin n) ℤ) (b : ℕ),
        (∀ i j, (M i j).natAbs ≤ b) → (∀ i j, (C i j).natAbs ≤ b) →
        let f := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
        ∃ (P : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ) (c : ℚ), c ≠ 0 ∧
          (∀ x i j, (i,j) ∈ s → (P x * f C) i j = (f M * P x) i j) ∧
          (∀ x, x * f C = f M * x → P x = c • x) ∧
          ∀ y : Matrix (Fin n) (Fin n) ℤ, (∀ i j, (y i j).natAbs ≤ n) →
            ∃ z : Matrix (Fin n) (Fin n) ℤ, f z = P (f y) ∧ ∀ i j, (z i j).natAbs ≤ D b := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_, Computable.const n, ?_⟩
    intro M C b hm hc f
    refine ⟨LinearMap.id,1,one_ne_zero,by simp,by simp,?_⟩
    exact fun y h => ⟨y,rfl,h⟩
  | @insert p s _ ih =>
    obtain ⟨D,hD,h⟩ := ih
    let E (b : ℕ) := 2 * (n * (D b * b))
    have hE : Computable E := Primrec.nat_mul.to_comp.comp (.const 2)
      (Primrec.nat_mul.to_comp.comp (.const n) (Primrec.nat_mul.to_comp.comp hD Computable.id))
    let D' (b : ℕ) := D b + 2 * (E b * D b)
    have hD' : Computable D' := Primrec.nat_add.to_comp.comp hD
      (Primrec.nat_mul.to_comp.comp (.const 2) (Primrec.nat_mul.to_comp.comp hE hD))
    refine ⟨D',hD',?_⟩
    intro M C b hm hc f
    obtain ⟨P,c,hc0,hs,hu,hb⟩ := h M C b hm hc
    let L : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] ℚ :=
      { toFun := fun y => (y * f C) p.1 p.2 - (f M * y) p.1 p.2
        map_add' := by
          intro x y
          simp only [add_mul,mul_add,Matrix.add_apply]
          ring
        map_smul' := by
          intro a x
          simp only [smul_mul_assoc,mul_smul_comm,Matrix.smul_apply,smul_sub,RingHom.id_apply] }
    by_cases ht : ∃ x, L (P x) ≠ 0
    · obtain ⟨w,hw,hz⟩ := basicPivot (F := L.comp P) ht
      let W := P (f w)
      let r := L W
      have hr : r ≠ 0 := hz
      let Q := r • P - (L.comp P).smulRight W
      have hq (x) : Q x = r • P x - L (P x) • W := rfl
      refine ⟨Q,r*c,mul_ne_zero hr hc0,?_,?_,?_⟩
      · intro x i j hij
        rcases Finset.mem_insert.mp hij with h₁|h₂
        · subst p
          apply sub_eq_zero.mp
          change L (Q x) = 0
          rw [hq,map_sub,map_smul,map_smul]
          change r * L (P x) - L (P x) * r = 0
          ring
        · rw [hq,sub_mul,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm]
          simp only [Matrix.sub_apply,Matrix.smul_apply, W]
          rw [hs x i j h₂, hs (f w) i j h₂]
      · intro x hx
        have hl : L x = 0 := by
          change (x * f C) p.1 p.2 - (f M * x) p.1 p.2 = 0
          rw [hx,sub_self]
        rw [hq,hu x hx,map_smul,hl,smul_zero,zero_smul,sub_zero,mul_smul]
      · intro y hy
        obtain ⟨A,hA,ha⟩ := hb y hy
        obtain ⟨B,hB,hb'⟩ := hb w hw
        let m (U : Matrix (Fin n) (Fin n) ℤ) := (U * C) p.1 p.2 - (M * U) p.1 p.2
        have he (U : Matrix (Fin n) (Fin n) ℤ) : (m U : ℚ) = L (f U) := by
          change ((m U : ℤ) : ℚ) = (f U * f C) p.1 p.2 - (f M * f U) p.1 p.2
          rw [← map_mul, ← map_mul]
          exact Int.cast_sub _ _
        have helper (z : ℤ) (U : Matrix (Fin n) (Fin n) ℤ) :
            f (z • U) = (z : ℚ) • f U := by
          ext i j
          exact Int.cast_mul _ _
        refine ⟨m B • A - m A • B,?_,?_⟩
        · rw [map_sub,helper,helper,he,he,hA,hB]
          rfl
        · have h1 : (m B).natAbs ≤ E b := intertwineBound hm hc hb' _ _
          have h2 : (m A).natAbs ≤ E b := intertwineBound hm hc ha _ _
          exact fun i j => (elimBound ha hb' h1 h2 i j).trans (Nat.le_add_left _ _)
    · push Not at ht
      refine ⟨P,c,hc0,?_,hu,?_⟩
      · intro x i j hij
        rcases Finset.mem_insert.mp hij with h₁|h₂
        · subst p
          exact sub_eq_zero.mp (ht x)
        · exact hs x i j h₂
      · intro y hy
        obtain ⟨z,he,hz⟩ := hb y hy
        exact ⟨z,he,fun i j => (hz i j).trans (Nat.le_add_right _ _)⟩

/-- In a rational similarity, the conjugator can be taken integral with
entry height bounded computably in the two input heights. -/
theorem bounded_change (n : ℕ) :
    ∃ D : ℕ → ℕ, Computable D ∧
      ∀ (M C : Matrix (Fin n) (Fin n) ℤ) (b : ℕ),
        (∀ i j, (M i j).natAbs ≤ b) → (∀ i j, (C i j).natAbs ≤ b) →
        let f := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
        (∃ u : (Matrix (Fin n) (Fin n) ℚ)ˣ, u.val * f C * (u⁻¹).val = f M) ↔
        ∃ U : Matrix (Fin n) (Fin n) ℤ, (∀ i j, (U i j).natAbs ≤ D b) ∧
          U * C = M * U ∧ U.det ≠ 0 := by
  obtain ⟨D,hD,h⟩ := projection (n := n) Finset.univ
  refine ⟨D,hD,?_⟩
  intro M C b hm hc f
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨P,c,hc0,hs,hk,hb⟩ := h M C b hm hc
    have he : u.val * f C = f M * u.val := by
      rw [← hu]
      simp [mul_assoc]
    have hp : IsUnit (P u.val) := by
      rw [hk _ he,Matrix.isUnit_iff_isUnit_det,Matrix.det_smul]
      exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc0))
        ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit)
    obtain ⟨y,hy,hp'⟩ := grid P _ hp
    obtain ⟨z,hz,ht⟩ := hb y hy
    refine ⟨z,ht,?_,?_⟩
    · apply Matrix.map_injective (Int.castRingHom ℚ).injective_int
      change f (z * C) = f (M * z)
      rw [map_mul,map_mul]
      change f z * f C = f M * f z
      rw [hz]
      ext i j
      exact hs _ i j (Finset.mem_univ _)
    · intro hd
      have hf := ((Matrix.isUnit_iff_isUnit_det _).mp hp').ne_zero
      apply hf
      have he : (Int.castRingHom ℚ).mapMatrix z = P ((Int.castRingHom ℚ).mapMatrix y) := hz
      rw [← he,← RingHom.map_det,hd,map_zero]
  · rintro ⟨U,_,hu,hd⟩
    have hi : IsUnit (f U) := by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      change ((Int.castRingHom ℚ).mapMatrix U).det ≠ 0
      rw [← RingHom.map_det]
      exact fun h0 => hd ((Int.castRingHom ℚ).injective_int (h0.trans (map_zero _).symm))
    refine ⟨hi.unit,?_⟩
    rw [hi.unit_spec,← map_mul,hu,map_mul,mul_assoc]
    change f M * (hi.unit.val * (hi.unit⁻¹).val) = f M
    rw [hi.unit.mul_inv,mul_one]

open OMA.R_mo_319036_R2

section Effective

variable {α : Type} [Primcodable α]

/-- Compute the determinant via the Leibniz formula in fixed dimension. -/
theorem primDet {f : α → Fin n → Fin n → ℤ} (hf : Primrec f) :
    Primrec (fun x => (Matrix.of (f x)).det) := by
  classical
  have hp (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
      Primrec (fun x => ∏ i ∈ s, f x (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Primrec.const (α := α) (1 : ℤ))
    | insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using signedMul (evalTwo hf (σ i) i) ih
  have hs (s : Finset (Equiv.Perm (Fin n))) :
      Primrec (fun x => ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, f x (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Primrec.const (α := α) (0 : ℤ))
    | insert σ s hσ ih =>
      simpa only [Finset.sum_insert hσ] using
        signedAdd (signedMul (.const ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) (hp σ Finset.univ)) ih
  simpa only [Matrix.det_apply,Units.smul_def,Int.zsmul_eq_mul,Matrix.of_apply] using hs Finset.univ

theorem primIntertwiner {U M C : α → Fin n → Fin n → ℤ}
    (hu : Primrec U) (hm : Primrec M) (hc : Primrec C) :
    PrimrecPred (fun x => Matrix.of (U x) * Matrix.of (C x) = Matrix.of (M x) * Matrix.of (U x) ∧
      (Matrix.of (U x)).det ≠ 0) := by
  exact ((Primrec.eq (α := Fin n → Fin n → ℤ)).comp (primMatrixMul hu hc)
    (primMatrixMul hm hu)).and ((Primrec.eq.comp (primDet hu) (.const 0)).not)

theorem positiveCertificate {U V M C : α → Fin n → Fin n → ℤ} {d : α → ℕ}
    (hu : Primrec U) (hv : Primrec V) (hm : Primrec M) (hc : Primrec C) (hd : Primrec d) :
    PrimrecPred (fun x => 0 < d x ∧
      Matrix.of (U x) * Matrix.of (C x) = Matrix.of (M x) * Matrix.of (U x) ∧
      Matrix.of (U x) * Matrix.of (V x) = (d x : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      Matrix.of (V x) * Matrix.of (U x) = (d x : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  have hD : Primrec (fun x i j => ((d x : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) i j) := by
    apply coordinatewise
    intro i
    apply coordinatewise
    intro j
    have hz : Primrec (fun x => (d x : ℤ)) :=
      separateSigns.mpr ⟨_,_,hd,.const 0,fun x => by simp⟩
    exact signedMul hz (.const ((1 : Matrix (Fin n) (Fin n) ℤ) i j))
  exact (Primrec.nat_lt.comp (.const 0) hd).and
    (((Primrec.eq (α := Fin n → Fin n → ℤ)).comp (primMatrixMul hu hc)
      (primMatrixMul hm hu)).and
      (((Primrec.eq (α := Fin n → Fin n → ℤ)).comp (primMatrixMul hu hv) hD).and
        ((Primrec.eq (α := Fin n → Fin n → ℤ)).comp (primMatrixMul hv hu) hD)))

end Effective

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-319036.R1.H2.R1.lean
-- Credit: @marksbuild, Apache-2.0. The following two bounded-search lemmas
-- are copied here to avoid depending on a parallel branch of the problem.
section
variable {α : Type} [Primcodable α]
theorem finiteInterval {Q : ℤ → α → Prop} (hq : PrimrecRel Q)
    {b : α → ℕ} (hb : Primrec b) :
    PrimrecPred (fun x => ∃ z : ℤ, z.natAbs ≤ b x ∧ Q z x) := by
  let R (u : ℕ) (x : α) := Q (↑u - (b x : ℤ)) x
  have hr : PrimrecRel R := hq.comp
    (separateSigns.mpr ⟨_,_, Primrec.fst, hb.comp Primrec.snd, fun _ => rfl⟩) Primrec.snd
  have hl := hr.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) hb)
      (.const 1))) Primrec.id
  apply hl.of_eq
  intro x
  simp only [R,List.mem_range,id_eq]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨_,by omega,h⟩
  · rintro ⟨z,hz,h⟩
    refine ⟨(z + (b x : ℤ)).toNat,by omega,?_⟩
    rwa [show (((z + (b x : ℤ)).toNat : ℤ) - b x) = z by omega]

/-- Search one new entry at a time, keeping unused positions zero. -/
theorem finiteBox (s : Finset (Fin n × Fin n)) {b : α → ℕ} (hb : Primrec b)
    {P : (Fin n → Fin n → ℤ) → α → Prop} (hp : PrimrecRel P) :
    PrimrecPred (fun x => ∃ f : Fin n → Fin n → ℤ,
      (∀ i j, (f i j).natAbs ≤ b x ∧ ((i,j) ∉ s → f i j = 0)) ∧ P f x) := by
  induction s using Finset.induction_on generalizing α with
  | empty =>
    apply (hp.comp (.const 0) Primrec.id).of_eq
    intro x
    constructor
    · exact fun h => ⟨0, by simp,h⟩
    · rintro ⟨f,hf,h⟩
      have hz : f = 0 := funext fun i => funext fun j => (hf i j).2 (by simp)
      rwa [hz] at h
  | @insert p s _ ih =>
    let changeAt (z : ℤ) (f : Fin n → Fin n → ℤ) (i j : Fin n) :=
      if (i,j) = p then z else f i j
    let Q (f : Fin n → Fin n → ℤ) (t : ℤ × α) := P (changeAt t.1 f) t.2
    have hc : Primrec (fun w : (Fin n → Fin n → ℤ) × (ℤ × α) => changeAt w.2.1 w.1) := by
      apply coordinatewise
      intro i
      apply coordinatewise
      intro j
      by_cases h : (i,j) = p
      · simpa only [changeAt,if_pos h] using
          (show Primrec (fun w : (Fin n → Fin n → ℤ) × (ℤ × α) => w.2.1) from
            Primrec.fst.comp Primrec.snd)
      · simpa only [changeAt,if_neg h] using
          (evalTwo (Primrec.fst (β := ℤ × α)) i j)
    have hq : PrimrecRel Q := hp.comp hc (Primrec.snd.comp Primrec.snd)
    have hs := ih (hb.comp (Primrec.snd (α := ℤ))) hq
    have hsr : PrimrecRel (fun z x => ∃ f : Fin n → Fin n → ℤ,
        (∀ i j, (f i j).natAbs ≤ b x ∧ ((i,j) ∉ s → f i j = 0)) ∧ Q f (z,x)) := hs
    apply (finiteInterval hsr hb).of_eq
    intro x
    constructor
    · rintro ⟨z,hz,f,hf,h⟩
      refine ⟨changeAt z f,?_,h⟩
      intro i j
      by_cases e : (i,j) = p
      · simp [changeAt,e,hz]
      · simp only [changeAt,if_neg e]
        exact ⟨(hf i j).1,fun h => (hf i j).2 (fun h' => h (Finset.mem_insert_of_mem h'))⟩
    · rintro ⟨f,hf,h⟩
      refine ⟨f p.1 p.2,(hf _ _).1,changeAt 0 f,?_,?_⟩
      · intro i j
        by_cases e : (i,j) = p
        · simp [changeAt,e]
        · simp only [changeAt,if_neg e]
          exact ⟨(hf i j).1, fun h => (hf i j).2 (by simp [e,h])⟩
      · have he : changeAt (f p.1 p.2) (changeAt 0 f) = f := by
          funext i j
          by_cases e : (i,j) = p
          · subst p
            simp [changeAt]
          · simp [changeAt,e]
        dsimp only [Q]
        rwa [he]

end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/112032
-- Credit: @UlteriorAI, Apache-2.0. The following height lemma is reproduced
-- from that reduction.
private theorem computable_height (n : ℕ) :
    ∃ H : (Fin n → Fin n → ℤ) → ℕ, Computable H ∧ ∀ M i j, (M i j).natAbs ≤ H M := by
  let a (i j : Fin n) (M : Fin n → Fin n → ℤ) := Encodable.encode (M i j)
  have ha (i j : Fin n) : Computable (a i j) := Computable.encode.comp
    (Computable.fin_app.comp (Computable.fin_app.comp Computable.id (Computable.const i))
      (Computable.const j))
  have hsum {ι : Type} (s : Finset ι) (f : ι → (Fin n → Fin n → ℤ) → ℕ)
      (hf : ∀ i, Computable (f i)) : Computable (fun M => ∑ i ∈ s, f i M) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (Computable.const (α := Fin n → Fin n → ℤ) 0)
    | insert i s hi ih => simpa [hi] using Primrec.nat_add.to_comp.comp (hf i) ih
  refine ⟨fun M => ∑ i, ∑ j, a i j M, hsum _ _ (fun i => hsum _ _ (ha i)), ?_⟩
  intro M i j
  have habs (x : ℤ) : x.natAbs ≤ Encodable.encode x := by
    cases x with
    | ofNat m => change m ≤ 2 * m; omega
    | negSucc m => change m + 1 ≤ 2 * m + 1; omega
  exact (habs (M i j)).trans <| (Finset.single_le_sum (f := fun u => a i u M)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans <| Finset.single_le_sum
    (f := fun v => ∑ u, a v u M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- A computable test for rational similarity of two integer matrices. -/
theorem similarity (n : ℕ) : ComputablePred
    (fun x : (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) =>
      let f := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
      ∃ u : (Matrix (Fin n) (Fin n) ℚ)ˣ,
        u.val * f (Matrix.of x.2) * (u⁻¹).val = f (Matrix.of x.1)) := by
  classical
  let F := Fin n → Fin n → ℤ
  obtain ⟨D,hD,h⟩ := bounded_change n
  obtain ⟨H,hH,hh⟩ := computable_height n
  let b (x : F × F) := H x.1 + H x.2
  have hb : Computable b :=
    Primrec.nat_add.to_comp.comp (hH.comp Computable.fst) (hH.comp Computable.snd)
  let P (U : F) (x : (F × F) × ℕ) :=
    Matrix.of U * Matrix.of x.1.2 = Matrix.of x.1.1 * Matrix.of U ∧ (Matrix.of U).det ≠ 0
  have hp : PrimrecRel P := primIntertwiner Primrec.fst
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hf := finiteBox Finset.univ (Primrec.snd (α := F × F)) hp
  have hg := (hf.decide.to_comp.comp (Computable.id.pair (hD.comp hb))).computablePred
  apply hg.of_eq
  intro x
  refine Iff.trans ?_ (h (Matrix.of x.1) (Matrix.of x.2) (b x)
    (fun i j => (hh x.1 i j).trans (Nat.le_add_right _ _))
    (fun i j => (hh x.2 i j).trans (Nat.le_add_left _ _))).symm
  simp only [P,Finset.mem_univ,not_true_eq_false,false_implies,and_true,id_eq]
  constructor
  · rintro ⟨U,hu,h₁,h₂⟩
    exact ⟨Matrix.of U,hu,h₁,h₂⟩
  · rintro ⟨U,hu,h₁,h₂⟩
    exact ⟨fun i j => U i j,hu,h₁,h₂⟩

/-- Every nonsingular integer matrix has an integral inverse numerator with
a positive denominator. The squared determinant avoids a sign branch. -/
theorem certificate_exists (U : Matrix (Fin n) (Fin n) ℤ) (h : U.det ≠ 0) :
    ∃ (V : Matrix (Fin n) (Fin n) ℤ) (d : ℕ), 0 < d ∧
      U * V = (d : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      V * U = (d : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  refine ⟨U.det • U.adjugate, U.det.natAbs ^ 2, pow_pos (Int.natAbs_pos.mpr h) _,?_,?_⟩
  · rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, Int.natCast_pow,
      Int.natCast_natAbs, sq_abs, pow_two]
  · rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, Int.natCast_pow,
      Int.natCast_natAbs, sq_abs, pow_two]

theorem certificate_valid (M C U V : Matrix (Fin n) (Fin n) ℤ)
    (d : ℕ) (hd : 0 < d) (hu : U * C = M * U)
    (hl : U * V = (d : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hr : V * U = (d : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    let f := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
    ∃ v : (Matrix (Fin n) (Fin n) ℚ)ˣ, v.val * f C * (v⁻¹).val = f M ∧
      v.val = f U ∧ (v⁻¹).val = (d : ℚ)⁻¹ • f V := by
  intro f
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (d : ℚ)⁻¹ • f ((d : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) = 1 := by
    have hcast : f ((d : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) =
        (d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      rw [← map_one f]
      ext i j
      change (((d : ℤ) * (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ) =
        (d : ℚ) * ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℚ)
      push_cast
      rfl
    rw [hcast,inv_smul_smul₀ hd']
  have h₁ : f U * ((d : ℚ)⁻¹ • f V) = 1 := by rw [mul_smul_comm,← map_mul,hl,he]
  have h₂ : ((d : ℚ)⁻¹ • f V) * f U = 1 := by rw [smul_mul_assoc,← map_mul,hr,he]
  refine ⟨⟨f U,(d : ℚ)⁻¹ • f V,h₁,h₂⟩,?_,rfl,rfl⟩
  change f U * f C * ((d : ℚ)⁻¹ • f V) = f M
  rw [← map_mul,hu,map_mul,mul_assoc,h₁,mul_one]

/-- Total search for witnesses of a total, computable relation. -/
theorem select {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {P : α × β → Prop} (hp : ComputablePred P) (ht : ∀ x, ∃ y, P (x,y)) :
    ∃ T : α → β, Computable T ∧ ∀ x, P (x, T x) := by
  classical
  let y (j : ℕ) := (@Encodable.decode β _ j).getD default
  have hy : Computable y := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  let R (x : α) (j : ℕ) := P (x,y j)
  have hr : ComputablePred (fun p : α × ℕ => R p.1 p.2) := by
    obtain ⟨f,hf,ef⟩ := ComputablePred.computable_iff.mp hp
    refine ComputablePred.computable_iff.mpr
      ⟨_,hf.comp (Computable.fst.pair (hy.comp Computable.snd)),?_⟩
    change (fun p : α × ℕ => P (p.1, y p.2)) = _
    rw [ef]
  have he (x) : ∃ j, R x j := by
    obtain ⟨v,hv⟩ := ht x
    exact ⟨Encodable.encode v,by simpa [R,y] using hv⟩
  exact ⟨_,hy.comp (Computable.find hr he),fun x => Nat.find_spec (he x)⟩

/-- The conjugator, the inverse numerator and the denominator are searched
together. On negative instances the similarity test permits denominator
zero, so the search terminates on every input. -/
theorem compute (n : ℕ) :
    ∃ T : ((Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)) →
        (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) × ℕ,
      Computable T ∧ ∀ x,
        let M := (Int.castRingHom ℚ).mapMatrix (Matrix.of x.1)
        let C := (Int.castRingHom ℚ).mapMatrix (Matrix.of x.2)
        let U := (Int.castRingHom ℚ).mapMatrix (Matrix.of (T x).1)
        let V := (Int.castRingHom ℚ).mapMatrix (Matrix.of (T x).2.1)
        let d := (T x).2.2
        (∀ v : (Matrix (Fin n) (Fin n) ℚ)ˣ, v.val * C * (v⁻¹).val = M → 0 < d) ∧
        (0 < d → ∃ v : (Matrix (Fin n) (Fin n) ℚ)ˣ,
          v.val * C * (v⁻¹).val = M ∧ v.val = U ∧ (v⁻¹).val = (d : ℚ)⁻¹ • V) := by
  classical
  let F := Fin n → Fin n → ℤ
  let Y := F × F × ℕ
  let X := F × F
  let S (x : X) := ∃ u : (Matrix (Fin n) (Fin n) ℚ)ˣ,
    u.val * (Int.castRingHom ℚ).mapMatrix (Matrix.of x.2) * (u⁻¹).val =
      (Int.castRingHom ℚ).mapMatrix (Matrix.of x.1)
  let P (p : X × Y) := 0 < p.2.2.2 ∧
      Matrix.of p.2.1 * Matrix.of p.1.2 = Matrix.of p.1.1 * Matrix.of p.2.1 ∧
      Matrix.of p.2.1 * Matrix.of p.2.2.1 = (p.2.2.2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      Matrix.of p.2.2.1 * Matrix.of p.2.1 = (p.2.2.2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  let R (p : X × Y) := P p ∨ (¬ S p.1 ∧ p.2.2.2 = 0)
  have hs : ComputablePred S := similarity n
  have hp : PrimrecPred P := positiveCertificate
    (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hz : PrimrecPred (fun p : X × Y => p.2.2.2 = 0) :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (.const 0)
  have hr : ComputablePred R := by
    refine ComputablePred.computable_iff.mpr ⟨_,Primrec.or.to_comp.comp hp.decide.to_comp
      (Primrec.and.to_comp.comp (hs.not.decide.comp Computable.fst) hz.decide.to_comp),?_⟩
    funext p
    simp [R]
  have he (x : X) : ∃ y : Y, R (x,y) := by
    by_cases h : S x
    · obtain ⟨D,_,hc⟩ := bounded_change n
      obtain ⟨H,_,hh⟩ := computable_height n
      obtain ⟨U,_,hu,hdet⟩ := (hc (Matrix.of x.1) (Matrix.of x.2) (H x.1 + H x.2)
        (fun i j => (hh x.1 i j).trans (Nat.le_add_right _ _))
        (fun i j => (hh x.2 i j).trans (Nat.le_add_left _ _))).mp h
      obtain ⟨V,d,hd,hl,hr⟩ := certificate_exists U hdet
      exact ⟨(fun i j => U i j,fun i j => V i j,d),Or.inl ⟨hd,hu,hl,hr⟩⟩
    · exact ⟨(0,0,0),Or.inr ⟨h,rfl⟩⟩
  obtain ⟨T,hT,ht⟩ := select hr he
  refine ⟨T,hT,?_⟩
  intro x M C U V d
  rcases ht x with ⟨hd,hu,hl,hr⟩|⟨hs,hz⟩
  · exact ⟨fun _ _ => hd,fun _ => certificate_valid (Matrix.of x.1) (Matrix.of x.2)
      (Matrix.of (T x).1) (Matrix.of (T x).2.1) d hd hu hl hr⟩
  · exact ⟨fun v hv => (hs ⟨v,hv⟩).elim,fun hd => (hd.ne' hz).elim⟩

end RationalConjugacy

theorem OMA.solution : OMA.R_mo_319036_R2.H1 := by
  intro n _
  exact RationalConjugacy.compute n
