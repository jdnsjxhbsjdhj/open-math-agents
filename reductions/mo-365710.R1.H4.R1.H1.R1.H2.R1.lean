import OMAReductions.R_mo_365710_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MvPolynomial
open scoped Matrix

namespace OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1

section
variable {K : Type} [Field K] {n : ℕ}

theorem symplectic_blocks (A B C D : Matrix (Fin n) (Fin n) K) :
    Matrix.fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin n) K ↔ Bᵀ = B ∧ Cᵀ = C ∧ D = -Aᵀ := by
  change Matrix.fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin n) K ↔
    Bᵀ = B ∧ Cᵀ = C ∧ D = -Aᵀ
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (Matrix.fromBlocks A B C D)ᵀ * Matrix.J (Fin n) K =
    Matrix.J (Fin n) K * (-Matrix.fromBlocks A B C D) ↔ _
  rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, zero_add, add_zero,
    Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hC, hD, _, hB⟩
    exact ⟨neg_injective hB, hC, hD.symm⟩
  · rintro ⟨hB, hC, rfl⟩
    simp [hB, hC]

end

/-- The universal family of highest weight modules is faithful. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let ι : L → U := fun a => UniversalEnvelopingAlgebra.ι K a
    let pos (a : L) := (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = ι h + algebraMap K U ((n : K) - i.val)) →
      let J (x : Fin n → K) := Ideal.span
        ({a : U | ∃ b : L, pos b ∧ a = ι b} ∪
          Set.range (fun i => e (X i) - algebraMap K U (x i)))
      ∀ t : U, (∀ x u, t * u ∈ J x) → t = 0

/-- The degree-zero part of the triangular remainder annihilates the highest weight line. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let ι : L → U := fun a => UniversalEnvelopingAlgebra.ι K a
    let pos (a : L) := (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = ι h + algebraMap K U ((n : K) - i.val)) →
      let J (x : Fin n → K) := Ideal.span
        ({a : U | ∃ b : L, pos b ∧ a = ι b} ∪
          Set.range (fun i => e (X i) - algebraMap K U (x i)))
      ∀ t : U, Commute (∑ i : Fin n, ((n : K) - i.val) • e (X i)) t →
        t ∈ Submodule.span K
          ({z | ∃ (a : L) (u : U), ((∀ i j : Fin n, i ≤ j → a.val (.inl i) (.inl j) = 0) ∧
            (∀ i j : Fin n, a.val (.inl i) (.inr j) = 0)) ∧ z = ι a * u} ∪
           {z | ∃ (a : L) (u : U), pos a ∧ z = u * ι a}) →
        ∀ x, t ∈ J x

/-- The simple negative root powers survive in the corresponding highest weight modules. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : ℕ), 3 ≤ k + 1 →
    let n := k + 1
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let ι : L → U := fun a => UniversalEnvelopingAlgebra.ι K a
    let pos (a : L) := (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = ι h + algebraMap K U ((n : K) - i.val)) →
      let J (x : Fin n → K) := Ideal.span
        ({a : U | ∃ b : L, pos b ∧ a = ι b} ∪
          Set.range (fun i => e (X i) - algebraMap K U (x i)))
      let f (i j : Fin n) : L :=
        ⟨Matrix.fromBlocks (Matrix.single j i 1) 0 0 (-Matrix.single i j 1),
          (symplectic_blocks _ _ _ _).2 (by simp [Matrix.transpose_single])⟩
      let g (j : Fin n) : L := ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0,
        (symplectic_blocks _ _ _ _).2 (by simp [Matrix.transpose_single])⟩
      ∀ (x : Fin n → K) (m : ℕ),
        (∀ i : Fin k, x i.castSucc = x i.succ + ((m + 1 : ℕ) : K) →
          ι (f i.castSucc i.succ) ^ (m + 1) ∉ J x) ∧
        (x (Fin.last k) = ((m + 1 : ℕ) : K) →
          ι (g (Fin.last k)) ^ (m + 1) ∉ J x)

/-- Simple negative root powers satisfy the reflected highest weight relations. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : ℕ), 3 ≤ k + 1 →
    let n := k + 1
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let ι : L → U := fun a => UniversalEnvelopingAlgebra.ι K a
    let pos (a : L) := (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = ι h + algebraMap K U ((n : K) - i.val)) →
      let J (x : Fin n → K) := Ideal.span
        ({a : U | ∃ b : L, pos b ∧ a = ι b} ∪
          Set.range (fun i => e (X i) - algebraMap K U (x i)))
      let f (i j : Fin n) : L :=
        ⟨Matrix.fromBlocks (Matrix.single j i 1) 0 0 (-Matrix.single i j 1),
          (symplectic_blocks _ _ _ _).2 (by simp [Matrix.transpose_single])⟩
      let g (j : Fin n) : L := ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0,
        (symplectic_blocks _ _ _ _).2 (by simp [Matrix.transpose_single])⟩
      ∀ (x : Fin n → K) (m : ℕ),
        (∀ i : Fin k, x i.castSucc = x i.succ + ((m + 1 : ℕ) : K) →
          ∀ b ∈ J (x ∘ Equiv.swap i.castSucc i.succ), b * ι (f i.castSucc i.succ) ^ (m + 1) ∈ J x) ∧
        (x (Fin.last k) = ((m + 1 : ℕ) : K) →
          ∀ b ∈ J (fun j => if Fin.last k = j then -x j else x j), b * ι (g (Fin.last k)) ^ (m + 1) ∈ J x)


section Reduction

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_365710_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  let L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
  let U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)
  let P (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
  let ι {K : Type} [Field K] {n : ℕ} : L K n → U K n :=
    fun a => UniversalEnvelopingAlgebra.ι K a

  let negative {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
    (∀ i j : Fin n, i ≤ j → a.val (.inl i) (.inl j) = 0) ∧
    (∀ i j : Fin n, a.val (.inl i) (.inr j) = 0)

  let positive {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
    (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
    (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

  let remainder (K : Type) [Field K] (n : ℕ) : Submodule K (U K n) :=
    Submodule.span K
      ({z | ∃ (a : L K n) (u : U K n), negative a ∧ z = ι a * u} ∪
       {z | ∃ (a : L K n) (u : U K n), positive a ∧ z = u * ι a})

  let shifted {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n) : Prop :=
    ∀ i, ∃ h : L K n, h.val = Matrix.diagonal
        (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
      e (X i) = ι h + algebraMap K (U K n) ((n : K) - i.val)

  let verma {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n)
      (x : Fin n → K) : Ideal (U K n) :=
    Ideal.span ({a | ∃ b : L K n, positive b ∧ a = ι b} ∪
      Set.range (fun i => e (X i) - algebraMap K (U K n) (x i)))

  let cartanGrade {K : Type} [Field K] {n : ℕ}
      (e : P K n →ₐ[K] U K n) : U K n :=
    ∑ i : Fin n, ((n : K) - i.val) • e (X i)

  let rootSign {K : Type} [Field K] {n : ℕ} (i : Fin n) (x : Fin n → K)
      (j : Fin n) : K := if i = j then -x j else x j

  let rootSwap {K : Type} [Field K] {n : ℕ} (i : Fin n) (x : Fin (n + 1) → K) :
      Fin (n + 1) → K := x ∘ Equiv.swap i.castSucc i.succ

  let longRoot {K : Type} [Field K] {n : ℕ} (j : Fin n) : L K n :=
    ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0, by
      apply (symplectic_blocks _ _ _ _).2
      simp [Matrix.transpose_single]⟩

  let shortRoot {K : Type} [Field K] {n : ℕ} (i j : Fin n) : L K n :=
    ⟨Matrix.fromBlocks (Matrix.single j i 1) 0 0 (-Matrix.single i j 1), by
      apply (symplectic_blocks _ _ _ _).2
      simp [Matrix.transpose_single]⟩

  have polynomial_on_line {K : Type} [Field K] [CharZero K] {σ : Type}
      [DecidableEq σ] (p q : MvPolynomial σ K) (i : σ) (x : σ → K) (a : K)
      (h : ∀ m : ℕ, let y := Function.update x i (a + ((m + 1 : ℕ) : K))
        eval y p = eval y q) : eval x p = eval x q := by
    let f : σ → Polynomial K := Function.update (fun j => Polynomial.C (x j)) i
      (Polynomial.C a + Polynomial.X)
    let g := eval₂Hom Polynomial.C f
    have hg (r : MvPolynomial σ K) (t : K) :
        Polynomial.eval t (g r) = eval (Function.update x i (a + t)) r := by
      rw [show Polynomial.eval t (g r) = (Polynomial.evalRingHom t) (eval₂ Polynomial.C f r) by rfl,
        eval₂_comp_left]
      congr 1
      · ext c; simp
      · funext j
        by_cases hji : j = i <;> simp [f, Function.update, hji]
    have he : g p = g q := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (f := fun m : ℕ => ((m + 1 : ℕ) : K)) ?_).mono
      · rintro _ ⟨m, rfl⟩
        exact (hg p _).trans ((h m).trans (hg q _).symm)
      · intro a b hab
        have hab' := Nat.cast_injective (R := K) hab
        omega
    have hx : Function.update x i (a + (x i - a)) = x := by
      rw [add_comm a, sub_add_cancel, Function.update_eq_self]
    simpa only [hg, hx] using congrArg (Polynomial.eval (x i - a)) he

  have eval_sign {K : Type} [Field K] {n : ℕ}
      (x : Fin n → K) (i : Fin n) (p : P K n) :
      eval x (aeval (fun j : Fin n => if i = j then -X j else X j) p) = eval (rootSign i x) p := by
    rw [aeval_def, MvPolynomial.algebraMap_eq, ← eval_assoc]
    refine congrArg (fun y => eval y p) ?_
    funext j
    by_cases h : i = j <;> simp [rootSign, h]

  have symmetric_of_adjacent {K : Type} [Field K] [CharZero K] {n : ℕ}
      (p : P K (n + 1)) (h : ∀ (i : Fin n) x, eval (rootSwap i x) p = eval x p) :
      p.IsSymmetric := by
    let S : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := {σ | ∀ x, eval (x ∘ σ) p = eval x p}
        one_mem' := fun x => rfl
        mul_mem' := by
          intro σ τ hσ hτ x
          exact (hτ (x ∘ σ)).trans (hσ x) }
    have htop : S = ⊤ := by
      apply top_unique
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    intro σ
    have hσ : σ ∈ S := htop.symm ▸ trivial
    apply MvPolynomial.funext
    intro x
    rw [eval_rename]
    exact hσ x

  have all_signs {K : Type} [Field K] [CharZero K] {n : ℕ}
      (p : P K (n + 1)) (hs : p.IsSymmetric)
      (h : ∀ x, eval (rootSign (Fin.last n) x) p = eval x p) (i : Fin (n + 1)) :
      aeval (fun j : Fin (n + 1) => if i = j then -X j else X j) p = p := by
    let σ := Equiv.swap i (Fin.last n)
    have hσ (x : Fin (n + 1) → K) : eval (x ∘ σ) p = eval x p := by
      rw [← eval_rename, hs σ]
    apply MvPolynomial.funext
    intro x
    rw [eval_sign, ← hσ (rootSign i x), ← hσ x]
    refine (congrArg (fun y => eval y p) ?_).trans (h (x ∘ σ))
    funext j
    have hj : i = σ j ↔ Fin.last n = j := by
      rw [← Equiv.apply_eq_iff_eq σ, Equiv.swap_apply_left]
      simp [σ, Equiv.swap_apply_self]
    simp only [Function.comp_apply, rootSign, hj]


  have eval_difference {K : Type} [Field K] {n : ℕ}
      (e : P K n →ₐ[K] U K n) (x : Fin n → K) (p : P K n) :
      e p - algebraMap K (U K n) (eval x p) ∈ verma e x := by
    let J := verma e x
    induction p using MvPolynomial.induction_on with
    | C k =>
      rw [eval_C, ← MvPolynomial.algebraMap_eq, e.commutes, sub_self]
      exact J.zero_mem
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact J.add_mem hp hq
    | mul_X p i hp =>
      let a : U K n := algebraMap K (U K n) (eval x p)
      let b : U K n := algebraMap K (U K n) (x i)
      have hb : e (X i) - b ∈ J := Ideal.subset_span (Or.inr ⟨i, rfl⟩)
      rw [map_mul, eval_mul, eval_X, map_mul]
      change e p * e (X i) - a * b ∈ J
      have hc : b * (e p - a) = (e p - a) * b := Algebra.commutes _ _
      rw [show e p * e (X i) - a * b =
            e p * (e (X i) - b) + b * (e p - a) by rw [hc]; simp only [mul_sub, sub_mul]; abel]
      exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_left _ hp)

  have transfer {K : Type} [Field K] {n : ℕ}
      (e : P K n →ₐ[K] U K n) (p : P K n) (z : Subalgebra.center K (U K n))
      (hc : ∀ x, (z : U K n) - algebraMap K (U K n) (eval x p) ∈ verma e x)
      {x y : Fin n → K}
      (hw : ∃ v, v ∉ verma e x ∧ ∀ b ∈ verma e y, b * v ∈ verma e x) :
      eval y p = eval x p := by
    obtain ⟨v, hv, hmul⟩ := hw
    let a := algebraMap K (U K n)
    have hmove : ((z : U K n) - a (eval x p)) * v = v * ((z : U K n) - a (eval x p)) := by
      rw [sub_mul, mul_sub, Subalgebra.mem_center_iff.mp z.property v,
        Algebra.commutes (eval x p) v]
    have hx : ((z : U K n) - a (eval x p)) * v ∈ verma e x :=
      hmove.symm ▸ (verma e x).mul_mem_left v (hc x)
    have hy := hmul _ (hc y)
    have hd := (verma e x).sub_mem hy hx
    rw [show ((z : U K n) - a (eval y p)) * v - ((z : U K n) - a (eval x p)) * v =
      a (eval x p - eval y p) * v by simp only [map_sub, sub_mul]; abel] at hd
    by_contra h
    have hne : eval x p - eval y p ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hm := (verma e x).mul_mem_left (a (eval x p - eval y p)⁻¹) hd
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hm
    exact hv hm

  have eval_adjacent {K : Type} [Field K] [CharZero K] {n : ℕ}
      (p : P K (n + 1)) (i : Fin n)
      (h : ∀ (x : Fin (n + 1) → K) (m : ℕ),
        x i.castSucc = x i.succ + ((m + 1 : ℕ) : K) → eval (rootSwap i x) p = eval x p)
      (x : Fin (n + 1) → K) : eval (rootSwap i x) p = eval x p := by
    let q := rename (Equiv.swap i.castSucc i.succ) p
    change eval (x ∘ Equiv.swap i.castSucc i.succ) p = _
    rw [← eval_rename]
    apply polynomial_on_line q p i.castSucc x (x i.succ)
    intro m
    dsimp only
    rw [show q = rename (Equiv.swap i.castSucc i.succ) p by rfl, eval_rename]
    apply h _ m
    have hne : i.succ ≠ i.castSucc := by
      intro h'
      have hh := congrArg Fin.val h'
      simp at hh
    simp [hne]

  have eval_last {K : Type} [Field K] [CharZero K] {n : ℕ}
      (p : P K (n + 1))
      (h : ∀ (x : Fin (n + 1) → K) (m : ℕ), x (Fin.last n) = ((m + 1 : ℕ) : K) →
        eval (rootSign (Fin.last n) x) p = eval x p)
      (x : Fin (n + 1) → K) : eval (rootSign (Fin.last n) x) p = eval x p := by
    rw [← eval_sign]
    apply polynomial_on_line _ p (Fin.last n) x 0
    intro m
    dsimp only
    rw [eval_sign]
    apply h _ m
    simp

  have combine (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
      (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ) (hn : 3 ≤ n)
      (e : P K n →ₐ[K] U K n) (he : shifted e)
      (z : Subalgebra.center K (U K n)) (p : P K n) (hz : (z : U K n) - e p ∈ remainder K n) :
      p.IsSymmetric ∧
        (∀ i : Fin n, aeval (fun j : Fin n => if i = j then -X j else X j) p = p) ∧
        (p = 0 → z = 0) := by
    cases n with
    | zero => omega
    | succ n =>
      have hgr : Commute (cartanGrade e) ((z : U K (n + 1)) - e p) := by
        apply Commute.sub_right
        · exact Subalgebra.mem_center_iff.mp z.property _
        · have hg : cartanGrade e = e (∑ i : Fin (n + 1), (((n + 1 : ℕ) : K) - i.val) • X i) := by
            simp only [cartanGrade, map_sum, map_smul]
          rw [hg]
          exact (Commute.all _ p).map e
      have hc : ∀ x, (z : U K (n + 1)) - algebraMap K (U K (n + 1)) (eval x p) ∈ verma e x := by
        intro x
        simpa only [sub_add_sub_cancel] using
          (verma e x).add_mem (h2 K (n + 1) hn e he _ hgr hz x) (eval_difference e x p)
      have hsym : p.IsSymmetric := symmetric_of_adjacent p fun i =>
        eval_adjacent p i fun x m hx => transfer e p z hc ⟨_, (h3 K n hn e he x m).1 i hx, (h4 K n hn e he x m).1 i hx⟩
      refine ⟨hsym, all_signs p hsym (eval_last p fun x m hx =>
        transfer e p z hc ⟨_, (h3 K n hn e he x m).2 hx, (h4 K n hn e he x m).2 hx⟩), ?_⟩
      intro hp
      apply Subtype.ext
      change (z : U K (n + 1)) = 0
      apply h1 K (n + 1) hn e he
      intro x u
      rw [← Subalgebra.mem_center_iff.mp z.property u]
      apply (verma e x).mul_mem_left
      simpa only [hp, map_zero, sub_zero] using hc x
  exact combine h1 h2 h3 h4

end Reduction

end OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1
