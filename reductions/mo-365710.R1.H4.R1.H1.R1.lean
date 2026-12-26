import OMAReductions.R_mo_365710_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open MvPolynomial
open scoped Matrix

namespace OMA.R_mo_365710_R1_H4_R1_H1_R1

/-- The triangular remainder has zero intersection with the shifted Cartan polynomials. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let I := Submodule.span K
      ({z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, i ≤ j → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inl i) (.inr j) = 0)) ∧
          z = UniversalEnvelopingAlgebra.ι K x * u} ∪
       {z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, j ≤ i → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inr i) (.inl j) = 0)) ∧
          z = u * UniversalEnvelopingAlgebra.ι K x})
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = UniversalEnvelopingAlgebra.ι K h + algebraMap K U ((n : K) - i.val)) →
      ∀ p, e p ∈ I → p = 0

/-- The shifted projection of a central element is invariant under the Weyl group.
The projection has trivial kernel on the centre. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let I := Submodule.span K
      ({z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, i ≤ j → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inl i) (.inr j) = 0)) ∧
          z = UniversalEnvelopingAlgebra.ι K x * u} ∪
       {z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, j ≤ i → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inr i) (.inl j) = 0)) ∧
          z = u * UniversalEnvelopingAlgebra.ι K x})
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = UniversalEnvelopingAlgebra.ι K h + algebraMap K U ((n : K) - i.val)) →
      ∀ (z : Subalgebra.center K U) (p : MvPolynomial (Fin n) K), (z : U) - e p ∈ I →
        p.IsSymmetric ∧
          (∀ i : Fin n, aeval (fun j : Fin n => if i = j then -X j else X j) p = p) ∧
          (p = 0 → z = 0)

/-- The elementary symmetric polynomials in squares have central lifts. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let I := Submodule.span K
      ({z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, i ≤ j → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inl i) (.inr j) = 0)) ∧
          z = UniversalEnvelopingAlgebra.ι K x * u} ∪
       {z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, j ≤ i → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inr i) (.inl j) = 0)) ∧
          z = u * UniversalEnvelopingAlgebra.ι K x})
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = UniversalEnvelopingAlgebra.ι K h + algebraMap K U ((n : K) - i.val)) →
      ∀ i : Fin n, ∃ z : Subalgebra.center K U,
        (z : U) - e (expand 2 (esymm (Fin n) K (i.val + 1))) ∈ I

/-- The elementary symmetric polynomials in squares freely generate the Weyl group invariants. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ),
    let g : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      aeval fun i : Fin n => expand 2 (esymm (Fin n) K (i.val + 1))
    Function.Injective g ∧
      ∀ p : MvPolynomial (Fin n) K, p.IsSymmetric →
        (∀ i : Fin n, aeval (fun j : Fin n => if i = j then -X j else X j) p = p) →
        ∃ q, g q = p

section Cartan

variable (K : Type) [Field K] (n : ℕ)

private theorem diagonal_mem_sp (i : Fin n) :
    Matrix.diagonal (Sum.elim (fun j => if i = j then (1 : K) else 0)
      (fun j => if i = j then -1 else 0)) ∈ LieAlgebra.Symplectic.sp (Fin n) K := by
  let d : Fin n ⊕ Fin n → K :=
    Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change (Matrix.diagonal d)ᵀ * Matrix.J (Fin n) K = Matrix.J (Fin n) K * (-Matrix.diagonal d)
  ext (a | a) (b | b) <;>
    simp [Matrix.J, d, Matrix.diagonal_mul, Matrix.mul_diagonal] <;>
    by_cases h : a = b <;> simp_all [Matrix.one_apply, apply_ite, ite_mul, mul_ite]

private theorem exists_shifted_evaluation :
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    ∃ (h : Fin n → L) (e : MvPolynomial (Fin n) K →ₐ[K] U), ∀ i,
      (h i).val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = UniversalEnvelopingAlgebra.ι K (h i) + algebraMap K U ((n : K) - i.val) := by
  dsimp only
  let L := LieAlgebra.Symplectic.sp (Fin n) K
  let U := UniversalEnvelopingAlgebra K L
  letI : LieRing U := LieRing.ofAssociativeRing
  let d (i : Fin n) : Fin n ⊕ Fin n → K :=
    Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)
  let h (i : Fin n) : L := ⟨Matrix.diagonal (d i), diagonal_mem_sp K n i⟩
  let s (i : Fin n) : U := UniversalEnvelopingAlgebra.ι K (h i) + algebraMap K U ((n : K) - i.val)
  have hc (i j : Fin n) : Commute (UniversalEnvelopingAlgebra.ι K (h i))
      (UniversalEnvelopingAlgebra.ι K (h j)) := by
    have hz : ⁅h i, h j⁆ = 0 := by
      apply Subtype.ext
      change Matrix.diagonal (d i) * Matrix.diagonal (d j) -
        Matrix.diagonal (d j) * Matrix.diagonal (d i) = 0
      simp [Matrix.diagonal_mul_diagonal, mul_comm]
    have hh := (UniversalEnvelopingAlgebra.ι K).map_lie (x := h i) (y := h j)
    rw [hz, map_zero] at hh
    exact sub_eq_zero.mp hh.symm
  have hs (i j : Fin n) : Commute (s i) (s j) := by
    apply Commute.add_left
    · apply Commute.add_right (hc i j)
      exact (Algebra.commutes _ _).symm
    · exact Algebra.commutes _ _
  let _ : CommRing (Algebra.adjoin K (Set.range s)) :=
    Algebra.adjoinCommRingOfComm K (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hs i j)
  refine ⟨h, (Algebra.adjoin K (Set.range s)).val.comp
    (aeval fun i => ⟨s i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => ⟨rfl, ?_⟩⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

end Cartan

section Remainder

variable {K : Type} [Field K]
variable {L : Type} [LieRing L] [LieAlgebra K L]
variable {I : Submodule K (UniversalEnvelopingAlgebra K L)}
variable {positive negative : L → Prop}

private theorem remainder_mul
    (hI : I = Submodule.span K
      ({z | ∃ (x : L) (u : UniversalEnvelopingAlgebra K L), negative x ∧ z = UniversalEnvelopingAlgebra.ι K x * u} ∪
       {z | ∃ (x : L) (u : UniversalEnvelopingAlgebra K L), positive x ∧ z = u * UniversalEnvelopingAlgebra.ι K x}))
    {a z : UniversalEnvelopingAlgebra K L} (hz : z ∈ I)
    (ha : ∀ (x : L) (u : UniversalEnvelopingAlgebra K L), positive x →
      u * UniversalEnvelopingAlgebra.ι K x * a ∈ I) :
    z * a ∈ I := by
  subst I
  refine Submodule.span_induction (p := fun w _ => w * a ∈ _) ?_ ?_ ?_ ?_ hz
  · rintro _ (⟨x, u, hx, rfl⟩ | ⟨x, u, hx, rfl⟩)
    · rw [mul_assoc]
      exact Submodule.subset_span (Or.inl ⟨x, u * a, hx, rfl⟩)
    · exact ha x u hx
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [add_mul]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hu

private theorem raising_bracket {n : ℕ} (x h : LieAlgebra.Symplectic.sp (Fin n) K)
    (d : Fin n ⊕ Fin n → K)
    (hd : h.val = Matrix.diagonal d)
    (hx₁ : ∀ i j : Fin n, j ≤ i → x.val (.inl i) (.inl j) = 0)
    (hx₂ : ∀ i j : Fin n, x.val (.inr i) (.inl j) = 0) :
    (∀ i j : Fin n, j ≤ i → (⁅x, h⁆ : LieAlgebra.Symplectic.sp (Fin n) K).val (.inl i) (.inl j) = 0) ∧
    (∀ i j : Fin n, (⁅x, h⁆ : LieAlgebra.Symplectic.sp (Fin n) K).val (.inr i) (.inl j) = 0) := by
  constructor
  · intro a b hab
    change (x.val * h.val - h.val * x.val) (.inl a) (.inl b) = 0
    simp [hd, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hx₁ a b hab]
  · intro a b
    change (x.val * h.val - h.val * x.val) (.inr a) (.inl b) = 0
    simp [hd, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hx₂ a b]

end Remainder

section ProjectionExistence


variable {K : Type} [Field K] {n : ℕ}

private theorem blocks_iff (A B C D : Matrix (Fin n) (Fin n) K) :
    Matrix.fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin n) K ↔
      Bᵀ = B ∧ Cᵀ = C ∧ D = -Aᵀ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (Matrix.fromBlocks A B C D)ᵀ * Matrix.J (Fin n) K =
    Matrix.J (Fin n) K * (-Matrix.fromBlocks A B C D) ↔ _
  rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, zero_add, add_zero,
    Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hC, hD, hA, hB⟩
    exact ⟨neg_injective hB, hC, hD.symm⟩
  · rintro ⟨hB, hC, rfl⟩
    simp [hB, hC]

private theorem split_matrix (x : LieAlgebra.Symplectic.sp (Fin n) K) :
    ∃ (neg pos : LieAlgebra.Symplectic.sp (Fin n) K) (d : Fin n → K),
      (∀ i j : Fin n, i ≤ j → neg.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, neg.val (.inl i) (.inr j) = 0) ∧
      (∀ i j : Fin n, j ≤ i → pos.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, pos.val (.inr i) (.inl j) = 0) ∧
      x.val = neg.val + Matrix.diagonal (Sum.elim d (fun i => -d i)) + pos.val := by
  let A := x.val.toBlocks₁₁
  let B := x.val.toBlocks₁₂
  let C := x.val.toBlocks₂₁
  let D := x.val.toBlocks₂₂
  have hx : x.val = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks x.val).symm
  have hsp := x.property
  rw [hx, blocks_iff] at hsp
  obtain ⟨hB, hC, hD⟩ := hsp
  let lower : Matrix (Fin n) (Fin n) K := fun i j => if j < i then A i j else 0
  let upper : Matrix (Fin n) (Fin n) K := fun i j => if i < j then A i j else 0
  let neg := Matrix.fromBlocks lower 0 C (-lowerᵀ)
  let pos := Matrix.fromBlocks upper B 0 (-upperᵀ)
  have hneg : neg ∈ LieAlgebra.Symplectic.sp (Fin n) K :=
    (blocks_iff lower 0 C (-lowerᵀ)).2 ⟨by simp, hC, rfl⟩
  have hpos : pos ∈ LieAlgebra.Symplectic.sp (Fin n) K :=
    (blocks_iff upper B 0 (-upperᵀ)).2 ⟨hB, by simp, rfl⟩
  refine ⟨⟨neg, hneg⟩, ⟨pos, hpos⟩, fun i => A i i, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change lower i j = 0
    simp [lower, not_lt_of_ge hij]
  · intro i j
    rfl
  · intro i j hij
    change upper i j = 0
    simp [upper, not_lt_of_ge hij]
  · intro i j
    rfl
  · rw [hx, hD]
    ext (i | i) (j | j)
    · change A i j = lower i j + Matrix.diagonal (Sum.elim (fun k => A k k)
        (fun k => -A k k)) (.inl i) (.inl j) + upper i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [lower, upper, hij, hij.ne, not_lt_of_ge hij.le]
      · simp [lower, upper]
      · simp [lower, upper, hji, hji.ne.symm, not_lt_of_ge hji.le]
    · simp [neg, pos]
    · simp [neg, pos]
    · change -A j i = -lower j i + Matrix.diagonal (Sum.elim (fun k => A k k)
        (fun k => -A k k)) (.inr i) (.inr j) + -upper j i
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [lower, upper, hij, hij.ne, not_lt_of_ge hij.le]
      · simp [lower, upper]
      · simp [lower, upper, hji, hji.ne.symm, not_lt_of_ge hji.le]


section Words

variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]

private theorem projection_exists {P : Type} [Ring P] [Algebra K P]
    (e : P →ₐ[K] UniversalEnvelopingAlgebra K L) (I : Submodule K (UniversalEnvelopingAlgebra K L))
    (negative positive : L → Prop)
    (hneg : ∀ x, negative x → ∀ u, UniversalEnvelopingAlgebra.ι K x * u ∈ I)
    (hpos : ∀ x, positive x → ∀ u, u * UniversalEnvelopingAlgebra.ι K x ∈ I)
    (hsplit : ∀ x : L, ∃ a b c : L, negative a ∧
      UniversalEnvelopingAlgebra.ι K b ∈ e.range ∧ positive c ∧ x = a + b + c) :
    ∀ z : UniversalEnvelopingAlgebra K L, ∃ p : P, z - e p ∈ I := by
  let word (l : List L) : UniversalEnvelopingAlgebra K L :=
    (l.map (UniversalEnvelopingAlgebra.ι K)).prod

  have word_append (l r : List L) :
      word (l ++ r) = word l * word r := by
    simp [word, List.prod_append]

  have word_cons (x : L) (l : List L) :
      word (x :: l) = UniversalEnvelopingAlgebra.ι K x * word l := rfl

  have word_swap (l r : List L) (x y : L) :
      word (l ++ x :: y :: r) - word (l ++ y :: x :: r) =
        word (l ++ ⁅x, y⁆ :: r) := by
    letI : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
    simp only [word_append, word_cons]
    have h := (UniversalEnvelopingAlgebra.ι K).map_lie (x := x) (y := y)
    rw [h, LieRing.of_associative_ring_bracket, sub_mul, mul_sub, mul_assoc, mul_assoc]

  have move_right {J : Submodule K (UniversalEnvelopingAlgebra K L)} {bound : ℕ}
      (lower : ∀ l : List L, l.length < bound → word l ∈ J)
      (l r : List L) (x : L) (hsize : l.length + r.length + 1 ≤ bound) :
      word (l ++ x :: r) - word (l ++ r ++ [x]) ∈ J := by
    induction r generalizing l with
    | nil => simp
    | cons y r ih =>
      have hstep : word (l ++ x :: y :: r) - word (l ++ y :: x :: r) ∈ J := by
        rw [word_swap]
        apply lower
        simp only [List.length_append, List.length_cons] at hsize ⊢
        omega
      have htail := ih (l ++ [y]) (by
        simp only [List.length_append, List.length_cons, List.length_nil] at hsize ⊢
        omega)
      simp only [List.append_assoc, List.singleton_append] at htail
      simpa only [List.cons_append, List.append_assoc, sub_add_sub_cancel] using J.add_mem hstep htail

  have move_left {J : Submodule K (UniversalEnvelopingAlgebra K L)} {bound : ℕ}
      (lower : ∀ l : List L, l.length < bound → word l ∈ J)
      (l r : List L) (x : L) (hsize : l.length + r.length + 1 ≤ bound) :
      word (l ++ x :: r) - word (x :: l ++ r) ∈ J := by
    induction l using List.reverseRecOn generalizing r with
    | nil => simp
    | append_singleton l y ih =>
      have hstep : word (l ++ y :: x :: r) - word (l ++ x :: y :: r) ∈ J := by
        rw [word_swap]
        apply lower
        simp only [List.length_append, List.length_cons, List.length_nil] at hsize ⊢
        omega
      have htail := ih (y :: r) (by simp only [List.length_cons]; simp only [List.length_append,
        List.length_cons, List.length_nil] at hsize; omega)
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, sub_add_sub_cancel] using J.add_mem hstep htail

  have words_span : Submodule.span K (Set.range (word )) = ⊤ := by
    let S : Submodule K (UniversalEnvelopingAlgebra K L) := Submodule.span K (Set.range word)
    have hword (l : List L) : word l ∈ S := Submodule.subset_span ⟨l, rfl⟩
    have hmul {a b : UniversalEnvelopingAlgebra K L} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := by
      refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ S)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
      · rintro _ _ ⟨l, rfl⟩ ⟨r, rfl⟩
        rw [← word_append]
        exact hword (l ++ r)
      · intro _ _
        simpa only [zero_mul] using S.zero_mem
      · intro _ _
        simpa only [mul_zero] using S.zero_mem
      · intro x y z _ _ _ hx hy
        rw [add_mul]
        exact S.add_mem hx hy
      · intro x y z _ _ _ hy hz
        rw [mul_add]
        exact S.add_mem hy hz
      · intro c x y _ _ h
        rw [smul_mul_assoc]
        exact S.smul_mem c h
      · intro c x y _ _ h
        rw [mul_smul_comm]
        exact S.smul_mem c h
    apply top_unique
    intro z hz
    clear hz
    change z ∈ S
    obtain ⟨a, rfl⟩ := Quotient.exists_rep z
    change UniversalEnvelopingAlgebra.mkAlgHom K L a ∈ S
    induction a using TensorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes]
      simpa only [Algebra.smul_def, mul_one] using S.smul_mem c (show (1 : UniversalEnvelopingAlgebra K L) ∈ S from hword [])
    | ι x =>
      change UniversalEnvelopingAlgebra.ι K x ∈ S
      simpa [word] using hword [x]
    | mul a b ha hb => rw [map_mul]; exact hmul ha hb
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  let J := I ⊔ LinearMap.range e.toLinearMap
  have hJI : I ≤ J := le_sup_left
  have hJE : LinearMap.range e.toLinearMap ≤ J := le_sup_right
  let admissible (x : L) :=
    negative x ∨ UniversalEnvelopingAlgebra.ι K x ∈ e.range ∨ positive x
  have hCartan (l : List L) (hl : ∀ x ∈ l, UniversalEnvelopingAlgebra.ι K x ∈ e.range) :
      word l ∈ e.range := by
    induction l with
    | nil => exact e.range.one_mem
    | cons x l ih =>
      rw [word_cons]
      exact e.range.mul_mem (hl x (List.mem_cons_self))
        (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
  have hall : ∀ m, ∀ l : List L, l.length = m → word l ∈ J := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hshort (l : List L) (hl : l.length < m) : word l ∈ J :=
        ih l.length hl l rfl
      have hadm (l : List L) (hlen : l.length = m) (hl : ∀ x ∈ l, admissible x) :
          word l ∈ J := by
        by_cases hp : ∃ x ∈ l, positive x
        · obtain ⟨x, hx, hxp⟩ := hp
          obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
          have hmod := move_right hshort a b x (by simp at hlen; omega)
          have hm : word (a ++ b ++ [x]) ∈ J := by
            rw [word_append, word_cons, show word ([] : List L) = 1 from rfl, mul_one]
            exact hJI (hpos x hxp _)
          simpa only [sub_add_cancel] using J.add_mem hmod hm
        by_cases hn : ∃ x ∈ l, negative x
        · obtain ⟨x, hx, hxn⟩ := hn
          obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
          have hmod := move_left hshort a b x (by simp at hlen; omega)
          have hm : word (x :: a ++ b) ∈ J := by
            change word (x :: (a ++ b)) ∈ J
            rw [word_cons]
            exact hJI (hneg x hxn _)
          simpa only [sub_add_cancel] using J.add_mem hmod hm
        have hc : word l ∈ e.range := hCartan l (fun x hx => by
          rcases hl x hx with hxneg | hxcart | hxpos
          · exact (hn ⟨x, hx, hxneg⟩).elim
          · exact hxcart
          · exact (hp ⟨x, hx, hxpos⟩).elim)
        exact hJE hc
      have hexpand (r : List L) :
          ∀ l : List L, (∀ x ∈ l, admissible x) →
            l.length + r.length = m → word (l ++ r) ∈ J := by
        induction r with
        | nil =>
          intro l hl hlen
          rw [List.append_nil]
          exact hadm l (by simpa using hlen) hl
        | cons x r ih =>
          intro l hl hlen
          obtain ⟨a, b, c, ha, hb, hc, hx⟩ := hsplit x
          have expand (y : L) (hy : admissible y) : word (l ++ y :: r) ∈ J := by
            have h := ih (l ++ [y]) (by
              intro z hz
              rcases List.mem_append.mp hz with hz | hz
              · exact hl z hz
              · simpa using (List.mem_singleton.mp hz ▸ hy))
              (by simp at hlen ⊢; omega)
            simpa [List.append_assoc] using h
          have hword : word (l ++ x :: r) =
              word (l ++ a :: r) + word (l ++ b :: r) + word (l ++ c :: r) := by
            simp only [hx, word_append, word_cons, map_add, add_mul, mul_add]
          rw [hword]
          exact J.add_mem (J.add_mem (expand a (Or.inl ha))
            (expand b (Or.inr (Or.inl hb)))) (expand c (Or.inr (Or.inr hc)))
      intro l hl
      simpa using hexpand l [] (by simp) (by simpa using hl)
  intro z
  have hz : z ∈ J := by
    have hspan : Submodule.span K (Set.range (word )) ≤ J :=
      Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hall l.length l rfl)
    rw [words_span] at hspan
    exact hspan Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hz
  obtain ⟨p, rfl⟩ := hb
  refine ⟨p, ?_⟩
  rw [← hab]
  simpa only [AlgHom.toLinearMap_apply, add_sub_cancel_right] using ha


end Words

open MvPolynomial

private theorem diagonal_split {K : Type} [Field K] {n : ℕ}
    (h : Fin n → LieAlgebra.Symplectic.sp (Fin n) K)
    (hh : ∀ i, (h i).val = Matrix.diagonal (Sum.elim
      (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)))
    (d : Fin n → K) :
    (∑ i, d i • h i : LieAlgebra.Symplectic.sp (Fin n) K).val =
      Matrix.diagonal (Sum.elim d (fun j => -d j)) := by
  letI : LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := LieRing.ofAssociativeRing
  change (LieAlgebra.Symplectic.sp (Fin n) K).incl (∑ i, d i • h i) = _
  rw [map_sum]
  simp_rw [map_smul]
  change (∑ i, d i • (h i).val) = _
  simp_rw [hh]
  ext (a | a) (b | b)
  · by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply, Matrix.diagonal_apply, mul_ite]
    · simp [Matrix.sum_apply, Matrix.diagonal_apply, hab]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply]
  · by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply, Matrix.diagonal_apply, mul_ite]
    · simp [Matrix.sum_apply, Matrix.diagonal_apply, hab]

private theorem type_c_projection_exists {K : Type} [Field K] {n : ℕ}
    (h : Fin n → LieAlgebra.Symplectic.sp (Fin n) K)
    (hh : ∀ i, (h i).val = Matrix.diagonal (Sum.elim
      (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)))
    (e : MvPolynomial (Fin n) K →ₐ[K]
      UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K))
    (he : ∀ i, e (X i) = UniversalEnvelopingAlgebra.ι K (h i) +
      algebraMap K (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K))
        ((n : K) - i.val)) :
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let I := Submodule.span K
      ({z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, i ≤ j → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inl i) (.inr j) = 0)) ∧
          z = UniversalEnvelopingAlgebra.ι K x * u} ∪
       {z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, j ≤ i → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inr i) (.inl j) = 0)) ∧
          z = u * UniversalEnvelopingAlgebra.ι K x})
    ∀ z : U, ∃ p, z - e p ∈ I := by
  let L := LieAlgebra.Symplectic.sp (Fin n) K
  let negative (x : L) :=
    (∀ i j : Fin n, i ≤ j → x.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, x.val (.inl i) (.inr j) = 0)
  let positive (x : L) :=
    (∀ i j : Fin n, j ≤ i → x.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, x.val (.inr i) (.inl j) = 0)
  apply projection_exists e _ negative positive
  · intro x hx u
    exact Submodule.subset_span (Or.inl ⟨x, u, hx, rfl⟩)
  · intro x hx u
    exact Submodule.subset_span (Or.inr ⟨x, u, hx, rfl⟩)
  · intro x
    obtain ⟨a, c, d, ha₁, ha₂, hc₁, hc₂, hx⟩ := split_matrix x
    refine ⟨a, ∑ i, d i • h i, c, ⟨ha₁, ha₂⟩, ?_, ⟨hc₁, hc₂⟩, ?_⟩
    · rw [map_sum]
      apply Subalgebra.sum_mem
      intro i _
      rw [map_smul]
      apply Subalgebra.smul_mem
      refine ⟨X i - C ((n : K) - i.val), ?_⟩
      change e (X i - C ((n : K) - i.val)) = UniversalEnvelopingAlgebra.ι K (h i)
      rw [map_sub, he, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, add_sub_cancel_right]
    · apply Subtype.ext
      change x.val = a.val + (∑ i, d i • h i : L).val + c.val
      rw [diagonal_split h hh d]
      exact hx


end ProjectionExistence

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_365710_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 K _ _ _ n hn
  classical
  let L := LieAlgebra.Symplectic.sp (Fin n) K
  let U := UniversalEnvelopingAlgebra K L
  let P := MvPolynomial (Fin n) K
  let Z := Subalgebra.center K U
  let negative (x : L) :=
    (∀ i j : Fin n, i ≤ j → x.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, x.val (.inl i) (.inr j) = 0)
  let positive (x : L) :=
    (∀ i j : Fin n, j ≤ i → x.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, x.val (.inr i) (.inl j) = 0)
  letI : LieRing U := LieRing.ofAssociativeRing
  let ι : L →ₗ⁅K⁆ U := UniversalEnvelopingAlgebra.ι K
  let I : Submodule K U := Submodule.span K
    ({z | ∃ (x : L) (u : U), negative x ∧ z = ι x * u} ∪
     {z | ∃ (x : L) (u : U), positive x ∧ z = u * ι x})
  obtain ⟨h, e, he⟩ := exists_shifted_evaluation K n
  have he' (i : Fin n) : ∃ t : L, t.val = Matrix.diagonal
      (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = ι t + algebraMap K U ((n : K) - i.val) := ⟨h i, he i⟩
  have hseparate : ∀ p : P, e p ∈ I → p = 0 := h1 K n hn e he'
  have hprojection : ∀ z : U, ∃ p : P, z - e p ∈ I :=
    type_c_projection_exists h (fun i => (he i).1) e (fun i => (he i).2)
  have hinvariant := h2 K n hn e he'
  have hlifts := h3 K n hn e he'
  have hpos (x : L) (u : U) (hx : positive x) : u * ι x ∈ I :=
    Submodule.subset_span (Or.inr ⟨x, u, hx, rfl⟩)
  have hright {a z : U} (hz : z ∈ I)
      (ha : ∀ (x : L) (u : U), positive x → u * ι x * a ∈ I) : z * a ∈ I :=
    remainder_mul (positive := positive) (negative := negative) rfl hz ha
  have hcenter {a z : U} (hz : z ∈ I) (ha : a ∈ Z) : z * a ∈ I := by
    apply hright hz
    intro x u hx
    rw [mul_assoc, Subalgebra.mem_center_iff.mp ha (ι x), ← mul_assoc]
    exact hpos x (u * a) hx
  have hCartan {z : U} (hz : z ∈ I) (i : Fin n) : z * ι (h i) ∈ I := by
    apply hright hz
    intro x u hx
    have hh := ι.map_lie (x := x) (y := h i)
    change ι ⁅x, h i⁆ = ι x * ι (h i) - ι (h i) * ι x at hh
    have hcomm : ι x * ι (h i) = ι (h i) * ι x + ι ⁅x, h i⁆ := by rw [hh]; abel
    rw [mul_assoc, hcomm, mul_add, ← mul_assoc]
    exact I.add_mem (hpos x (u * ι (h i)) hx)
      (hpos _ u (raising_bracket x (h i) _ (he i).1 hx.1 hx.2))
  have hEval : ∀ (p : P) {z : U}, z ∈ I → z * e p ∈ I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro z hz
      rw [← algebraMap_eq, AlgHom.commutes]
      exact hcenter hz (Z.algebraMap_mem c)
    | add p q hp hq =>
      intro z hz
      rw [map_add, mul_add]
      exact I.add_mem (hp hz) (hq hz)
    | mul_X p i hp =>
      intro z hz
      rw [map_mul, ← mul_assoc, (he i).2, mul_add]
      exact I.add_mem (hCartan (hp hz) i) (hcenter (hp hz) (Z.algebraMap_mem _))
  let project (z : U) : P := (hprojection z).choose
  have hproject (z : U) : z - e (project z) ∈ I := (hprojection z).choose_spec
  have unique {z : U} {p : P} (hp : z - e p ∈ I) : project z = p := by
    apply sub_eq_zero.mp
    apply hseparate
    rw [map_sub, show e (project z) - e p = (z - e p) - (z - e (project z)) by abel]
    exact I.sub_mem hp (hproject z)
  let f : Z →ₐ[K] P :=
    { toFun := fun z => project z
      map_one' := unique (z := 1) (p := 1) (by simp)
      map_zero' := unique (z := 0) (p := 0) (by simp)
      map_mul' := fun z w => unique (by
        change (z : U) * w - e (project z * project w) ∈ I
        have h₁ := hcenter (hproject w) z.property
        rw [Subalgebra.mem_center_iff.mp z.property ((w : U) - e (project w))] at h₁
        rw [map_mul, show (z : U) * w - e (project z) * e (project w) =
          (z : U) * ((w : U) - e (project w)) + ((z : U) - e (project z)) * e (project w) by
            simp only [mul_sub, sub_mul]
            abel]
        exact I.add_mem h₁ (hEval (project w) (hproject z)))
      map_add' := fun z w => unique (by
        change (z : U) + w - e (project z + project w) ∈ I
        rw [map_add, add_sub_add_comm]
        exact I.add_mem (hproject z) (hproject w))
      commutes' := fun r => unique (z := algebraMap K U r) (p := algebraMap K P r) (by
        rw [e.commutes, sub_self]
        exact I.zero_mem) }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    exact (hinvariant z (f z) (hproject z)).2.2 hz
  let g : P →ₐ[K] P := aeval fun i : Fin n => expand 2 (esymm (Fin n) K (i.val + 1))
  have hg : Function.Injective g := (h4 K n).1
  choose lift hlift using hlifts
  let F : P →ₐ[K] Z := aeval lift
  have hcomp : f.comp F = g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [F, g, AlgHom.comp_apply, aeval_X]
    exact unique (z := (lift i : U)) (p := expand 2 (esymm (Fin n) K (i.val + 1))) (hlift i)
  refine ⟨AlgEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro p q hpq
    apply hg
    rw [← hcomp, AlgHom.comp_apply, AlgHom.comp_apply, hpq]
  · intro z
    obtain ⟨hz, hs, _⟩ := hinvariant z (f z) (hproject z)
    obtain ⟨q, hq⟩ := (h4 K n).2 (f z) hz hs
    refine ⟨q, hf ?_⟩
    rwa [← AlgHom.comp_apply, hcomp]

end OMA.R_mo_365710_R1_H4_R1_H1_R1
