import OMAReductions.R_mo_365710_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MvPolynomial
open scoped Matrix

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H2

open OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1

abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)
abbrev P (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev ι {K : Type} [Field K] {n : ℕ} : L K n → U K n :=
  fun a => UniversalEnvelopingAlgebra.ι K a

def negative {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
  (∀ i j : Fin n, i ≤ j → a.val (.inl i) (.inl j) = 0) ∧
  (∀ i j : Fin n, a.val (.inl i) (.inr j) = 0)

def positive {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
  (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
  (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

def remainder (K : Type) [Field K] (n : ℕ) : Submodule K (U K n) :=
  Submodule.span K
    ({z | ∃ (a : L K n) (u : U K n), negative a ∧ z = ι a * u} ∪
     {z | ∃ (a : L K n) (u : U K n), positive a ∧ z = u * ι a})

def shifted {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n) : Prop :=
  ∀ i, ∃ h : L K n, h.val = Matrix.diagonal
      (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
    e (X i) = ι h + algebraMap K (U K n) ((n : K) - i.val)

def verma {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n)
    (x : Fin n → K) : Ideal (U K n) :=
  Ideal.span ({a | ∃ b : L K n, positive b ∧ a = ι b} ∪
    Set.range (fun i => e (X i) - algebraMap K (U K n) (x i)))

noncomputable def cartanGrade {K : Type} [Field K] {n : ℕ}
    (e : P K n →ₐ[K] U K n) : U K n :=
  ∑ i : Fin n, ((n : K) - i.val) • e (X i)

def rootSign {K : Type} [Field K] {n : ℕ} (i : Fin n) (x : Fin n → K)
    (j : Fin n) : K := if i = j then -x j else x j

def rootSwap {K : Type} [Field K] {n : ℕ} (i : Fin n) (x : Fin (n + 1) → K) :
    Fin (n + 1) → K := x ∘ Equiv.swap i.castSucc i.succ


section
variable {K : Type} [Field K] {n : ℕ}

private theorem bottomRight (a : L K n) (i j : Fin n) :
    a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) := by
  have ha := a.property
  nth_rw 1 [← Matrix.fromBlocks_toBlocks a.val] at ha
  have h := ((symplectic_blocks _ _ _ _).mp ha).2.2
  exact congrFun (congrFun h i) j

private theorem env_bracket (a b : L K n) :
    ι ⁅a, b⁆ = ι a * ι b - ι b * ι a := by
  let : LieRing (U K n) := LieRing.ofAssociativeRing
  exact (UniversalEnvelopingAlgebra.ι K).map_lie a b

private theorem env_smul (c : K) (a : L K n) : ι (c • a) = c • ι a :=
  (UniversalEnvelopingAlgebra.ι K).map_smul c a

private theorem positive_in_verma (e : P K n →ₐ[K] U K n) (x : Fin n → K) (a : L K n)
    (ha : positive a) : ι a ∈ verma e x :=
  Ideal.subset_span (Or.inl ⟨a, ha, rfl⟩)

end

section Grading

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private def height : Fin n ⊕ Fin n → ℤ :=
  Sum.elim (fun i => (n : ℤ) - i.val) (fun i => i.val - (n : ℤ))

private theorem height_pos (i : Fin n) : 0 < height (.inl i) := by
  change 0 < (n : ℤ) - i.val
  omega

private theorem height_neg (i : Fin n) : height (.inr i) < 0 := by
  change (i.val : ℤ) - n < 0
  omega

private noncomputable def sliceMatrix (a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (k : ℤ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fun i j => if height i - height j = k then a i j else 0

omit [CharZero K] in
private theorem slice_mem (a : L K n) (k : ℤ) :
    sliceMatrix a.val k ∈ L K n := by
  let A := a.val.toBlocks₁₁
  let B := a.val.toBlocks₁₂
  let C := a.val.toBlocks₂₁
  let D := a.val.toBlocks₂₂
  have hA : a.val = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks a.val).symm
  have ha := a.property
  rw [hA, symplectic_blocks] at ha
  have hB (i j : Fin n) : a.val (.inl j) (.inr i) = a.val (.inl i) (.inr j) :=
    congrFun (congrFun ha.1 i) j
  have hC (i j : Fin n) : a.val (.inr j) (.inl i) = a.val (.inr i) (.inl j) :=
    congrFun (congrFun ha.2.1 i) j
  have hD (i j : Fin n) : a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) :=
    congrFun (congrFun ha.2.2 i) j
  nth_rw 1 [← Matrix.fromBlocks_toBlocks (sliceMatrix a.val k)]
  apply (symplectic_blocks _ _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    change (if height (.inl j) - height (.inr i) = k then a.val (.inl j) (.inr i) else 0) =
      if height (.inl i) - height (.inr j) = k then a.val (.inl i) (.inr j) else 0
    rw [hB, show height (.inl j) - height (.inr i) =
      height (.inl i) - height (.inr j) by simp [height]; ring]
  · ext i j
    change (if height (.inr j) - height (.inl i) = k then a.val (.inr j) (.inl i) else 0) =
      if height (.inr i) - height (.inl j) = k then a.val (.inr i) (.inl j) else 0
    rw [hC, show height (.inr j) - height (.inl i) =
      height (.inr i) - height (.inl j) by simp [height]; ring]
  · ext i j
    change (if height (.inr i) - height (.inr j) = k then a.val (.inr i) (.inr j) else 0) =
      -(if height (.inl j) - height (.inl i) = k then a.val (.inl j) (.inl i) else 0)
    rw [hD, show height (.inr i) - height (.inr j) =
      height (.inl j) - height (.inl i) by simp [height]]
    split_ifs <;> simp

private noncomputable def slice (a : L K n) (k : ℤ) : L K n :=
  ⟨sliceMatrix a.val k, slice_mem a k⟩

private def allHeights (n : ℕ) : Finset ℤ :=
  (Finset.univ : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n))).image
    (fun ij => height ij.1 - height ij.2)

private theorem slice_sum (a : L K n) : ∑ k ∈ allHeights n, slice a k = a := by
  apply Subtype.ext
  let : LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := LieRing.ofAssociativeRing
  let f := (LieAlgebra.Symplectic.sp (Fin n) K).incl
  change f (∑ k ∈ allHeights n, slice a k) = _
  rw [map_sum]
  ext i j
  simp only [Matrix.sum_apply]
  change ∑ k ∈ allHeights n, (if height i - height j = k then a.val i j else 0) = a.val i j
  rw [Finset.sum_eq_single_of_mem (height i - height j) ?_ (fun k _ hk => if_neg hk.symm), if_pos rfl]
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

private theorem slice_eigen (D a : L K n)
    (hD : D.val = Matrix.diagonal (fun i => (height i : K))) (k : ℤ) :
    ⁅D, slice a k⁆ = (k : K) • slice a k := by
  apply Subtype.ext
  change D.val * (slice a k).val - (slice a k).val * D.val = (k : K) • (slice a k).val
  rw [hD]
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  change (height i : K) * sliceMatrix a.val k i j - sliceMatrix a.val k i j * (height j : K) =
    (k : K) * sliceMatrix a.val k i j
  by_cases hk : height i - height j = k
  · simp only [sliceMatrix, if_pos hk]
    rw [← hk]
    push_cast
    ring
  · simp [sliceMatrix, hk]

private theorem positive_of_eigen (D a : L K n)
    (hD : D.val = Matrix.diagonal (fun i => (height i : K))) {k : ℤ} (hk : 0 < k)
    (ha : ⁅D, a⁆ = (k : K) • a) : positive a := by
  have elem (i j : Fin n ⊕ Fin n) (hd : height i - height j ≤ 0) : a.val i j = 0 := by
    have hv : (D.val * a.val - a.val * D.val) i j = (k : K) * a.val i j :=
      congrArg (fun z : L K n => z.val i j) ha
    rw [hD, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hv
    have hh : (((height i - height j - k : ℤ) : K)) * a.val i j = 0 := by
      push_cast
      linear_combination hv
    exact (mul_eq_zero.mp hh).resolve_left (Int.cast_ne_zero.mpr (by omega))
  constructor
  · intro i j hij
    apply elem
    change ((n : ℤ) - i.val) - ((n : ℤ) - j.val) ≤ 0
    exact sub_nonpos.mpr (by
      have h : j.val ≤ i.val := hij
      omega)
  · intro i j
    apply elem
    have h₁ := height_neg i
    have h₂ := height_pos j
    omega

private theorem slice_of_negative (a : L K n) (ha : negative a) (k : ℤ) (hk : 0 ≤ k) :
    slice a k = 0 := by
  have haD (i j : Fin n) : a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) :=
    bottomRight a i j
  apply Subtype.ext
  ext (i | i) (j | j) <;> change sliceMatrix a.val k _ _ = (0 : K)
  · by_cases h : i ≤ j
    · simp [sliceMatrix, ha.1 i j h]
    · have h' : ¬height (.inl i) - height (.inl j) = k := by
        change ¬((n : ℤ) - i.val) - ((n : ℤ) - j.val) = k
        have hh : j.val < i.val := lt_of_not_ge h
        omega
      simp [sliceMatrix, h']
  · simp [sliceMatrix, ha.2]
  · have hh₁ := height_neg i
    have hh₂ := height_pos j
    have hh : ¬height (.inr i) - height (.inl j) = k := by omega
    simp [sliceMatrix, hh]
  · by_cases h : j ≤ i
    · simp [sliceMatrix, haD, ha.1 j i h]
    · have h' : ¬height (.inr i) - height (.inr j) = k := by
        change ¬((i.val : ℤ) - n) - ((j.val : ℤ) - n) = k
        have hh : i.val < j.val := lt_of_not_ge h
        omega
      simp [sliceMatrix, h']

end Grading

section WeightedWords

variable {K : Type} [Field K] {n : ℕ}

private abbrev Letter (D : L K n) :=
  {p : ℤ × L K n // ⁅D, p.2⁆ = (p.1 : K) • p.2}

private def deg {D : L K n} (w : List (Letter D)) : ℤ :=
  (w.map fun a => a.val.1).sum

private noncomputable def word {D : L K n} (w : List (Letter D)) : U K n :=
  (w.map fun a => ι a.val.2).prod

private theorem deg_append {D : L K n} (w v : List (Letter D)) :
    deg (w ++ v) = deg w + deg v := by simp [deg]

private theorem deg_cons {D : L K n} (a : Letter D) (w : List (Letter D)) :
    deg (a :: w) = a.val.1 + deg w := rfl

private theorem word_append {D : L K n} (w v : List (Letter D)) :
    word (w ++ v) = word w * word v := by simp [word]

private theorem word_cons {D : L K n} (a : Letter D) (w : List (Letter D)) :
    word (a :: w) = ι a.val.2 * word w := rfl

private def bracketLetter {D : L K n} (a b : Letter D) : Letter D :=
  ⟨(a.val.1 + b.val.1, ⁅a.val.2, b.val.2⁆), by
    rw [leibniz_lie, a.property, b.property, lie_smul, smul_lie, Int.cast_add, add_smul]⟩

private theorem word_swap {D : L K n} (w v : List (Letter D)) (a b : Letter D) :
    word (w ++ a :: b :: v) - word (w ++ b :: a :: v) =
      word (w ++ bracketLetter a b :: v) := by
  simp only [word_append, word_cons]
  change _ = word w * (ι ⁅a.val.2, b.val.2⁆ * word v)
  rw [env_bracket]
  noncomm_ring

private theorem positive_word {D : L K n} (J : Ideal (U K n))
    (hJ : ∀ a : Letter D, 0 < a.val.1 → ι a.val.2 ∈ J) (w : List (Letter D))
    (hw : 0 < deg w) : word w ∈ J := by
  have h_exists (w : List (Letter D)) (hw : 0 < deg w) : ∃ a ∈ w, 0 < a.val.1 := by
    induction w with
    | nil => simp [deg] at hw
    | cons a w ih =>
      by_cases ha : 0 < a.val.1
      · exact ⟨a, List.mem_cons_self, ha⟩
      · rw [deg_cons] at hw
        obtain ⟨b, hb, hpos⟩ := ih (by omega)
        exact ⟨b, List.mem_cons_of_mem _ hb, hpos⟩
  have hmain (len : ℕ) (w : List (Letter D)) (hlen : w.length = len) (hw : 0 < deg w) :
      word w ∈ J := by
    induction len using Nat.strong_induction_on generalizing w with
    | h len ih =>
      have move (a : Letter D) (ha : 0 < a.val.1) (v u : List (Letter D))
          (hlen : v.length + u.length + 1 = len)
          (hdeg : 0 < deg v + deg u + a.val.1) : word (v ++ a :: u) ∈ J := by
        induction u generalizing v with
        | nil =>
          rw [word_append, word_cons, show word ([] : List (Letter D)) = 1 from rfl, mul_one]
          exact J.mul_mem_left _ (hJ a ha)
        | cons b u iu =>
          have hshort : word (v ++ bracketLetter a b :: u) ∈ J := by
            refine ih (v ++ bracketLetter a b :: u).length ?_ _ rfl ?_
            · simp only [List.length_append, List.length_cons] at hlen ⊢
              omega
            · rw [deg_cons] at hdeg
              rw [deg_append, deg_cons]
              change 0 < deg v + (a.val.1 + b.val.1 + deg u)
              omega
          have hsame := iu (v ++ [b]) (by simp at hlen ⊢; omega) (by
            rw [deg_cons] at hdeg
            rw [deg_append, deg_cons]
            change 0 < deg v + (b.val.1 + 0) + deg u + a.val.1
            omega)
          have hstep : word (v ++ a :: b :: u) - word (v ++ b :: a :: u) ∈ J := by
            rw [word_swap]
            exact hshort
          simpa only [List.append_assoc, List.singleton_append, sub_add_cancel] using
            J.add_mem hstep hsame
      obtain ⟨a, ha, hapos⟩ := h_exists w hw
      obtain ⟨v, u, rfl⟩ := List.append_of_mem ha
      apply move a hapos v u
      · simp at hlen
        omega
      · rw [deg_append, deg_cons] at hw
        omega
  exact hmain w.length w rfl hw

private theorem words_span {D : L K n}
    (hgen : ∀ a : L K n, ι a ∈ Submodule.span K (Set.range (word (D := D)))) :
    Submodule.span K (Set.range (word (D := D))) = ⊤ := by
  let S := Submodule.span K (Set.range (word (D := D)))
  have hword (w : List (Letter D)) : word w ∈ S := Submodule.subset_span ⟨w, rfl⟩
  have hmul {a b : U K n} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := by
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
    · intro c x y _ _ hw
      rw [smul_mul_assoc]
      exact S.smul_mem c hw
    · intro c x y _ _ hw
      rw [mul_smul_comm]
      exact S.smul_mem c hw
  apply top_unique
  intro z hz
  clear hz
  change z ∈ S
  obtain ⟨a, rfl⟩ := Quotient.exists_rep z
  change UniversalEnvelopingAlgebra.mkAlgHom K (L K n) a ∈ S
  induction a using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes]
    simpa only [Algebra.smul_def, mul_one] using S.smul_mem c (show (1 : U K n) ∈ S from hword [])
  | ι x => exact hgen x
  | mul a b ha hb => rw [map_mul]; exact hmul ha hb
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb

private noncomputable def ad (D : L K n) : Module.End K (U K n) :=
  LinearMap.mulLeft K (ι D) - LinearMap.mulRight K (ι D)

private theorem ad_apply (D : L K n) (u : U K n) : ad D u = ι D * u - u * ι D := rfl

private theorem ad_mul (D : L K n) (u v : U K n) :
    ad D (u * v) = ad D u * v + u * ad D v := by
  simp only [ad_apply]
  noncomm_ring

private theorem ad_env (D a : L K n) : ad D (ι a) = ι ⁅D, a⁆ := (env_bracket D a).symm

private theorem ad_word {D : L K n} (w : List (Letter D)) :
    ad D (word w) = (deg w : K) • word w := by
  induction w with
  | nil =>
    simp [ad_apply, word, deg]
  | cons a w ih =>
    rw [word_cons, deg_cons, ad_mul, ad_env, a.property, env_smul, ih,
      smul_mul_assoc, mul_smul_comm, Int.cast_add, add_smul]

end WeightedWords

section DegreeZero

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
private theorem ad_preserves_verma (D : L K n)
    (hD : D.val = Matrix.diagonal (fun i => (height i : K)))
    (e : P K n →ₐ[K] U K n) (x : Fin n → K) (hCartan : ∀ i, ad D (e (X i)) = 0) :
    ∀ t ∈ verma e x, ad D t ∈ verma e x := by
  intro t ht
  let J := verma e x
  refine Submodule.span_induction (p := fun y _ => ad D y ∈ J) ?_ ?_ ?_ ?_ ht
  · rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · rw [ad_env]
      apply positive_in_verma
      constructor
      · intro u v huv
        change (D.val * a.val - a.val * D.val) (Sum.inl u) (Sum.inl v) = 0
        simp [hD, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ha.1 u v huv]
      · intro u v
        change (D.val * a.val - a.val * D.val) (Sum.inr u) (Sum.inl v) = 0
        simp [hD, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ha.2 u v]
    · rw [map_sub, hCartan, ad_apply, ← Algebra.commutes, sub_self, sub_zero]
      exact J.zero_mem
  · simpa only [map_zero] using J.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact J.add_mem ha hb
  · intro a b hb hab
    change ad D (a * b) ∈ J
    rw [ad_mul]
    exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_left _ hab)

private theorem quotient_remainder (D : L K n)
    (hD : D.val = Matrix.diagonal (fun i => (height i : K)))
    (e : P K n →ₐ[K] U K n) (x : Fin n → K) (hCartan : ∀ i, ad D (e (X i)) = 0)
    {t : U K n} (ht : t ∈ remainder K n) (he : ad D t = 0) : t ∈ verma e x := by
  let J := (verma e x).restrictScalars K
  let E : Module.End K (U K n ⧸ J) := J.mapQ J (ad D) (ad_preserves_verma D hD e x hCartan)
  have hE (u : U K n) : E (J.mkQ u) = J.mkQ (ad D u) := rfl
  let W := ⨆ (r : K) (_ : r ≠ 0), E.eigenspace r
  have notzeroEigen (t : U K n) (k : ℤ) (hk : k ≠ 0) (hker : ad D t = (k : K) • t) :
      J.mkQ t ∈ W := by
    apply Submodule.mem_iSup_of_mem (k : K)
    apply Submodule.mem_iSup_of_mem (Int.cast_ne_zero.mpr hk)
    rw [Module.End.mem_eigenspace_iff, hE, hker, map_smul]
  have hmodZero (t : U K n) (ht : t ∈ verma e x) : J.mkQ t ∈ W := by
    have hq : J.mkQ t = 0 := (Submodule.Quotient.mk_eq_zero J).mpr ht
    rw [hq]
    exact W.zero_mem
  have hwords : Submodule.span K (Set.range (word (D := D))) = ⊤ := by
    apply words_span
    intro a
    rw [← slice_sum a]
    change (UniversalEnvelopingAlgebra.ι K) (∑ k ∈ allHeights n, slice a k) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro k _
    let l : Letter D := ⟨(k, slice a k), slice_eigen D a hD k⟩
    refine Submodule.subset_span ⟨[l], ?_⟩
    simp [word, l, ι]
  have hwpos (w : List (Letter D)) (h : 0 < deg w) : word w ∈ verma e x := by
    refine positive_word (verma e x) (fun a ha => positive_in_verma e x _ ?_) w h
    exact positive_of_eigen D _ hD ha a.property
  have hneg (a : L K n) (ha : negative a) (u : U K n) : J.mkQ (ι a * u) ∈ W := by
    have hu : u ∈ Submodule.span K (Set.range (word (D := D))) := hwords.symm ▸ trivial
    refine Submodule.span_induction (p := fun u _ => J.mkQ (ι a * u) ∈ W) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨w, rfl⟩
      rw [← slice_sum a]
      change J.mkQ ((UniversalEnvelopingAlgebra.ι K) (∑ k ∈ allHeights n, slice a k) * word w) ∈ W
      rw [map_sum, Finset.sum_mul, map_sum]
      apply Submodule.sum_mem
      intro k _
      by_cases hkn : 0 ≤ k
      · simp [slice_of_negative a ha k hkn]
      · by_cases hkw : k + deg w = 0
        · exact hmodZero _ ((verma e x).mul_mem_left _ (hwpos w (by omega)))
        · apply notzeroEigen _ _ hkw
          rw [ad_mul, ad_env, slice_eigen D a hD, env_smul, ad_word, smul_mul_assoc,
            mul_smul_comm, Int.cast_add, add_smul]
    · simp
    · intro u v _ _ hu hv
      rw [mul_add, map_add]
      exact W.add_mem hu hv
    · intro k u _ hu
      rw [mul_smul_comm, map_smul]
      exact W.smul_mem k hu
  have hspan : remainder K n ≤ W.comap J.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ (⟨a, u, ha, rfl⟩ | ⟨a, u, ha, rfl⟩)
    · exact hneg a ha u
    · exact hmodZero _ ((verma e x).mul_mem_left u (positive_in_verma e x a ha))
  have htE : J.mkQ t ∈ E.eigenspace 0 := by
    rw [Module.End.mem_eigenspace_iff, hE, he, map_zero, zero_smul]
  have hdis : Disjoint (E.eigenspace 0) W :=
    (Module.End.eigenspaces_iSupIndep E).disjoint_biSup
      (y := {r : K | r ≠ 0}) (by simp)
  have hq : J.mkQ t = 0 := Submodule.disjoint_def.mp hdis _ htE (hspan ht)
  exact (Submodule.Quotient.mk_eq_zero J).mp hq

private theorem grade_mod_verma (e : P K n →ₐ[K] U K n) (he : shifted e)
    (t : U K n) (hcom : Commute (cartanGrade e) t) (ht : t ∈ remainder K n) (x : Fin n → K) :
    t ∈ verma e x := by
  choose h hh heq using he
  let ρ (i : Fin n) : K := (n : K) - i.val
  let D : L K n := ∑ i, ρ i • h i
  have hD : D.val = Matrix.diagonal (fun i => (height i : K)) := by
    let : LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := LieRing.ofAssociativeRing
    let f := (LieAlgebra.Symplectic.sp (Fin n) K).incl
    change f (∑ i, ρ i • h i) = _
    rw [map_sum]
    simp_rw [map_smul]
    change (∑ i, ρ i • (h i).val) = _
    simp_rw [hh]
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst j
        simp [Matrix.sum_apply, ρ, height, mul_ite]
      · simp [Matrix.sum_apply, hij]
    · simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply]
    · by_cases hij : i = j
      · subst j
        simp [Matrix.sum_apply, ρ, height, mul_ite]
      · simp [Matrix.sum_apply, hij]
  let b := ∑ i : Fin n, ρ i * ρ i
  have hsc (i : Fin n) : ρ i • algebraMap K (U K n) (ρ i) = algebraMap K (U K n) (ρ i * ρ i) := by
    rw [Algebra.smul_def, map_mul]
  have hDι : ι D = ∑ i : Fin n, ρ i • ι (h i) := by
    change (UniversalEnvelopingAlgebra.ι K) (∑ i : Fin n, ρ i • h i) = _
    simp only [map_sum, map_smul, ι]
  have hgD : cartanGrade e = ι D + algebraMap K (U K n) b := by
    change ∑ i : Fin n, ρ i • e (X i) = _
    simp only [heq, ← show ∀ i, ρ i = (n : K) - i.val from fun _ => rfl,
      smul_add, Finset.sum_add_distrib, hsc, hDι, b, map_sum]
  have ad_grade (u : U K n) : ad D u = cartanGrade e * u - u * cartanGrade e := by
    rw [ad_apply, hgD, mul_add, add_mul, Algebra.commutes b u]
    abel
  have hCartan (i : Fin n) : ad D (e (X i)) = 0 := by
    have hr : cartanGrade e = e (∑ j : Fin n, ρ j • X j) := by
      simp only [cartanGrade, map_sum, map_smul, ρ]
    rw [ad_grade, hr, ← map_mul, ← map_mul, mul_comm, sub_self]
  exact quotient_remainder D hD e x hCartan ht (by rw [ad_grade, hcom.eq, sub_self])

end DegreeZero

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H2]
  intro K _ _ _ n _ e he t hcom ht x
  exact OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H2.grade_mod_verma e he t hcom ht x
