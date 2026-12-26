import OMAReductions.R_mo_365710_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MvPolynomial
open scoped Matrix

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4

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



section LongRoot

variable {K : Type} [Field K] {n : ℕ}

noncomputable def longRoot (j : Fin n) : L K n :=
  ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0, by
    apply (symplectic_blocks _ _ _ _).2
    simp [Matrix.transpose_single]⟩

noncomputable def shortRoot (i j : Fin n) : L K n :=
  ⟨Matrix.fromBlocks (Matrix.single j i 1) 0 0 (-Matrix.single i j 1), by
    apply (symplectic_blocks _ _ _ _).2
    simp [Matrix.transpose_single]⟩


private theorem longRoot_eq (j : Fin n) :
    (longRoot (K := K) j).val = Matrix.single (.inr j) (.inl j) 1 := by
  ext (a | a) (b | b) <;> simp [longRoot, Matrix.single]

private theorem long_bracket_apply (j : Fin n) (a : L K n) (s t : Fin n ⊕ Fin n) :
    (⁅a, longRoot (K := K) j⁆ : L K n).val s t =
      (if t = .inl j then a.val s (.inr j) else 0) -
        (if s = .inr j then a.val (.inl j) t else 0) := by
  change (a.val * (longRoot (K := K) j).val - (longRoot (K := K) j).val * a.val) s t = _
  rw [longRoot_eq, Matrix.sub_apply]
  by_cases hs : s = .inr j <;> by_cases ht : t = .inl j <;>
    simp [hs, ht, Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne]

private theorem bottomRight (a : L K n) (i j : Fin n) :
    a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) := by
  have ha := a.property
  nth_rw 1 [← Matrix.fromBlocks_toBlocks a.val] at ha
  have h := ((symplectic_blocks _ _ _ _).mp ha).2.2
  exact congrFun (congrFun h i) j

private theorem diagonal_single (d : Fin n ⊕ Fin n → K) (u v : Fin n ⊕ Fin n) :
    Matrix.diagonal d * Matrix.single u v 1 - Matrix.single u v 1 * Matrix.diagonal d =
      (d u - d v) • Matrix.single u v 1 := by
  ext a b
  by_cases hu : u = a <;> by_cases hv : v = b <;>
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single, hu, hv]

private theorem cartan_long (i j : Fin n) (h : L K n)
    (hh : h.val = Matrix.diagonal
      (Sum.elim (fun s => if i = s then 1 else 0) (fun s => if i = s then -1 else 0))) :
    ⁅h, longRoot (K := K) j⁆ = (if i = j then (-2 : K) else 0) • longRoot (K := K) j := by
  apply Subtype.ext
  change h.val * (longRoot (K := K) j).val - (longRoot (K := K) j).val * h.val =
    _ • (longRoot (K := K) j).val
  rw [longRoot_eq, hh, diagonal_single]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> norm_num

private theorem long_deviation (j : Fin n) (hj : ∀ i : Fin n, i ≤ j)
    (h : L K n)
    (hh : h.val = Matrix.diagonal
      (Sum.elim (fun s => if j = s then 1 else 0) (fun s => if j = s then -1 else 0)))
    (a : L K n) (ha : positive a) :
    let c := a.val (.inl j) (.inr j)
    let t := ⁅a, longRoot (K := K) j⁆ - c • h
    positive t ∧ ⁅t, longRoot (K := K) j⁆ = 0 := by
  let c := a.val (.inl j) (.inr j)
  let t := ⁅a, longRoot (K := K) j⁆ - c • h
  have hrow (b : Fin n) : a.val (.inl j) (.inl b) = 0 := ha.1 j b (hj b)
  have hcol (b : Fin n) : a.val (.inr b) (.inr j) = 0 := by
    rw [bottomRight, hrow, neg_zero]
  have ht (s b : Fin n ⊕ Fin n) :
      t.val s b = ((if b = .inl j then a.val s (.inr j) else 0) -
        (if s = .inr j then a.val (.inl j) b else 0)) - c * h.val s b := by
    change (⁅a, longRoot (K := K) j⁆ : L K n).val s b - c * h.val s b = _
    rw [long_bracket_apply]
  have hp : positive t := by
    constructor
    · intro i k hk
      rw [ht, hh]
      have hkj : k = j → i = j := fun e => le_antisymm (hj i) (e ▸ hk)
      by_cases he : k = j
      · have hi := hkj he
        subst k
        subst i
        simp [c]
      · simp [he, Matrix.diagonal_apply]
        aesop
    · intro i k
      rw [ht, hh]
      simp [hcol, hrow]
  have htr (i k : Fin n) : t.val (.inl i) (.inr k) = 0 := by
    rw [ht, hh]
    simp
  refine ⟨hp, ?_⟩
  change ⁅t, longRoot (K := K) j⁆ = 0
  apply Subtype.ext
  have htrow (k : Fin n) := hp.1 j k (hj k)
  have htcol (i : Fin n) : t.val (.inr i) (.inr j) = 0 := by
    rw [bottomRight, htrow, neg_zero]
  ext (i | i) (k | k) <;> rw [long_bracket_apply] <;> change _ = (0 : K) <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, htr, htrow, htcol, ite_self, sub_zero]


private theorem shortRoot_eq (i j : Fin n) :
    (shortRoot (K := K) i j).val =
      Matrix.single (.inl j) (.inl i) 1 - Matrix.single (.inr i) (.inr j) 1 := by
  ext (a | a) (b | b) <;> simp [shortRoot, Matrix.single]

private theorem single_comm (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (u v s t : Fin n ⊕ Fin n) :
    (M * Matrix.single u v (1 : K) - Matrix.single u v (1 : K) * M) s t =
      (if t = v then M s u else 0) - (if s = u then M v t else 0) := by
  rw [Matrix.sub_apply]
  by_cases hs : s = u <;> by_cases ht : t = v <;>
    simp [hs, ht, Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne]

private theorem short_apply (i j : Fin n) (a : L K n) (s b : Fin n ⊕ Fin n) :
    (⁅a, shortRoot (K := K) i j⁆ : L K n).val s b =
      ((if b = .inl i then a.val s (.inl j) else 0) -
        (if s = .inl j then a.val (.inl i) b else 0)) -
      ((if b = .inr j then a.val s (.inr i) else 0) -
        (if s = .inr i then a.val (.inr j) b else 0)) := by
  change (a.val * (shortRoot (K := K) i j).val - (shortRoot (K := K) i j).val * a.val) s b = _
  rw [shortRoot_eq, Matrix.mul_sub, Matrix.sub_mul]
  have he (X Y Z T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
      X - Y - (Z - T) = X - Z - (Y - T) := by abel
  rw [he, Matrix.sub_apply, single_comm, single_comm]

private theorem cartan_short (i j k : Fin n) (h : L K n)
    (hh : h.val = Matrix.diagonal
      (Sum.elim (fun s => if k = s then 1 else 0) (fun s => if k = s then -1 else 0))) :
    ⁅h, shortRoot (K := K) i j⁆ =
      (((if k = j then 1 else 0) - if k = i then 1 else 0 : K)) • shortRoot i j := by
  apply Subtype.ext
  change h.val * (shortRoot (K := K) i j).val - (shortRoot (K := K) i j).val * h.val =
    _ • (shortRoot (K := K) i j).val
  rw [shortRoot_eq, hh, Matrix.mul_sub, Matrix.sub_mul]
  have he (X Y Z T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
      X - Y - (Z - T) = X - Z - (Y - T) := by abel
  rw [he, diagonal_single, diagonal_single, smul_sub]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> norm_num

def shortStable (i j : Fin n) (a : L K n) : Prop :=
  positive a ∧ a.val (.inl i) (.inl j) = 0

private theorem short_deviation (i j : Fin n) (hij : i < j)
    (hne₁ : ∀ k : Fin n, k < j → k ≤ i) (hne₂ : ∀ k : Fin n, i < k → j ≤ k)
    (hi hj : L K n)
    (hhi : hi.val = Matrix.diagonal
      (Sum.elim (fun s => if i = s then 1 else 0) (fun s => if i = s then -1 else 0)))
    (hhj : hj.val = Matrix.diagonal
      (Sum.elim (fun s => if j = s then 1 else 0) (fun s => if j = s then -1 else 0)))
    (a : L K n) (ha : positive a) :
    shortStable i j (⁅a, shortRoot i j⁆ - a.val (.inl i) (.inl j) • (hi - hj)) := by
  let c := a.val (.inl i) (.inl j)
  let t := ⁅a, shortRoot i j⁆ - c • (hi - hj)
  have ht (s b : Fin n ⊕ Fin n) :
      t.val s b = (⁅a, shortRoot i j⁆ : L K n).val s b - c * (hi.val s b - hj.val s b) := rfl
  have hfirst (u v : Fin n) (hvu : v ≤ u) :
      (if v = i then a.val (.inl u) (.inl j) else 0) = if u = i ∧ v = i then c else 0 := by
    by_cases hv : v = i
    · subst v
      by_cases hu : u = i
      · subst u
        simp [c]
      · have hju := hne₂ u (lt_of_le_of_ne hvu (Ne.symm hu))
        simp [hu, ha.1 u j hju]
    · simp [hv]
  have hsecond (u v : Fin n) (hvu : v ≤ u) :
      (if u = j then a.val (.inl i) (.inl v) else 0) = if u = j ∧ v = j then c else 0 := by
    by_cases hu : u = j
    · subst u
      by_cases hv : v = j
      · subst v
        simp [c]
      · have hvi := hne₁ v (lt_of_le_of_ne hvu hv)
        simp [hv, ha.1 i v hvi]
    · simp [hu]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v hvu
    rw [ht, short_apply, hhi, hhj]
    simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sub_zero, hfirst _ _ hvu,
      hsecond _ _ hvu, Matrix.diagonal_apply, Sum.elim_inl]
    by_cases huv : u = v
    · subst v
      simp [eq_comm]
      split_ifs <;> ring
    · simp [huv, show ¬(u = i ∧ v = i) by aesop, show ¬(u = j ∧ v = j) by aesop]
  · intro u v
    rw [ht, short_apply, hhi, hhj]
    simp [ha.2]
  · rw [ht, short_apply, hhi, hhj]
    simp [hij.ne, hij.ne.symm]

end LongRoot

section Powers

variable {K R : Type} [Field K] [Ring R] [Algebra K R]

private theorem cartan_power (f h : R) (d : K) (hh : h * f = f * h + d • f) (r : ℕ) :
    h * f ^ r = f ^ r * h + ((r : K) * d) • f ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      h * f ^ (r + 1) = (h * f ^ r) * f := by rw [pow_succ, mul_assoc]
      _ = f ^ r * (h * f) + ((r : K) * d) • (f ^ r * f) := by
        rw [ih, add_mul, smul_mul_assoc, mul_assoc (f ^ r)]
      _ = f ^ (r + 1) * h + ((r + 1 : ℕ) * d : K) • f ^ (r + 1) := by
        rw [hh, mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ, Nat.cast_add, Nat.cast_one]
        module

private theorem cartan_power_mem (J : Ideal R) (f h : R) (d a : K)
    (hh : h * f = f * h + d • f) (ha : h - algebraMap K R a ∈ J) (r : ℕ) :
    (h - algebraMap K R (a + (r : K) * d)) * f ^ r ∈ J := by
  have he : (h - algebraMap K R (a + (r : K) * d)) * f ^ r =
      f ^ r * (h - algebraMap K R a) := by
    rw [sub_mul, cartan_power f h d hh, mul_sub, Algebra.commutes a (f ^ r) |>.symm]
    simp only [← Algebra.smul_def]
    module
  rw [he]
  exact J.mul_mem_left _ ha

private theorem raising_power_mod (J : Ideal R) (f h a t : R) (c weight : K)
    (hh : h * f = f * h + (-2 : K) • f)
    (ha : a * f = f * a + t + c • h)
    (haJ : a ∈ J) (htJ : ∀ k : ℕ, t * f ^ k ∈ J) (hJ : h - algebraMap K R weight ∈ J)
    (r : ℕ) :
    a * f ^ (r + 1) - (c * ((r : K) + 1) * (weight - (r : K))) • f ^ r ∈ J := by
  have hsmul (k : K) {v : R} (hv : v ∈ J) : k • v ∈ J := by
    rw [Algebra.smul_def]
    exact J.mul_mem_left _ hv
  induction r with
  | zero =>
    have hs := hsmul c hJ
    have ht := htJ 0
    simp only [pow_zero, mul_one] at ht
    have hmem := J.add_mem (J.add_mem (J.mul_mem_left f haJ) ht) hs
    simp only [pow_zero, pow_one, Nat.cast_zero, zero_add, sub_zero, mul_one]
    convert hmem using 1
    rw [ha, Algebra.algebraMap_eq_smul_one]
    module
  | succ r ih =>
    have hcartan : h * f ^ (r + 1) - (weight + (((r + 1 : ℕ) : K) * -2)) • f ^ (r + 1) ∈ J := by
      simpa only [sub_mul, Algebra.smul_def] using cartan_power_mem J f h (-2 : K) weight hh hJ (r + 1)
    have hmem := J.add_mem (J.add_mem (J.mul_mem_left f ih) (htJ (r + 1))) (hsmul c hcartan)
    convert hmem using 1
    rw [pow_succ' f (r + 1), ← mul_assoc a f _, ha, add_mul, add_mul, mul_assoc,
      smul_mul_assoc]
    simp only [mul_sub, mul_smul_comm, ← pow_succ' f, Nat.cast_add, Nat.cast_one]
    module

private theorem raising_power_mem (J : Ideal R) (f h a t : R) (c : K)
    (hh : h * f = f * h + (-2 : K) • f)
    (ha : a * f = f * a + t + c • h)
    (haJ : a ∈ J) (htJ : ∀ k : ℕ, t * f ^ k ∈ J) (r : ℕ)
    (hr : h - algebraMap K R (r : K) ∈ J) :
    a * f ^ (r + 1) ∈ J := by
  simpa only [sub_self, mul_zero, zero_smul, sub_zero] using
    raising_power_mod J f h a t c (r : K) hh ha haJ htJ hr r

end Powers


section Singular

variable {K : Type} [Field K] {n : ℕ}

private theorem env_bracket (a b : L K n) :
    ι ⁅a, b⁆ = ι a * ι b - ι b * ι a := by
  let : LieRing (U K n) := LieRing.ofAssociativeRing
  exact (UniversalEnvelopingAlgebra.ι K).map_lie a b

private theorem env_smul (c : K) (a : L K n) : ι (c • a) = c • ι a :=
  (UniversalEnvelopingAlgebra.ι K).map_smul c a

private theorem env_add (a b : L K n) : ι (a + b) = ι a + ι b :=
  (UniversalEnvelopingAlgebra.ι K).map_add a b

private theorem env_sub (a b : L K n) : ι (a - b) = ι a - ι b :=
  (UniversalEnvelopingAlgebra.ι K).map_sub a b

private theorem cartan_in_verma (e : P K n →ₐ[K] U K n) (x : Fin n → K)
    (h : Fin n → L K n)
    (he : ∀ i, e (X i) = ι (h i) + algebraMap K (U K n) ((n : K) - i.val)) (i : Fin n) :
    ι (h i) - algebraMap K (U K n) (x i - ((n : K) - i.val)) ∈ verma e x := by
  have ht : e (X i) - algebraMap K (U K n) (x i) ∈ verma e x :=
    Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  rw [map_sub]
  convert ht using 1
  rw [he]
  abel

private theorem positive_in_verma (e : P K n →ₐ[K] U K n) (x : Fin n → K) (a : L K n)
    (ha : positive a) : ι a ∈ verma e x :=
  Ideal.subset_span (Or.inl ⟨a, ha, rfl⟩)

private theorem root_singular (e : P K n →ₐ[K] U K n) (x y : Fin n → K)
    (m : ℕ) (F H : L K n) (h : Fin n → L K n) (d : Fin n → K)
    (he : ∀ i, e (X i) = ι (h i) + algebraMap K (U K n) ((n : K) - i.val))
    (hy : ∀ i, y i = x i + ((m + 1 : ℕ) : K) * d i)
    (hCartan : ∀ i, ⁅h i, F⁆ = d i • F) (hH : ⁅H, F⁆ = (-2 : K) • F)
    (hHm : ι H - algebraMap K (U K n) (m : K) ∈ verma e x)
    (good : L K n → Prop) (hgood : ∀ t, good t → positive t)
    (hstable : ∀ t, good t → good ⁅t, F⁆)
    (hdev : ∀ (a : L K n), positive a → ∃ (t : L K n) (c : K), good t ∧ ⁅a, F⁆ = t + c • H) :
    ∀ b ∈ verma e y, b * ι F ^ (m + 1) ∈ verma e x := by
  let J := verma e x
  let f := ι F
  have order (a : L K n) : ι a * f = f * ι a + ι ⁅a, F⁆ := by
    rw [env_bracket]
    change ι a * f = f * ι a + (ι a * f - f * ι a)
    abel
  have hzero : ∀ (r : ℕ) (t : L K n), good t → ι t * f ^ r ∈ J := by
    intro r
    induction r with
    | zero =>
      intro t ht
      simpa only [pow_zero, mul_one] using positive_in_verma e x t (hgood t ht)
    | succ r ih =>
      intro t ht
      rw [pow_succ', ← mul_assoc, order, add_mul, mul_assoc]
      exact J.add_mem (J.mul_mem_left f (ih t ht)) (ih _ (hstable t ht))
  have hHo : ι H * f = f * ι H + (-2 : K) • f := by rw [order, hH, env_smul]
  let T : Ideal (U K n) :=
    Submodule.comap (LinearMap.mulRight (U K n) (f ^ (m + 1))) J
  suffices hle : verma e y ≤ T from fun b hb => hle hb
  apply Ideal.span_le.mpr
  rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨t, c, ht, hat⟩ := hdev a ha
    have hao : ι a * f = f * ι a + ι t + c • ι H := by
      rw [order, hat, env_add, env_smul, add_assoc]
    exact raising_power_mem J f (ι H) (ι a) (ι t) c hHo hao
      (positive_in_verma e x a ha) (fun r => hzero r t ht) m hHm
  · have hio : ι (h i) * f = f * ι (h i) + d i • f := by rw [order, hCartan, env_smul]
    have heq : e (X i) - algebraMap K (U K n) (y i) =
        ι (h i) - algebraMap K (U K n)
          (x i - ((n : K) - i.val) + ((m + 1 : ℕ) : K) * d i) := by
      simp only [he, hy, map_add, map_sub]
      abel
    change (e (X i) - algebraMap K (U K n) (y i)) * f ^ (m + 1) ∈ J
    rw [heq]
    exact cartan_power_mem J f (ι (h i)) (d i) (x i - ((n : K) - i.val))
      hio (cartan_in_verma e x h he i) (m + 1)

end Singular

section Walls

variable {K : Type} [Field K] {n : ℕ}

private theorem long_singular (e : P K (n + 1) →ₐ[K] U K (n + 1))
    (he : shifted e) (x : Fin (n + 1) → K) (m : ℕ)
    (hx : x (Fin.last n) = ((m + 1 : ℕ) : K)) :
    ∀ b ∈ verma e (rootSign (Fin.last n) x), b * ι (longRoot (Fin.last n)) ^ (m + 1) ∈ verma e x := by
  choose h hh heq using he
  let j := Fin.last n
  let F := longRoot (K := K) j
  let d (k : Fin (n + 1)) : K := if k = j then -2 else 0
  let good (t : L K (n + 1)) : Prop := positive t ∧ ⁅t, F⁆ = 0
  have hxj : x j = ((m + 1 : ℕ) : K) := hx
  have hCartan (k : Fin (n + 1)) : ⁅h k, F⁆ = d k • F := cartan_long k j (h k) (hh k)
  have hH : ⁅h j, F⁆ = (-2 : K) • F := by simpa [d] using hCartan j
  have hHm : ι (h j) - algebraMap K (U K (n + 1)) (m : K) ∈ verma e x := by
    have hjvalue : x j - ((((n + 1 : ℕ) : K)) - j.val) = (m : K) := by
      rw [hxj]
      simp only [j, Fin.val_last, Nat.cast_succ]
      ring
    simpa only [hjvalue] using cartan_in_verma e x h heq j
  refine root_singular e x _ m F (h j) h d heq ?_ hCartan hH hHm good
    (fun _ ht => ht.1) ?_ ?_
  · intro k
    change rootSign j x k = _
    by_cases hk : k = j
    · subst k
      simp only [rootSign, d, if_pos rfl, if_true, hxj]
      ring
    · simp [rootSign, d, hk, Ne.symm hk]
  · intro t ht
    change positive ⁅t, F⁆ ∧ ⁅⁅t, F⁆, F⁆ = 0
    rw [ht.2]
    exact ⟨⟨by simp, by simp⟩, zero_lie F⟩
  · intro a ha
    let c := a.val (.inl j) (.inr j)
    refine ⟨⁅a, F⁆ - c • h j, c, ?_, sub_add_cancel _ _ |>.symm⟩
    exact long_deviation j (fun k => Fin.le_last k) (h j) (hh j) a ha

private theorem short_singular (e : P K (n + 1) →ₐ[K] U K (n + 1))
    (he : shifted e) (s : Fin n) (x : Fin (n + 1) → K) (m : ℕ)
    (hx : x s.castSucc = x s.succ + ((m + 1 : ℕ) : K)) :
    ∀ b ∈ verma e (rootSwap s x),
      b * ι (shortRoot s.castSucc s.succ) ^ (m + 1) ∈ verma e x := by
  choose h hh heq using he
  let i := s.castSucc
  let j := s.succ
  let F := shortRoot (K := K) i j
  let d (k : Fin (n + 1)) : K := (if k = j then 1 else 0) - if k = i then 1 else 0
  have hij : i < j := by change s.val < s.val + 1; omega
  have hnear₁ (k : Fin (n + 1)) (hk : k < j) : k ≤ i := by
    change k.val < s.val + 1 at hk
    change k.val ≤ s.val
    omega
  have hnear₂ (k : Fin (n + 1)) (hk : i < k) : j ≤ k := by
    change s.val < k.val at hk
    change s.val + 1 ≤ k.val
    omega
  have hxij : x i = x j + ((m + 1 : ℕ) : K) := hx
  have hCartan (k : Fin (n + 1)) : ⁅h k, F⁆ = d k • F := cartan_short i j k (h k) (hh k)
  have hH : ⁅h i - h j, F⁆ = (-2 : K) • F := by
    have hd : d i - d j = (-2 : K) := by
      simp [d, hij.ne, hij.ne.symm]
      ring
    rw [sub_lie, hCartan, hCartan, ← sub_smul, hd]
  have hHm : ι (h i - h j) - algebraMap K (U K (n + 1)) (m : K) ∈ verma e x := by
    have hiJ := cartan_in_verma e x h heq i
    have hjJ := cartan_in_verma e x h heq j
    have hweight : (x i - ((((n + 1 : ℕ) : K)) - i.val)) -
        (x j - ((((n + 1 : ℕ) : K)) - j.val)) = (m : K) := by
      rw [hxij]
      simp only [i, j, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
      ring
    rw [env_sub, ← hweight, map_sub]
    convert (verma e x).sub_mem hiJ hjJ using 1
    abel
  refine root_singular e x _ m F (h i - h j) h d heq ?_ hCartan hH hHm (shortStable i j)
    (fun _ ht => ht.1) ?_ ?_
  · intro k
    change x (Equiv.swap i j k) = _
    by_cases hk : k = i
    · subst k
      rw [Equiv.swap_apply_left, hxij]
      simp [d, hij.ne]
      ring
    · by_cases hkj : k = j
      · subst k
        simp [d, hij.ne.symm, hxij]
      · simp [Equiv.swap_apply_of_ne_of_ne hk hkj, d, hk, hkj]
  · intro t ht
    have hdev := short_deviation i j hij hnear₁ hnear₂ (h i) (h j) (hh i) (hh j) t ht.1
    simpa only [ht.2, zero_smul, sub_zero] using hdev
  · intro a ha
    let c := a.val (.inl i) (.inl j)
    refine ⟨⁅a, F⁆ - c • (h i - h j), c, ?_, sub_add_cancel _ _ |>.symm⟩
    exact short_deviation i j hij hnear₁ hnear₂ (h i) (h j) (hh i) (hh j) a ha

end Walls

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H4 := by
  dsimp only [OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H4]
  intro K _ _ _ n _ e he x m
  exact ⟨fun i => OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4.short_singular e he i x m,
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4.long_singular e he x m⟩
