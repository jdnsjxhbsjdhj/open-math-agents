import OMAReductions.R_mo_365710_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Split the symplectic quotient skew field along its upper contact root spaces.
The residual Weyl generators must commute with the explicit contact system.
-/

open OMA.S_mo_365710
open Matrix LieAlgebra

namespace OMA.R_mo_365710_R1_H4_R1_H3_R1
private abbrev Sp (K : Type) [Field K] (n : ℕ) := Symplectic.sp (Fin n) K

theorem memSp {K : Type} [Field K] {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} :
    M ∈ Sp K n ↔ Mᵀ * Matrix.J (Fin n) K = -(Matrix.J (Fin n) K * M) := by
  change M ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin n) K) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  simp [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

theorem blockMem {K : Type} [Field K] {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) K} :
    fromBlocks A B C D ∈ Sp K n ↔ Bᵀ = B ∧ Cᵀ = C ∧ D = -Aᵀ := by
  rw [memSp]
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg,
    mul_zero, zero_mul, zero_add, add_zero, mul_neg, neg_mul, one_mul, mul_one, neg_neg,
    fromBlocks_inj, neg_inj]
  constructor
  · rintro ⟨hC, hA, hD, hB⟩
    exact ⟨hB, hC, hA.symm⟩
  · rintro ⟨hB, hC, rfl⟩
    simp [hB, hC]

private def rootMat {K : Type} [Field K] {n : ℕ} (i : Fin n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks 0 (Matrix.single i i 1) 0 0

private def gradeMat (K : Type) [Field K] (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks ((2 : K)⁻¹ • (1 : Matrix (Fin n) (Fin n) K)) 0 0
    (-((2 : K)⁻¹ • (1 : Matrix (Fin n) (Fin n) K)))

theorem rootMem {K : Type} [Field K] {n : ℕ} (i : Fin n) : rootMat (K := K) i ∈ Sp K n := by
  simp [rootMat, blockMem, Matrix.transpose_single]

theorem gradeMem (K : Type) [Field K] (n : ℕ) : gradeMat K n ∈ Sp K n := by
  simp [gradeMat, blockMem]

theorem half_add_half (K : Type) [Field K] [CharZero K] : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
  field_simp
  ring

theorem gradeBlocks {K : Type} [Field K] [CharZero K] {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) K) :
    gradeMat K n * fromBlocks A B C D - fromBlocks A B C D * gradeMat K n =
      fromBlocks 0 B (-C) 0 := by
  rw [sub_eq_add_neg]
  simp only [gradeMat, fromBlocks_multiply, mul_zero, zero_mul,
    zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, mul_neg,
    neg_mul, fromBlocks_neg, neg_neg, fromBlocks_add, add_neg_cancel,
    ← neg_add_rev, neg_add_cancel, ← add_smul, half_add_half, one_smul]

private def root {K : Type} [Field K] {n : ℕ} (i : Fin n) : Sp K n :=
  ⟨rootMat i, rootMem i⟩

private def grading (K : Type) [Field K] (n : ℕ) : Sp K n :=
  ⟨gradeMat K n, gradeMem K n⟩

theorem gradeRoot {K : Type} [Field K] [CharZero K] {n : ℕ} (i : Fin n) :
    ⁅grading K n, root (K := K) i⁆ = root i := by
  apply Subtype.ext
  change gradeMat K n * rootMat i - rootMat i * gradeMat K n = rootMat i
  simpa [rootMat] using gradeBlocks (0 : Matrix (Fin n) (Fin n) K) (Matrix.single i i 1) 0 0

theorem rootNonzero {K : Type} [Field K] {n : ℕ} (i : Fin n) : root (K := K) i ≠ 0 := by
  intro he
  have hh := congrArg (fun a : Sp K n => a.val (Sum.inl i) (Sum.inr i)) he
  simp [root, rootMat, Matrix.single] at hh

private abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (Sp K n)

private def image {K D : Type} [Field K] [Ring D] [Algebra K D] {n : ℕ}
    (f : U K n →ₐ[K] D) (a : Sp K n) : D :=
  f (UniversalEnvelopingAlgebra.ι K a)

private def bracket {D : Type} [Ring D] (a b : D) := a * b - b * a

theorem bracket_image {K D : Type} [Field K] [Ring D] [Algebra K D] {n : ℕ}
    (f : U K n →ₐ[K] D) (a b : Sp K n) :
    bracket (image f a) (image f b) = image f ⁅a, b⁆ := by
  let _ : LieRing (U K n) := LieRing.ofAssociativeRing
  have h := (UniversalEnvelopingAlgebra.ι K).map_lie a b
  change UniversalEnvelopingAlgebra.ι K ⁅a, b⁆ =
    UniversalEnvelopingAlgebra.ι K a * UniversalEnvelopingAlgebra.ι K b -
    UniversalEnvelopingAlgebra.ι K b * UniversalEnvelopingAlgebra.ι K a at h
  simpa only [bracket, image, map_sub, map_mul] using (congrArg f h).symm

theorem image_nonzero {K D : Type} [Field K] [Ring D] [Algebra K D] {n : ℕ}
    (f : U K n →ₐ[K] D) (hf : Function.Injective f) {a : Sp K n} (ha : a ≠ 0) :
    image f a ≠ 0 := by
  intro hfa
  apply ha
  apply Subtype.ext
  let _ : LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := LieRing.ofAssociativeRing
  let inc := (LieAlgebra.Symplectic.sp (Fin n) K).incl
  let hlift := UniversalEnvelopingAlgebra.lift K inc
  have he : UniversalEnvelopingAlgebra.ι K a = 0 := hf (by simpa only [image, map_zero] using hfa)
  have he' := congrArg hlift he
  change a.val = 0
  simpa only [hlift, inc, UniversalEnvelopingAlgebra.lift_ι_apply, map_zero, LieSubalgebra.coe_incl] using he'

theorem pair_of_bracket {D : Type} [DivisionRing D] {x h : D} (hx : x ≠ 0)
    (hh : bracket h x = x) : (x⁻¹ * h) * x = x * (x⁻¹ * h) + 1 := by
  have he : h * x = x * h + x := sub_eq_iff_eq_add'.mp hh
  rw [mul_assoc, he, mul_add, inv_mul_cancel_left₀ hx, inv_mul_cancel₀ hx,
    mul_inv_cancel_left₀ hx]

private def posCoordinate {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {n : ℕ}
    (f : U K n →ₐ[K] D) (i : Fin n) : D :=
  image f (root i)

private def diffCoordinate {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {n : ℕ}
    (f : U K n →ₐ[K] D) (i : Fin n) : D :=
  (posCoordinate f i)⁻¹ * image f (grading K n)

private def WeylSystem {D : Type} [Ring D] {m : ℕ} (p q : Fin m → D) : Prop :=
  (∀ i j, p i * p j = p j * p i) ∧ (∀ i j, q i * q j = q j * q i) ∧
    ∀ i j, q i * p j = p j * q i + if i = j then 1 else 0

private def PairCentralizer {D : Type} [Ring D] (x d : D) : Subring D :=
  Subring.centralizer ({x, d} : Set D)

theorem joint_commute {D : Type} [Ring D] {x d z : D} (hz : z ∈ PairCentralizer x d) :
    Commute x z ∧ Commute d z := by
  have h := Subring.mem_centralizer_iff.mp hz
  exact ⟨h x (by simp), h d (by simp)⟩

theorem prependWeylRelations {D : Type} [Ring D] {m : ℕ} {x d : D} {p q : Fin m → D}
    (hdx : d * x = x * d + 1) (hpq : WeylSystem p q)
    (hp : ∀ i, p i ∈ PairCentralizer x d) (hq : ∀ i, q i ∈ PairCentralizer x d) :
    WeylSystem (Fin.cases x p) (Fin.cases d q) := by
  obtain ⟨hpp, hqq, hqp⟩ := hpq
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simpa using (joint_commute (hp j)).1.eq
    · simpa using (joint_commute (hp i)).1.symm.eq
    · simpa using hpp i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simpa using (joint_commute (hq j)).2.eq
    · simpa using (joint_commute (hq i)).2.symm.eq
    · simpa using hqq i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hdx
    · simpa [Ne.symm (Fin.succ_ne_zero j)] using (joint_commute (hp j)).2.eq
    · simpa using (joint_commute (hq i)).1.symm.eq
    · simpa using hqp i j

theorem prependWeylPair {D : Type} [DivisionRing D] {N : ℕ} (hN : 0 < N)
    {x d : D} (hdx : d * x = x * d + 1)
    (hgenerate : ∀ S : Subring D, PairCentralizer x d ≤ S → x ∈ S → d ∈ S →
      (∀ z ∈ S, z⁻¹ ∈ S) → S = ⊤)
    (hcentral : ∃ p q : Fin (N - 1) → D, WeylSystem p q ∧
      (∀ i, p i ∈ PairCentralizer x d) ∧ (∀ i, q i ∈ PairCentralizer x d) ∧
      ∀ S : Subring D, Subring.center D ≤ S → (∀ i, p i ∈ S) → (∀ i, q i ∈ S) →
        (∀ z ∈ S, z⁻¹ ∈ S) → PairCentralizer x d ≤ S) :
    ∃ p q : Fin N → D, WeylSystem p q ∧
      ∀ S : Subring D, Subring.center D ≤ S → (∀ i, p i ∈ S) → (∀ i, q i ∈ S) →
        (∀ z ∈ S, z⁻¹ ∈ S) → S = ⊤ := by
  have h : N - 1 + 1 = N := by omega
  generalize N - 1 = m at h hcentral
  subst N
  obtain ⟨p, q, hpq, hp, hq, hgen⟩ := hcentral
  refine ⟨Fin.cases x p, Fin.cases d q, prependWeylRelations hdx hpq hp hq, ?_⟩
  intro S hS hx hd hi
  apply hgenerate S (hgen S hS (fun i => ?_) (fun i => ?_) hi) (hx 0) (hd 0) hi
  · exact hx i.succ
  · exact hd i.succ

private def upperRoot {K : Type} [Field K] {m : ℕ} (i : Fin m) : Sp K (m + 1) :=
  ⟨fromBlocks 0 (Matrix.single 0 i.succ 1 + Matrix.single i.succ 0 1) 0 0, by
    simp [blockMem, Matrix.transpose_single, add_comm]⟩

private def shiftRoot {K : Type} [Field K] {m : ℕ} (i : Fin m) : Sp K (m + 1) :=
  ⟨fromBlocks (Matrix.single 0 i.succ (2 : K)⁻¹) 0 0
    (-Matrix.single i.succ 0 (2 : K)⁻¹), by
      simp [blockMem, Matrix.transpose_single]⟩

private def contactPosition {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1) →ₐ[K] D) (i : Fin m) : D :=
  (posCoordinate f 0)⁻¹ * image f (upperRoot (K := K) i)

private def contactDerivative {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1) →ₐ[K] D) (i : Fin m) : D :=
  image f (shiftRoot (K := K) i)

theorem joint_mem {D : Type} [Ring D] {x d z : D} (hx : Commute x z) (hd : Commute d z) :
    z ∈ PairCentralizer x d := by
  apply Subring.mem_centralizer_iff.mpr
  intro a ha
  change a ∈ ({x, d} : Set D) at ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · exact hx.eq
  · exact hd.eq

theorem bracket_mul {D : Type} [Ring D] (a b c : D) :
    bracket a (b * c) = bracket a b * c + b * bracket a c := by
  unfold bracket
  noncomm_ring

theorem bracket_zero {D : Type} [Ring D] {a b : D} :
    bracket a b = 0 ↔ Commute a b := sub_eq_zero

private def SystemCentralizer {D : Type} [Ring D] {m : ℕ} (p q : Fin m → D) : Subring D :=
  Subring.centralizer (Set.range p ∪ Set.range q)

theorem systemCentralizer_commute {D : Type} [Ring D] {m : ℕ} {p q : Fin m → D} {z : D}
    (h : z ∈ SystemCentralizer p q) (i : Fin m) : Commute (p i) z ∧ Commute (q i) z := by
  have hz := Subring.mem_centralizer_iff.mp h
  exact ⟨hz _ (Or.inl ⟨i, rfl⟩), hz _ (Or.inr ⟨i, rfl⟩)⟩

theorem castAdd_ne_natAdd {m l : ℕ} (i : Fin m) (j : Fin l) :
    Fin.castAdd l i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

theorem appendWeyl {D : Type} [Ring D] {m l : ℕ} {p q : Fin m → D} {u v : Fin l → D}
    (hpq : WeylSystem p q) (huv : WeylSystem u v)
    (hu : ∀ j, u j ∈ SystemCentralizer p q) (hv : ∀ j, v j ∈ SystemCentralizer p q) :
    WeylSystem (Fin.append p u) (Fin.append q v) := by
  obtain ⟨hpp, hqq, hqp⟩ := hpq
  obtain ⟨huu, hvv, hvu⟩ := huv
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
    · simpa using hpp i j
    · simpa using (systemCentralizer_commute (hu j) i).1.eq
    · simpa using (systemCentralizer_commute (hu i) j).1.symm.eq
    · simpa using huu i j
  · intro i j
    refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
    · simpa using hqq i j
    · simpa using (systemCentralizer_commute (hv j) i).2.eq
    · simpa using (systemCentralizer_commute (hv i) j).2.symm.eq
    · simpa using hvv i j
  · intro i j
    refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
    · simpa using hqp i j
    · simpa [castAdd_ne_natAdd i j] using (systemCentralizer_commute (hu j) i).2.eq
    · simpa [Ne.symm (castAdd_ne_natAdd j i)] using (systemCentralizer_commute (hv i) j).1.symm.eq
    · simpa using hvu i j

/-- The upper contact root spaces give a rank `m + 1` Weyl system in the quotient skew field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m : ℕ)
    (D : Type) [DivisionRing D] [Algebra K D]
    (f : U K (m + 1) →ₐ[K] D), Function.Injective f →
    let x := posCoordinate f 0
    let d := diffCoordinate f 0
    let p := contactPosition f
    let q := contactDerivative f
    d * x = x * d + 1 ∧ WeylSystem p q ∧ (∀ i, p i ∈ PairCentralizer x d) ∧ ∀ i, q i ∈ PairCentralizer x d

/-- The commuting complement gives the residual Weyl system of rank `(m + 1) * m`.
Together with the known contact pairs it must generate the centralizer of the first pair. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (m : ℕ), 3 ≤ m + 1 →
    ∀ (D : Type) [DivisionRing D] [Algebra K D]
      (f : U K (m + 1) →ₐ[K] D), IsFractionEmbedding f.toRingHom →
      let C := PairCentralizer (posCoordinate f 0) (diffCoordinate f 0)
      let p := contactPosition f
      let q := contactDerivative f
      let A := C ⊓ SystemCentralizer p q
      ∃ u v : Fin ((m + 1) * m) → D, WeylSystem u v ∧ (∀ i, u i ∈ A) ∧ (∀ i, v i ∈ A) ∧
        ∀ S : Subring D, Subring.center D ≤ S → (∀ i, p i ∈ S) → (∀ i, q i ∈ S) →
          (∀ i, u i ∈ S) → (∀ i, v i ∈ S) → (∀ z ∈ S, z⁻¹ ∈ S) → C ≤ S

/-- The first pair and its joint centralizer generate the original skew field. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (i : Fin n)
    (D : Type) [DivisionRing D] [Algebra K D]
    (f : U K n →ₐ[K] D), IsFractionEmbedding f.toRingHom →
    ∀ S : Subring D, PairCentralizer (posCoordinate f i) (diffCoordinate f i) ≤ S →
      posCoordinate f i ∈ S → diffCoordinate f i ∈ S → (∀ z ∈ S, z⁻¹ ∈ S) → S = ⊤

theorem main : H1 → H2 → H3 → OMA.R_mo_365710_R1_H4_R1.H3 := by
  intro h1 h2 h3 K _ _ _ n hn D _ _ f hf
  cases n with
  | zero => omega
  | succ m =>
    let x := posCoordinate f 0
    let d := diffCoordinate f 0
    let p := contactPosition f
    let q := contactDerivative f
    let C := PairCentralizer x d
    obtain ⟨hdx, hpq, hp, hq⟩ := h1 K m D f hf.1
    obtain ⟨u, v, huv, hu, hv, hgen⟩ := h2 K m hn D f hf
    have hc : ∃ a b : Fin (m + (m + 1) * m) → D,
        WeylSystem a b ∧ (∀ i, a i ∈ C) ∧ (∀ i, b i ∈ C) ∧
          ∀ S : Subring D, Subring.center D ≤ S → (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
            (∀ z ∈ S, z⁻¹ ∈ S) → C ≤ S := by
      refine ⟨Fin.append p u, Fin.append q v,
        appendWeyl hpq huv (fun j => (hu j).2) (fun j => (hv j).2), ?_, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa [p] using hp j
        · simpa using (hu j).1
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa [q] using hq j
        · simpa using (hv j).1
      · intro S hZ ha hb hinv
        exact hgen S hZ (fun i => by simpa [p] using ha (Fin.castAdd _ i))
          (fun i => by simpa [q] using hb (Fin.castAdd _ i))
          (fun i => by simpa using ha (Fin.natAdd _ i))
          (fun i => by simpa using hb (Fin.natAdd _ i)) hinv
    have hs : m + (m + 1) * m = (m + 1) * (m + 1) - 1 := by
      rw [Nat.mul_succ (m + 1) m]
      omega
    rw [hs] at hc
    have hpositive : 0 < (m + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
    obtain ⟨a, b, ⟨ha, hb, hab⟩, hg⟩ := prependWeylPair hpositive hdx (h3 K (m + 1) 0 D f hf) hc
    exact ⟨a, b, ha, hb, hab, hg⟩

end OMA.R_mo_365710_R1_H4_R1_H3_R1
