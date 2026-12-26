import OMAStatements.S_mo_372270

open scoped TensorProduct
open CategoryTheory
open OMA.S_mo_372270

namespace MO372270Proof

/-! ## Part 1: Fast Bitmask Linear Algebra over `ZMod 2` -/

abbrev F2 := ZMod 2

def b2z (b : Bool) : F2 := if b then 1 else 0

lemma b2z_false : b2z false = 0 := rfl
lemma b2z_true : b2z true = 1 := rfl

lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

lemma b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

def xorRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, f => xor (f k) (xorRange k f)

def allNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allNat n f

lemma allNat_eq_true {n : ℕ} {f : ℕ → Bool} (h : allNat n f = true) :
    ∀ i : Fin n, f i.1 = true := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro i
    by_cases hi : i.1 = n
    · simpa [hi] using h.1
    · exact ih h.2 ⟨i.1, by omega⟩

lemma b2z_xorRange (k : ℕ) (f : ℕ → Bool) :
    b2z (xorRange k f) = ∑ i : Fin k, b2z (f i.1) := by
  induction k with
  | zero => simp [xorRange, b2z]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, xorRange, b2z_xor, ih, add_comm]
    rfl

def bmAt (M : List ℕ) (i j : ℕ) : Bool := (M.getD i 0).testBit j

def toMat (m n : ℕ) (M : List ℕ) : Matrix (Fin m) (Fin n) F2 :=
  fun i j => b2z (bmAt M i.1 j.1)

def bmMulZero (m k n : ℕ) (A B : List ℕ) : Bool :=
  allNat m fun i =>
    let rowA := A.getD i 0
    allNat n fun j =>
      !(xorRange k fun t => rowA.testBit t && (B.getD t 0).testBit j)

def bmMulOne (m k : ℕ) (A B : List ℕ) : Bool :=
  allNat m fun i =>
    let rowA := A.getD i 0
    allNat m fun j =>
      (xorRange k fun t => rowA.testBit t && (B.getD t 0).testBit j) == (i == j)

def bmHomotopy2 (m n p : ℕ) (A S T B : List ℕ) : Bool :=
  allNat m fun i =>
    let rowA := A.getD i 0
    let rowT := T.getD i 0
    allNat m fun j =>
      let v1 := xorRange n fun t => rowA.testBit t && (S.getD t 0).testBit j
      let v2 := xorRange p fun t => rowT.testBit t && (B.getD t 0).testBit j
      xor v1 v2 == (i == j)

def bmHomotopy3 (m n p q : ℕ) (A U V B W C : List ℕ) : Bool :=
  allNat m fun i =>
    let rowA := A.getD i 0
    let rowV := V.getD i 0
    let rowW := W.getD i 0
    allNat m fun j =>
      let v1 := xorRange n fun t => rowA.testBit t && (U.getD t 0).testBit j
      let v2 := xorRange p fun t => rowV.testBit t && (B.getD t 0).testBit j
      let v3 := xorRange q fun t => rowW.testBit t && (C.getD t 0).testBit j
      xor (xor v1 v2) v3 == (i == j)

lemma toMat_mul_eq_zero {m k n : ℕ} {A B : List ℕ} (h : bmMulZero m k n A B = true) :
    toMat m k A * toMat k n B = 0 := by
  ext i j
  have hij := allNat_eq_true (allNat_eq_true h i) j
  simp only [Bool.not_eq_true'] at hij
  change ∑ t : Fin k, b2z (bmAt A i.1 t.1) * b2z (bmAt B t.1 j.1) = 0
  have hsum : (∑ t : Fin k, b2z (bmAt A i.1 t.1) * b2z (bmAt B t.1 j.1)) =
      b2z (xorRange k fun t => (A.getD i.1 0).testBit t && (B.getD t 0).testBit j.1) := by
    rw [b2z_xorRange]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [b2z_and]; rfl
  rw [hsum, hij, b2z_false]

lemma toMat_mul_eq_one {m k : ℕ} {A B : List ℕ} (h : bmMulOne m k A B = true) :
    toMat m k A * toMat k m B = 1 := by
  ext i j
  have hij := allNat_eq_true (allNat_eq_true h i) j
  simp only [beq_iff_eq] at hij
  change ∑ t : Fin k, b2z (bmAt A i.1 t.1) * b2z (bmAt B t.1 j.1) = (1 : Matrix (Fin m) (Fin m) F2) i j
  have hsum : (∑ t : Fin k, b2z (bmAt A i.1 t.1) * b2z (bmAt B t.1 j.1)) =
      b2z (xorRange k fun t => (A.getD i.1 0).testBit t && (B.getD t 0).testBit j.1) := by
    rw [b2z_xorRange]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [b2z_and]; rfl
  rw [hsum, hij, Matrix.one_apply]
  by_cases heq : i = j
  · subst heq; simp [b2z]
  · have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h' => heq (Fin.ext h'))
    simp [heq, hne, b2z]

lemma toMat_homotopy2 {m n p : ℕ} {A S T B : List ℕ}
    (h : bmHomotopy2 m n p A S T B = true) :
    toMat m n A * toMat n m S + toMat m p T * toMat p m B = 1 := by
  ext i j
  have hij := allNat_eq_true (allNat_eq_true h i) j
  simp only [beq_iff_eq] at hij
  change (∑ t : Fin n, b2z (bmAt A i.1 t.1) * b2z (bmAt S t.1 j.1)) +
      (∑ t : Fin p, b2z (bmAt T i.1 t.1) * b2z (bmAt B t.1 j.1)) =
      (1 : Matrix (Fin m) (Fin m) F2) i j
  have hs1 : (∑ t : Fin n, b2z (bmAt A i.1 t.1) * b2z (bmAt S t.1 j.1)) =
      b2z (xorRange n fun t => (A.getD i.1 0).testBit t && (S.getD t 0).testBit j.1) := by
    rw [b2z_xorRange]; refine Finset.sum_congr rfl fun t _ => ?_; rw [b2z_and]; rfl
  have hs2 : (∑ t : Fin p, b2z (bmAt T i.1 t.1) * b2z (bmAt B t.1 j.1)) =
      b2z (xorRange p fun t => (T.getD i.1 0).testBit t && (B.getD t 0).testBit j.1) := by
    rw [b2z_xorRange]; refine Finset.sum_congr rfl fun t _ => ?_; rw [b2z_and]; rfl
  rw [hs1, hs2, ← b2z_xor, hij, Matrix.one_apply]
  by_cases heq : i = j
  · subst heq; simp [b2z]
  · have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h' => heq (Fin.ext h'))
    simp [heq, hne, b2z]

lemma toMat_homotopy3 {m n p q : ℕ} {A U V B W C : List ℕ}
    (h : bmHomotopy3 m n p q A U V B W C = true) :
    toMat m n A * toMat n m U + toMat m p V * toMat p m B + toMat m q W * toMat q m C = 1 := by
  ext i j
  have hij := allNat_eq_true (allNat_eq_true h i) j
  simp only [beq_iff_eq] at hij
  change (∑ t : Fin n, b2z (bmAt A i.1 t.1) * b2z (bmAt U t.1 j.1)) +
      (∑ t : Fin p, b2z (bmAt V i.1 t.1) * b2z (bmAt B t.1 j.1)) +
      (∑ t : Fin q, b2z (bmAt W i.1 t.1) * b2z (bmAt C t.1 j.1)) =
      (1 : Matrix (Fin m) (Fin m) F2) i j
  have hs1 : (∑ t : Fin n, b2z (bmAt A i.1 t.1) * b2z (bmAt U t.1 j.1)) =
      b2z (xorRange n fun t => (A.getD i.1 0).testBit t && (U.getD t 0).testBit j.1) := by
    rw [b2z_xorRange]; refine Finset.sum_congr rfl fun t _ => ?_; rw [b2z_and]; rfl
  have hs2 : (∑ t : Fin p, b2z (bmAt V i.1 t.1) * b2z (bmAt B t.1 j.1)) =
      b2z (xorRange p fun t => (V.getD i.1 0).testBit t && (B.getD t 0).testBit j.1) := by
    rw [b2z_xorRange]; refine Finset.sum_congr rfl fun t _ => ?_; rw [b2z_and]; rfl
  have hs3 : (∑ t : Fin q, b2z (bmAt W i.1 t.1) * b2z (bmAt C t.1 j.1)) =
      b2z (xorRange q fun t => (W.getD i.1 0).testBit t && (C.getD t 0).testBit j.1) := by
    rw [b2z_xorRange]; refine Finset.sum_congr rfl fun t _ => ?_; rw [b2z_and]; rfl
  rw [hs1, hs2, hs3, ← b2z_xor, ← b2z_xor, hij, Matrix.one_apply]
  by_cases heq : i = j
  · subst heq; simp [b2z]
  · have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h' => heq (Fin.ext h'))
    simp [heq, hne, b2z]

lemma mulVec_inj_of_left_inv {m n : ℕ} {A : Matrix (Fin m) (Fin n) F2}
    {L : Matrix (Fin n) (Fin m) F2} (h : L * A = 1) :
    Function.Injective A.mulVec := by
  intro x y hxy
  have := congrArg L.mulVec hxy
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, Matrix.one_mulVec] at this

lemma mulVec_surj_of_right_inv {p m : ℕ} {B : Matrix (Fin p) (Fin m) F2}
    {R : Matrix (Fin m) (Fin p) F2} (h : B * R = 1) :
    Function.Surjective B.mulVec := by
  intro y
  refine ⟨R.mulVec y, ?_⟩
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma mulVec_exact_of_homotopy2 {m n p : ℕ} {A : Matrix (Fin m) (Fin n) F2}
    {B : Matrix (Fin p) (Fin m) F2} {S : Matrix (Fin n) (Fin m) F2}
    {T : Matrix (Fin m) (Fin p) F2} (h : A * S + T * B = 1)
    {x : Fin m → F2} (hx : B.mulVec x = 0) :
    ∃ y : Fin n → F2, A.mulVec y = x := by
  refine ⟨S.mulVec x, ?_⟩
  have h1 : (A * S + T * B).mulVec x = x := by rw [h, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero, add_zero] at h1
  exact h1

lemma mulVec_exact_of_homotopy3 {m n p q : ℕ} {A : Matrix (Fin m) (Fin n) F2}
    {B : Matrix (Fin p) (Fin m) F2} {C : Matrix (Fin q) (Fin m) F2}
    {U : Matrix (Fin n) (Fin m) F2} {V : Matrix (Fin m) (Fin p) F2}
    {W : Matrix (Fin m) (Fin q) F2} (h : A * U + V * B + W * C = 1)
    {x : Fin m → F2} (hxB : B.mulVec x = 0) (hxC : C.mulVec x = 0) :
    ∃ y : Fin n → F2, A.mulVec y = x := by
  refine ⟨U.mulVec x, ?_⟩
  have h1 : (A * U + V * B + W * C).mulVec x = x := by rw [h, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hxB, hxC, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero] at h1
  exact h1

/-! ## Part 2: The Counterexample Quiver `ourA4` and Algebra Isomorphism `B ≃ₐ[F2] B0` -/

/-- `A_4` quiver oriented `0 → 1 → 2 ← 3`. -/
def ourA4 : DynkinQuiver where
  diagram := .A 4 (by decide)
  orient := fun i => match i.1 with | 0 => true | 1 => true | _ => false

abbrev A_alg := PathAlgebra F2 ourA4
abbrev B_alg := Enveloping F2 ourA4

def vA4 (k : Fin 4) : DynkinQuiver.Vertex ourA4 := k

lemma vA4_inj {a b : Fin 4} (h : vA4 a = vA4 b) : a = b := h

lemma ourA4_edges_len : ourA4.diagram.edges.length = 3 := rfl

lemma ourA4_ep0 : ourA4.edgeEndpoints ⟨0, by decide⟩ = (vA4 0, vA4 1) := rfl
lemma ourA4_ep1 : ourA4.edgeEndpoints ⟨1, by decide⟩ = (vA4 1, vA4 2) := rfl
lemma ourA4_ep2 : ourA4.edgeEndpoints ⟨2, by decide⟩ = (vA4 3, vA4 2) := rfl

def arr0 : vA4 0 ⟶ vA4 1 := ⟨⟨0, by decide⟩, ourA4_ep0⟩
def arr1 : vA4 1 ⟶ vA4 2 := ⟨⟨1, by decide⟩, ourA4_ep1⟩
def arr2 : vA4 3 ⟶ vA4 2 := ⟨⟨2, by decide⟩, ourA4_ep2⟩

/-- The 8 directed paths of `ourA4`:
0: (0), 1: (1), 2: (2), 3: (3), 4: (0→1), 5: (1→2), 6: (3→2), 7: (0→1→2). -/
def pathOfFin : Fin 8 → PathBasis ourA4
  | ⟨0, _⟩ => ⟨vA4 0, vA4 0, .nil⟩
  | ⟨1, _⟩ => ⟨vA4 1, vA4 1, .nil⟩
  | ⟨2, _⟩ => ⟨vA4 2, vA4 2, .nil⟩
  | ⟨3, _⟩ => ⟨vA4 3, vA4 3, .nil⟩
  | ⟨4, _⟩ => ⟨vA4 0, vA4 1, .cons .nil arr0⟩
  | ⟨5, _⟩ => ⟨vA4 1, vA4 2, .cons .nil arr1⟩
  | ⟨6, _⟩ => ⟨vA4 3, vA4 2, .cons .nil arr2⟩
  | ⟨7, _⟩ => ⟨vA4 0, vA4 2, .cons (.cons .nil arr0) arr1⟩

def pathStart8 : Fin 8 → Fin 4
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 0

def pathEnd8 : Fin 8 → Fin 4
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 2

lemma pathOfFin_endpoints (i : Fin 8) :
    (pathOfFin i).1 = vA4 (pathStart8 i) ∧ (pathOfFin i).2.1 = vA4 (pathEnd8 i) := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

lemma pathOfFin_inj_aux : ∀ i j : Fin 8, pathStart8 i = pathStart8 j → pathEnd8 i = pathEnd8 j → i = j := by
  decide

lemma pathOfFin_injective : Function.Injective pathOfFin := by
  intro i j h
  have h1 : pathStart8 i = pathStart8 j := vA4_inj (by
    have := congrArg (fun x : PathBasis ourA4 => x.1) h
    rwa [(pathOfFin_endpoints i).1, (pathOfFin_endpoints j).1] at this)
  have h2 : pathEnd8 i = pathEnd8 j := vA4_inj (by
    have := congrArg (fun x : PathBasis ourA4 => x.2.1) h
    rwa [(pathOfFin_endpoints i).2, (pathOfFin_endpoints j).2] at this)
  exact pathOfFin_inj_aux i j h1 h2

lemma ourA4_hom_cases {u v : DynkinQuiver.Vertex ourA4} (e : u ⟶ v) :
    (u = vA4 0 ∧ v = vA4 1 ∧ e.1 = ⟨0, by decide⟩) ∨
    (u = vA4 1 ∧ v = vA4 2 ∧ e.1 = ⟨1, by decide⟩) ∨
    (u = vA4 3 ∧ v = vA4 2 ∧ e.1 = ⟨2, by decide⟩) := by
  rcases e with ⟨i, hi⟩
  have hi' : i.1 < 3 := by rw [← ourA4_edges_len]; exact i.2
  match hi_val : i.1, hi' with
  | 0, _ =>
    have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi_val
    subst hi0; rw [ourA4_ep0] at hi
    left; exact ⟨(Prod.mk.inj hi).1.symm, (Prod.mk.inj hi).2.symm, rfl⟩
  | 1, _ =>
    have hi1 : i = ⟨1, by decide⟩ := Fin.ext hi_val
    subst hi1; rw [ourA4_ep1] at hi
    right; left; exact ⟨(Prod.mk.inj hi).1.symm, (Prod.mk.inj hi).2.symm, rfl⟩
  | 2, _ =>
    have hi2 : i = ⟨2, by decide⟩ := Fin.ext hi_val
    subst hi2; rw [ourA4_ep2] at hi
    right; right; exact ⟨(Prod.mk.inj hi).1.symm, (Prod.mk.inj hi).2.symm, rfl⟩

lemma pathEnd8_eq_0 : ∀ j : Fin 8, pathEnd8 j = 0 → j = 0 := by decide
lemma pathEnd8_eq_1 : ∀ j : Fin 8, pathEnd8 j = 1 → j = 1 ∨ j = 4 := by decide
lemma pathEnd8_eq_3 : ∀ j : Fin 8, pathEnd8 j = 3 → j = 3 := by decide

lemma pathOfFin_surjective : Function.Surjective pathOfFin := by
  rintro ⟨u, v, p⟩
  induction p with
  | nil =>
    change ∃ i, pathOfFin i = ⟨u, u, .nil⟩
    have hu : u.1 < 4 := u.2
    match hu_val : u.1, hu with
    | 0, _ => exact ⟨0, by rcases u with ⟨_, _⟩; subst hu_val; rfl⟩
    | 1, _ => exact ⟨1, by rcases u with ⟨_, _⟩; subst hu_val; rfl⟩
    | 2, _ => exact ⟨2, by rcases u with ⟨_, _⟩; subst hu_val; rfl⟩
    | 3, _ => exact ⟨3, by rcases u with ⟨_, _⟩; subst hu_val; rfl⟩
  | @cons w z q e ih =>
    obtain ⟨j, hj⟩ := ih
    rcases ourA4_hom_cases e with ⟨hw, hz, he⟩ | ⟨hw, hz, he⟩ | ⟨hw, hz, he⟩
    · subst hw; subst hz
      have he_eq : e = arr0 := Subtype.ext he
      subst he_eq
      have hj_end : pathEnd8 j = 0 := vA4_inj (by
        have := congrArg (fun x : PathBasis ourA4 => x.2.1) hj
        rwa [(pathOfFin_endpoints j).2] at this)
      have hj0 := pathEnd8_eq_0 j hj_end; subst hj0
      have hq : (⟨u, vA4 0, q⟩ : PathBasis ourA4) = ⟨vA4 0, vA4 0, .nil⟩ := hj.symm
      cases hq; exact ⟨4, rfl⟩
    · subst hw; subst hz
      have he_eq : e = arr1 := Subtype.ext he
      subst he_eq
      have hj_end : pathEnd8 j = 1 := vA4_inj (by
        have := congrArg (fun x : PathBasis ourA4 => x.2.1) hj
        rwa [(pathOfFin_endpoints j).2] at this)
      rcases pathEnd8_eq_1 j hj_end with rfl | rfl
      · have hq : (⟨u, vA4 1, q⟩ : PathBasis ourA4) = ⟨vA4 1, vA4 1, .nil⟩ := hj.symm
        cases hq; exact ⟨5, rfl⟩
      · have hq : (⟨u, vA4 1, q⟩ : PathBasis ourA4) = ⟨vA4 0, vA4 1, .cons .nil arr0⟩ := hj.symm
        cases hq; exact ⟨7, rfl⟩
    · subst hw; subst hz
      have he_eq : e = arr2 := Subtype.ext he
      subst he_eq
      have hj_end : pathEnd8 j = 3 := vA4_inj (by
        have := congrArg (fun x : PathBasis ourA4 => x.2.1) hj
        rwa [(pathOfFin_endpoints j).2] at this)
      have hj3 := pathEnd8_eq_3 j hj_end; subst hj3
      have hq : (⟨u, vA4 3, q⟩ : PathBasis ourA4) = ⟨vA4 3, vA4 3, .nil⟩ := hj.symm
      cases hq; exact ⟨6, rfl⟩

noncomputable def pathEquiv : Fin 8 ≃ PathBasis ourA4 :=
  Equiv.ofBijective pathOfFin ⟨pathOfFin_injective, pathOfFin_surjective⟩

def mul8 (i j : Fin 8) : Option (Fin 8) :=
  match i.1, j.1 with
  | 0, 0 => some 0 | 0, 4 => some 4 | 0, 7 => some 7
  | 1, 1 => some 1 | 1, 5 => some 5
  | 2, 2 => some 2
  | 3, 3 => some 3 | 3, 6 => some 6
  | 4, 1 => some 4 | 4, 5 => some 7
  | 5, 2 => some 5
  | 6, 2 => some 6
  | 7, 2 => some 7
  | _, _ => none

lemma mulPath_pathOfFin (i j : Fin 8) :
    mulPath (pathOfFin i) (pathOfFin j) = (mul8 i j).map pathOfFin := by
  fin_cases i <;> fin_cases j <;> rfl

lemma mul8_assoc (a b c : Fin 8) :
    (mul8 a b).bind (fun ab => mul8 ab c) = (mul8 b c).bind (fun bc => mul8 a bc) := by
  revert a b c; decide

def pairTo64 (i j : Fin 8) : Fin 64 := ⟨i.1 * 8 + j.1, by omega⟩
def fst64 (a : Fin 64) : Fin 8 := ⟨a.1 / 8, by omega⟩
def snd64 (a : Fin 64) : Fin 8 := ⟨a.1 % 8, by omega⟩

lemma pairTo64_fst_snd (a : Fin 64) : pairTo64 (fst64 a) (snd64 a) = a := by
  ext; simp [pairTo64, fst64, snd64]; omega

lemma fst64_pair (i j : Fin 8) : fst64 (pairTo64 i j) = i := by
  ext; simp [pairTo64, fst64]; omega

lemma snd64_pair (i j : Fin 8) : snd64 (pairTo64 i j) = j := by
  ext; simp [pairTo64, snd64]

def mul64 (a b : Fin 64) : Option (Fin 64) :=
  match mul8 (fst64 b) (fst64 a), mul8 (snd64 a) (snd64 b) with
  | some ki, some jl => some (pairTo64 ki jl)
  | _, _ => none

lemma mul64_pair (i j k l : Fin 8) :
    mul64 (pairTo64 i j) (pairTo64 k l) =
      (mul8 k i).bind fun ki => (mul8 j l).map fun jl => pairTo64 ki jl := by
  simp only [mul64, fst64_pair, snd64_pair]
  cases mul8 k i <;> cases mul8 j l <;> rfl

lemma mul64_assoc (a b c : Fin 64) :
    (mul64 a b).bind (fun ab => mul64 ab c) = (mul64 b c).bind (fun bc => mul64 a bc) := by
  rw [← pairTo64_fst_snd a, ← pairTo64_fst_snd b, ← pairTo64_fst_snd c]
  generalize fst64 a = a1; generalize snd64 a = a2
  generalize fst64 b = b1; generalize snd64 b = b2
  generalize fst64 c = c1; generalize snd64 c = c2
  have ha1 := mul8_assoc c1 b1 a1
  have ha2 := mul8_assoc a2 b2 c2
  simp only [mul64_pair]
  cases hba1 : mul8 b1 a1 with
  | none =>
    simp only [hba1, Option.bind_none] at ha1 ⊢
    cases hcb1 : mul8 c1 b1 with
    | none => simp
    | some cb =>
      cases hbc2 : mul8 b2 c2 with
      | none => simp
      | some bc =>
        simp only [hcb1, Option.bind_some, Option.map_some] at ha1 ⊢
        rw [mul64_pair, ha1]; rfl
  | some ba =>
    cases hab2 : mul8 a2 b2 with
    | none =>
      simp only [hab2, Option.bind_none] at ha2 ⊢
      cases hcb1 : mul8 c1 b1 with
      | none => simp
      | some cb =>
        cases hbc2 : mul8 b2 c2 with
        | none => simp
        | some bc =>
          simp only [hbc2, Option.bind_some] at ha2
          simp only [Option.bind_some, Option.map_some, mul64_pair, ← ha2, Option.map_none]
          cases mul8 cb a1 <;> rfl
    | some ab =>
      simp only [hba1, hab2, Option.bind_some, Option.map_some, mul64_pair] at ha1 ha2 ⊢
      cases hcb1 : mul8 c1 b1 with
      | none =>
        simp only [hcb1, Option.bind_none] at ha1 ⊢
        rw [← ha1]; rfl
      | some cb =>
        cases hbc2 : mul8 b2 c2 with
        | none =>
          simp only [hbc2, Option.bind_none] at ha2 ⊢
          rw [ha2]; cases mul8 c1 ba <;> rfl
        | some bc =>
          simp only [hcb1, hbc2, Option.bind_some, Option.map_some, mul64_pair] at ha1 ha2 ⊢
          rw [ha1, ha2]

def srcB (b : Fin 64) : Fin 16 :=
  ⟨(pathStart8 (fst64 b)).1 * 4 + (pathEnd8 (snd64 b)).1, by
    have := (pathStart8 (fst64 b)).2; have := (pathEnd8 (snd64 b)).2; omega⟩

def tgtB (b : Fin 64) : Fin 16 :=
  ⟨(pathEnd8 (fst64 b)).1 * 4 + (pathStart8 (snd64 b)).1, by
    have := (pathEnd8 (fst64 b)).2; have := (pathStart8 (snd64 b)).2; omega⟩

def id64 (w : Fin 16) : Fin 64 :=
  ⟨(w.1 / 4) * 8 + (w.1 % 4), by omega⟩

lemma mul64_id64_right (b : Fin 64) (w : Fin 16) :
    mul64 b (id64 w) = if srcB b = w then some b else none := by
  rw [← pairTo64_fst_snd b]
  generalize fst64 b = i; generalize snd64 b = j
  have h : ∀ (i j : Fin 8) (u v : Fin 4),
      mul64 (pairTo64 i j) (id64 ⟨u.1 * 4 + v.1, by omega⟩) =
      if srcB (pairTo64 i j) = ⟨u.1 * 4 + v.1, by omega⟩ then some (pairTo64 i j) else none := by
    decide
  have hw : w = ⟨(w.1 / 4) * 4 + (w.1 % 4), by omega⟩ := by ext; simp; omega
  have := h i j ⟨w.1 / 4, by omega⟩ ⟨w.1 % 4, by omega⟩
  simpa [← hw] using this

lemma mul64_id64_left (w : Fin 16) (b : Fin 64) :
    mul64 (id64 w) b = if tgtB b = w then some b else none := by
  rw [← pairTo64_fst_snd b]
  generalize fst64 b = i; generalize snd64 b = j
  have h : ∀ (i j : Fin 8) (u v : Fin 4),
      mul64 (id64 ⟨u.1 * 4 + v.1, by omega⟩) (pairTo64 i j) =
      if tgtB (pairTo64 i j) = ⟨u.1 * 4 + v.1, by omega⟩ then some (pairTo64 i j) else none := by
    decide
  have hw : w = ⟨(w.1 / 4) * 4 + (w.1 % 4), by omega⟩ := by ext; simp; omega
  have := h i j ⟨w.1 / 4, by omega⟩ ⟨w.1 % 4, by omega⟩
  simpa [← hw] using this

lemma mul64_src_tgt {b1 b2 b : Fin 64} (h : mul64 b1 b2 = some b) :
    srcB b1 = tgtB b2 ∧ srcB b = srcB b2 ∧ tgtB b = tgtB b1 := by
  have key : ∀ i1 j1 i2 j2 : Fin 8,
      ∀ b, mul64 (pairTo64 i1 j1) (pairTo64 i2 j2) = some b →
      srcB (pairTo64 i1 j1) = tgtB (pairTo64 i2 j2) ∧
      srcB b = srcB (pairTo64 i2 j2) ∧ tgtB b = tgtB (pairTo64 i1 j1) := by
    intro i1 j1 i2 j2 b hb
    rw [mul64_pair] at hb
    cases h1 : mul8 i2 i1 with
    | none => simp [h1] at hb
    | some ki =>
      cases h2 : mul8 j1 j2 with
      | none => simp [h1, h2] at hb
      | some jl =>
        simp [h1, h2] at hb
        subst hb
        have hc : ∀ a b c : Fin 8, mul8 a b = some c →
            pathEnd8 a = pathStart8 b ∧ pathStart8 c = pathStart8 a ∧ pathEnd8 c = pathEnd8 b := by
          decide
        obtain ⟨e1, s1, t1⟩ := hc i2 i1 ki h1
        obtain ⟨e2, s2, t2⟩ := hc j1 j2 jl h2
        refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
        · simp [srcB, tgtB, fst64_pair, snd64_pair, e1, e2]
        · simp [srcB, fst64_pair, snd64_pair, s1, t2]
        · simp [tgtB, fst64_pair, snd64_pair, t1, s2]
  rw [← pairTo64_fst_snd b1, ← pairTo64_fst_snd b2] at h ⊢
  exact key _ _ _ _ b h

lemma mul64_eq_none_of_ne {b1 b2 : Fin 64} (h : srcB b1 ≠ tgtB b2) : mul64 b1 b2 = none := by
  cases hm : mul64 b1 b2 with
  | none => rfl
  | some b => exact (h (mul64_src_tgt hm).1).elim

lemma mul64_exists_of_eq {b1 b2 : Fin 64} (h : srcB b1 = tgtB b2) : ∃ b, mul64 b1 b2 = some b := by
  rw [← pairTo64_fst_snd b1, ← pairTo64_fst_snd b2] at h ⊢
  generalize fst64 b1 = i1 at h ⊢; generalize snd64 b1 = j1 at h ⊢
  generalize fst64 b2 = i2 at h ⊢; generalize snd64 b2 = j2 at h ⊢
  have key : ∀ i1 j1 i2 j2 : Fin 8,
      srcB (pairTo64 i1 j1) = tgtB (pairTo64 i2 j2) →
      (mul64 (pairTo64 i1 j1) (pairTo64 i2 j2)).isSome = true := by decide
  exact Option.isSome_iff_exists.mp (key i1 j1 i2 j2 h)

/-- Concrete 64-dimensional enveloping algebra `B0 = Fin 64 → F2`. -/
structure B0 where
  val : Fin 64 → F2

namespace B0

instance : Zero B0 := ⟨⟨0⟩⟩
instance : Add B0 := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg B0 := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub B0 := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul F2 B0 := ⟨fun c x => ⟨c • x.val⟩⟩

lemma ext {x y : B0} (h : ∀ i, x.val i = y.val i) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; exact congrArg B0.mk (funext h)

instance : AddCommGroup B0 where
  add_assoc a b c := ext fun i => add_assoc (a.val i) (b.val i) (c.val i)
  zero_add a := ext fun i => zero_add (a.val i)
  add_zero a := ext fun i => add_zero (a.val i)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := ext fun i => sub_eq_add_neg (a.val i) (b.val i)
  neg_add_cancel a := ext fun i => neg_add_cancel (a.val i)
  add_comm a b := ext fun i => add_comm (a.val i) (b.val i)

instance : Module F2 B0 where
  one_smul a := ext fun i => one_smul F2 (a.val i)
  mul_smul r s a := ext fun i => mul_smul r s (a.val i)
  smul_zero r := ext fun _ => smul_zero r
  smul_add r a b := ext fun i => smul_add r (a.val i) (b.val i)
  add_smul r s a := ext fun i => add_smul r s (a.val i)
  zero_smul a := ext fun i => zero_smul F2 (a.val i)

def single (a : Fin 64) (c : F2) : B0 := ⟨Pi.single (M := fun _ => F2) a c⟩

lemma sum_val {ι : Type} (s : Finset ι) (f : ι → B0) (k : Fin 64) :
    (∑ x ∈ s, f x).val k = ∑ x ∈ s, (f x).val k := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih

instance : Mul B0 where
  mul x y := ⟨fun k => ∑ a : Fin 64, ∑ b : Fin 64, if mul64 a b = some k then x.val a * y.val b else 0⟩

instance : One B0 where
  one := ⟨fun k => if k.1 / 8 < 4 ∧ k.1 % 8 < 4 then 1 else 0⟩

lemma one_eq_sum : (1 : B0) = ∑ w : Fin 16, single (id64 w) 1 := by
  apply ext; intro k
  rw [sum_val]
  change (if k.1 / 8 < 4 ∧ k.1 % 8 < 4 then (1 : F2) else 0) =
    ∑ w : Fin 16, Pi.single (M := fun _ => F2) (id64 w) (1 : F2) k
  by_cases hk : k.1 / 8 < 4 ∧ k.1 % 8 < 4
  · rw [if_pos hk]
    let w0 : Fin 16 := ⟨(k.1 / 8) * 4 + (k.1 % 8), by omega⟩
    have hw0 : id64 w0 = k := by ext; simp [id64, w0]; omega
    rw [Finset.sum_eq_single w0]
    · simp [hw0]
    · intro w _ hne
      have hneq : id64 w ≠ k := by
        intro h; apply hne; ext
        have := congrArg Fin.val h; simp [id64, w0] at this ⊢; omega
      exact Pi.single_eq_of_ne (Ne.symm hneq) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hk]
    symm; apply Finset.sum_eq_zero; intro w _
    have hneq : id64 w ≠ k := by
      intro h; apply hk
      have := congrArg Fin.val h; simp [id64] at this; omega
    exact Pi.single_eq_of_ne (Ne.symm hneq) _

lemma single_mul_single (a b : Fin 64) (c₁ c₂ : F2) :
    single a c₁ * single b c₂ = match mul64 a b with | some k => single k (c₁ * c₂) | none => 0 := by
  apply ext; intro k
  change (∑ a' : Fin 64, ∑ b' : Fin 64,
      if mul64 a' b' = some k then
        Pi.single (M := fun _ => F2) a c₁ a' * Pi.single (M := fun _ => F2) b c₂ b'
      else 0) = _
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      cases h : mul64 a b with
      | none => simp; rfl
      | some m =>
        by_cases hmk : m = k
        · subst hmk; simp [single]
        · have hne : some m ≠ some k := fun h' => hmk (Option.some.inj h')
          rw [if_neg hne]
          exact (Pi.single_eq_of_ne (M := fun _ => F2) (Ne.symm hmk) _).symm
    · intro b' _ hb'; rw [Pi.single_eq_of_ne hb', mul_zero, ite_self]
    · intro hb; exact (hb (Finset.mem_univ _)).elim
  · intro a' _ ha'
    apply Finset.sum_eq_zero; intro b' _; rw [Pi.single_eq_of_ne ha', zero_mul, ite_self]
  · intro ha; exact (ha (Finset.mem_univ _)).elim

lemma eq_sum_single (x : B0) : x = ∑ a : Fin 64, single a (x.val a) := by
  apply ext; intro k
  rw [sum_val, Finset.sum_eq_single k]
  · simp [single]
  · intro a _ ha; exact Pi.single_eq_of_ne (Ne.symm ha) _
  · intro hk; exact (hk (Finset.mem_univ _)).elim

lemma smul_single (c : F2) (a : Fin 64) (d : F2) : c • single a d = single a (c * d) := by
  apply ext; intro k
  change c * Pi.single (M := fun _ => F2) a d k = Pi.single (M := fun _ => F2) a (c * d) k
  by_cases h : k = a
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

instance : Ring B0 := by
  have ld : ∀ x y z : B0, x * (y + z) = x * y + x * z := by
    intro x y z; apply ext; intro k
    change (∑ a : Fin 64, ∑ b : Fin 64, if mul64 a b = some k then x.val a * (y.val b + z.val b) else 0) = _
    simp only [mul_add, ite_add_zero, Finset.sum_add_distrib]; rfl
  have rd : ∀ x y z : B0, (x + y) * z = x * z + y * z := by
    intro x y z; apply ext; intro k
    change (∑ a : Fin 64, ∑ b : Fin 64, if mul64 a b = some k then (x.val a + y.val a) * z.val b else 0) = _
    simp only [add_mul, ite_add_zero, Finset.sum_add_distrib]; rfl
  have zm : ∀ x : B0, 0 * x = 0 := by
    intro x; apply ext; intro k
    change (∑ a : Fin 64, ∑ b : Fin 64, if mul64 a b = some k then (0 : F2) * x.val b else 0) = 0
    simp
  have mz : ∀ x : B0, x * 0 = 0 := by
    intro x; apply ext; intro k
    change (∑ a : Fin 64, ∑ b : Fin 64, if mul64 a b = some k then x.val a * (0 : F2) else 0) = 0
    simp
  have sum_mul : ∀ {ι : Type} (s : Finset ι) (f : ι → B0) (y : B0),
      (∑ i ∈ s, f i) * y = ∑ i ∈ s, f i * y := by
    intro ι s f y; induction s using Finset.cons_induction with
    | empty => simp [zm]
    | cons a s ha ih => rw [Finset.sum_cons, rd, ih, Finset.sum_cons]
  have mul_sum : ∀ {ι : Type} (s : Finset ι) (x : B0) (f : ι → B0),
      x * (∑ i ∈ s, f i) = ∑ i ∈ s, x * f i := by
    intro ι s x f; induction s using Finset.cons_induction with
    | empty => simp [mz]
    | cons a s ha ih => rw [Finset.sum_cons, ld, ih, Finset.sum_cons]
  have ma : ∀ x y z : B0, x * y * z = x * (y * z) := by
    intro x y z
    rw [eq_sum_single x, eq_sum_single y, eq_sum_single z]
    simp only [sum_mul, mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [single_mul_single, single_mul_single]
    have ha := mul64_assoc a b c
    cases hab : mul64 a b <;> cases hbc : mul64 b c
    · simp [zm, mz]
    · simp only [hab, hbc, Option.bind_none, Option.bind_some] at ha
      simp [zm, single_mul_single, ha.symm]
    · simp only [hab, hbc, Option.bind_none, Option.bind_some] at ha
      simp [mz, single_mul_single, ha]
    · simp only [hab, hbc, Option.bind_some] at ha
      simp [single_mul_single, ha, mul_assoc]
  have om : ∀ x : B0, 1 * x = x := by
    intro x
    conv_lhs => rw [one_eq_sum, eq_sum_single x]
    conv_rhs => rw [eq_sum_single x]
    rw [mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_mul, Finset.sum_eq_single (tgtB b)]
    · rw [single_mul_single, mul64_id64_left]; simp
    · intro w _ hw; rw [single_mul_single, mul64_id64_left]; simp [Ne.symm hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have mo : ∀ x : B0, x * 1 = x := by
    intro x
    conv_lhs => rw [one_eq_sum, eq_sum_single x]
    conv_rhs => rw [eq_sum_single x]
    rw [sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_sum, Finset.sum_eq_single (srcB a)]
    · rw [single_mul_single, mul64_id64_right]; simp
    · intro w _ hw; rw [single_mul_single, mul64_id64_right]; simp [Ne.symm hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact
    { mul_assoc := ma, one_mul := om, mul_one := mo,
      left_distrib := ld, right_distrib := rd, zero_mul := zm, mul_zero := mz }

instance : Algebra F2 B0 :=
  Algebra.ofModule
    (fun c x y => by
      apply ext; intro k
      change (∑ a : Fin 64, ∑ b : Fin 64, if mul64 a b = some k then (c * x.val a) * y.val b else 0) =
        c * (∑ a : Fin 64, ∑ b : Fin 64, if mul64 a b = some k then x.val a * y.val b else 0)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring)
    (fun c x y => by
      apply ext; intro k
      change (∑ a : Fin 64, ∑ b : Fin 64, if mul64 a b = some k then x.val a * (c * y.val b) else 0) =
        c * (∑ a : Fin 64, ∑ b : Fin 64, if mul64 a b = some k then x.val a * y.val b else 0)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring)

end B0

/-- Helper: concrete evaluation of `A_alg` multiplication on the 8 basis paths. -/
lemma aAlg_mul_eval (f g : A_alg) (m : Fin 8) :
    (f * g).toFinsupp (pathOfFin m) =
    ∑ i : Fin 8, ∑ j : Fin 8,
      if mul8 i j = some m then f.toFinsupp (pathOfFin i) * g.toFinsupp (pathOfFin j) else 0 := by
  let _ : Fintype (PathBasis ourA4) := Fintype.ofEquiv (Fin 8) pathEquiv
  change (f.toFinsupp.sum fun x c₁ => g.toFinsupp.sum fun y c₂ =>
    PathAlgebra.mulAux x y c₁ c₂) (pathOfFin m) = _
  rw [Finsupp.sum_fintype _ _ (fun x => by
    apply Finset.sum_eq_zero; intro y _; dsimp [PathAlgebra.mulAux]; split <;> simp)]
  rw [Finsupp.finsetSum_apply, ← Equiv.sum_comp pathEquiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun y => by dsimp [PathAlgebra.mulAux]; split <;> simp)]
  rw [Finsupp.finsetSum_apply, ← Equiv.sum_comp pathEquiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  change PathAlgebra.mulAux (pathOfFin i) (pathOfFin j) _ _ (pathOfFin m) = _
  unfold PathAlgebra.mulAux
  rw [mulPath_pathOfFin]
  cases hm : mul8 i j with
  | none => simp
  | some r =>
    simp only [Option.map_some]
    by_cases hrm : r = m
    · subst hrm; simp; rfl
    · have hne : pathOfFin r ≠ pathOfFin m := fun h => hrm (pathOfFin_injective h)
      have hne' : some r ≠ some m := fun h' => hrm (Option.some.inj h')
      rw [if_neg hne', Finsupp.single_eq_of_ne hne.symm]

lemma aAlg_one_eval (i : Fin 8) :
    (1 : A_alg).toFinsupp (pathOfFin i) = if i.1 < 4 then 1 else 0 := by
  change (∑ v : Fin 4,
    Finsupp.single (⟨vA4 v, vA4 v, Quiver.Path.nil⟩ : PathBasis ourA4) (1 : F2)) (pathOfFin i) = _
  rw [Finsupp.finsetSum_apply]
  have h1 : ∀ v : Fin 4,
      (⟨vA4 v, vA4 v, Quiver.Path.nil⟩ : PathBasis ourA4) = pathOfFin ⟨v.1, by omega⟩ := by
    intro v; fin_cases v <;> rfl
  simp only [h1]
  by_cases hi : i.1 < 4
  · rw [if_pos hi, Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp
    · intro v _ hv
      have hne : pathOfFin ⟨v.1, by omega⟩ ≠ pathOfFin i := fun h =>
        hv (Fin.ext (by simpa using congrArg Fin.val (pathOfFin_injective h)))
      exact Finsupp.single_eq_of_ne hne.symm
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hi]
    apply Finset.sum_eq_zero; intro v _
    have hne : pathOfFin ⟨v.1, by omega⟩ ≠ pathOfFin i := fun h => by
      have := congrArg Fin.val (pathOfFin_injective h); simp at this; omega
    exact Finsupp.single_eq_of_ne hne.symm

lemma aAlg_eq_sum_single (a : A_alg) :
    a = ∑ i : Fin 8, a.toFinsupp (pathOfFin i) • PathAlgebra.single (pathOfFin i) 1 := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → A_alg) (p : PathBasis ourA4),
      (∑ i ∈ s, g i).toFinsupp p = ∑ i ∈ s, (g i).toFinsupp p := by
    intro ι s g p; induction s using Finset.cons_induction with
    | empty => rfl
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
  have hf : a.toFinsupp =
      (∑ i : Fin 8, a.toFinsupp (pathOfFin i) • PathAlgebra.single (pathOfFin i) (1 : F2)).toFinsupp := by
    ext p
    rw [hsum]
    obtain ⟨k, rfl⟩ := pathOfFin_surjective p
    rw [Finset.sum_eq_single k]
    · change a.toFinsupp (pathOfFin k) =
        a.toFinsupp (pathOfFin k) * Finsupp.single (pathOfFin k) (1 : F2) (pathOfFin k)
      simp
    · intro i _ hi
      change a.toFinsupp (pathOfFin i) * Finsupp.single (pathOfFin i) (1 : F2) (pathOfFin k) = 0
      have hne : pathOfFin i ≠ pathOfFin k := fun h => hi (pathOfFin_injective h)
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  rcases a with ⟨fa⟩
  cases h2 : ∑ i : Fin 8, ({ toFinsupp := fa } : A_alg).toFinsupp (pathOfFin i) • PathAlgebra.single (pathOfFin i) (1 : F2)
  rw [h2] at hf
  exact congrArg PathAlgebra.mk hf

/-- Embedding `A_algᵐᵒᵖ →ₐ[F2] B0` sending `p_iᵒᵖ ↦ ∑_{v < 4} (p_iᵒᵖ ⊗ e_v)`. -/
def leftElem (i : Fin 8) : B0 :=
  ∑ v : Fin 4, B0.single (pairTo64 i ⟨v.1, by omega⟩) 1

/-- Embedding `A_alg →ₐ[F2] B0` sending `p_j ↦ ∑_{u < 4} (e_uᵒᵖ ⊗ p_j)`. -/
def rightElem (j : Fin 8) : B0 :=
  ∑ u : Fin 4, B0.single (pairTo64 ⟨u.1, by omega⟩ j) 1

lemma leftElem_mul (i j : Fin 8) :
    leftElem i * leftElem j = match mul8 j i with | some ji => leftElem ji | none => 0 := by
  apply B0.ext; intro k
  unfold leftElem
  simp only [Finset.sum_mul, Finset.mul_sum, B0.single_mul_single, B0.sum_val]
  have hmul4 : ∀ (u v : Fin 4), mul8 ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ =
      if u = v then some ⟨u.1, by omega⟩ else none := by decide
  cases hji : mul8 j i with
  | none =>
    apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
    rw [mul64_pair, hji]; rfl
  | some r =>
    simp only [B0.sum_val]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [mul64_pair, hji, hmul4]; simp
    · intro v _ hv; rw [mul64_pair, hji, hmul4, if_neg hv]; rfl
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma rightElem_mul (i j : Fin 8) :
    rightElem i * rightElem j = match mul8 i j with | some ij => rightElem ij | none => 0 := by
  apply B0.ext; intro k
  unfold rightElem
  simp only [Finset.sum_mul, Finset.mul_sum, B0.single_mul_single, B0.sum_val]
  have hmul4 : ∀ (u v : Fin 4), mul8 ⟨v.1, by omega⟩ ⟨u.1, by omega⟩ =
      if u = v then some ⟨u.1, by omega⟩ else none := by decide
  cases hij : mul8 i j with
  | none =>
    apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
    rw [mul64_pair, hmul4]; split_ifs <;> simp [hij] <;> rfl
  | some r =>
    simp only [B0.sum_val]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [mul64_pair, hmul4, if_pos rfl, hij]; simp
    · intro v _ hv; rw [mul64_pair, hmul4, if_neg hv]; rfl
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma leftElem_mul_rightElem (i j : Fin 8) :
    leftElem i * rightElem j = B0.single (pairTo64 i j) 1 := by
  apply B0.ext; intro k
  unfold leftElem rightElem
  simp only [Finset.sum_mul, Finset.mul_sum, B0.single_mul_single, B0.sum_val]
  have hl : ∀ (u : Fin 4) (x : Fin 8), mul8 ⟨u.1, by omega⟩ x =
      if u = pathStart8 x then some x else none := by decide
  rw [Finset.sum_eq_single (pathStart8 i)]
  · rw [Finset.sum_eq_single (pathStart8 j)]
    · rw [mul64_pair, hl (pathStart8 i) i, hl (pathStart8 j) j]; simp
    · intro v _ hv; rw [mul64_pair, hl (pathStart8 i) i, hl v j, if_pos rfl, if_neg hv]; rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u _ hu
    apply Finset.sum_eq_zero; intro v _
    rw [mul64_pair, hl u i, if_neg hu]; rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma rightElem_mul_leftElem (i j : Fin 8) :
    rightElem j * leftElem i = B0.single (pairTo64 i j) 1 := by
  apply B0.ext; intro k
  unfold leftElem rightElem
  simp only [Finset.sum_mul, Finset.mul_sum, B0.single_mul_single, B0.sum_val]
  have hr : ∀ (x : Fin 8) (v : Fin 4), mul8 x ⟨v.1, by omega⟩ =
      if v = pathEnd8 x then some x else none := by decide
  rw [Finset.sum_eq_single (pathEnd8 j)]
  · rw [Finset.sum_eq_single (pathEnd8 i)]
    · rw [mul64_pair, hr i (pathEnd8 i), hr j (pathEnd8 j)]; simp
    · intro u _ hu; rw [mul64_pair, hr i u, if_neg hu]; rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro v _ hv
    apply Finset.sum_eq_zero; intro u _
    rw [mul64_pair, hr i u, hr j v, if_neg hv]; split_ifs <;> rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_leftElem_eq_one : ∑ u : Fin 4, leftElem ⟨u.1, by omega⟩ = (1 : B0) := by
  rw [B0.one_eq_sum]
  apply B0.ext; intro k
  unfold leftElem
  simp only [B0.sum_val]
  have h1 : ∀ u v : Fin 4, pairTo64 ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ = id64 ⟨u.1 * 4 + v.1, by omega⟩ := by
    decide
  rw [show (Finset.univ : Finset (Fin 16)) =
      Finset.univ.biUnion (fun u : Fin 4 => Finset.univ.image (fun v : Fin 4 => (⟨u.1 * 4 + v.1, by omega⟩ : Fin 16))) by
    ext w; simp; exact ⟨⟨w.1 / 4, by omega⟩, ⟨w.1 % 4, by omega⟩, by ext; simp; omega⟩]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun v _ => by rw [h1]
    · intro v1 _ v2 _ h; ext; have := congrArg Fin.val h; simp at this; omega
  · intro u1 _ u2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw1 hw2
    obtain ⟨v1, rfl⟩ := hw1; obtain ⟨v2, h2⟩ := hw2
    apply hne; ext; have := congrArg Fin.val h2; simp at this; omega

lemma sum_rightElem_eq_one : ∑ v : Fin 4, rightElem ⟨v.1, by omega⟩ = (1 : B0) := by
  rw [← sum_leftElem_eq_one]
  unfold leftElem rightElem
  rw [Finset.sum_comm]

noncomputable def toB0Left : A_algᵐᵒᵖ →ₐ[F2] B0 where
  toFun a := ∑ i : Fin 8, (MulOpposite.unop a).toFinsupp (pathOfFin i) • leftElem i
  map_one' := by
    simp only [MulOpposite.unop_one, aAlg_one_eval]
    rw [← sum_leftElem_eq_one]
    trans ∑ i : Fin 8, if i.1 < 4 then leftElem i else 0
    · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · rw [Fin.sum_univ_eight, Fin.sum_univ_four]; simp
  map_mul' a b := by
    simp only [MulOpposite.unop_mul, aAlg_mul_eval, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, leftElem_mul]
    have h1 : ∀ i : Fin 8,
        (∑ x : Fin 8, ∑ y : Fin 8, if mul8 x y = some i then
          (MulOpposite.unop b).toFinsupp (pathOfFin x) * (MulOpposite.unop a).toFinsupp (pathOfFin y) else 0) • leftElem i =
        ∑ x : Fin 8, ∑ y : Fin 8,
          if mul8 x y = some i then
            ((MulOpposite.unop b).toFinsupp (pathOfFin x) * (MulOpposite.unop a).toFinsupp (pathOfFin y)) • leftElem i
          else 0 := by
      intro i; rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    trans ∑ y : Fin 8, (MulOpposite.unop b).toFinsupp (pathOfFin x) •
      ((MulOpposite.unop a).toFinsupp (pathOfFin y) •
        match mul8 x y with | some ji => leftElem ji | none => 0)
    · refine Finset.sum_congr rfl fun y _ => ?_
      cases hxy : mul8 x y with
      | none => simp
      | some r =>
        rw [Finset.sum_eq_single r]
        · simp [smul_smul]
        · intro i _ hi; simp [Ne.symm hi]
        · intro hr; exact (hr (Finset.mem_univ _)).elim
    · rw [← Finset.smul_sum]
  map_zero' := by
    change ∑ x : Fin 8, (0 : PathBasis ourA4 →₀ F2) (pathOfFin x) • leftElem x = 0
    simp
  map_add' a b := by
    simp only [MulOpposite.unop_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((MulOpposite.unop a).toFinsupp (pathOfFin i) + (MulOpposite.unop b).toFinsupp (pathOfFin i)) • leftElem i = _
    rw [add_smul]
  commutes' c := by
    change (∑ i : Fin 8, (c • (1 : A_alg)).toFinsupp (pathOfFin i) • leftElem i) = c • (1 : B0)
    have hc : ∀ i : Fin 8, (c • (1 : A_alg)).toFinsupp (pathOfFin i) = c * (1 : A_alg).toFinsupp (pathOfFin i) :=
      fun _ => rfl
    simp only [hc, aAlg_one_eval, ← sum_leftElem_eq_one, Finset.smul_sum]
    trans ∑ i : Fin 8, if i.1 < 4 then c • leftElem i else 0
    · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · rw [Fin.sum_univ_eight, Fin.sum_univ_four]; simp

noncomputable def toB0Right : A_alg →ₐ[F2] B0 where
  toFun a := ∑ j : Fin 8, a.toFinsupp (pathOfFin j) • rightElem j
  map_one' := by
    simp only [aAlg_one_eval, ← sum_rightElem_eq_one]
    trans ∑ j : Fin 8, if j.1 < 4 then rightElem j else 0
    · refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    · rw [Fin.sum_univ_eight, Fin.sum_univ_four]; simp
  map_mul' a b := by
    simp only [aAlg_mul_eval, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, rightElem_mul]
    have h1 : ∀ k : Fin 8,
        (∑ i : Fin 8, ∑ j : Fin 8, if mul8 i j = some k then
          a.toFinsupp (pathOfFin i) * b.toFinsupp (pathOfFin j) else 0) • rightElem k =
        ∑ j : Fin 8, ∑ i : Fin 8,
          if mul8 i j = some k then (b.toFinsupp (pathOfFin j) * a.toFinsupp (pathOfFin i)) • rightElem k else 0 := by
      intro k; rw [Finset.sum_smul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [mul_comm]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    trans ∑ i : Fin 8, b.toFinsupp (pathOfFin j) •
      (a.toFinsupp (pathOfFin i) • match mul8 i j with | some ij => rightElem ij | none => 0)
    · refine Finset.sum_congr rfl fun i _ => ?_
      cases hij : mul8 i j with
      | none => simp
      | some r =>
        rw [Finset.sum_eq_single r]
        · simp [smul_smul]
        · intro k _ hk; simp [Ne.symm hk]
        · intro hr; exact (hr (Finset.mem_univ _)).elim
    · rw [← Finset.smul_sum]
  map_zero' := by
    change ∑ j : Fin 8, (0 : PathBasis ourA4 →₀ F2) (pathOfFin j) • rightElem j = 0
    simp
  map_add' a b := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (a.toFinsupp (pathOfFin j) + b.toFinsupp (pathOfFin j)) • rightElem j = _
    rw [add_smul]
  commutes' c := by
    change (∑ j : Fin 8, (c • (1 : A_alg)).toFinsupp (pathOfFin j) • rightElem j) = c • (1 : B0)
    have hc : ∀ j : Fin 8, (c • (1 : A_alg)).toFinsupp (pathOfFin j) = c * (1 : A_alg).toFinsupp (pathOfFin j) :=
      fun _ => rfl
    simp only [hc, aAlg_one_eval, ← sum_rightElem_eq_one, Finset.smul_sum]
    trans ∑ j : Fin 8, if j.1 < 4 then c • rightElem j else 0
    · refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    · rw [Fin.sum_univ_eight, Fin.sum_univ_four]; simp

noncomputable def toB0AlgHom : B_alg →ₐ[F2] B0 :=
  Algebra.TensorProduct.lift toB0Left toB0Right fun a b => by
    change (∑ i : Fin 8, (MulOpposite.unop a).toFinsupp (pathOfFin i) • leftElem i) *
      (∑ j : Fin 8, b.toFinsupp (pathOfFin j) • rightElem j) =
      (∑ j : Fin 8, b.toFinsupp (pathOfFin j) • rightElem j) *
      (∑ i : Fin 8, (MulOpposite.unop a).toFinsupp (pathOfFin i) • leftElem i)
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      leftElem_mul_rightElem, rightElem_mul_leftElem, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [smul_comm]

lemma toB0Left_single (i : Fin 8) :
    toB0Left (MulOpposite.op (PathAlgebra.single (pathOfFin i) 1)) = leftElem i := by
  change ∑ i' : Fin 8, Finsupp.single (pathOfFin i) (1 : F2) (pathOfFin i') • leftElem i' = leftElem i
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    have hne : pathOfFin i ≠ pathOfFin i' := fun h => hi' (pathOfFin_injective h.symm)
    rw [Finsupp.single_eq_of_ne hne.symm, zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma toB0Right_single (j : Fin 8) :
    toB0Right (PathAlgebra.single (pathOfFin j) 1) = rightElem j := by
  change ∑ j' : Fin 8, Finsupp.single (pathOfFin j) (1 : F2) (pathOfFin j') • rightElem j' = rightElem j
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : pathOfFin j ≠ pathOfFin j' := fun h => hj' (pathOfFin_injective h.symm)
    rw [Finsupp.single_eq_of_ne hne.symm, zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma toB0AlgHom_tmul_single (i j : Fin 8) :
    toB0AlgHom (MulOpposite.op (PathAlgebra.single (pathOfFin i) 1) ⊗ₜ[F2] PathAlgebra.single (pathOfFin j) 1) =
      B0.single (pairTo64 i j) 1 := by
  simp [toB0AlgHom, toB0Left_single, toB0Right_single, leftElem_mul_rightElem]

noncomputable def fromB0Fun (x : B0) : B_alg :=
  ∑ a : Fin 64, x.val a •
    (MulOpposite.op (PathAlgebra.single (pathOfFin (fst64 a)) 1) ⊗ₜ[F2]
      PathAlgebra.single (pathOfFin (snd64 a)) 1)

lemma fromB0Fun_zero : fromB0Fun 0 = 0 := by
  unfold fromB0Fun
  apply Finset.sum_eq_zero; intro a _
  change (0 : F2) • _ = 0
  exact zero_smul F2 _

lemma fromB0Fun_single (a : Fin 64) (c : F2) :
    fromB0Fun (B0.single a c) =
      c • (MulOpposite.op (PathAlgebra.single (pathOfFin (fst64 a)) 1) ⊗ₜ[F2]
        PathAlgebra.single (pathOfFin (snd64 a)) 1) := by
  unfold fromB0Fun
  rw [Finset.sum_eq_single a]
  · change Pi.single (M := fun _ => F2) a c a • _ = _; rw [Pi.single_eq_same]
  · intro b _ hb
    change Pi.single (M := fun _ => F2) a c b • _ = 0
    rw [Pi.single_eq_of_ne hb, zero_smul]
  · intro ha; exact (ha (Finset.mem_univ _)).elim

lemma fromB0Fun_add (x y : B0) : fromB0Fun (x + y) = fromB0Fun x + fromB0Fun y := by
  unfold fromB0Fun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (x.val a + y.val a) • _ = _
  rw [add_smul]

lemma fromB0Fun_smul (c : F2) (x : B0) : fromB0Fun (c • x) = c • fromB0Fun x := by
  unfold fromB0Fun
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (c * x.val a) • _ = c • (x.val a • _)
  rw [smul_smul]

lemma fromB0Fun_toB0AlgHom (t : B_alg) : fromB0Fun (toB0AlgHom t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, fromB0Fun_zero]
  | add x y hx hy => rw [map_add, fromB0Fun_add, hx, hy]
  | tmul a b =>
    have ha : a = ∑ i : Fin 8,
        (MulOpposite.unop a).toFinsupp (pathOfFin i) • MulOpposite.op (PathAlgebra.single (pathOfFin i) 1) := by
      conv_lhs => rw [← MulOpposite.op_unop a, aAlg_eq_sum_single (MulOpposite.unop a)]
      change MulOpposite.opAddEquiv _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => rfl
    have hb : b = ∑ j : Fin 8, b.toFinsupp (pathOfFin j) • PathAlgebra.single (pathOfFin j) 1 :=
      aAlg_eq_sum_single b
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → B0),
        fromB0Fun (∑ x ∈ s, f x) = ∑ x ∈ s, fromB0Fun (f x) := by
      intro ι s f; induction s using Finset.cons_induction with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, fromB0Fun_zero]
      | cons x s hx ih => rw [Finset.sum_cons, fromB0Fun_add, ih, Finset.sum_cons]
    conv_lhs => rw [ha, hb]
    conv_rhs => rw [ha, hb]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_sum, map_smul, hsum, fromB0Fun_smul,
      toB0AlgHom_tmul_single, fromB0Fun_single, fst64_pair, snd64_pair, one_smul]

lemma toB0AlgHom_fromB0Fun (x : B0) : toB0AlgHom (fromB0Fun x) = x := by
  unfold fromB0Fun
  rw [map_sum]
  trans ∑ a : Fin 64, B0.single a (x.val a)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, toB0AlgHom_tmul_single, pairTo64_fst_snd, B0.smul_single, mul_one]
  · exact (B0.eq_sum_single x).symm

noncomputable def eB : B_alg ≃ₐ[F2] B0 where
  toFun := fun t => toB0AlgHom t
  invFun := fromB0Fun
  left_inv := fromB0Fun_toB0AlgHom
  right_inv := toB0AlgHom_fromB0Fun
  map_mul' := fun x y => map_mul toB0AlgHom x y
  map_add' := fun x y => map_add toB0AlgHom x y
  commutes' := fun c => toB0AlgHom.commutes c

lemma B0.single_id64_mul_val (w : Fin 16) (x : B0) (b : Fin 64) :
    (B0.single (id64 w) 1 * x).val b = if tgtB b = w then x.val b else 0 := by
  change (∑ u : Fin 64, ∑ v : Fin 64,
    if mul64 u v = some b then Pi.single (M := fun _ => F2) (id64 w) 1 u * x.val v else 0) = _
  rw [Finset.sum_eq_single (id64 w)]
  · rw [Finset.sum_eq_single b]
    · rw [Pi.single_eq_same, one_mul, mul64_id64_left]
      by_cases hw : tgtB b = w
      · rw [if_pos hw, if_pos hw, if_pos rfl]
      · rw [if_neg hw, if_neg hw]; simp
    · intro v _ hv
      rw [Pi.single_eq_same, one_mul, mul64_id64_left]
      by_cases hw : tgtB v = w
      · rw [if_pos hw, if_neg (fun h => hv (Option.some.inj h))]
      · rw [if_neg hw]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u _ hu; apply Finset.sum_eq_zero; intro v _; rw [Pi.single_eq_of_ne hu, zero_mul, ite_self]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ## Part 3: Monomial `B0`-Modules, Projective Summands, and Homological Engine -/

def finIdxOf {α : Type} [DecidableEq α] (l : List α) (a : α) : Option (Fin l.length) :=
  (List.finRange l.length).find? fun i => decide (l[i] = a)

lemma finIdxOf_eq_some {α : Type} [DecidableEq α] {l : List α} {a : α} {i : Fin l.length}
    (h : finIdxOf l a = some i) : l[i] = a := by
  have := List.find?_some h
  simpa using this

lemma finIdxOf_eq_none_iff {α : Type} [DecidableEq α] {l : List α} {a : α} :
    finIdxOf l a = none ↔ a ∉ l := by
  rw [finIdxOf, List.find?_eq_none]
  constructor
  · intro h hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have := h ⟨i, hi⟩ (List.mem_finRange _)
    simp at this
  · intro h i _
    simp only [decide_eq_true_eq]
    intro heq
    exact h (heq ▸ List.getElem_mem i.2)

lemma finIdxOf_get {α : Type} [DecidableEq α] {l : List α} (hnodup : l.Nodup) (i : Fin l.length) :
    finIdxOf l l[i] = some i := by
  cases h : finIdxOf l l[i] with
  | none =>
    exact ((finIdxOf_eq_none_iff.mp h) (List.getElem_mem i.2)).elim
  | some j =>
    have hj := finIdxOf_eq_some h
    have hij : j.1 = i.1 := (List.Nodup.getElem_inj_iff hnodup).mp hj
    exact congrArg some (Fin.ext hij)

lemma finIdxOf_eq_some_iff {α : Type} [DecidableEq α] {l : List α} (hnodup : l.Nodup)
    {a : α} {i : Fin l.length} : finIdxOf l a = some i ↔ l[i] = a := by
  constructor
  · exact finIdxOf_eq_some
  · rintro rfl; exact finIdxOf_get hnodup i

/-- View a `B_alg`-module as an object of `ModuleCat.{0} B_alg`. -/
noncomputable abbrev ofB0 (X : Type) [AddCommGroup X] [Module B_alg X] : ModuleCat.{0} B_alg :=
  ModuleCat.of B_alg X

/-- A finite-dimensional monomial `B0`-module on `Fin d → F2`. -/
structure MonoMod (d : ℕ) where
  act : Fin 64 → Fin d → Option (Fin d)
  vert : Fin d → Fin 16
  h_id : ∀ (w : Fin 16) (c : Fin d), act (id64 w) c = if vert c = w then some c else none
  h_mul : ∀ (b1 b2 : Fin 64) (c : Fin d),
    (act b2 c).bind (act b1) = (mul64 b1 b2).bind fun b => act b c

/-- Carrier type of a monomial `B0`-module (distinguishes different `MonoMod` instances). -/
structure MonoCarrier {d : ℕ} (M : MonoMod d) where
  vec : Fin d → F2

namespace MonoCarrier

variable {d : ℕ} {M : MonoMod d}

instance : Zero (MonoCarrier M) := ⟨⟨0⟩⟩
instance : Add (MonoCarrier M) := ⟨fun x y => ⟨x.vec + y.vec⟩⟩
instance : Neg (MonoCarrier M) := ⟨fun x => ⟨-x.vec⟩⟩
instance : Sub (MonoCarrier M) := ⟨fun x y => ⟨x.vec - y.vec⟩⟩
instance : SMul F2 (MonoCarrier M) := ⟨fun c x => ⟨c • x.vec⟩⟩

lemma ext {x y : MonoCarrier M} (h : ∀ i, x.vec i = y.vec i) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; exact congrArg MonoCarrier.mk (funext h)

lemma ext_vec {x y : MonoCarrier M} (h : x.vec = y.vec) : x = y :=
  ext (congrFun h)

instance : AddCommGroup (MonoCarrier M) where
  add_assoc a b c := ext fun i => add_assoc (a.vec i) (b.vec i) (c.vec i)
  zero_add a := ext fun i => zero_add (a.vec i)
  add_zero a := ext fun i => add_zero (a.vec i)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := ext fun i => sub_eq_add_neg (a.vec i) (b.vec i)
  neg_add_cancel a := ext fun i => neg_add_cancel (a.vec i)
  add_comm a b := ext fun i => add_comm (a.vec i) (b.vec i)

instance : Module F2 (MonoCarrier M) where
  one_smul a := ext fun i => one_smul F2 (a.vec i)
  mul_smul r s a := ext fun i => mul_smul r s (a.vec i)
  smul_zero r := ext fun _ => smul_zero r
  smul_add r a b := ext fun i => smul_add r (a.vec i) (b.vec i)
  add_smul r s a := ext fun i => add_smul r s (a.vec i)
  zero_smul a := ext fun i => zero_smul F2 (a.vec i)

def basis (c : Fin d) : MonoCarrier M := ⟨Pi.single (M := fun _ => F2) c 1⟩

lemma sum_vec {ι : Type} (s : Finset ι) (f : ι → MonoCarrier M) (r : Fin d) :
    (∑ i ∈ s, f i).vec r = ∑ i ∈ s, (f i).vec r := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih

instance : SMul B0 (MonoCarrier M) where
  smul x v := ⟨fun r => ∑ b : Fin 64, ∑ c : Fin d, if M.act b c = some r then x.val b * v.vec c else 0⟩

lemma single_smul_basis (b : Fin 64) (a : F2) (c : Fin d) :
    B0.single b a • (basis c : MonoCarrier M) =
      match M.act b c with | some r => ⟨Pi.single (M := fun _ => F2) r a⟩ | none => 0 := by
  apply ext; intro r
  change (∑ b' : Fin 64, ∑ c' : Fin d,
    if M.act b' c' = some r then
      Pi.single (M := fun _ => F2) b a b' * Pi.single (M := fun _ => F2) c 1 c'
    else 0) = _
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c]
    · rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
      cases h : M.act b c with
      | none => simp; rfl
      | some m =>
        by_cases hmr : m = r
        · subst hmr; simp
        · have hne : some m ≠ some r := fun h' => hmr (Option.some.inj h')
          rw [if_neg hne]
          exact (Pi.single_eq_of_ne (M := fun _ => F2) (Ne.symm hmr) _).symm
    · intro c' _ hc'; rw [Pi.single_eq_of_ne hc', mul_zero, ite_self]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  · intro b' _ hb'
    apply Finset.sum_eq_zero; intro c' _; rw [Pi.single_eq_of_ne hb', zero_mul, ite_self]
  · intro hb; exact (hb (Finset.mem_univ _)).elim

instance : Module B0 (MonoCarrier M) := by
  have sa : ∀ (x : B0) (u v : MonoCarrier M), x • (u + v) = x • u + x • v := by
    intro x u v; apply ext; intro r
    change (∑ b : Fin 64, ∑ c : Fin d, if M.act b c = some r then x.val b * (u.vec c + v.vec c) else 0) = _
    simp only [mul_add, ite_add_zero, Finset.sum_add_distrib]; rfl
  have as : ∀ (x y : B0) (u : MonoCarrier M), (x + y) • u = x • u + y • u := by
    intro x y u; apply ext; intro r
    change (∑ b : Fin 64, ∑ c : Fin d, if M.act b c = some r then (x.val b + y.val b) * u.vec c else 0) = _
    simp only [add_mul, ite_add_zero, Finset.sum_add_distrib]; rfl
  have sz : ∀ x : B0, x • (0 : MonoCarrier M) = 0 := by
    intro x; apply ext; intro r
    change (∑ b : Fin 64, ∑ c : Fin d, if M.act b c = some r then x.val b * (0 : F2) else 0) = 0; simp
  have zs : ∀ u : MonoCarrier M, (0 : B0) • u = 0 := by
    intro u; apply ext; intro r
    change (∑ b : Fin 64, ∑ c : Fin d, if M.act b c = some r then (0 : F2) * u.vec c else 0) = 0; simp
  have smul_sum : ∀ {ι : Type} (s : Finset ι) (x : B0) (f : ι → MonoCarrier M),
      x • (∑ i ∈ s, f i) = ∑ i ∈ s, x • f i := by
    intro ι s x f; induction s using Finset.cons_induction with
    | empty => simp [sz]
    | cons a s ha ih => rw [Finset.sum_cons, sa, ih, Finset.sum_cons]
  have sum_smul : ∀ {ι : Type} (s : Finset ι) (f : ι → B0) (u : MonoCarrier M),
      (∑ i ∈ s, f i) • u = ∑ i ∈ s, f i • u := by
    intro ι s f u; induction s using Finset.cons_induction with
    | empty => simp [zs]
    | cons a s ha ih => rw [Finset.sum_cons, as, ih, Finset.sum_cons]
  have os : ∀ u : MonoCarrier M, (1 : B0) • u = u := by
    intro u; rw [B0.one_eq_sum, sum_smul]
    apply ext; intro r; rw [sum_vec]
    rw [Finset.sum_eq_single (M.vert r)]
    · change (∑ b : Fin 64, ∑ c : Fin d,
        if M.act b c = some r then Pi.single (M := fun _ => F2) (id64 (M.vert r)) 1 b * u.vec c else 0) = u.vec r
      rw [Finset.sum_eq_single (id64 (M.vert r))]
      · simp only [Pi.single_eq_same, one_mul]
        rw [Finset.sum_eq_single r]
        · rw [M.h_id, if_pos rfl, if_pos rfl]
        · intro c _ hc; rw [M.h_id]
          by_cases hvc : M.vert c = M.vert r
          · rw [if_pos hvc, if_neg (fun h => hc (Option.some.inj h))]
          · rw [if_neg hvc]; simp
        · intro hr; exact (hr (Finset.mem_univ _)).elim
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _; rw [Pi.single_eq_of_ne hb, zero_mul, ite_self]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro w _ hw
      change (∑ b : Fin 64, ∑ c : Fin d,
        if M.act b c = some r then Pi.single (M := fun _ => F2) (id64 w) 1 b * u.vec c else 0) = 0
      rw [Finset.sum_eq_single (id64 w)]
      · apply Finset.sum_eq_zero; intro c _; rw [M.h_id]
        by_cases hvc : M.vert c = w
        · rw [if_pos hvc, if_neg (fun h => hw (hvc.symm.trans (congrArg M.vert (Option.some.inj h))))]
        · rw [if_neg hvc]; simp
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _; rw [Pi.single_eq_of_ne hb, zero_mul, ite_self]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  have ms : ∀ (x y : B0) (u : MonoCarrier M), (x * y) • u = x • (y • u) := by
    intro x y u
    have hu : u = ∑ c : Fin d, ⟨Pi.single (M := fun _ => F2) c (u.vec c)⟩ := by
      apply ext; intro r; rw [sum_vec, Finset.sum_eq_single r]
      · simp
      · intro c _ hc; exact Pi.single_eq_of_ne (Ne.symm hc) _
      · intro hr; exact (hr (Finset.mem_univ _)).elim
    have single_smul_scaled : ∀ (b : Fin 64) (a : F2) (c : Fin d) (e : F2),
        B0.single b a • (⟨Pi.single (M := fun _ => F2) c e⟩ : MonoCarrier M) =
        match M.act b c with | some r => ⟨Pi.single (M := fun _ => F2) r (a * e)⟩ | none => 0 := by
      intro b a c e; apply ext; intro r
      change (∑ b' : Fin 64, ∑ c' : Fin d,
        if M.act b' c' = some r then
          Pi.single (M := fun _ => F2) b a b' * Pi.single (M := fun _ => F2) c e c' else 0) = _
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · rw [Pi.single_eq_same, Pi.single_eq_same]
          cases h : M.act b c with
          | none => simp; rfl
          | some m =>
            by_cases hmr : m = r
            · subst hmr; simp
            · have hne : some m ≠ some r := fun h' => hmr (Option.some.inj h')
              rw [if_neg hne]
              exact (Pi.single_eq_of_ne (M := fun _ => F2) (Ne.symm hmr) _).symm
        · intro c' _ hc'; rw [Pi.single_eq_of_ne hc', mul_zero, ite_self]
        · intro hc; exact (hc (Finset.mem_univ _)).elim
      · intro b' _ hb'; apply Finset.sum_eq_zero; intro c' _; rw [Pi.single_eq_of_ne hb', zero_mul, ite_self]
      · intro hb; exact (hb (Finset.mem_univ _)).elim
    rw [B0.eq_sum_single x, B0.eq_sum_single y, hu]
    simp only [Finset.sum_mul, Finset.mul_sum, sum_smul, smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [B0.single_mul_single, single_smul_scaled]
    have hm := M.h_mul b1 b2 c
    cases h12 : mul64 b1 b2 <;> cases h2c : M.act b2 c
    · simp only [zs, sz]
    · simp only [h12, h2c, Option.bind_none, Option.bind_some] at hm
      rw [zs, single_smul_scaled, hm]
    · simp only [h12, h2c, Option.bind_none, Option.bind_some] at hm
      rw [sz, single_smul_scaled, ← hm]
    · simp only [h12, h2c, Option.bind_some] at hm
      rw [single_smul_scaled, single_smul_scaled, hm, mul_assoc]
  exact { one_smul := os, mul_smul := ms, smul_zero := sz, smul_add := sa, add_smul := as, zero_smul := zs }

noncomputable instance : Module B_alg (MonoCarrier M) :=
  Module.compHom (MonoCarrier M) eB.toRingHom

lemma smul_B_alg (b : B_alg) (v : MonoCarrier M) : b • v = eB b • v := rfl

lemma smul_vec_single (b : Fin 64) (v : MonoCarrier M) (r : Fin d) :
    (B0.single b 1 • v).vec r = ∑ c : Fin d, if M.act b c = some r then v.vec c else 0 := by
  change (∑ b' : Fin 64, ∑ c : Fin d,
    if M.act b' c = some r then Pi.single (M := fun _ => F2) b 1 b' * v.vec c else 0) = _
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun c _ => by rw [Pi.single_eq_same, one_mul]
  · intro b' _ hb'; apply Finset.sum_eq_zero; intro c _; rw [Pi.single_eq_of_ne hb', zero_mul, ite_self]
  · intro hb; exact (hb (Finset.mem_univ _)).elim

end MonoCarrier

/-- Convex subset modules `SubsetMod mask`. -/
def maskVerts (mask : ℕ) : List (Fin 16) :=
  (List.finRange 16).filter fun w => mask.testBit w.1

abbrev maskDim (mask : ℕ) : ℕ := (maskVerts mask).length

lemma maskVerts_nodup (mask : ℕ) : (maskVerts mask).Nodup :=
  (List.nodup_finRange 16).filter _

lemma mem_maskVerts (mask : ℕ) (w : Fin 16) : w ∈ maskVerts mask ↔ mask.testBit w.1 = true := by
  simp [maskVerts, List.mem_finRange]

def maskIdxOf (mask : ℕ) (w : Fin 16) : Option (Fin (maskDim mask)) :=
  finIdxOf (maskVerts mask) w

def subsetAct (mask : ℕ) (b : Fin 64) (c : Fin (maskDim mask)) : Option (Fin (maskDim mask)) :=
  if srcB b = (maskVerts mask)[c] then maskIdxOf mask (tgtB b) else none

def reach8 (u v : ℕ) : Bool :=
  u == v || (u == 0 && (v == 1 || v == 2)) || (u == 1 && v == 2) || (u == 3 && v == 2)

def reach16 (w1 w2 : ℕ) : Bool :=
  reach8 (w1 / 4) (w2 / 4) && reach8 (w2 % 4) (w1 % 4)

lemma reach16_of_b (b : Fin 64) : reach16 (srcB b).1 (tgtB b).1 = true := by
  rw [← pairTo64_fst_snd b]
  generalize fst64 b = i; generalize snd64 b = j
  revert i j; decide

def isConvex (mask : ℕ) : Bool :=
  allNat 16 fun w1 =>
    allNat 16 fun w2 =>
      allNat 16 fun w3 =>
        !(reach16 w1 w2 && reach16 w2 w3 && mask.testBit w1 && mask.testBit w3) || mask.testBit w2

lemma isConvex_spec {mask : ℕ} (h : isConvex mask = true) {b1 b2 b : Fin 64}
    (hmul : mul64 b1 b2 = some b)
    (hsrc : mask.testBit (srcB b).1 = true) (htgt : mask.testBit (tgtB b).1 = true) :
    mask.testBit (tgtB b2).1 = true := by
  obtain ⟨hst, hsb, htb⟩ := mul64_src_tgt hmul
  have h12 : reach16 (srcB b2).1 (tgtB b2).1 = true := reach16_of_b b2
  have h23 : reach16 (tgtB b2).1 (tgtB b1).1 = true := by rw [← hst]; exact reach16_of_b b1
  rw [hsb] at hsrc; rw [htb] at htgt
  have hchk := allNat_eq_true (allNat_eq_true (allNat_eq_true h (srcB b2)) (tgtB b2)) (tgtB b1)
  simp only [h12, h23, hsrc, htgt] at hchk
  simpa using hchk

def subsetMono (mask : ℕ) (h : isConvex mask = true) : MonoMod (maskDim mask) where
  act := subsetAct mask
  vert c := (maskVerts mask)[c]
  h_id w c := by
    unfold subsetAct
    have hst : srcB (id64 w) = w ∧ tgtB (id64 w) = w := by revert w; decide
    rw [hst.1, hst.2]
    by_cases heq : (maskVerts mask)[c] = w
    · rw [if_pos heq.symm, if_pos heq, ← heq]; exact finIdxOf_get (maskVerts_nodup mask) c
    · rw [if_neg (Ne.symm heq), if_neg heq]
  h_mul b1 b2 c := by
    unfold subsetAct
    by_cases h2 : srcB b2 = (maskVerts mask)[c]
    · rw [if_pos h2]
      cases hmid : maskIdxOf mask (tgtB b2) with
      | none =>
        rw [Option.bind_none]
        have hnot : mask.testBit (tgtB b2).1 = false := by
          have := (finIdxOf_eq_none_iff.mp hmid)
          rw [mem_maskVerts] at this
          cases hb : mask.testBit (tgtB b2).1 <;> simp_all
        cases h12 : mul64 b1 b2 with
        | none => rfl
        | some b =>
          rw [Option.bind_some]
          obtain ⟨_, hsb, _⟩ := mul64_src_tgt h12
          rw [if_pos (hsb.trans h2)]
          cases ht : maskIdxOf mask (tgtB b) with
          | none => rfl
          | some r =>
            have hsrc_mem : mask.testBit (srcB b).1 = true := by
              rw [hsb, h2]; exact (mem_maskVerts mask _).mp (List.getElem_mem c.2)
            have htgt_mem : mask.testBit (tgtB b).1 = true := by
              have hr := finIdxOf_eq_some ht
              rw [← hr]; exact (mem_maskVerts mask _).mp (List.getElem_mem r.2)
            have := isConvex_spec h h12 hsrc_mem htgt_mem
            rw [hnot] at this; exact absurd this (by decide)
      | some m =>
        rw [Option.bind_some]
        have hm : (maskVerts mask)[m] = tgtB b2 := finIdxOf_eq_some hmid
        rw [hm]
        by_cases h1 : srcB b1 = tgtB b2
        · rw [if_pos h1]
          obtain ⟨b, hb⟩ := mul64_exists_of_eq h1
          rw [hb, Option.bind_some]
          obtain ⟨_, hsb, htb⟩ := mul64_src_tgt hb
          rw [if_pos (hsb.trans h2), htb]
        · rw [if_neg h1, mul64_eq_none_of_ne h1]; rfl
    · rw [if_neg h2, Option.bind_none]
      cases h12 : mul64 b1 b2 with
      | none => rfl
      | some b =>
        rw [Option.bind_some]
        obtain ⟨_, hsb, _⟩ := mul64_src_tgt h12
        rw [if_neg (by rwa [hsb])]

noncomputable def monoHom {d1 d2 : ℕ} {M1 : MonoMod d1} {M2 : MonoMod d2}
    (f : MonoCarrier M1 →ₗ[B0] MonoCarrier M2) :
    ModuleCat.of B_alg (MonoCarrier M1) ⟶ ModuleCat.of B_alg (MonoCarrier M2) :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun b x => f.map_smul (eB b) x }

noncomputable abbrev subsetMod (mask : ℕ) (h : isConvex mask = true) : ModuleCat.{0} B_alg :=
  ModuleCat.of B_alg (MonoCarrier (subsetMono mask h))

noncomputable def toAlgA : (bimodA F2 ourA4 : Type) ≃+ A_alg where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma toAlgA_smul_tmul (op_u : A_algᵐᵒᵖ) (v : A_alg) (a : bimodA F2 ourA4) :
    toAlgA ((op_u ⊗ₜ[F2] v) • a) = v * toAlgA a * MulOpposite.unop op_u := by
  have hcomm : ∀ (x : (PathAlgebra F2 ourA4)ᵐᵒᵖ) (y : PathAlgebra F2 ourA4),
      Commute (rightMulAlgHom F2 ourA4 x) (Algebra.lmul F2 (PathAlgebra F2 ourA4) y) := fun x y => by
    ext z
    change (y * z) * MulOpposite.unop x = y * (z * MulOpposite.unop x)
    exact mul_assoc y z (MulOpposite.unop x)
  change (Algebra.TensorProduct.lift (rightMulAlgHom F2 ourA4) (Algebra.lmul F2 (PathAlgebra F2 ourA4)) hcomm
    (op_u ⊗ₜ[F2] v)) (toAlgA a) = v * toAlgA a * MulOpposite.unop op_u
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

/-- Proof that `WIter F2 ourA4 0 = bimodA F2 ourA4 ≅ subsetMod 36657`. -/
lemma mask_0_convex : isConvex 36657 = true := rfl

/-- Bijection between path index `Fin 8` and vertex index in `maskVerts 36657`. -/
def pathToM0 (i : Fin 8) : Fin (maskDim 36657) :=
  match i.1 with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨1, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨6, by decide⟩
  | _ => ⟨3, by decide⟩

def m0ToPath (j : Fin (maskDim 36657)) : Fin 8 :=
  match j.1 with
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 7 | 4 => 5 | 5 => 2 | 6 => 6 | _ => 3

lemma m0ToPath_pathToM0 (i : Fin 8) : m0ToPath (pathToM0 i) = i := by revert i; decide
lemma pathToM0_m0ToPath (j : Fin (maskDim 36657)) : pathToM0 (m0ToPath j) = j := by revert j; decide

lemma bimodA_act_matches : ∀ (i j x : Fin 8),
    subsetAct 36657 (pairTo64 i j) (pathToM0 x) =
      ((mul8 j x).bind fun jx => mul8 jx i).map pathToM0 := by
  decide

noncomputable def bimodA_iso_M0 : bimodA F2 ourA4 ≅ subsetMod 36657 mask_0_convex := by
  let f_fun : bimodA F2 ourA4 → MonoCarrier (subsetMono 36657 mask_0_convex) :=
    fun a => ⟨fun r => (toAlgA a).toFinsupp (pathOfFin (m0ToPath r))⟩
  let g_fun : MonoCarrier (subsetMono 36657 mask_0_convex) → bimodA F2 ourA4 :=
    fun v => toAlgA.symm (∑ i : Fin 8, v.vec (pathToM0 i) • PathAlgebra.single (pathOfFin i) 1)
  have fg : ∀ v, f_fun (g_fun v) = v := by
    intro v; apply MonoCarrier.ext; intro r
    change (∑ i : Fin 8, v.vec (pathToM0 i) • PathAlgebra.single (pathOfFin i) (1 : F2)).toFinsupp
      (pathOfFin (m0ToPath r)) = v.vec r
    have hsum : ∀ {ι : Type} (s : Finset ι) (h : ι → A_alg) (p : PathBasis ourA4),
        (∑ i ∈ s, h i).toFinsupp p = ∑ i ∈ s, (h i).toFinsupp p := by
      intro ι s h p; induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
    rw [hsum, Finset.sum_eq_single (m0ToPath r)]
    · rw [pathToM0_m0ToPath]
      change v.vec r * Finsupp.single (pathOfFin (m0ToPath r)) (1 : F2) (pathOfFin (m0ToPath r)) = v.vec r
      simp
    · intro i _ hi
      change v.vec (pathToM0 i) * Finsupp.single (pathOfFin i) (1 : F2) (pathOfFin (m0ToPath r)) = 0
      have hne : pathOfFin i ≠ pathOfFin (m0ToPath r) := fun h => hi (pathOfFin_injective h)
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro hr; exact (hr (Finset.mem_univ _)).elim
  have gf : ∀ a, g_fun (f_fun a) = a := by
    intro a; apply toAlgA.injective
    dsimp only [f_fun, g_fun]
    rw [toAlgA.apply_symm_apply]
    conv_rhs => rw [aAlg_eq_sum_single (toAlgA a)]
    refine Finset.sum_congr rfl fun i _ => by rw [m0ToPath_pathToM0]
  have f_add : ∀ a b, f_fun (a + b) = f_fun a + f_fun b := fun a b =>
    MonoCarrier.ext fun r => by change (toAlgA (a + b)).toFinsupp _ = _; rw [map_add]; rfl
  have f_smul : ∀ (t : B_alg) (a : bimodA F2 ourA4),
      f_fun (t • a) = t • f_fun a := by
    intro t a
    rw [MonoCarrier.smul_B_alg]
    induction t using TensorProduct.induction_on with
    | zero =>
      have hz : (0 : B_alg) • a = 0 := zero_smul B_alg a
      rw [hz, map_zero, zero_smul]; apply MonoCarrier.ext; intro r
      change (toAlgA 0).toFinsupp _ = 0; rw [map_zero]; rfl
    | add t1 t2 h1 h2 =>
      rw [add_smul, f_add, map_add, add_smul, h1, h2]
    | tmul op_u v =>
      apply MonoCarrier.ext; intro r
      have hact : (f_fun ((op_u ⊗ₜ[F2] v) • a)).vec r =
          (v * toAlgA a * MulOpposite.unop op_u).toFinsupp (pathOfFin (m0ToPath r)) := by
        change (toAlgA ((op_u ⊗ₜ[F2] v) • a)).toFinsupp (pathOfFin (m0ToPath r)) = _
        rw [toAlgA_smul_tmul]
      have hr_lhs : (f_fun ((op_u ⊗ₜ[F2] v) • a)).vec r =
          ∑ i : Fin 8, ∑ j : Fin 8, ∑ x : Fin 8,
            if ((mul8 j x).bind fun jx => mul8 jx i) = some (m0ToPath r) then
              (MulOpposite.unop op_u).toFinsupp (pathOfFin i) * v.toFinsupp (pathOfFin j) * (toAlgA a).toFinsupp (pathOfFin x)
            else 0 := by
        rw [hact, aAlg_mul_eval]
        simp only [aAlg_mul_eval, Finset.sum_mul, ite_mul, zero_mul]
        trans ∑ jx : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, ∑ x : Fin 8,
          if mul8 jx i = some (m0ToPath r) then
            if mul8 j x = some jx then
              (MulOpposite.unop op_u).toFinsupp (pathOfFin i) * v.toFinsupp (pathOfFin j) * (toAlgA a).toFinsupp (pathOfFin x)
            else 0
          else 0
        · refine Finset.sum_congr rfl fun jx _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hji
          · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
          · simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          cases hjx : mul8 j x with
          | none => simp
          | some m =>
            rw [Finset.sum_eq_single m]
            · simp
            · intro jx _ hne; simp [Ne.symm hne]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
      have heB_val : ∀ k : Fin 64, (eB (op_u ⊗ₜ[F2] v)).val k =
          (MulOpposite.unop op_u).toFinsupp (pathOfFin (fst64 k)) * v.toFinsupp (pathOfFin (snd64 k)) := by
        intro k
        change (toB0Left op_u * toB0Right v).val k = _
        change ((∑ i : Fin 8, (MulOpposite.unop op_u).toFinsupp (pathOfFin i) • leftElem i) *
          (∑ j : Fin 8, v.toFinsupp (pathOfFin j) • rightElem j)).val k = _
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          leftElem_mul_rightElem, B0.smul_single, mul_one, Finset.smul_sum, B0.sum_val]
        rw [Finset.sum_eq_single (snd64 k)]
        · rw [Finset.sum_eq_single (fst64 k)]
          · rw [pairTo64_fst_snd]
            change Pi.single (M := fun _ => F2) k _ k = _
            rw [Pi.single_eq_same, mul_comm]
          · intro i _ hi
            have hne : pairTo64 i (snd64 k) ≠ k := fun h => hi (by
              have := congrArg fst64 h; rwa [fst64_pair] at this)
            exact Pi.single_eq_of_ne (M := fun _ => F2) (Ne.symm hne) _
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j _ hj
          apply Finset.sum_eq_zero; intro i _
          have hne : pairTo64 i j ≠ k := fun h => hj (by
            have := congrArg snd64 h; rwa [snd64_pair] at this)
          exact Pi.single_eq_of_ne (M := fun _ => F2) (Ne.symm hne) _
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hr_lhs]
      change _ = ∑ b : Fin 64, ∑ c : Fin (maskDim 36657),
        if subsetAct 36657 b c = some r then
          (eB (op_u ⊗ₜ[F2] v)).val b * (toAlgA a).toFinsupp (pathOfFin (m0ToPath c))
        else 0
      simp only [heB_val]
      let e64 : Fin 8 × Fin 8 ≃ Fin 64 :=
        { toFun := fun p => pairTo64 p.1 p.2
          invFun := fun b => (fst64 b, snd64 b)
          left_inv := fun ⟨i, j⟩ => Prod.ext (fst64_pair i j) (snd64_pair i j)
          right_inv := pairTo64_fst_snd }
      let e8 : Fin 8 ≃ Fin (maskDim 36657) :=
        { toFun := pathToM0, invFun := m0ToPath,
          left_inv := m0ToPath_pathToM0, right_inv := pathToM0_m0ToPath }
      symm
      rw [← Equiv.sum_comp e64, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp e8]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (if subsetAct 36657 (pairTo64 i j) (pathToM0 x) = some r then
          (MulOpposite.unop op_u).toFinsupp (pathOfFin (fst64 (pairTo64 i j))) *
            v.toFinsupp (pathOfFin (snd64 (pairTo64 i j))) *
            (toAlgA a).toFinsupp (pathOfFin (m0ToPath (pathToM0 x)))
        else 0) = _
      rw [fst64_pair, snd64_pair, m0ToPath_pathToM0, bimodA_act_matches]
      cases h : ((mul8 j x).bind fun jx => mul8 jx i) with
      | none => simp
      | some m =>
        simp only [Option.map_some]
        by_cases hmr : m = m0ToPath r
        · subst hmr; simp [pathToM0_m0ToPath]
        · have hne1 : some (pathToM0 m) ≠ some r := fun h' => hmr (by
            have := congrArg m0ToPath (Option.some.inj h'); rwa [m0ToPath_pathToM0] at this)
          have hne2 : some m ≠ some (m0ToPath r) := fun h' => hmr (Option.some.inj h')
          rw [if_neg hne1, if_neg hne2]
  exact
    { hom := ModuleCat.homAddEquiv.symm
        ({ toFun := f_fun, map_add' := f_add, map_smul' := f_smul } :
          bimodA F2 ourA4 →ₗ[B_alg] subsetMod 36657 mask_0_convex)
      inv := ModuleCat.homAddEquiv.symm
        ({ toFun := g_fun
           map_add' := fun u v => by
             have := congrArg g_fun (f_add (g_fun u) (g_fun v))
             rw [fg, fg, gf] at this; exact this.symm
           map_smul' := fun t v => by
             have := congrArg g_fun (f_smul t (g_fun v))
             rw [fg, gf] at this; exact this.symm } :
          subsetMod 36657 mask_0_convex →ₗ[B_alg] bimodA F2 ourA4)
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext gf)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fg) }

/-! ### Projective Modules `projMod ws` and `Hom(-, B)` -/

def pPairs (ws : List (Fin 16)) : List (Fin ws.length × Fin 64) :=
  (List.finRange ws.length).flatMap fun s =>
    (List.finRange 64).filterMap fun b => if srcB b = ws[s] then some (s, b) else none

def hPairs (ws : List (Fin 16)) : List (Fin ws.length × Fin 64) :=
  (List.finRange ws.length).flatMap fun s =>
    (List.finRange 64).filterMap fun b => if tgtB b = ws[s] then some (s, b) else none

abbrev pDim (ws : List (Fin 16)) : ℕ := (pPairs ws).length
abbrev hDim (ws : List (Fin 16)) : ℕ := (hPairs ws).length

lemma mem_pPairs (ws : List (Fin 16)) (p : Fin ws.length × Fin 64) :
    p ∈ pPairs ws ↔ srcB p.2 = ws[p.1] := by
  simp only [pPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨s, b, hb⟩
    by_cases h : srcB b = ws[s]
    · rw [if_pos h] at hb; have hp := Option.some.inj hb; subst hp; exact h
    · rw [if_neg h] at hb; exact absurd hb (by simp)
  · intro h
    refine ⟨p.1, p.2, ?_⟩
    rw [if_pos h]

lemma mem_hPairs (ws : List (Fin 16)) (p : Fin ws.length × Fin 64) :
    p ∈ hPairs ws ↔ tgtB p.2 = ws[p.1] := by
  simp only [hPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨s, b, hb⟩
    by_cases h : tgtB b = ws[s]
    · rw [if_pos h] at hb; have hp := Option.some.inj hb; subst hp; exact h
    · rw [if_neg h] at hb; exact absurd hb (by simp)
  · intro h
    refine ⟨p.1, p.2, ?_⟩
    rw [if_pos h]

lemma pPairs_nodup (ws : List (Fin 16)) : (pPairs ws).Nodup := by
  unfold pPairs
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · refine List.Nodup.filterMap ?_ (List.nodup_finRange 64)
    intro b1 b2 p h1 h2
    by_cases c1 : srcB b1 = ws[s]
    · rw [if_pos c1] at h1
      by_cases c2 : srcB b2 = ws[s]
      · rw [if_pos c2] at h2
        have h := (Option.some.inj h1).trans (Option.some.inj h2).symm
        exact (Prod.mk.inj h).2
      · rw [if_neg c2] at h2; exact absurd h2 (by simp)
    · rw [if_neg c1] at h1; exact absurd h1 (by simp)
  · refine (List.nodup_finRange ws.length).imp_of_mem ?_
    intro s1 s2 _ _ hne p hp1 hp2
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hp1 hp2
    obtain ⟨b1, hb1⟩ := hp1; obtain ⟨b2, hb2⟩ := hp2
    by_cases c1 : srcB b1 = ws[s1]
    · rw [if_pos c1] at hb1
      by_cases c2 : srcB b2 = ws[s2]
      · rw [if_pos c2] at hb2
        have h := (Option.some.inj hb1).trans (Option.some.inj hb2).symm
        exact hne (Prod.mk.inj h).1
      · rw [if_neg c2] at hb2; exact absurd hb2 (by simp)
    · rw [if_neg c1] at hb1; exact absurd hb1 (by simp)

lemma hPairs_nodup (ws : List (Fin 16)) : (hPairs ws).Nodup := by
  unfold hPairs
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · refine List.Nodup.filterMap ?_ (List.nodup_finRange 64)
    intro b1 b2 p h1 h2
    by_cases c1 : tgtB b1 = ws[s]
    · rw [if_pos c1] at h1
      by_cases c2 : tgtB b2 = ws[s]
      · rw [if_pos c2] at h2
        have h := (Option.some.inj h1).trans (Option.some.inj h2).symm
        exact (Prod.mk.inj h).2
      · rw [if_neg c2] at h2; exact absurd h2 (by simp)
    · rw [if_neg c1] at h1; exact absurd h1 (by simp)
  · refine (List.nodup_finRange ws.length).imp_of_mem ?_
    intro s1 s2 _ _ hne p hp1 hp2
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hp1 hp2
    obtain ⟨b1, hb1⟩ := hp1; obtain ⟨b2, hb2⟩ := hp2
    by_cases c1 : tgtB b1 = ws[s1]
    · rw [if_pos c1] at hb1
      by_cases c2 : tgtB b2 = ws[s2]
      · rw [if_pos c2] at hb2
        have h := (Option.some.inj hb1).trans (Option.some.inj hb2).symm
        exact hne (Prod.mk.inj h).1
      · rw [if_neg c2] at hb2; exact absurd hb2 (by simp)
    · rw [if_neg c1] at hb1; exact absurd hb1 (by simp)

def pIdxOf (ws : List (Fin 16)) (s : Fin ws.length) (b : Fin 64) : Option (Fin (pDim ws)) :=
  finIdxOf (pPairs ws) (s, b)

def hIdxOf (ws : List (Fin 16)) (s : Fin ws.length) (b : Fin 64) : Option (Fin (hDim ws)) :=
  finIdxOf (hPairs ws) (s, b)

lemma pPairs_src (ws : List (Fin 16)) (i : Fin (pDim ws)) :
    srcB (pPairs ws)[i].2 = ws[(pPairs ws)[i].1] :=
  (mem_pPairs ws (pPairs ws)[i]).mp (List.getElem_mem i.2)

lemma hPairs_tgt (ws : List (Fin 16)) (j : Fin (hDim ws)) :
    tgtB (hPairs ws)[j].2 = ws[(hPairs ws)[j].1] :=
  (mem_hPairs ws (hPairs ws)[j]).mp (List.getElem_mem j.2)

def pAct (ws : List (Fin 16)) (b : Fin 64) (i : Fin (pDim ws)) : Option (Fin (pDim ws)) :=
  (mul64 b (pPairs ws)[i].2).bind fun b' => pIdxOf ws (pPairs ws)[i].1 b'

def hRightAct (ws : List (Fin 16)) (j : Fin (hDim ws)) (b : Fin 64) : Option (Fin (hDim ws)) :=
  (mul64 (hPairs ws)[j].2 b).bind fun b' => hIdxOf ws (hPairs ws)[j].1 b'

def projMono (ws : List (Fin 16)) : MonoMod (pDim ws) where
  act := pAct ws
  vert i := tgtB (pPairs ws)[i].2
  h_id w i := by
    unfold pAct
    rw [mul64_id64_left]
    split_ifs with h
    · rw [Option.bind_some]; exact finIdxOf_get (pPairs_nodup ws) i
    · rfl
  h_mul b1 b2 i := by
    unfold pAct
    have ha := mul64_assoc b1 b2 (pPairs ws)[i].2
    cases h2 : mul64 b2 (pPairs ws)[i].2 with
    | none =>
      simp only [h2, Option.bind_none] at ha ⊢
      cases h12 : mul64 b1 b2 with
      | none => rfl
      | some b =>
        simp only [h12, Option.bind_some] at ha ⊢
        rw [ha]; rfl
    | some b' =>
      have hsrc' : srcB b' = ws[(pPairs ws)[i].1] :=
        (mul64_src_tgt h2).2.1.trans (pPairs_src ws i)
      have hmem' : ((pPairs ws)[i].1, b') ∈ pPairs ws := (mem_pPairs ws _).mpr hsrc'
      obtain ⟨j, hj⟩ : ∃ j, pIdxOf ws (pPairs ws)[i].1 b' = some j := by
        cases hc : pIdxOf ws (pPairs ws)[i].1 b' with
        | none => exact ((finIdxOf_eq_none_iff.mp hc) hmem').elim
        | some j => exact ⟨j, rfl⟩
      have hj_val : (pPairs ws)[j] = ((pPairs ws)[i].1, b') := finIdxOf_eq_some hj
      simp only [Option.bind_some, hj, hj_val]
      simp only [h2, Option.bind_some] at ha
      rw [← ha]
      cases h12 : mul64 b1 b2 with
      | none => rfl
      | some b => rfl

/-- Free `B0`-module `Fin r → B0` wrapped with its `Module B_alg` instance via `eB`. -/
structure FreeB0 (r : ℕ) where
  val : Fin r → B0

namespace FreeB0

instance (r : ℕ) : Zero (FreeB0 r) := ⟨⟨0⟩⟩
instance (r : ℕ) : Add (FreeB0 r) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance (r : ℕ) : Neg (FreeB0 r) := ⟨fun x => ⟨-x.val⟩⟩
instance (r : ℕ) : Sub (FreeB0 r) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance (r : ℕ) : SMul B0 (FreeB0 r) := ⟨fun b x => ⟨fun s => b * x.val s⟩⟩

lemma ext {r : ℕ} {x y : FreeB0 r} (h : ∀ s, x.val s = y.val s) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; exact congrArg FreeB0.mk (funext h)

instance (r : ℕ) : AddCommGroup (FreeB0 r) where
  add_assoc a b c := ext fun s => add_assoc (a.val s) (b.val s) (c.val s)
  zero_add a := ext fun s => zero_add (a.val s)
  add_zero a := ext fun s => add_zero (a.val s)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := ext fun s => sub_eq_add_neg (a.val s) (b.val s)
  neg_add_cancel a := ext fun s => neg_add_cancel (a.val s)
  add_comm a b := ext fun s => add_comm (a.val s) (b.val s)

instance (r : ℕ) : Module B0 (FreeB0 r) where
  one_smul a := ext fun s => one_mul (a.val s)
  mul_smul x y a := ext fun s => mul_assoc x y (a.val s)
  smul_zero x := ext fun _ => mul_zero x
  smul_add x a b := ext fun s => mul_add x (a.val s) (b.val s)
  add_smul x y a := ext fun s => add_mul x y (a.val s)
  zero_smul a := ext fun s => zero_mul (a.val s)

noncomputable instance (r : ℕ) : Module B_alg (FreeB0 r) :=
  Module.compHom (FreeB0 r) eB.toRingHom

lemma smul_B_alg {r : ℕ} (b : B_alg) (x : FreeB0 r) : b • x = eB b • x := rfl

lemma sum_val {r : ℕ} {ι : Type} (S : Finset ι) (f : ι → FreeB0 r) (s : Fin r) :
    (∑ i ∈ S, f i).val s = ∑ i ∈ S, (f i).val s := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih

end FreeB0

noncomputable abbrev projMod (ws : List (Fin 16)) : ModuleCat.{0} B_alg :=
  ModuleCat.of B_alg (MonoCarrier (projMono ws))

lemma projective_FreeB0 (r : ℕ) : Projective (ofB0 (FreeB0 r)) where
  factors {E X} f e _ := by
    have hsurj : Function.Surjective e := (ModuleCat.epi_iff_surjective e).mp inferInstance
    let e_vec : Fin r → FreeB0 r := fun s => ⟨Pi.single (M := fun _ => B0) s 1⟩
    let x : Fin r → E := fun s => Classical.choose (hsurj (f (e_vec s)))
    have hx : ∀ s, e (x s) = f (e_vec s) := fun s => Classical.choose_spec (hsurj (f (e_vec s)))
    let lift_hom : ofB0 (FreeB0 r) ⟶ E :=
      ModuleCat.ofHom
        { toFun := fun v => ∑ s : Fin r, eB.symm (v.val s) • x s
          map_add' := fun u v => by
            change (∑ s : Fin r, eB.symm (u.val s + v.val s) • x s) = _
            simp only [map_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun b v => by
            change (∑ s : Fin r, eB.symm (eB b * v.val s) • x s) = b • ∑ s : Fin r, eB.symm (v.val s) • x s
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [map_mul, AlgEquiv.symm_apply_apply, mul_smul] }
    refine ⟨lift_hom, ModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩
    change e.hom (∑ s : Fin r, eB.symm (v.val s) • x s) = f.hom v
    rw [map_sum e.hom]
    have hv : v = ∑ s : Fin r, eB.symm (v.val s) • e_vec s := by
      apply FreeB0.ext; intro s
      rw [FreeB0.sum_val, Finset.sum_eq_single s]
      · rw [FreeB0.smul_B_alg, AlgEquiv.apply_symm_apply]
        change v.val s = v.val s * Pi.single (M := fun _ => B0) s 1 s
        rw [Pi.single_eq_same, mul_one]
      · intro t _ ht
        rw [FreeB0.smul_B_alg, AlgEquiv.apply_symm_apply]
        change v.val t * Pi.single (M := fun _ => B0) t 1 s = 0
        rw [Pi.single_eq_of_ne (Ne.symm ht), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hfv : f.hom v = f.hom (∑ s : Fin r, eB.symm (v.val s) • e_vec s) := congrArg f.hom hv
    rw [hfv, map_sum f.hom]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, hx s]

lemma projective_projMod (ws : List (Fin 16)) : Projective (projMod ws) := by
  let ι : MonoCarrier (projMono ws) →ₗ[B0] FreeB0 ws.length :=
    { toFun := fun v => ⟨fun s => ⟨fun b => match pIdxOf ws s b with | some i => v.vec i | none => 0⟩⟩
      map_add' := fun u v => FreeB0.ext fun s => B0.ext fun b => by
        change (match pIdxOf ws s b with | some i => u.vec i + v.vec i | none => 0) =
          (match pIdxOf ws s b with | some i => u.vec i | none => 0) +
          (match pIdxOf ws s b with | some i => v.vec i | none => 0)
        cases pIdxOf ws s b <;> simp
      map_smul' := fun x v => FreeB0.ext fun s => B0.ext fun b => by
        let vx : B0 := ⟨fun b' => match pIdxOf ws s b' with | some i => v.vec i | none => 0⟩
        change (match pIdxOf ws s b with | some i => (x • v).vec i | none => 0) = (x * vx).val b
        cases hi : pIdxOf ws s b with
        | none =>
          change 0 = ∑ a : Fin 64, ∑ b' : Fin 64, if mul64 a b' = some b then x.val a * vx.val b' else 0
          symm; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b' _
          split_ifs with hm
          · change x.val a * (match pIdxOf ws s b' with | some i => v.vec i | none => 0) = 0
            cases hj : pIdxOf ws s b' with
            | none => simp
            | some j =>
              have hsrc_b' : srcB b' = ws[s] := by
                have hpair := finIdxOf_eq_some hj
                have h1 := (Prod.mk.inj hpair).1
                have h2 := (Prod.mk.inj hpair).2
                have hs := pPairs_src ws j
                rw [← h2, ← h1]; exact hs
              have hsrc_b : srcB b = ws[s] := (mul64_src_tgt hm).2.1.trans hsrc_b'
              exact ((finIdxOf_eq_none_iff.mp hi) ((mem_pPairs ws (s, b)).mpr hsrc_b)).elim
          · rfl
        | some i =>
          have hi_eq : (pPairs ws)[i] = (s, b) := finIdxOf_eq_some hi
          change (∑ a : Fin 64, ∑ j : Fin (pDim ws),
            if pAct ws a j = some i then x.val a * v.vec j else 0) =
            ∑ a : Fin 64, ∑ b' : Fin 64,
              if mul64 a b' = some b then x.val a * (match pIdxOf ws s b' with | some j => v.vec j | none => 0) else 0
          refine Finset.sum_congr rfl fun a _ => ?_
          symm
          trans ∑ b' : Fin 64, ∑ j : Fin (pDim ws),
            if pIdxOf ws s b' = some j then
              if mul64 a b' = some b then x.val a * v.vec j else 0
            else 0
          · refine Finset.sum_congr rfl fun b' _ => ?_
            cases hj : pIdxOf ws s b' with
            | none => simp
            | some j =>
              rw [Finset.sum_eq_single j]
              · simp
              · intro j' _ hne; simp [Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hs : (pPairs ws)[j].1 = s
            · rw [Finset.sum_eq_single (pPairs ws)[j].2]
              · have hget : pIdxOf ws s (pPairs ws)[j].2 = some j := by
                  rw [← hs]; exact finIdxOf_get (pPairs_nodup ws) j
                rw [if_pos hget]
                have hiff : mul64 a (pPairs ws)[j].2 = some b ↔ pAct ws a j = some i := by
                  unfold pAct
                  constructor
                  · intro hm; rw [hm, Option.bind_some, hs, hi]
                  · intro hp
                    cases hm : mul64 a (pPairs ws)[j].2 with
                    | none => rw [hm] at hp; exact absurd hp (by simp)
                    | some b'' =>
                      simp only [hm, Option.bind_some] at hp
                      have hpair := finIdxOf_eq_some hp
                      rw [hi_eq] at hpair
                      rw [(Prod.mk.inj hpair).2]
                by_cases hm : mul64 a (pPairs ws)[j].2 = some b
                · rw [if_pos hm, if_pos (hiff.mp hm)]
                · rw [if_neg hm, if_neg (fun hp => hm (hiff.mpr hp))]
              · intro b' _ hb'
                rw [if_neg]; intro hget
                exact hb' (Prod.mk.inj (finIdxOf_eq_some hget)).2.symm
              · intro h; exact (h (Finset.mem_univ _)).elim
            · have hp_ne : pAct ws a j ≠ some i := by
                unfold pAct
                cases hm : mul64 a (pPairs ws)[j].2 with
                | none => simp
                | some b'' =>
                  simp only [Option.bind_some]
                  intro hp
                  have hpair := finIdxOf_eq_some hp
                  rw [hi_eq] at hpair
                  exact hs (Prod.mk.inj hpair).1.symm
              rw [if_neg hp_ne]
              apply Finset.sum_eq_zero; intro b' _
              rw [if_neg]; intro hget
              exact hs (Prod.mk.inj (finIdxOf_eq_some hget)).1 }
  let π : FreeB0 ws.length →ₗ[B0] MonoCarrier (projMono ws) :=
    { toFun := fun u => ⟨fun i => (u.val (pPairs ws)[i].1).val (pPairs ws)[i].2⟩
      map_add' := fun _ _ => MonoCarrier.ext fun _ => rfl
      map_smul' := fun x u => by
        apply MonoCarrier.ext; intro i
        change (x * u.val (pPairs ws)[i].1).val (pPairs ws)[i].2 =
          ∑ a : Fin 64, ∑ j : Fin (pDim ws),
            if pAct ws a j = some i then x.val a * (u.val (pPairs ws)[j].1).val (pPairs ws)[j].2 else 0
        change (∑ a : Fin 64, ∑ b' : Fin 64,
          if mul64 a b' = some (pPairs ws)[i].2 then x.val a * (u.val (pPairs ws)[i].1).val b' else 0) = _
        refine Finset.sum_congr rfl fun a _ => ?_
        trans ∑ b' : Fin 64, ∑ j : Fin (pDim ws),
          if pIdxOf ws (pPairs ws)[i].1 b' = some j then
            if mul64 a b' = some (pPairs ws)[i].2 then x.val a * (u.val (pPairs ws)[j].1).val (pPairs ws)[j].2 else 0
          else 0
        · refine Finset.sum_congr rfl fun b' _ => ?_
          by_cases hm : mul64 a b' = some (pPairs ws)[i].2
          · have hsrc' : srcB b' = ws[(pPairs ws)[i].1] :=
              (mul64_src_tgt hm).2.1.symm.trans (pPairs_src ws i)
            have hmem' : ((pPairs ws)[i].1, b') ∈ pPairs ws := (mem_pPairs ws _).mpr hsrc'
            obtain ⟨j, hj⟩ : ∃ j, pIdxOf ws (pPairs ws)[i].1 b' = some j := by
              cases hc : pIdxOf ws (pPairs ws)[i].1 b' with
              | none => exact ((finIdxOf_eq_none_iff.mp hc) hmem').elim
              | some j => exact ⟨j, rfl⟩
            have hj_eq : (pPairs ws)[j] = ((pPairs ws)[i].1, b') := finIdxOf_eq_some hj
            rw [if_pos hm, Finset.sum_eq_single j]
            · rw [if_pos hj, if_pos hm, hj_eq]
            · intro j' _ hne; rw [if_neg (by rw [hj]; exact fun h => hne (Option.some.inj h).symm)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [if_neg hm]; symm; apply Finset.sum_eq_zero; intro j _
            by_cases h1 : pIdxOf ws (pPairs ws)[i].1 b' = some j
            · rw [if_pos h1, if_neg hm]
            · rw [if_neg h1]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hs : (pPairs ws)[j].1 = (pPairs ws)[i].1
          · rw [Finset.sum_eq_single (pPairs ws)[j].2]
            · have hget : pIdxOf ws (pPairs ws)[i].1 (pPairs ws)[j].2 = some j := by
                rw [← hs]; exact finIdxOf_get (pPairs_nodup ws) j
              rw [if_pos hget]
              have hiff : mul64 a (pPairs ws)[j].2 = some (pPairs ws)[i].2 ↔ pAct ws a j = some i := by
                unfold pAct
                constructor
                · intro hm; rw [hm, Option.bind_some, hs]; exact finIdxOf_get (pPairs_nodup ws) i
                · intro hp
                  cases hm : mul64 a (pPairs ws)[j].2 with
                  | none => rw [hm] at hp; exact absurd hp (by simp)
                  | some b'' =>
                    rw [hm, Option.bind_some] at hp
                    have hpair := finIdxOf_eq_some hp
                    exact congrArg some (Prod.mk.inj hpair).2.symm
              by_cases hm : mul64 a (pPairs ws)[j].2 = some (pPairs ws)[i].2
              · rw [if_pos hm, if_pos (hiff.mp hm)]
              · rw [if_neg hm, if_neg (fun hp => hm (hiff.mpr hp))]
            · intro b' _ hb'; rw [if_neg]; intro hget
              exact hb' (Prod.mk.inj (finIdxOf_eq_some hget)).2.symm
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hp_ne : pAct ws a j ≠ some i := by
              unfold pAct
              cases hm : mul64 a (pPairs ws)[j].2 with
              | none => simp
              | some b'' =>
                simp only [Option.bind_some]; intro hp
                exact hs (Prod.mk.inj (finIdxOf_eq_some hp)).1.symm
            rw [if_neg hp_ne]; apply Finset.sum_eq_zero; intro b' _
            rw [if_neg]; intro hget; exact hs (Prod.mk.inj (finIdxOf_eq_some hget)).1 }
  let ι_hom : projMod ws ⟶ ofB0 (FreeB0 ws.length) :=
    ModuleCat.ofHom { toFun := ι, map_add' := ι.map_add, map_smul' := fun b x => ι.map_smul (eB b) x }
  let π_hom : ofB0 (FreeB0 ws.length) ⟶ projMod ws :=
    ModuleCat.ofHom { toFun := π, map_add' := π.map_add, map_smul' := fun b x => π.map_smul (eB b) x }
  have hcomp : ι_hom ≫ π_hom = 𝟙 (projMod ws) := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; apply MonoCarrier.ext; intro i
    change (match pIdxOf ws (pPairs ws)[i].1 (pPairs ws)[i].2 with | some j => v.vec j | none => 0) = v.vec i
    rw [show pIdxOf ws (pPairs ws)[i].1 (pPairs ws)[i].2 = some i from finIdxOf_get (pPairs_nodup ws) i]
  exact
    { factors := fun {E X} f e _ => by
        obtain ⟨h, hh⟩ := (projective_FreeB0 ws.length).factors (π_hom ≫ f) e
        refine ⟨ι_hom ≫ h, ?_⟩
        rw [Category.assoc, hh, ← Category.assoc, hcomp, Category.id_comp] }

/-- Generator index of summand `s` inside `pPairs ws` (corresponds to `(s, id64 ws[s])`). -/
lemma id64_mem_pPairs (ws : List (Fin 16)) (s : Fin ws.length) :
    (s, id64 ws[s]) ∈ pPairs ws := by
  rw [mem_pPairs]
  have h : ∀ w : Fin 16, srcB (id64 w) = w := by decide
  exact h ws[s]

lemma pIdxOf_id64_exists (ws : List (Fin 16)) (s : Fin ws.length) :
    ∃ i : Fin (pDim ws), pIdxOf ws s (id64 ws[s]) = some i := by
  cases h : pIdxOf ws s (id64 ws[s]) with
  | none => exact ((finIdxOf_eq_none_iff.mp h) (id64_mem_pPairs ws s)).elim
  | some i => exact ⟨i, rfl⟩

noncomputable def pGenIdx (ws : List (Fin 16)) (s : Fin ws.length) : Fin (pDim ws) :=
  Classical.choose (pIdxOf_id64_exists ws s)

lemma pGenIdx_spec (ws : List (Fin 16)) (s : Fin ws.length) :
    (pPairs ws)[pGenIdx ws s] = (s, id64 ws[s]) :=
  finIdxOf_eq_some (Classical.choose_spec (pIdxOf_id64_exists ws s))

lemma eB_hom_val_eq_zero_of_tgt_ne (ws : List (Fin 16))
    (f : projMod ws ⟶ ModuleCat.of B_alg B_alg) (s : Fin ws.length) (x : Fin 64)
    (hne : tgtB x ≠ ws[s]) :
    (eB (f (MonoCarrier.basis (pGenIdx ws s)))).val x = 0 := by
  have hsmul : eB.symm (B0.single (id64 ws[s]) 1) •
      (MonoCarrier.basis (pGenIdx ws s) : MonoCarrier (projMono ws)) =
      MonoCarrier.basis (pGenIdx ws s) := by
    rw [MonoCarrier.smul_B_alg, AlgEquiv.apply_symm_apply, MonoCarrier.single_smul_basis]
    have hp : pAct ws (id64 ws[s]) (pGenIdx ws s) = some (pGenIdx ws s) := by
      unfold pAct; rw [pGenIdx_spec, mul64_id64_left]
      have h1 : ∀ w : Fin 16, tgtB (id64 w) = w := by decide
      rw [h1, if_pos rfl, Option.bind_some]
      have := pGenIdx_spec ws s; rw [← this]; exact finIdxOf_get (pPairs_nodup ws) _
    dsimp only [projMono]
    rw [hp]; rfl
  have hfix : B0.single (id64 ws[s]) 1 * eB (f (MonoCarrier.basis (pGenIdx ws s))) =
      eB (f (MonoCarrier.basis (pGenIdx ws s))) := by
    have hf1 : f.hom (eB.symm (B0.single (id64 ws[s]) 1) • MonoCarrier.basis (pGenIdx ws s)) =
        eB.symm (B0.single (id64 ws[s]) 1) • f.hom (MonoCarrier.basis (pGenIdx ws s)) :=
      f.hom.map_smul _ _
    rw [hsmul] at hf1
    have hf2 := congrArg eB hf1
    rw [smul_eq_mul, map_mul eB, AlgEquiv.apply_symm_apply] at hf2
    exact hf2.symm
  rw [← hfix, B0.single_id64_mul_val, if_neg hne]

lemma proj_basis_eq_smul_gen (ws : List (Fin 16)) (i : Fin (pDim ws)) :
    (MonoCarrier.basis i : MonoCarrier (projMono ws)) =
      B0.single (pPairs ws)[i].2 1 • MonoCarrier.basis (pGenIdx ws (pPairs ws)[i].1) := by
  rw [MonoCarrier.single_smul_basis]
  have hp : pAct ws (pPairs ws)[i].2 (pGenIdx ws (pPairs ws)[i].1) = some i := by
    unfold pAct
    rw [pGenIdx_spec, mul64_id64_right, if_pos (pPairs_src ws i), Option.bind_some]
    exact finIdxOf_get (pPairs_nodup ws) i
  dsimp only [projMono]
  rw [hp]; rfl

/-- Right `B0`-action on `Fin (hDim ws) → F2` via `hRightAct`. -/
def hRightSmul (ws : List (Fin 16)) (y : Fin (hDim ws) → F2) (x : B0) : Fin (hDim ws) → F2 :=
  fun j' => ∑ j : Fin (hDim ws), ∑ b : Fin 64,
    if hRightAct ws j b = some j' then y j * x.val b else 0

lemma hRightSmul_single (ws : List (Fin 16)) (y : Fin (hDim ws) → F2) (b : Fin 64) (j' : Fin (hDim ws)) :
    hRightSmul ws y (B0.single b 1) j' =
      ∑ j : Fin (hDim ws), if hRightAct ws j b = some j' then y j else 0 := by
  unfold hRightSmul
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [show (B0.single b 1).val b = 1 from Pi.single_eq_same b 1, mul_one]
  · intro b' _ hb'
    rw [show (B0.single b 1).val b' = 0 from Pi.single_eq_of_ne hb' 1, mul_zero, ite_self]
  · intro hb; exact (hb (Finset.mem_univ _)).elim

/-- Helper definitions for `homEquivProj`. -/
noncomputable def homEquivProj_toF (ws : List (Fin 16))
    (f : projMod ws ⟶ ModuleCat.of B_alg B_alg) : Fin (hDim ws) → F2 :=
  fun j => (eB (f (MonoCarrier.basis (pGenIdx ws (hPairs ws)[j].1)))).val (hPairs ws)[j].2

def homEquivProj_hElem (ws : List (Fin 16)) (y : Fin (hDim ws) → F2) (s : Fin ws.length) : B0 :=
  ⟨fun b => match hIdxOf ws s b with | some j => y j | none => 0⟩

lemma homEquivProj_hElem_left_id (ws : List (Fin 16)) (y : Fin (hDim ws) → F2) (s : Fin ws.length) :
    B0.single (id64 ws[s]) 1 * homEquivProj_hElem ws y s = homEquivProj_hElem ws y s := by
  apply B0.ext; intro b
  rw [B0.single_id64_mul_val]
  cases hj : hIdxOf ws s b with
  | none =>
    change (if tgtB b = ws[s] then (match hIdxOf ws s b with | some j => y j | none => 0) else 0) =
      (match hIdxOf ws s b with | some j => y j | none => 0)
    rw [hj]; simp
  | some j =>
    have htgt : tgtB b = ws[s] := by
      have hpair := finIdxOf_eq_some hj
      have h1 := (Prod.mk.inj hpair).1
      have h2 := (Prod.mk.inj hpair).2
      have ht := hPairs_tgt ws j
      rw [← h2, ← h1]; exact ht
    rw [if_pos htgt]

def homEquivProj_ofFB0 (ws : List (Fin 16)) (y : Fin (hDim ws) → F2) :
    MonoCarrier (projMono ws) →ₗ[B0] B0 where
  toFun v := ∑ i : Fin (pDim ws), v.vec i • (B0.single (pPairs ws)[i].2 1 * homEquivProj_hElem ws y (pPairs ws)[i].1)
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by change (u.vec i + v.vec i) • _ = _; rw [add_smul]
  map_smul' x v := by
    change (∑ i : Fin (pDim ws), (x • v).vec i • (B0.single (pPairs ws)[i].2 1 * homEquivProj_hElem ws y (pPairs ws)[i].1)) =
      x * ∑ i : Fin (pDim ws), v.vec i • (B0.single (pPairs ws)[i].2 1 * homEquivProj_hElem ws y (pPairs ws)[i].1)
    rw [Finset.mul_sum]
    have hvec : ∀ i : Fin (pDim ws), (x • v).vec i =
        ∑ a : Fin 64, ∑ j : Fin (pDim ws), if pAct ws a j = some i then x.val a * v.vec j else 0 :=
      fun _ => rfl
    simp only [hvec, Finset.sum_smul]
    rw [Finset.sum_comm]; trans ∑ a : Fin 64, ∑ j : Fin (pDim ws),
      x.val a • (v.vec j • (B0.single a 1 * (B0.single (pPairs ws)[j].2 1 * homEquivProj_hElem ws y (pPairs ws)[j].1)))
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, B0.single_mul_single]
      cases hm : mul64 a (pPairs ws)[j].2 with
      | none =>
        simp only [zero_mul, smul_zero]
        apply Finset.sum_eq_zero; intro i _
        have hp : pAct ws a j = none := by unfold pAct; rw [hm]; rfl
        rw [if_neg (by rw [hp]; simp), zero_smul]
      | some b' =>
        have hsrc' : srcB b' = ws[(pPairs ws)[j].1] := (mul64_src_tgt hm).2.1.trans (pPairs_src ws j)
        obtain ⟨i0, hi0⟩ : ∃ i0, pIdxOf ws (pPairs ws)[j].1 b' = some i0 := by
          cases hc : pIdxOf ws (pPairs ws)[j].1 b' with
          | none => exact ((finIdxOf_eq_none_iff.mp hc) ((mem_pPairs ws _).mpr hsrc')).elim
          | some i0 => exact ⟨i0, rfl⟩
        have hi0_eq : (pPairs ws)[i0] = ((pPairs ws)[j].1, b') := finIdxOf_eq_some hi0
        have hp : pAct ws a j = some i0 := by unfold pAct; rw [hm, Option.bind_some, hi0]
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hp, hi0_eq, one_mul, smul_smul]
        · intro i _ hi; rw [if_neg (by rw [hp]; exact fun h => hi (Option.some.inj h).symm), zero_smul]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm]
      trans v.vec j • ∑ a : Fin 64,
        x.val a • (B0.single a 1 * (B0.single (pPairs ws)[j].2 1 * homEquivProj_hElem ws y (pPairs ws)[j].1))
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => smul_comm (x.val a) (v.vec j) _
      · apply congrArg (v.vec j • ·)
        conv_rhs => rw [B0.eq_sum_single x]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← smul_mul_assoc, B0.smul_single, mul_one]

noncomputable def homEquivProj_ofF (ws : List (Fin 16)) (y : Fin (hDim ws) → F2) :
    projMod ws ⟶ ModuleCat.of B_alg B_alg :=
  ModuleCat.ofHom
    { toFun := fun v => eB.symm (homEquivProj_ofFB0 ws y v)
      map_add' := fun u v => by rw [map_add, map_add]
      map_smul' := fun b v => by
        change eB.symm (homEquivProj_ofFB0 ws y (eB b • v)) = b * eB.symm (homEquivProj_ofFB0 ws y v)
        rw [LinearMap.map_smul, smul_eq_mul, map_mul, AlgEquiv.symm_apply_apply] }

lemma homEquivProj_left_inv (ws : List (Fin 16)) (f : projMod ws ⟶ ModuleCat.of B_alg B_alg) :
    homEquivProj_ofF ws (homEquivProj_toF ws f) = f := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
  have hv : v = ∑ i : Fin (pDim ws), (eB.symm (B0.single (pPairs ws)[i].2 (v.vec i))) •
      (MonoCarrier.basis (pGenIdx ws (pPairs ws)[i].1) : MonoCarrier (projMono ws)) := by
    apply MonoCarrier.ext; intro r
    rw [MonoCarrier.sum_vec]
    rw [Finset.sum_eq_single r]
    · rw [MonoCarrier.smul_B_alg, AlgEquiv.apply_symm_apply, MonoCarrier.single_smul_basis]
      have hp : pAct ws (pPairs ws)[r].2 (pGenIdx ws (pPairs ws)[r].1) = some r := by
        unfold pAct; rw [pGenIdx_spec, mul64_id64_right, if_pos (pPairs_src ws r), Option.bind_some]
        exact finIdxOf_get (pPairs_nodup ws) r
      dsimp only [projMono]
      rw [hp]; dsimp only; exact (Pi.single_eq_same (M := fun _ => F2) r (v.vec r)).symm
    · intro i _ hi
      rw [MonoCarrier.smul_B_alg, AlgEquiv.apply_symm_apply, MonoCarrier.single_smul_basis]
      have hp : pAct ws (pPairs ws)[i].2 (pGenIdx ws (pPairs ws)[i].1) = some i := by
        unfold pAct; rw [pGenIdx_spec, mul64_id64_right, if_pos (pPairs_src ws i), Option.bind_some]
        exact finIdxOf_get (pPairs_nodup ws) i
      dsimp only [projMono]
      rw [hp]; dsimp only; exact Pi.single_eq_of_ne (M := fun _ => F2) (Ne.symm hi) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfv : f.hom v = f.hom (∑ i : Fin (pDim ws), (eB.symm (B0.single (pPairs ws)[i].2 (v.vec i))) •
      (MonoCarrier.basis (pGenIdx ws (pPairs ws)[i].1) : MonoCarrier (projMono ws))) := congrArg f.hom hv
  change eB.symm (homEquivProj_ofFB0 ws (homEquivProj_toF ws f) v) = f.hom v
  rw [hfv, map_sum f.hom]
  apply eB.injective
  rw [AlgEquiv.apply_symm_apply, map_sum eB]
  change (∑ i : Fin (pDim ws), v.vec i • (B0.single (pPairs ws)[i].2 1 * homEquivProj_hElem ws (homEquivProj_toF ws f) (pPairs ws)[i].1)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, map_mul eB, AlgEquiv.apply_symm_apply]
  have hge : homEquivProj_hElem ws (homEquivProj_toF ws f) (pPairs ws)[i].1 =
      eB (f (MonoCarrier.basis (pGenIdx ws (pPairs ws)[i].1))) := by
    apply B0.ext; intro b
    change (match hIdxOf ws (pPairs ws)[i].1 b with | some j => homEquivProj_toF ws f j | none => 0) = _
    cases hj : hIdxOf ws (pPairs ws)[i].1 b with
    | some j =>
      have hj_eq := finIdxOf_eq_some hj
      dsimp only [homEquivProj_toF]; rw [hj_eq]
    | none =>
      have htgt_ne : tgtB b ≠ ws[(pPairs ws)[i].1] := fun h =>
        (finIdxOf_eq_none_iff.mp hj) ((mem_hPairs ws _).mpr h)
      exact (eB_hom_val_eq_zero_of_tgt_ne ws f (pPairs ws)[i].1 b htgt_ne).symm
  rw [hge, ← smul_mul_assoc, B0.smul_single, mul_one]

lemma homEquivProj_right_inv (ws : List (Fin 16)) (y : Fin (hDim ws) → F2) :
    homEquivProj_toF ws (homEquivProj_ofF ws y) = y := by
  funext j
  have hof : ∀ v, (homEquivProj_ofF ws y) v = eB.symm (homEquivProj_ofFB0 ws y v) := fun _ => rfl
  dsimp only [homEquivProj_toF]
  rw [hof, AlgEquiv.apply_symm_apply]
  change (∑ i : Fin (pDim ws),
    Pi.single (M := fun _ => F2) (pGenIdx ws (hPairs ws)[j].1) 1 i •
      (B0.single (pPairs ws)[i].2 1 * homEquivProj_hElem ws y (pPairs ws)[i].1)).val (hPairs ws)[j].2 = y j
  rw [Finset.sum_eq_single (pGenIdx ws (hPairs ws)[j].1)]
  · rw [Pi.single_eq_same, one_smul, pGenIdx_spec, homEquivProj_hElem_left_id]
    change (match hIdxOf ws (hPairs ws)[j].1 (hPairs ws)[j].2 with | some j' => y j' | none => 0) = y j
    rw [show hIdxOf ws (hPairs ws)[j].1 (hPairs ws)[j].2 = some j from finIdxOf_get (hPairs_nodup ws) j]
  · intro i _ hi; rw [Pi.single_eq_of_ne hi, zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Canonical `F2`-linear equivalence `(projMod ws ⟶ B) ≃ₗ[F2] (Fin (hDim ws) → F2)`
intertwining right multiplication on `B` with `hRightSmul ws`. -/
noncomputable def homEquivProj (ws : List (Fin 16)) :
    (projMod ws ⟶ ModuleCat.of B_alg B_alg) ≃ₗ[F2] (Fin (hDim ws) → F2) where
  toFun := homEquivProj_toF ws
  invFun := homEquivProj_ofF ws
  left_inv := homEquivProj_left_inv ws
  right_inv := homEquivProj_right_inv ws
  map_add' f g := funext fun j => by
    dsimp only [homEquivProj_toF]
    have hfg : (f + g) (MonoCarrier.basis (pGenIdx ws (hPairs ws)[j].1)) =
        f (MonoCarrier.basis (pGenIdx ws (hPairs ws)[j].1)) +
        g (MonoCarrier.basis (pGenIdx ws (hPairs ws)[j].1)) := rfl
    rw [hfg, map_add eB]; rfl
  map_smul' c f := funext fun j => by
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · dsimp only [homEquivProj_toF]
      have h0 : ((0 : F2) • f) (MonoCarrier.basis (pGenIdx ws (hPairs ws)[j].1)) = 0 := by
        rw [zero_smul]; rfl
      rw [h0, map_zero eB]; change (0 : F2) = (0 : F2) * _; simp
    · dsimp only [homEquivProj_toF]
      have h1 : ((1 : F2) • f) (MonoCarrier.basis (pGenIdx ws (hPairs ws)[j].1)) =
          f (MonoCarrier.basis (pGenIdx ws (hPairs ws)[j].1)) := by
        rw [one_smul]
      rw [h1]; change _ = (1 : F2) * _; simp; rfl

lemma homEquivProj_rightMul (ws : List (Fin 16)) (f : projMod ws ⟶ ModuleCat.of B_alg B_alg) (b : B_alg) :
    homEquivProj ws (f ≫ rightMulHom B_alg b) = hRightSmul ws (homEquivProj ws f) (eB b) := by
  funext j'
  change (eB (f _ * b)).val (hPairs ws)[j'].2 =
    ∑ j : Fin (hDim ws), ∑ a : Fin 64,
      if hRightAct ws j a = some j' then (eB (f _)).val (hPairs ws)[j].2 * (eB b).val a else 0
  rw [map_mul]
  change (∑ x : Fin 64, ∑ a : Fin 64,
    if mul64 x a = some (hPairs ws)[j'].2 then (eB (f _)).val x * (eB b).val a else 0) = _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  trans ∑ x : Fin 64, ∑ j : Fin (hDim ws),
    if hIdxOf ws (hPairs ws)[j'].1 x = some j then
      if mul64 x a = some (hPairs ws)[j'].2 then
        (eB (f (MonoCarrier.basis (pGenIdx ws (hPairs ws)[j].1)))).val (hPairs ws)[j].2 * (eB b).val a
      else 0
    else 0
  · refine Finset.sum_congr rfl fun x _ => ?_
    cases hj : hIdxOf ws (hPairs ws)[j'].1 x with
    | none =>
      have htgt_ne : tgtB x ≠ ws[(hPairs ws)[j'].1] := fun h =>
        (finIdxOf_eq_none_iff.mp hj) ((mem_hPairs ws _).mpr h)
      rw [eB_hom_val_eq_zero_of_tgt_ne ws f _ _ htgt_ne, zero_mul, ite_self]
      symm; apply Finset.sum_eq_zero; intro j _; rw [if_neg (by simp)]
    | some j =>
      have hj_eq := finIdxOf_eq_some hj
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl, hj_eq]
      · intro j2 _ hne; rw [if_neg (fun h => hne (Option.some.inj h).symm)]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : (hPairs ws)[j].1 = (hPairs ws)[j'].1
    · rw [Finset.sum_eq_single (hPairs ws)[j].2]
      · have hget : hIdxOf ws (hPairs ws)[j'].1 (hPairs ws)[j].2 = some j := by
          rw [← hs]; exact finIdxOf_get (hPairs_nodup ws) j
        rw [if_pos hget]
        have hiff : mul64 (hPairs ws)[j].2 a = some (hPairs ws)[j'].2 ↔ hRightAct ws j a = some j' := by
          unfold hRightAct
          constructor
          · intro hm; rw [hm, Option.bind_some, hs]; exact finIdxOf_get (hPairs_nodup ws) j'
          · intro hp
            cases hm : mul64 (hPairs ws)[j].2 a with
            | none => rw [hm] at hp; exact absurd hp (by simp)
            | some b' =>
              rw [hm, Option.bind_some] at hp
              exact congrArg some (Prod.mk.inj (finIdxOf_eq_some hp)).2.symm
        by_cases hm : mul64 (hPairs ws)[j].2 a = some (hPairs ws)[j'].2
        · rw [if_pos hm, if_pos (hiff.mp hm)]
        · rw [if_neg hm, if_neg (fun hp => hm (hiff.mpr hp))]
      · intro x _ hx; rw [if_neg]; intro hget
        exact hx (Prod.mk.inj (finIdxOf_eq_some hget)).2.symm
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hp_ne : hRightAct ws j a ≠ some j' := by
        unfold hRightAct
        cases hm : mul64 (hPairs ws)[j].2 a with
        | none => simp
        | some b' =>
          simp only [Option.bind_some]; intro hp
          exact hs (Prod.mk.inj (finIdxOf_eq_some hp)).1.symm
      rw [if_neg hp_ne]; apply Finset.sum_eq_zero; intro x _
      rw [if_neg]; intro hget; exact hs (Prod.mk.inj (finIdxOf_eq_some hget)).1

/-! ### Lifting `B0`-Linear Maps from `projMod ws` and Matrix Checkers -/

noncomputable def liftProj {d : ℕ} (ws : List (Fin 16)) (M : MonoMod d)
    (gens : Fin ws.length → MonoCarrier M)
    (_hgens : ∀ s, B0.single (id64 ws[s]) 1 • gens s = gens s) :
    MonoCarrier (projMono ws) →ₗ[B0] MonoCarrier M where
  toFun v := ∑ i : Fin (pDim ws), v.vec i • (B0.single (pPairs ws)[i].2 1 • gens (pPairs ws)[i].1)
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      change (u.vec i + v.vec i) • _ = _; exact add_smul _ _ _
  map_smul' x v := by
    have hvec : ∀ i : Fin (pDim ws), (x • v).vec i =
        ∑ a : Fin 64, ∑ j : Fin (pDim ws), if pAct ws a j = some i then x.val a * v.vec j else 0 :=
      fun _ => rfl
    have hF2 : ∀ (c : F2) (b : Fin 64) (u : MonoCarrier M),
        c • (B0.single b 1 • u) = B0.single b c • u := by
      intro c b u; apply MonoCarrier.ext; intro r
      change c * (B0.single b 1 • u).vec r = _
      rw [MonoCarrier.smul_vec_single, Finset.mul_sum]
      change _ = ∑ b' : Fin 64, ∑ c' : Fin d,
        if M.act b' c' = some r then Pi.single (M := fun _ => F2) b c b' * u.vec c' else 0
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun c' _ => by rw [Pi.single_eq_same]; split_ifs <;> ring
      · intro b' _ hb'; apply Finset.sum_eq_zero; intro c' _; rw [Pi.single_eq_of_ne hb', zero_mul, ite_self]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [hF2, hvec]
    trans ∑ a : Fin 64, ∑ j : Fin (pDim ws),
      B0.single a (x.val a) • (B0.single (pPairs ws)[j].2 (v.vec j) • gens (pPairs ws)[j].1)
    · have hsum_s : ∀ (i : Fin (pDim ws)),
          B0.single (pPairs ws)[i].2
            (∑ a : Fin 64, ∑ j : Fin (pDim ws), if pAct ws a j = some i then x.val a * v.vec j else 0) •
            gens (pPairs ws)[i].1 =
          ∑ a : Fin 64, ∑ j : Fin (pDim ws),
            if pAct ws a j = some i then
              B0.single (pPairs ws)[i].2 (x.val a * v.vec j) • gens (pPairs ws)[i].1
            else 0 := by
        intro i
        have hb : B0.single (pPairs ws)[i].2
            (∑ a : Fin 64, ∑ j : Fin (pDim ws), if pAct ws a j = some i then x.val a * v.vec j else 0) =
            ∑ a : Fin 64, ∑ j : Fin (pDim ws),
              if pAct ws a j = some i then B0.single (pPairs ws)[i].2 (x.val a * v.vec j) else 0 := by
          apply B0.ext; intro k; simp only [B0.sum_val]
          by_cases hk : k = (pPairs ws)[i].2
          · subst hk
            change Pi.single (M := fun _ => F2) _ _ _ = ∑ a : Fin 64, ∑ j : Fin (pDim ws),
              (if pAct ws a j = some i then B0.single (pPairs ws)[i].2 (x.val a * v.vec j) else 0).val (pPairs ws)[i].2
            rw [Pi.single_eq_same]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · exact (Pi.single_eq_same (M := fun _ => F2) (pPairs ws)[i].2 (x.val a * v.vec j)).symm
            · rfl
          · change Pi.single (M := fun _ => F2) _ _ k = _
            rw [Pi.single_eq_of_ne hk]; symm
            apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro j _
            split_ifs
            · exact Pi.single_eq_of_ne (M := fun _ => F2) hk _
            · rfl
        rw [hb, Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      simp only [hsum_s]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_smul, B0.single_mul_single]
      cases hm : mul64 a (pPairs ws)[j].2 with
      | none =>
        simp only [zero_smul]
        apply Finset.sum_eq_zero; intro i _
        have hp : pAct ws a j = none := by unfold pAct; rw [hm]; rfl
        rw [hp]; simp
      | some b' =>
        have hsrc' : srcB b' = ws[(pPairs ws)[j].1] := (mul64_src_tgt hm).2.1.trans (pPairs_src ws j)
        obtain ⟨i0, hi0⟩ : ∃ i0, pIdxOf ws (pPairs ws)[j].1 b' = some i0 := by
          cases hc : pIdxOf ws (pPairs ws)[j].1 b' with
          | none => exact ((finIdxOf_eq_none_iff.mp hc) ((mem_pPairs ws _).mpr hsrc')).elim
          | some i0 => exact ⟨i0, rfl⟩
        have hi0_eq : (pPairs ws)[i0] = ((pPairs ws)[j].1, b') := finIdxOf_eq_some hi0
        have hp : pAct ws a j = some i0 := by unfold pAct; rw [hm, Option.bind_some, hi0]
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hp, hi0_eq]
        · intro i _ hi; rw [if_neg (by rw [hp]; exact fun h => hi (Option.some.inj h).symm)]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_comm, RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [B0.eq_sum_single x]
      rw [Finset.sum_smul]

/-- Matrix of `liftProj` on basis vector `i`: `col(i) = B0.single (pPairs ws)[i].2 1 • gens (pPairs ws)[i].1`. -/
lemma liftProj_eq_mulVec {d : ℕ} (ws : List (Fin 16)) (M : MonoMod d)
    (gens : Fin ws.length → MonoCarrier M)
    (hgens : ∀ s, B0.single (id64 ws[s]) 1 • gens s = gens s)
    (Mat : List ℕ)
    (hmat : ∀ (r : Fin d) (i : Fin (pDim ws)),
      (B0.single (pPairs ws)[i].2 1 • gens (pPairs ws)[i].1).vec r = b2z (bmAt Mat r.1 i.1))
    (v : MonoCarrier (projMono ws)) :
    (liftProj ws M gens hgens v).vec = (toMat d (pDim ws) Mat).mulVec v.vec := by
  funext r
  change (∑ i : Fin (pDim ws), v.vec i • (B0.single (pPairs ws)[i].2 1 • gens (pPairs ws)[i].1)).vec r =
    ∑ i : Fin (pDim ws), b2z (bmAt Mat r.1 i.1) * v.vec i
  rw [MonoCarrier.sum_vec]
  refine Finset.sum_congr rfl fun i _ => ?_
  change v.vec i * (B0.single (pPairs ws)[i].2 1 • gens (pPairs ws)[i].1).vec r = _
  rw [hmat r i, mul_comm]

def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ && allFin n fun i => f i.castSucc

lemma allFin_eq_true {n : ℕ} {f : Fin n → Bool} (h : allFin n f = true) :
    ∀ i : Fin n, f i = true := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true] at h
    intro i
    by_cases hi : i.1 = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      subst this; exact h.1
    · have := ih h.2 ⟨i.1, by omega⟩
      simpa [Fin.castSucc] using this

def xorFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f ⟨n, Nat.lt_succ_self n⟩) (xorFin n fun i => f i.castSucc)

lemma b2z_xorFin (n : ℕ) (f : Fin n → Bool) :
    b2z (xorFin n f) = ∑ i : Fin n, b2z (f i) := by
  induction n with
  | zero => simp [xorFin, b2z]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, xorFin, b2z_xor, ih, add_comm]
    rfl

/-- Generator vectors specified by a `ws.length × d` bitmask matrix `G`. -/
def gensOfBM {d : ℕ} (ws : List (Fin 16)) (M : MonoMod d) (G : List ℕ) :
    Fin ws.length → MonoCarrier M :=
  fun s => ⟨fun c => b2z (bmAt G s.1 c.1)⟩

def checkGens {d : ℕ} (ws : List (Fin 16)) (M : MonoMod d) (G : List ℕ) : Bool :=
  allFin ws.length fun s =>
    allFin d fun c => !(bmAt G s.1 c.1) || decide (M.vert c = ws[s])

lemma gensOfBM_fixed {d : ℕ} (ws : List (Fin 16)) (M : MonoMod d) (G : List ℕ)
    (h : checkGens ws M G = true) (s : Fin ws.length) :
    B0.single (id64 ws[s]) 1 • gensOfBM ws M G s = gensOfBM ws M G s := by
  apply MonoCarrier.ext; intro r
  rw [MonoCarrier.smul_vec_single]
  have hr : ∀ c : Fin d, M.act (id64 ws[s]) c = if M.vert c = ws[s] then some c else none :=
    M.h_id ws[s]
  rw [Finset.sum_eq_single r]
  · rw [hr r]
    by_cases hbm : bmAt G s.1 r.1 = true
    · have hchk := allFin_eq_true (allFin_eq_true h s) r
      simp only [hbm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hchk
      rw [if_pos hchk, if_pos rfl]
    · simp only [Bool.not_eq_true] at hbm
      change (if _ then b2z (bmAt G s.1 r.1) else 0) = b2z (bmAt G s.1 r.1)
      rw [hbm, b2z_false, ite_self]
  · intro c _ hc
    rw [hr c]
    by_cases hvc : M.vert c = ws[s]
    · rw [if_pos hvc, if_neg (fun h => hc (Option.some.inj h))]
    · rw [if_neg hvc]; simp
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

def checkLiftMat {d : ℕ} (ws : List (Fin 16)) (M : MonoMod d) (G Mat : List ℕ) : Bool :=
  allFin d fun r =>
    allFin (pDim ws) fun i =>
      let pair := (pPairs ws)[i]
      xorFin d (fun c => decide (M.act pair.2 c = some r) && bmAt G pair.1.1 c.1) == bmAt Mat r.1 i.1

lemma liftProj_gensOfBM_eq_mulVec {d : ℕ} (ws : List (Fin 16)) (M : MonoMod d) (G Mat : List ℕ)
    (hg : checkGens ws M G = true) (hm : checkLiftMat ws M G Mat = true)
    (v : MonoCarrier (projMono ws)) :
    (liftProj ws M (gensOfBM ws M G) (gensOfBM_fixed ws M G hg) v).vec =
      (toMat d (pDim ws) Mat).mulVec v.vec := by
  refine liftProj_eq_mulVec ws M (gensOfBM ws M G) (gensOfBM_fixed ws M G hg) Mat ?_ v
  intro r i
  rw [MonoCarrier.smul_vec_single]
  have hchk := allFin_eq_true (allFin_eq_true hm r) i
  simp only [beq_iff_eq] at hchk
  rw [← hchk, b2z_xorFin]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [b2z_and]
  by_cases ha : M.act (pPairs ws)[i].2 c = some r
  · rw [if_pos ha, decide_eq_true ha, b2z_true, one_mul]; rfl
  · rw [if_neg ha, decide_eq_false ha, b2z_false, zero_mul]

def checkPullMat (ws1 ws0 : List (Fin 16)) (G H : List ℕ) : Bool :=
  allFin (hDim ws1) fun j1 =>
    let p1 := (hPairs ws1)[j1]
    allFin (hDim ws0) fun j0 =>
      let p0 := (hPairs ws0)[j0]
      xorFin (pDim ws0) (fun pos0 =>
        let q0 := (pPairs ws0)[pos0]
        decide (q0.1 = p0.1 ∧ mul64 q0.2 p0.2 = some p1.2) && bmAt G p1.1.1 pos0.1) == bmAt H j1.1 j0.1

set_option maxHeartbeats 400000 in
lemma homEquivProj_pullback {ws1 ws0 : List (Fin 16)} {G H : List ℕ}
    (hg : checkGens ws1 (projMono ws0) G = true)
    (hH : checkPullMat ws1 ws0 G H = true)
    (f : projMod ws0 ⟶ ModuleCat.of B_alg B_alg) :
    homEquivProj ws1 (monoHom
      (liftProj ws1 (projMono ws0) (gensOfBM ws1 (projMono ws0) G)
        (gensOfBM_fixed ws1 (projMono ws0) G hg)) ≫ f) =
      (toMat (hDim ws1) (hDim ws0) H).mulVec (homEquivProj ws0 f) := by
  funext j1
  let d := liftProj ws1 (projMono ws0) (gensOfBM ws1 (projMono ws0) G)
    (gensOfBM_fixed ws1 (projMono ws0) G hg)
  have hd_gen : d (MonoCarrier.basis (pGenIdx ws1 (hPairs ws1)[j1].1)) =
      gensOfBM ws1 (projMono ws0) G (hPairs ws1)[j1].1 := by
    change ∑ i : Fin (pDim ws1),
      Pi.single (M := fun _ => F2) (pGenIdx ws1 (hPairs ws1)[j1].1) 1 i •
        (B0.single (pPairs ws1)[i].2 1 • gensOfBM ws1 (projMono ws0) G (pPairs ws1)[i].1) = _
    rw [Finset.sum_eq_single (pGenIdx ws1 (hPairs ws1)[j1].1)]
    · rw [Pi.single_eq_same, one_smul, pGenIdx_spec]
      exact gensOfBM_fixed ws1 (projMono ws0) G hg _
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hgens_decomp : gensOfBM ws1 (projMono ws0) G (hPairs ws1)[j1].1 =
      ∑ pos0 : Fin (pDim ws0),
        (eB.symm (B0.single (pPairs ws0)[pos0].2 (b2z (bmAt G (hPairs ws1)[j1].1.1 pos0.1)))) •
          (MonoCarrier.basis (pGenIdx ws0 (pPairs ws0)[pos0].1) : MonoCarrier (projMono ws0)) := by
    apply MonoCarrier.ext; intro r
    rw [MonoCarrier.sum_vec, Finset.sum_eq_single r]
    · rw [MonoCarrier.smul_B_alg, AlgEquiv.apply_symm_apply, MonoCarrier.single_smul_basis]
      have hp : pAct ws0 (pPairs ws0)[r].2 (pGenIdx ws0 (pPairs ws0)[r].1) = some r := by
        unfold pAct; rw [pGenIdx_spec, mul64_id64_right, if_pos (pPairs_src ws0 r), Option.bind_some]
        exact finIdxOf_get (pPairs_nodup ws0) r
      dsimp only [projMono]
      rw [hp]; dsimp only; exact (Pi.single_eq_same (M := fun _ => F2) r _).symm
    · intro pos0 _ hne
      rw [MonoCarrier.smul_B_alg, AlgEquiv.apply_symm_apply, MonoCarrier.single_smul_basis]
      have hp : pAct ws0 (pPairs ws0)[pos0].2 (pGenIdx ws0 (pPairs ws0)[pos0].1) = some pos0 := by
        unfold pAct; rw [pGenIdx_spec, mul64_id64_right, if_pos (pPairs_src ws0 pos0), Option.bind_some]
        exact finIdxOf_get (pPairs_nodup ws0) pos0
      dsimp only [projMono]
      rw [hp]; dsimp only; exact Pi.single_eq_of_ne (M := fun _ => F2) (Ne.symm hne) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  change (eB (f.hom (d (MonoCarrier.basis (pGenIdx ws1 (hPairs ws1)[j1].1))))).val (hPairs ws1)[j1].2 =
    ∑ j0 : Fin (hDim ws0), b2z (bmAt H j1.1 j0.1) * homEquivProj ws0 f j0
  rw [hd_gen, hgens_decomp, map_sum f.hom, map_sum eB, B0.sum_val]
  trans ∑ pos0 : Fin (pDim ws0), ∑ j0 : Fin (hDim ws0),
    if (pPairs ws0)[pos0].1 = (hPairs ws0)[j0].1 ∧
        mul64 (pPairs ws0)[pos0].2 (hPairs ws0)[j0].2 = some (hPairs ws1)[j1].2 then
      b2z (bmAt G (hPairs ws1)[j1].1.1 pos0.1) * homEquivProj ws0 f j0
    else 0
  · refine Finset.sum_congr rfl fun pos0 _ => ?_
    rw [map_smul f.hom, smul_eq_mul, map_mul eB, AlgEquiv.apply_symm_apply]
    change (∑ a : Fin 64, ∑ x : Fin 64,
      if mul64 a x = some (hPairs ws1)[j1].2 then
        Pi.single (M := fun _ => F2) (pPairs ws0)[pos0].2 (b2z (bmAt G (hPairs ws1)[j1].1.1 pos0.1)) a *
          (eB (f (MonoCarrier.basis (pGenIdx ws0 (pPairs ws0)[pos0].1)))).val x else 0) = _
    rw [Finset.sum_eq_single (pPairs ws0)[pos0].2]
    · trans ∑ x : Fin 64, ∑ j0 : Fin (hDim ws0),
        if hIdxOf ws0 (pPairs ws0)[pos0].1 x = some j0 then
          if mul64 (pPairs ws0)[pos0].2 x = some (hPairs ws1)[j1].2 then
            b2z (bmAt G (hPairs ws1)[j1].1.1 pos0.1) * homEquivProj ws0 f j0
          else 0
        else 0
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.single_eq_same]
        cases hj0 : hIdxOf ws0 (pPairs ws0)[pos0].1 x with
        | none =>
          have htgt_ne : tgtB x ≠ ws0[(pPairs ws0)[pos0].1] := fun h =>
            (finIdxOf_eq_none_iff.mp hj0) ((mem_hPairs ws0 _).mpr h)
          rw [eB_hom_val_eq_zero_of_tgt_ne ws0 f _ _ htgt_ne, mul_zero, ite_self]
          symm; apply Finset.sum_eq_zero; intro j0 _; rw [if_neg (by simp)]
        | some j0 =>
          have hj0_eq := finIdxOf_eq_some hj0
          rw [Finset.sum_eq_single j0]
          · rw [if_pos rfl]
            change (if _ then _ else 0) = if _ then _ * (eB (f (MonoCarrier.basis (pGenIdx ws0 (hPairs ws0)[j0].1)))).val (hPairs ws0)[j0].2 else 0
            rw [hj0_eq]
          · intro j' _ hne; rw [if_neg (fun h => hne (Option.some.inj h).symm)]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j0 _ => ?_
        by_cases hs : (pPairs ws0)[pos0].1 = (hPairs ws0)[j0].1
        · rw [Finset.sum_eq_single (hPairs ws0)[j0].2]
          · have hget : hIdxOf ws0 (pPairs ws0)[pos0].1 (hPairs ws0)[j0].2 = some j0 := by
              rw [hs]; exact finIdxOf_get (hPairs_nodup ws0) j0
            rw [if_pos hget]
            by_cases hm : mul64 (pPairs ws0)[pos0].2 (hPairs ws0)[j0].2 = some (hPairs ws1)[j1].2
            · rw [if_pos hm, if_pos ⟨hs, hm⟩]
            · rw [if_neg hm, if_neg (fun h => hm h.2)]
          · intro x _ hx; rw [if_neg]; intro hget
            exact hx (Prod.mk.inj (finIdxOf_eq_some hget)).2.symm
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [if_neg (fun h => hs h.1)]
          apply Finset.sum_eq_zero; intro x _
          rw [if_neg]; intro hget
          exact hs (Prod.mk.inj (finIdxOf_eq_some hget)).1.symm
    · intro a _ ha; apply Finset.sum_eq_zero; intro x _; rw [Pi.single_eq_of_ne ha, zero_mul, ite_self]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j0 _ => ?_
    have hchk := allFin_eq_true (allFin_eq_true hH j1) j0
    simp only [beq_iff_eq] at hchk
    rw [← hchk, b2z_xorFin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun pos0 _ => ?_
    rw [b2z_and]
    by_cases hc : (pPairs ws0)[pos0].1 = (hPairs ws0)[j0].1 ∧
        mul64 (pPairs ws0)[pos0].2 (hPairs ws0)[j0].2 = some (hPairs ws1)[j1].2
    · rw [if_pos hc, decide_eq_true hc, b2z_true, one_mul]
    · rw [if_neg hc, decide_eq_false hc, b2z_false, zero_mul]; exact (zero_mul _).symm

/-- Pairing `ψ : (Fin h → F2) →ₗ[F2] Module.Dual F2 (Fin dN → F2)` from a `dN × h` bitmask matrix `Psi`. -/
def psiOfBM (dN h : ℕ) (Psi : List ℕ) : (Fin h → F2) →ₗ[F2] Module.Dual F2 (Fin dN → F2) where
  toFun y :=
    { toFun := fun v => ∑ i : Fin dN, v i * ((toMat dN h Psi).mulVec y i)
      map_add' := fun u v => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  map_add' y1 y2 := by
    apply LinearMap.ext; intro v
    change (∑ i : Fin dN, v i * (toMat dN h Psi).mulVec (y1 + y2) i) =
      (∑ i : Fin dN, v i * (toMat dN h Psi).mulVec y1 i) +
      (∑ i : Fin dN, v i * (toMat dN h Psi).mulVec y2 i)
    simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    apply LinearMap.ext; intro v
    change (∑ i : Fin dN, v i * (toMat dN h Psi).mulVec (c • y) i) =
      c * (∑ i : Fin dN, v i * (toMat dN h Psi).mulVec y i)
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

lemma psiOfBM_eq_zero_iff {dN h : ℕ} {Psi : List ℕ} {y : Fin h → F2} :
    psiOfBM dN h Psi y = 0 ↔ (toMat dN h Psi).mulVec y = 0 := by
  constructor
  · intro h0; funext i
    have hi := LinearMap.congr_fun h0 (Pi.single (M := fun _ => F2) i 1)
    change (∑ r : Fin dN, Pi.single (M := fun _ => F2) i 1 r * (toMat dN h Psi).mulVec y r) = 0 at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro r _ hr; rw [Pi.single_eq_of_ne hr, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro h0; apply LinearMap.ext; intro v
    change (∑ i : Fin dN, v i * (toMat dN h Psi).mulVec y i) = 0
    simp [h0]

lemma psiOfBM_apply_vec {dN h : ℕ} {Psi : List ℕ} (y : Fin h → F2) (v : Fin dN → F2) :
    psiOfBM dN h Psi y v = ∑ i : Fin dN, v i * (toMat dN h Psi).mulVec y i := rfl

/-- Equivariance check for `Psi` on ALL of `Hom(P, B)` (`hRightSmul` vs `subsetMod`). -/
def checkPsiEquivFull (ws : List (Fin 16)) (maskN : ℕ) (Psi : List ℕ) : Bool :=
  allFin 64 fun b =>
    allFin (maskDim maskN) fun i =>
      allFin (hDim ws) fun j =>
        (match hRightAct ws j b with | some j' => bmAt Psi i.1 j'.1 | none => false) ==
        (match subsetAct maskN b i with | some i' => bmAt Psi i'.1 j.1 | none => false)

lemma psiOfBM_equiv_full {ws : List (Fin 16)} {maskN : ℕ} (hN : isConvex maskN = true)
    {Psi : List ℕ} (heq : checkPsiEquivFull ws maskN Psi = true)
    (b : B_alg) (y : Fin (hDim ws) → F2) (v : MonoCarrier (subsetMono maskN hN)) :
    psiOfBM (maskDim maskN) (hDim ws) Psi (hRightSmul ws y (eB b)) v.vec =
      psiOfBM (maskDim maskN) (hDim ws) Psi y (eB b • v).vec := by
  simp only [psiOfBM_apply_vec, Matrix.mulVec, dotProduct, toMat]
  change (∑ i : Fin (maskDim maskN), v.vec i *
      ∑ j' : Fin (hDim ws), b2z (bmAt Psi i.1 j'.1) *
        (∑ j : Fin (hDim ws), ∑ a : Fin 64, if hRightAct ws j a = some j' then y j * (eB b).val a else 0)) =
    ∑ i' : Fin (maskDim maskN),
      (∑ a : Fin 64, ∑ i : Fin (maskDim maskN), if subsetAct maskN a i = some i' then (eB b).val a * v.vec i else 0) *
      ∑ j : Fin (hDim ws), b2z (bmAt Psi i'.1 j.1) * y j
  generalize (eB b).val = coeff
  trans ∑ a : Fin 64, ∑ i : Fin (maskDim maskN), ∑ j : Fin (hDim ws),
    coeff a * v.vec i * y j *
      b2z (match hRightAct ws j a with | some j' => bmAt Psi i.1 j'.1 | none => false)
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; trans ∑ i : Fin (maskDim maskN), ∑ a : Fin 64, ∑ j : Fin (hDim ws),
      coeff a * v.vec i * y j *
        b2z (match hRightAct ws j a with | some j' => bmAt Psi i.1 j'.1 | none => false)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      trans ∑ j' : Fin (hDim ws), ∑ j : Fin (hDim ws), ∑ a : Fin 64,
        if hRightAct ws j a = some j' then coeff a * v.vec i * y j * b2z (bmAt Psi i.1 j'.1) else 0
      · refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      · rw [Finset.sum_comm]; conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
        cases hr : hRightAct ws j a with
        | none =>
          rw [b2z_false, mul_zero]; apply Finset.sum_eq_zero; intro j' _
          rw [if_neg (by simp)]
        | some j0 =>
          rw [Finset.sum_eq_single j0]
          · rw [if_pos rfl]
          · intro j' _ hne; rw [if_neg (fun h => hne (Option.some.inj h).symm)]
          · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_comm]
  · symm
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    trans ∑ i' : Fin (maskDim maskN), ∑ a : Fin 64, ∑ i : Fin (maskDim maskN), ∑ j : Fin (hDim ws),
      if subsetAct maskN a i = some i' then coeff a * v.vec i * y j * b2z (bmAt Psi i'.1 j.1) else 0
    · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hchk := allFin_eq_true (allFin_eq_true (allFin_eq_true heq a) i) j
      simp only [beq_iff_eq] at hchk
      rw [hchk]
      cases hs : subsetAct maskN a i with
      | none =>
        rw [b2z_false, mul_zero]; apply Finset.sum_eq_zero; intro i' _
        rw [if_neg (by simp)]
      | some i0 =>
        rw [Finset.sum_eq_single i0]
        · rw [if_pos rfl]
        · intro i' _ hne; rw [if_neg (fun h => hne (Option.some.inj h).symm)]
        · intro h; exact (h (Finset.mem_univ _)).elim

/-- Equivariance check for `Psi` on `im(K_mat)` (used for mixed-grade Steps 3 and 5). -/
def checkPsiEquivKer (ws : List (Fin 16)) (maskN k : ℕ) (Psi K_mat : List ℕ) : Bool :=
  allFin 64 fun b =>
    allFin (maskDim maskN) fun i =>
      allFin k fun col =>
        let lhs := xorFin (hDim ws) fun j =>
          match hRightAct ws j b with
          | some j' => bmAt Psi i.1 j'.1 && bmAt K_mat j.1 col.1
          | none => false
        let rhs := match subsetAct maskN b i with
          | some i' => xorFin (hDim ws) fun j => bmAt Psi i'.1 j.1 && bmAt K_mat j.1 col.1
          | none => false
        lhs == rhs

lemma psiOfBM_equiv_ker {ws : List (Fin 16)} {maskN k : ℕ} (hN : isConvex maskN = true)
    {Psi K_mat : List ℕ} (heq : checkPsiEquivKer ws maskN k Psi K_mat = true)
    (b : B_alg) (z : Fin k → F2) (v : MonoCarrier (subsetMono maskN hN)) :
    psiOfBM (maskDim maskN) (hDim ws) Psi (hRightSmul ws ((toMat (hDim ws) k K_mat).mulVec z) (eB b)) v.vec =
      psiOfBM (maskDim maskN) (hDim ws) Psi ((toMat (hDim ws) k K_mat).mulVec z) (eB b • v).vec := by
  simp only [psiOfBM_apply_vec, Matrix.mulVec, dotProduct, toMat]
  change (∑ i : Fin (maskDim maskN), v.vec i *
      ∑ j' : Fin (hDim ws), b2z (bmAt Psi i.1 j'.1) *
        (∑ j : Fin (hDim ws), ∑ a : Fin 64,
          if hRightAct ws j a = some j' then
            (∑ col : Fin k, b2z (bmAt K_mat j.1 col.1) * z col) * (eB b).val a
          else 0)) =
    ∑ i' : Fin (maskDim maskN),
      (∑ a : Fin 64, ∑ i : Fin (maskDim maskN), if subsetAct maskN a i = some i' then (eB b).val a * v.vec i else 0) *
      ∑ j : Fin (hDim ws), b2z (bmAt Psi i'.1 j.1) * ∑ col : Fin k, b2z (bmAt K_mat j.1 col.1) * z col
  generalize (eB b).val = coeff
  have hterm : ∀ (a : Fin 64) (i : Fin (maskDim maskN)) (col : Fin k),
      (∑ j : Fin (hDim ws), b2z (match hRightAct ws j a with
        | some j' => bmAt Psi i.1 j'.1 && bmAt K_mat j.1 col.1 | none => false)) =
      (match subsetAct maskN a i with
        | some i' => ∑ j : Fin (hDim ws), b2z (bmAt Psi i'.1 j.1 && bmAt K_mat j.1 col.1)
        | none => 0) := by
    intro a i col
    have hchk := allFin_eq_true (allFin_eq_true (allFin_eq_true heq a) i) col
    simp only [beq_iff_eq] at hchk
    rw [← b2z_xorFin, hchk]
    cases subsetAct maskN a i with
    | none => rfl
    | some i' => exact b2z_xorFin (hDim ws) _
  trans ∑ a : Fin 64, ∑ i : Fin (maskDim maskN), ∑ col : Fin k,
    coeff a * v.vec i * z col *
      (∑ j : Fin (hDim ws), b2z (match hRightAct ws j a with
        | some j' => bmAt Psi i.1 j'.1 && bmAt K_mat j.1 col.1 | none => false))
  · trans ∑ i : Fin (maskDim maskN), ∑ a : Fin 64, ∑ col : Fin k,
      coeff a * v.vec i * z col *
        (∑ j : Fin (hDim ws), b2z (match hRightAct ws j a with
          | some j' => bmAt Psi i.1 j'.1 && bmAt K_mat j.1 col.1 | none => false))
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      trans ∑ j' : Fin (hDim ws), ∑ j : Fin (hDim ws), ∑ a : Fin 64, ∑ col : Fin k,
        if hRightAct ws j a = some j' then
          coeff a * v.vec i * z col * (b2z (bmAt Psi i.1 j'.1) * b2z (bmAt K_mat j.1 col.1))
        else 0
      · refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ => by ring
        · simp
      · rw [Finset.sum_comm]; conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun col _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        cases hr : hRightAct ws j a with
        | none =>
          rw [b2z_false, mul_zero]; apply Finset.sum_eq_zero; intro j' _
          rw [if_neg (by simp)]
        | some j0 =>
          rw [Finset.sum_eq_single j0]
          · rw [if_pos rfl, b2z_and]
          · intro j' _ hne; rw [if_neg (fun h => hne (Option.some.inj h).symm)]
          · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_comm]
  · symm
    trans ∑ i' : Fin (maskDim maskN), ∑ a : Fin 64, ∑ i : Fin (maskDim maskN), ∑ col : Fin k,
      if subsetAct maskN a i = some i' then
        coeff a * v.vec i * z col *
          (∑ j : Fin (hDim ws), b2z (bmAt Psi i'.1 j.1 && bmAt K_mat j.1 col.1))
      else 0
    · refine Finset.sum_congr rfl fun i' _ => ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [Finset.mul_sum]
        trans ∑ j : Fin (hDim ws), ∑ col : Fin k,
          coeff a * v.vec i * z col * b2z (bmAt Psi i'.1 j.1 && bmAt K_mat j.1 col.1)
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ => by rw [b2z_and]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [Finset.mul_sum]
      · simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [hterm a i col]
      cases hs : subsetAct maskN a i with
      | none =>
        rw [mul_zero]; apply Finset.sum_eq_zero; intro i' _; rw [if_neg (by simp)]
      | some i0 =>
        rw [Finset.sum_eq_single i0]
        · rw [if_pos rfl]
        · intro i' _ hne; rw [if_neg (fun h => hne (Option.some.inj h).symm)]
        · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Homological Bridge Lemmas (`W_iso_of_iso`, `grade 0 / 1 / 2`) -/

noncomputable def extCast {M : ModuleCat.{0} B_alg} {g1 g2 : ℕ} (h : g1 = g2) :
    Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) g1 ≃ₗ[F2]
      Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) g2 := by
  subst h; exact LinearEquiv.refl F2 _

lemma extCast_rightMul {M : ModuleCat.{0} B_alg} {g1 g2 : ℕ} (h : g1 = g2) (b : B_alg)
    (e : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) g1) :
    extCast h (e.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero g1)) =
      (extCast h e).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero g2) := by
  subst h; rfl

noncomputable def extEquivOfIso {M N : ModuleCat.{0} B_alg} (e : M ≅ N) (i : ℕ) :
    Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) i ≃ₗ[F2]
      Abelian.Ext.{0} N (ModuleCat.of B_alg B_alg) i where
  toFun α := (Abelian.Ext.mk₀ e.inv).comp α (zero_add i)
  invFun β := (Abelian.Ext.mk₀ e.hom).comp β (zero_add i)
  left_inv α := by dsimp; rw [Abelian.Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Abelian.Ext.mk₀_id_comp]
  right_inv β := by dsimp; rw [Abelian.Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Abelian.Ext.mk₀_id_comp]
  map_add' _ _ := Abelian.Ext.comp_add _ _ _ _
  map_smul' _ _ := Abelian.Ext.comp_smul _ _ _ _

lemma extEquivOfIso_rightMul {M N : ModuleCat.{0} B_alg} (e : M ≅ N) (i : ℕ) (b : B_alg)
    (α : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) i) :
    extEquivOfIso e i (α.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero i)) =
      (extEquivOfIso e i α).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero i) := by
  change (Abelian.Ext.mk₀ e.inv).comp (α.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero i)) (zero_add i) =
    ((Abelian.Ext.mk₀ e.inv).comp α (zero_add i)).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero i)
  exact (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ e.inv) α
    (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (zero_add i) (add_zero i) (by omega)).symm

lemma grade_eq_of_iso {M N : ModuleCat.{0} B_alg} (e : M ≅ N) :
    OMA.S_mo_372270.grade M = OMA.S_mo_372270.grade N := by
  unfold OMA.S_mo_372270.grade
  congr 1; ext i
  exact (extEquivOfIso e i).toEquiv.nontrivial_congr

noncomputable def toDualW (M : ModuleCat.{0} B_alg) :
    (W (k := F2) M : Type) ≃+
      Module.Dual F2 (Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) (OMA.S_mo_372270.grade M)) where
  toFun φ := φ
  invFun φ := φ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma toDualW_smul (M : ModuleCat.{0} B_alg) (b : B_alg) (φ : W (k := F2) M)
    (e : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) (OMA.S_mo_372270.grade M)) :
    toDualW M (b • φ) e =
      toDualW M φ (e.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade M))) :=
  rfl

noncomputable def W_iso_of_iso {M N : ModuleCat.{0} B_alg} (e : M ≅ N) :
    W (k := F2) M ≅ W (k := F2) N := by
  have hg : OMA.S_mo_372270.grade M = OMA.S_mo_372270.grade N := grade_eq_of_iso e
  let Φ : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) (OMA.S_mo_372270.grade M) ≃ₗ[F2]
      Abelian.Ext.{0} N (ModuleCat.of B_alg B_alg) (OMA.S_mo_372270.grade N) :=
    (extEquivOfIso e (OMA.S_mo_372270.grade M)).trans (extCast hg)
  have hΦ : ∀ (b : B_alg) (α : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) (OMA.S_mo_372270.grade M)),
      Φ (α.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade M))) =
      (Φ α).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade N)) := by
    intro b α
    change extCast hg (extEquivOfIso e (OMA.S_mo_372270.grade M) _) = _
    rw [extEquivOfIso_rightMul, extCast_rightMul]; rfl
  have hΦ_symm : ∀ (b : B_alg) (β : Abelian.Ext.{0} N (ModuleCat.of B_alg B_alg) (OMA.S_mo_372270.grade N)),
      Φ.symm (β.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade N))) =
      (Φ.symm β).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade M)) := by
    intro b β
    apply Φ.injective
    rw [LinearEquiv.apply_symm_apply, hΦ, LinearEquiv.apply_symm_apply]
  let toW : W (k := F2) M → W (k := F2) N :=
    fun φ => (toDualW N).symm ((toDualW M φ).comp Φ.symm.toLinearMap)
  let ofW : W (k := F2) N → W (k := F2) M :=
    fun ψ => (toDualW M).symm ((toDualW N ψ).comp Φ.toLinearMap)
  exact
    { hom := ModuleCat.homAddEquiv.symm
        ({ toFun := toW
           map_add' := fun φ₁ φ₂ => (toDualW N).injective (LinearMap.ext fun β => by
             change toDualW M (φ₁ + φ₂) (Φ.symm β) = toDualW M φ₁ (Φ.symm β) + toDualW M φ₂ (Φ.symm β)
             rw [map_add]; rfl)
           map_smul' := fun b φ => (toDualW N).injective (LinearMap.ext fun β => by
             change toDualW M (b • φ) (Φ.symm β) = toDualW N (b • toW φ) β
             rw [toDualW_smul, toDualW_smul]
             change toDualW M φ ((Φ.symm β).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade M))) =
               toDualW M φ (Φ.symm (β.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade N))))
             rw [hΦ_symm]) } :
          W (k := F2) M →ₗ[B_alg] W (k := F2) N)
      inv := ModuleCat.homAddEquiv.symm
        ({ toFun := ofW
           map_add' := fun ψ₁ ψ₂ => (toDualW M).injective (LinearMap.ext fun α => by
             change toDualW N (ψ₁ + ψ₂) (Φ α) = toDualW N ψ₁ (Φ α) + toDualW N ψ₂ (Φ α)
             rw [map_add]; rfl)
           map_smul' := fun b ψ => (toDualW M).injective (LinearMap.ext fun α => by
             change toDualW N (b • ψ) (Φ α) = toDualW M (b • ofW ψ) α
             rw [toDualW_smul, toDualW_smul]
             change toDualW N ψ ((Φ α).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade N))) =
               toDualW N ψ (Φ (α.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade M))))
             rw [hΦ]) } :
          W (k := F2) N →ₗ[B_alg] W (k := F2) M)
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun φ => (toDualW M).injective (LinearMap.ext fun α => by
        change toDualW M φ (Φ.symm (Φ α)) = toDualW M φ α; rw [LinearEquiv.symm_apply_apply]))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun ψ => (toDualW N).injective (LinearMap.ext fun β => by
        change toDualW N ψ (Φ (Φ.symm β)) = toDualW N ψ β; rw [LinearEquiv.apply_symm_apply])) }

/-- Canonical double-duality equivalence `(Fin d → F2) ≃ₗ[F2] Dual (Dual (Fin d → F2))`. -/
noncomputable def doubleDualFin (d : ℕ) :
    (Fin d → F2) ≃ₗ[F2] Module.Dual F2 (Module.Dual F2 (Fin d → F2)) where
  toFun v :=
    { toFun := fun α => α v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  invFun Ψ i := Ψ (LinearMap.proj i)
  left_inv v := funext fun _ => rfl
  right_inv Ψ := by
    apply LinearMap.ext; intro α
    have hα : α = ∑ i : Fin d, α (Pi.single (M := fun _ => F2) i 1) • LinearMap.proj (R := F2) i := by
      apply LinearMap.ext; intro v
      rw [LinearMap.sum_apply]
      conv_lhs => rw [show v = ∑ i : Fin d, v i • Pi.single (M := fun _ => F2) i 1 by
        funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
        · simp
        · intro i _ hi; change v i * Pi.single (M := fun _ => F2) i 1 r = 0
          rw [Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; change v i * _ = _ * v i; ring
    change α (fun i => Ψ (LinearMap.proj i)) = Ψ α
    conv_rhs => rw [hα]
    rw [map_sum]
    conv_lhs => rw [hα]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, map_smul]; rfl
  map_add' u v := LinearMap.ext fun α => map_add α u v
  map_smul' c v := LinearMap.ext fun α => map_smul α c v

/-- Build `W M ≅ subsetMod maskN` from `grade M = g` and an equivariant `Ext^g(M, B) ≃ₗ[F2] Dual N`. -/
noncomputable def W_iso_of_dual_ext {M : ModuleCat.{0} B_alg} {maskN : ℕ} (hN : isConvex maskN = true)
    {g : ℕ} (hg : OMA.S_mo_372270.grade M = g)
    (Φ : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) g ≃ₗ[F2]
      Module.Dual F2 (Fin (maskDim maskN) → F2))
    (hΦ : ∀ (b : B_alg) (e : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) g)
        (v : MonoCarrier (subsetMono maskN hN)),
      Φ (e.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero g)) v.vec =
        Φ e (eB b • v).vec) :
    W (k := F2) M ≅ subsetMod maskN hN := by
  let Φ' : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) (OMA.S_mo_372270.grade M) ≃ₗ[F2]
      Module.Dual F2 (Fin (maskDim maskN) → F2) :=
    (extCast hg).trans Φ
  have hΦ' : ∀ (b : B_alg) (e : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) (OMA.S_mo_372270.grade M))
      (v : MonoCarrier (subsetMono maskN hN)),
      Φ' (e.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero (OMA.S_mo_372270.grade M))) v.vec =
        Φ' e (eB b • v).vec := by
    intro b e v
    change Φ (extCast hg _) v.vec = Φ (extCast hg e) (eB b • v).vec
    rw [extCast_rightMul, hΦ]
  let toN : W (k := F2) M → MonoCarrier (subsetMono maskN hN) :=
    fun φ => ⟨(doubleDualFin (maskDim maskN)).symm ((toDualW M φ).comp Φ'.symm.toLinearMap)⟩
  let ofN : MonoCarrier (subsetMono maskN hN) → W (k := F2) M :=
    fun v => (toDualW M).symm (((doubleDualFin (maskDim maskN)) v.vec).comp Φ'.toLinearMap)
  have hto_of : ∀ v, toN (ofN v) = v := by
    intro v; apply MonoCarrier.ext; intro i
    have hcomp : (((doubleDualFin (maskDim maskN)) v.vec).comp Φ'.toLinearMap).comp Φ'.symm.toLinearMap =
        (doubleDualFin (maskDim maskN)) v.vec :=
      LinearMap.ext fun α => by change (doubleDualFin (maskDim maskN) v.vec) (Φ' (Φ'.symm α)) = _; simp
    dsimp only [toN, ofN]
    rw [(toDualW M).apply_symm_apply, hcomp, LinearEquiv.symm_apply_apply]
  have hof_to : ∀ φ, ofN (toN φ) = φ := by
    intro φ; apply (toDualW M).injective; apply LinearMap.ext; intro e
    change ((doubleDualFin (maskDim maskN)) ((doubleDualFin (maskDim maskN)).symm
      ((toDualW M φ).comp Φ'.symm.toLinearMap))) (Φ' e) = toDualW M φ e
    rw [LinearEquiv.apply_symm_apply]; simp
  have hof_add : ∀ u v, ofN (u + v) = ofN u + ofN v := fun u v =>
    (toDualW M).injective (LinearMap.ext fun e => by
      change Φ' e (u.vec + v.vec) = toDualW M (ofN u + ofN v) e
      rw [map_add, map_add]; rfl)
  have hof_smul : ∀ (b : B_alg) (v : MonoCarrier (subsetMono maskN hN)),
      ofN (b • v) = b • ofN v := fun b v =>
    (toDualW M).injective (LinearMap.ext fun e => by
      change Φ' e (eB b • v).vec = toDualW M (b • ofN v) e
      rw [toDualW_smul]
      exact (hΦ' b e v).symm)
  have iso_symm : subsetMod maskN hN ≅ W (k := F2) M :=
    { hom := ModuleCat.homAddEquiv.symm
        ({ toFun := ofN, map_add' := hof_add, map_smul' := hof_smul } :
          subsetMod maskN hN →ₗ[B_alg] W (k := F2) M)
      inv := ModuleCat.homAddEquiv.symm
        ({ toFun := toN
           map_add' := fun φ₁ φ₂ => by
             have := congrArg toN (hof_add (toN φ₁) (toN φ₂))
             rw [hof_to, hof_to, hto_of] at this; exact this.symm
           map_smul' := fun b φ => by
             have := congrArg toN (hof_smul b (toN φ))
             rw [hof_to, hto_of] at this; exact this.symm } :
          W (k := F2) M →ₗ[B_alg] subsetMod maskN hN)
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext hto_of)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext hof_to) }
  exact iso_symm.symm

/-- Linear equivalence induced by two surjections with identical kernels. -/
noncomputable def linearEquivOfSameKer {V X Y : Type} [AddCommGroup V] [Module F2 V]
    [AddCommGroup X] [Module F2 X] [AddCommGroup Y] [Module F2 Y]
    (f : V →ₗ[F2] X) (g : V →ₗ[F2] Y)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : ∀ v, f v = 0 ↔ g v = 0) : X ≃ₗ[F2] Y := by
  have heq : ∀ u v, f u = f v → g u = g v := by
    intro u v huv
    have h0 : f (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have g0 := (hker (u - v)).mp h0
    rw [map_sub, sub_eq_zero] at g0; exact g0
  have heq' : ∀ u v, g u = g v → f u = f v := by
    intro u v huv
    have h0 : g (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have f0 := (hker (u - v)).mpr h0
    rw [map_sub, sub_eq_zero] at f0; exact f0
  let toF : X → Y := fun x => g (Classical.choose (hf x))
  let invF : Y → X := fun y => f (Classical.choose (hg y))
  have toF_apply : ∀ v, toF (f v) = g v := fun v =>
    heq _ v (Classical.choose_spec (hf (f v)))
  have invF_apply : ∀ v, invF (g v) = f v := fun v =>
    heq' _ v (Classical.choose_spec (hg (g v)))
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        obtain ⟨v, rfl⟩ := hf x; rw [toF_apply, invF_apply]
      right_inv := fun y => by
        obtain ⟨v, rfl⟩ := hg y; rw [invF_apply, toF_apply]
      map_add' := fun x1 x2 => by
        obtain ⟨v1, rfl⟩ := hf x1; obtain ⟨v2, rfl⟩ := hf x2
        rw [← map_add, toF_apply, toF_apply, toF_apply, map_add]
      map_smul' := fun c x => by
        obtain ⟨v, rfl⟩ := hf x
        rw [← map_smul, toF_apply, toF_apply, map_smul]; rfl }

lemma linearEquivOfSameKer_apply {V X Y : Type} [AddCommGroup V] [Module F2 V]
    [AddCommGroup X] [Module F2 X] [AddCommGroup Y] [Module F2 Y]
    (f : V →ₗ[F2] X) (g : V →ₗ[F2] Y)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : ∀ v, f v = 0 ↔ g v = 0) (v : V) :
    linearEquivOfSameKer f g hf hg hker (f v) = g v := by
  change g (Classical.choose (hf (f v))) = g v
  have h0 : f (Classical.choose (hf (f v)) - v) = 0 := by
    rw [map_sub, Classical.choose_spec (hf (f v)), sub_self]
  have g0 := (hker _).mp h0
  rw [map_sub, sub_eq_zero] at g0; exact g0

lemma nontrivial_dual_fin {d : ℕ} (hd : 0 < d) : Nontrivial (Module.Dual F2 (Fin d → F2)) := by
  refine ⟨⟨LinearMap.proj ⟨0, hd⟩, 0, ?_⟩⟩
  intro h
  have := LinearMap.congr_fun h (Pi.single (M := fun _ => F2) ⟨0, hd⟩ 1)
  simp at this

noncomputable def ext0Equiv (M : ModuleCat.{0} B_alg) :
    Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) 0 ≃ₗ[F2] (M ⟶ ModuleCat.of B_alg B_alg) where
  toAddEquiv := Abelian.Ext.addEquiv₀
  map_smul' c e := by
    fin_cases c
    · change Abelian.Ext.addEquiv₀ ((0 : F2) • e) = (0 : F2) • Abelian.Ext.addEquiv₀ e
      rw [zero_smul, map_zero, zero_smul]
    · change Abelian.Ext.addEquiv₀ ((1 : F2) • e) = (1 : F2) • Abelian.Ext.addEquiv₀ e
      rw [one_smul, one_smul]

lemma mk₀_ext0Equiv_apply {M : ModuleCat.{0} B_alg}
    (e : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) 0) :
    Abelian.Ext.mk₀ (ext0Equiv M e) = e :=
  Abelian.Ext.mk₀_linearEquiv₀_apply (R := F2) e

lemma ext0_linearEquiv_rightMul {M : ModuleCat.{0} B_alg}
    (e : Abelian.Ext.{0} M (ModuleCat.of B_alg B_alg) 0) (b : B_alg) :
    ext0Equiv M (e.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 0)) =
      ext0Equiv M e ≫ rightMulHom B_alg b := by
  apply (ext0Equiv M).symm.injective
  simp only [LinearEquiv.symm_apply_apply]
  change e.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 0) =
    Abelian.Ext.mk₀ (ext0Equiv M e ≫ rightMulHom B_alg b)
  rw [← Abelian.Ext.mk₀_comp_mk₀, mk₀_ext0Equiv_apply]

/-- Grade 0 step: `M ≅ P₀` (projective) with bijective equivariant `Psi : Hom(P₀, B) ≃ Dual N`. -/
noncomputable def W_iso_grade0
    {maskM maskN : ℕ} (hM : isConvex maskM = true) (hN : isConvex maskN = true)
    (ws0 : List (Fin 16)) (g_pi PiM Pi_inv Psi Psi_inv : List ℕ)
    (hdN : 0 < maskDim maskN)
    (hg_pi : checkGens ws0 (subsetMono maskM hM) g_pi = true)
    (hPi : checkLiftMat ws0 (subsetMono maskM hM) g_pi PiM = true)
    (hPi_R : bmMulOne (maskDim maskM) (pDim ws0) PiM Pi_inv = true)
    (hPi_L : bmMulOne (pDim ws0) (maskDim maskM) Pi_inv PiM = true)
    (hPsi_R : bmMulOne (maskDim maskN) (hDim ws0) Psi Psi_inv = true)
    (hPsi_L : bmMulOne (hDim ws0) (maskDim maskN) Psi_inv Psi = true)
    (hPsi_eq : checkPsiEquivFull ws0 maskN Psi = true) :
    W (k := F2) (subsetMod maskM hM) ≅ subsetMod maskN hN := by
  let π_lin := liftProj ws0 (subsetMono maskM hM) (gensOfBM ws0 (subsetMono maskM hM) g_pi)
    (gensOfBM_fixed ws0 (subsetMono maskM hM) g_pi hg_pi)
  have hπ_vec : ∀ v, (π_lin v).vec = (toMat (maskDim maskM) (pDim ws0) PiM).mulVec v.vec :=
    liftProj_gensOfBM_eq_mulVec ws0 (subsetMono maskM hM) g_pi PiM hg_pi hPi
  have hπ_bij : Function.Bijective π_lin := by
    constructor
    · intro u v huv
      apply MonoCarrier.ext_vec; apply mulVec_inj_of_left_inv (toMat_mul_eq_one hPi_L)
      rw [← hπ_vec u, ← hπ_vec v, huv]
    · intro y
      obtain ⟨v, hv⟩ := mulVec_surj_of_right_inv (toMat_mul_eq_one hPi_R) y.vec
      exact ⟨⟨v⟩, MonoCarrier.ext_vec (by rw [hπ_vec ⟨v⟩, hv])⟩
  let e_lin := LinearEquiv.ofBijective π_lin hπ_bij
  let ePM : projMod ws0 ≅ subsetMod maskM hM :=
    { hom := monoHom π_lin
      inv := monoHom e_lin.symm.toLinearMap
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun v => e_lin.left_inv v)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun y => e_lin.right_inv y) }
  let Ψ_map : (Fin (hDim ws0) → F2) →ₗ[F2] Module.Dual F2 (Fin (maskDim maskN) → F2) :=
    psiOfBM (maskDim maskN) (hDim ws0) Psi
  have hΨ_bij : Function.Bijective Ψ_map := by
    constructor
    · intro x y hxy
      have h0 : Ψ_map (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      rw [psiOfBM_eq_zero_iff] at h0
      have hxy0 : x - y = 0 :=
        mulVec_inj_of_left_inv (toMat_mul_eq_one hPsi_L) (by rw [h0, Matrix.mulVec_zero])
      exact sub_eq_zero.mp hxy0
    · intro α
      let target : Fin (maskDim maskN) → F2 := fun i => α (Pi.single (M := fun _ => F2) i 1)
      obtain ⟨y, hy⟩ := mulVec_surj_of_right_inv (toMat_mul_eq_one hPsi_R) target
      refine ⟨y, ?_⟩
      apply LinearMap.ext; intro v
      rw [psiOfBM_apply_vec, hy]
      conv_rhs => rw [show v = ∑ i : Fin (maskDim maskN), v i • Pi.single (M := fun _ => F2) i 1 by
        funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
        · simp
        · intro i _ hi; change v i * Pi.single (M := fun _ => F2) i 1 r = 0
          rw [Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  let Φ0 : Abelian.Ext.{0} (projMod ws0) (ModuleCat.of B_alg B_alg) 0 ≃ₗ[F2]
      (projMod ws0 ⟶ ModuleCat.of B_alg B_alg) := ext0Equiv (projMod ws0)
  let Φ : Abelian.Ext.{0} (projMod ws0) (ModuleCat.of B_alg B_alg) 0 ≃ₗ[F2]
      Module.Dual F2 (Fin (maskDim maskN) → F2) :=
    Φ0.trans ((homEquivProj ws0).trans (LinearEquiv.ofBijective Ψ_map hΨ_bij))
  have hgrade : OMA.S_mo_372270.grade (projMod ws0) = 0 := by
    obtain ⟨a, b, hab⟩ := nontrivial_dual_fin hdN
    have h0 : 0 ∈ {i : ℕ | Nontrivial (Abelian.Ext.{0} (projMod ws0) (ModuleCat.of B_alg B_alg) i)} :=
      ⟨⟨Φ.symm a, Φ.symm b, fun h => hab (Φ.symm.injective h)⟩⟩
    exact Nat.sInf_eq_zero.mpr (Or.inl h0)
  have hW_P : W (k := F2) (projMod ws0) ≅ subsetMod maskN hN :=
    W_iso_of_dual_ext hN hgrade Φ fun b e v => by
      change psiOfBM (maskDim maskN) (hDim ws0) Psi
          (homEquivProj ws0 (ext0Equiv (projMod ws0)
            (e.comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 0)))) v.vec = _
      rw [ext0_linearEquiv_rightMul, homEquivProj_rightMul]
      exact psiOfBM_equiv_full hN hPsi_eq b _ v
  exact (W_iso_of_iso ePM.symm).trans hW_P

/-- Grade 1 step with `P₂ = 0` (`0 → P₁ →[d₁] P₀ →[π] M → 0`, Steps 0, 1, 2, 9, 10). -/
noncomputable def W_iso_grade1_short
    {maskM maskN : ℕ} (hM : isConvex maskM = true) (hN : isConvex maskN = true)
    (ws0 ws1 : List (Fin 16))
    (g_pi PiM R_pi g_d1 D1 S0 T0 T1 H1 L_H1 Psi U W_mat Sec : List ℕ)
    (hdN : 0 < maskDim maskN)
    (hg_pi : checkGens ws0 (subsetMono maskM hM) g_pi = true)
    (hPi : checkLiftMat ws0 (subsetMono maskM hM) g_pi PiM = true)
    (hR_pi : bmMulOne (maskDim maskM) (pDim ws0) PiM R_pi = true)
    (hg_d1 : checkGens ws1 (projMono ws0) g_d1 = true)
    (hD1 : checkLiftMat ws1 (projMono ws0) g_d1 D1 = true)
    (hPid1 : bmMulZero (maskDim maskM) (pDim ws0) (pDim ws1) PiM D1 = true)
    (hHom0 : bmHomotopy2 (pDim ws0) (pDim ws1) (maskDim maskM) D1 S0 T0 PiM = true)
    (hT1 : bmMulOne (pDim ws1) (pDim ws0) T1 D1 = true)
    (hH1 : checkPullMat ws1 ws0 g_d1 H1 = true)
    (hL_H1 : bmMulOne (hDim ws0) (hDim ws1) L_H1 H1 = true)
    (hPsiH1 : bmMulZero (maskDim maskN) (hDim ws1) (hDim ws0) Psi H1 = true)
    (hHomH : bmHomotopy2 (hDim ws1) (hDim ws0) (maskDim maskN) H1 U W_mat Psi = true)
    (hSec : bmMulOne (maskDim maskN) (hDim ws1) Psi Sec = true)
    (hPsi_eq : checkPsiEquivFull ws1 maskN Psi = true) :
    W (k := F2) (subsetMod maskM hM) ≅ subsetMod maskN hN := by
  haveI : Projective (projMod ws0) := projective_projMod ws0
  let π_lin := liftProj ws0 (subsetMono maskM hM) (gensOfBM ws0 (subsetMono maskM hM) g_pi)
    (gensOfBM_fixed ws0 (subsetMono maskM hM) g_pi hg_pi)
  let d1_lin := liftProj ws1 (projMono ws0) (gensOfBM ws1 (projMono ws0) g_d1)
    (gensOfBM_fixed ws1 (projMono ws0) g_d1 hg_d1)
  have hπ_vec : ∀ v, (π_lin v).vec = (toMat (maskDim maskM) (pDim ws0) PiM).mulVec v.vec :=
    liftProj_gensOfBM_eq_mulVec ws0 (subsetMono maskM hM) g_pi PiM hg_pi hPi
  have hd1_vec : ∀ v, (d1_lin v).vec = (toMat (pDim ws0) (pDim ws1) D1).mulVec v.vec :=
    liftProj_gensOfBM_eq_mulVec ws1 (projMono ws0) g_d1 D1 hg_d1 hD1
  let π_hom : projMod ws0 ⟶ subsetMod maskM hM := monoHom π_lin
  let d1_hom : projMod ws1 ⟶ projMod ws0 := monoHom d1_lin
  have hd1_π : d1_hom ≫ π_hom = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; apply MonoCarrier.ext_vec
    change (π_lin (d1_lin v)).vec = 0
    rw [hπ_vec, hd1_vec, Matrix.mulVec_mulVec, toMat_mul_eq_zero hPid1, Matrix.zero_mulVec]
  have hπ_surj : Function.Surjective π_hom := by
    intro y; obtain ⟨v, hv⟩ := mulVec_surj_of_right_inv (toMat_mul_eq_one hR_pi) y.vec
    exact ⟨⟨v⟩, MonoCarrier.ext_vec (by change (π_lin ⟨v⟩).vec = y.vec; rw [hπ_vec, hv])⟩
  have hd1_inj : Function.Injective d1_hom := by
    intro u v huv; apply MonoCarrier.ext_vec
    apply mulVec_inj_of_left_inv (toMat_mul_eq_one hT1)
    rw [← hd1_vec u, ← hd1_vec v]
    exact congrArg MonoCarrier.vec huv
  have hexact : ∀ x : projMod ws0, π_hom x = 0 → ∃ y : projMod ws1, d1_hom y = x := by
    intro x hx
    have hx0 : (toMat (maskDim maskM) (pDim ws0) PiM).mulVec x.vec = 0 := by
      rw [← hπ_vec x]; exact congrArg MonoCarrier.vec hx
    obtain ⟨y, hy⟩ := mulVec_exact_of_homotopy2 (toMat_homotopy2 hHom0) hx0
    exact ⟨⟨y⟩, MonoCarrier.ext_vec (by change (d1_lin ⟨y⟩).vec = x.vec; rw [hd1_vec, hy])⟩
  let S : ShortComplex (ModuleCat.{0} B_alg) := ShortComplex.mk d1_hom π_hom hd1_π
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff S).mpr hexact
      mono_f := (ModuleCat.mono_iff_injective d1_hom).mpr hd1_inj
      epi_g := (ModuleCat.epi_iff_surjective π_hom).mpr hπ_surj }
  have hExt0 : ¬ Nontrivial (Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 0) := by
    intro hnt
    obtain ⟨e, he⟩ := exists_ne (0 : Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 0)
    let f : subsetMod maskM hM ⟶ ModuleCat.of B_alg B_alg := Abelian.Ext.linearEquiv₀ (R := F2) e
    have hdf : d1_hom ≫ (π_hom ≫ f) = 0 := by rw [← Category.assoc, hd1_π, Limits.zero_comp]
    have hH1f : (toMat (hDim ws1) (hDim ws0) H1).mulVec (homEquivProj ws0 (π_hom ≫ f)) = 0 := by
      rw [← homEquivProj_pullback hg_d1 hH1 (π_hom ≫ f), hdf, map_zero]
    have hπf0 : π_hom ≫ f = 0 := (homEquivProj ws0).injective (by
      rw [map_zero]; exact mulVec_inj_of_left_inv (toMat_mul_eq_one hL_H1) (by rw [hH1f, Matrix.mulVec_zero]))
    have hf0 : f = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      obtain ⟨x, rfl⟩ := hπ_surj y
      exact congrArg (fun g : projMod ws0 ⟶ ModuleCat.of B_alg B_alg => g x) hπf0
    exact he ((Abelian.Ext.linearEquiv₀ (R := F2)).injective (by rwa [map_zero]))
  let δ : (projMod ws1 ⟶ ModuleCat.of B_alg B_alg) →ₗ[F2]
      Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 1 :=
    { toFun := fun g => hS.extClass.comp (Abelian.Ext.mk₀ g) (add_zero 1)
      map_add' := fun g1 g2 => by rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
      map_smul' := fun c g => by
        fin_cases c
        · change hS.extClass.comp (Abelian.Ext.mk₀ ((0 : F2) • g)) (add_zero 1) = (0 : F2) • _
          rw [zero_smul, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero, zero_smul]
        · change hS.extClass.comp (Abelian.Ext.mk₀ ((1 : F2) • g)) (add_zero 1) = (1 : F2) • _
          rw [one_smul, one_smul] }
  have hδ_surj : Function.Surjective δ := by
    intro e
    have h0 : (Abelian.Ext.mk₀ S.g).comp e (zero_add 1) = 0 := Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x1, hx1⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS (ModuleCat.of B_alg B_alg) e h0 (add_zero 1)
    exact ⟨Abelian.Ext.linearEquiv₀ (R := F2) x1, by
      change hS.extClass.comp (Abelian.Ext.mk₀ (Abelian.Ext.linearEquiv₀ (R := F2) x1)) (add_zero 1) = e
      rwa [Abelian.Ext.mk₀_linearEquiv₀_apply]⟩
  have hδ_ker : ∀ g, δ g = 0 ↔ ∃ f : projMod ws0 ⟶ ModuleCat.of B_alg B_alg, d1_hom ≫ f = g := by
    intro g; constructor
    · intro h0
      obtain ⟨x2, hx2⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of B_alg B_alg)
        (Abelian.Ext.mk₀ g) (add_zero 1) h0
      refine ⟨Abelian.Ext.linearEquiv₀ (R := F2) x2, ?_⟩
      apply (Abelian.Ext.linearEquiv₀ (R := F2)).symm.injective
      change Abelian.Ext.mk₀ (d1_hom ≫ Abelian.Ext.linearEquiv₀ (R := F2) x2) = Abelian.Ext.mk₀ g
      rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_linearEquiv₀_apply]; exact hx2
    · rintro ⟨f, rfl⟩
      change hS.extClass.comp (Abelian.Ext.mk₀ (S.f ≫ f)) (add_zero 1) = 0
      rw [← Abelian.Ext.mk₀_comp_mk₀]
      exact ShortComplex.ShortExact.extClass_comp_assoc hS (Abelian.Ext.mk₀ f)
  let Ψ : (projMod ws1 ⟶ ModuleCat.of B_alg B_alg) →ₗ[F2] Module.Dual F2 (Fin (maskDim maskN) → F2) :=
    (psiOfBM (maskDim maskN) (hDim ws1) Psi).comp (homEquivProj ws1).toLinearMap
  have hΨ_surj : Function.Surjective Ψ := by
    intro α
    let target : Fin (maskDim maskN) → F2 := fun i => α (Pi.single (M := fun _ => F2) i 1)
    obtain ⟨y, hy⟩ := mulVec_surj_of_right_inv (toMat_mul_eq_one hSec) target
    refine ⟨(homEquivProj ws1).symm y, ?_⟩
    change psiOfBM (maskDim maskN) (hDim ws1) Psi (homEquivProj ws1 ((homEquivProj ws1).symm y)) = α
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext; intro v; rw [psiOfBM_apply_vec, hy]
    conv_rhs => rw [show v = ∑ i : Fin (maskDim maskN), v i • Pi.single (M := fun _ => F2) i 1 by
      funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
      · simp
      · intro i _ hi; change v i * Pi.single (M := fun _ => F2) i 1 r = 0
        rw [Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have hker_eq : ∀ g, δ g = 0 ↔ Ψ g = 0 := by
    intro g; rw [hδ_ker]; constructor
    · rintro ⟨f, rfl⟩
      change psiOfBM (maskDim maskN) (hDim ws1) Psi (homEquivProj ws1 (d1_hom ≫ f)) = 0
      rw [psiOfBM_eq_zero_iff, homEquivProj_pullback hg_d1 hH1 f, Matrix.mulVec_mulVec,
        toMat_mul_eq_zero hPsiH1, Matrix.zero_mulVec]
    · intro hΨ0
      rw [show Ψ g = 0 ↔ (toMat (maskDim maskN) (hDim ws1) Psi).mulVec (homEquivProj ws1 g) = 0 from
        psiOfBM_eq_zero_iff] at hΨ0
      obtain ⟨u, hu⟩ := mulVec_exact_of_homotopy2 (toMat_homotopy2 hHomH) hΨ0
      refine ⟨(homEquivProj ws0).symm u, (homEquivProj ws1).injective ?_⟩
      rw [homEquivProj_pullback hg_d1 hH1, LinearEquiv.apply_symm_apply, hu]
  let Φ : Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 1 ≃ₗ[F2]
      Module.Dual F2 (Fin (maskDim maskN) → F2) :=
    linearEquivOfSameKer δ Ψ hδ_surj hΨ_surj hker_eq
  have hgrade : OMA.S_mo_372270.grade (subsetMod maskM hM) = 1 := by
    obtain ⟨a, b, hab⟩ := nontrivial_dual_fin hdN
    have h1 : 1 ∈ {i : ℕ | Nontrivial (Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) i)} :=
      ⟨⟨Φ.symm a, Φ.symm b, fun h => hab (Φ.symm.injective h)⟩⟩
    apply le_antisymm (Nat.sInf_le h1)
    apply le_csInf ⟨1, h1⟩
    intro i hi
    cases i with
    | zero => exact (hExt0 hi).elim
    | succ _ => omega
  exact W_iso_of_dual_ext hN hgrade Φ fun b e v => by
    obtain ⟨g, rfl⟩ := hδ_surj e
    have hδb : (δ g).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 1) =
        δ (g ≫ rightMulHom B_alg b) := by
      change (hS.extClass.comp (Abelian.Ext.mk₀ g) (add_zero 1)).comp
          (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 1) =
        hS.extClass.comp (Abelian.Ext.mk₀ (g ≫ rightMulHom B_alg b)) (add_zero 1)
      rw [← Abelian.Ext.mk₀_comp_mk₀]
      exact Abelian.Ext.comp_assoc hS.extClass (Abelian.Ext.mk₀ g)
        (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 1) (zero_add 0) (add_zero 1)
    rw [hδb, linearEquivOfSameKer_apply, linearEquivOfSameKer_apply]
    change psiOfBM (maskDim maskN) (hDim ws1) Psi (homEquivProj ws1 (g ≫ rightMulHom B_alg b)) v.vec = _
    rw [homEquivProj_rightMul]
    exact psiOfBM_equiv_full hN hPsi_eq b _ v

/-- Grade 1 step with `P₂ ≠ 0` (`P₂ →[d₂] P₁ →[d₁] P₀ →[π] M → 0`, Steps 3 and 5). -/
noncomputable def W_iso_grade1_long
    {maskM maskN : ℕ} (hM : isConvex maskM = true) (hN : isConvex maskN = true)
    (ws0 ws1 ws2 : List (Fin 16)) (k_g : ℕ)
    (g_pi PiM R_pi g_d1 D1 S0 T0 g_d2 D2 S1 T1 H1 L_H1 H2 Psi U V W_mat Sec K_mat SK TK : List ℕ)
    (hdN : 0 < maskDim maskN)
    (hg_pi : checkGens ws0 (subsetMono maskM hM) g_pi = true)
    (hPi : checkLiftMat ws0 (subsetMono maskM hM) g_pi PiM = true)
    (hR_pi : bmMulOne (maskDim maskM) (pDim ws0) PiM R_pi = true)
    (hg_d1 : checkGens ws1 (projMono ws0) g_d1 = true)
    (hD1 : checkLiftMat ws1 (projMono ws0) g_d1 D1 = true)
    (hPid1 : bmMulZero (maskDim maskM) (pDim ws0) (pDim ws1) PiM D1 = true)
    (hHom0 : bmHomotopy2 (pDim ws0) (pDim ws1) (maskDim maskM) D1 S0 T0 PiM = true)
    (hg_d2 : checkGens ws2 (projMono ws1) g_d2 = true)
    (hD2 : checkLiftMat ws2 (projMono ws1) g_d2 D2 = true)
    (hd1d2 : bmMulZero (pDim ws0) (pDim ws1) (pDim ws2) D1 D2 = true)
    (hHom1 : bmHomotopy2 (pDim ws1) (pDim ws2) (pDim ws0) D2 S1 T1 D1 = true)
    (hH1 : checkPullMat ws1 ws0 g_d1 H1 = true)
    (hL_H1 : bmMulOne (hDim ws0) (hDim ws1) L_H1 H1 = true)
    (hH2 : checkPullMat ws2 ws1 g_d2 H2 = true)
    (hPsiH1 : bmMulZero (maskDim maskN) (hDim ws1) (hDim ws0) Psi H1 = true)
    (hHomH : bmHomotopy3 (hDim ws1) (hDim ws0) (hDim ws2) (maskDim maskN) H1 U V H2 W_mat Psi = true)
    (hH2Sec : bmMulZero (hDim ws2) (hDim ws1) (maskDim maskN) H2 Sec = true)
    (hPsiSec : bmMulOne (maskDim maskN) (hDim ws1) Psi Sec = true)
    (hHomK : bmHomotopy2 (hDim ws1) k_g (hDim ws2) K_mat SK TK H2 = true)
    (hPsi_eq : checkPsiEquivKer ws1 maskN k_g Psi K_mat = true) :
    W (k := F2) (subsetMod maskM hM) ≅ subsetMod maskN hN := by
  haveI : Projective (projMod ws0) := projective_projMod ws0
  let π_lin := liftProj ws0 (subsetMono maskM hM) (gensOfBM ws0 (subsetMono maskM hM) g_pi)
    (gensOfBM_fixed ws0 (subsetMono maskM hM) g_pi hg_pi)
  let d1_lin := liftProj ws1 (projMono ws0) (gensOfBM ws1 (projMono ws0) g_d1)
    (gensOfBM_fixed ws1 (projMono ws0) g_d1 hg_d1)
  let d2_lin := liftProj ws2 (projMono ws1) (gensOfBM ws2 (projMono ws1) g_d2)
    (gensOfBM_fixed ws2 (projMono ws1) g_d2 hg_d2)
  have hπ_vec : ∀ v, (π_lin v).vec = (toMat (maskDim maskM) (pDim ws0) PiM).mulVec v.vec :=
    liftProj_gensOfBM_eq_mulVec ws0 (subsetMono maskM hM) g_pi PiM hg_pi hPi
  have hd1_vec : ∀ v, (d1_lin v).vec = (toMat (pDim ws0) (pDim ws1) D1).mulVec v.vec :=
    liftProj_gensOfBM_eq_mulVec ws1 (projMono ws0) g_d1 D1 hg_d1 hD1
  have hd2_vec : ∀ v, (d2_lin v).vec = (toMat (pDim ws1) (pDim ws2) D2).mulVec v.vec :=
    liftProj_gensOfBM_eq_mulVec ws2 (projMono ws1) g_d2 D2 hg_d2 hD2
  let π_hom : projMod ws0 ⟶ subsetMod maskM hM := monoHom π_lin
  let d1_hom : projMod ws1 ⟶ projMod ws0 := monoHom d1_lin
  let d2_hom : projMod ws2 ⟶ projMod ws1 := monoHom d2_lin
  have hd1_π : d1_hom ≫ π_hom = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; apply MonoCarrier.ext_vec
    change (π_lin (d1_lin v)).vec = 0
    rw [hπ_vec, hd1_vec, Matrix.mulVec_mulVec, toMat_mul_eq_zero hPid1, Matrix.zero_mulVec]
  have hd2_d1 : d2_hom ≫ d1_hom = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; apply MonoCarrier.ext_vec
    change (d1_lin (d2_lin v)).vec = 0
    rw [hd1_vec, hd2_vec, Matrix.mulVec_mulVec, toMat_mul_eq_zero hd1d2, Matrix.zero_mulVec]
  have hπ_surj : Function.Surjective π_hom := by
    intro y; obtain ⟨v, hv⟩ := mulVec_surj_of_right_inv (toMat_mul_eq_one hR_pi) y.vec
    exact ⟨⟨v⟩, MonoCarrier.ext_vec (by change (π_lin ⟨v⟩).vec = y.vec; rw [hπ_vec, hv])⟩
  have hexact0 : ∀ x : projMod ws0, π_hom x = 0 → ∃ y : projMod ws1, d1_hom y = x := by
    intro x hx
    have hx0 : (toMat (maskDim maskM) (pDim ws0) PiM).mulVec x.vec = 0 := by
      rw [← hπ_vec x]; exact congrArg MonoCarrier.vec hx
    obtain ⟨y, hy⟩ := mulVec_exact_of_homotopy2 (toMat_homotopy2 hHom0) hx0
    exact ⟨⟨y⟩, MonoCarrier.ext_vec (by change (d1_lin ⟨y⟩).vec = x.vec; rw [hd1_vec, hy])⟩
  have hexact1 : ∀ x : projMod ws1, d1_hom x = 0 → ∃ y : projMod ws2, d2_hom y = x := by
    intro x hx
    have hx0 : (toMat (pDim ws0) (pDim ws1) D1).mulVec x.vec = 0 := by
      rw [← hd1_vec x]; exact congrArg MonoCarrier.vec hx
    obtain ⟨y, hy⟩ := mulVec_exact_of_homotopy2 (toMat_homotopy2 hHom1) hx0
    exact ⟨⟨y⟩, MonoCarrier.ext_vec (by change (d2_lin ⟨y⟩).vec = x.vec; rw [hd2_vec, hy])⟩
  let K0 : ModuleCat.{0} B_alg := ModuleCat.of B_alg (LinearMap.ker π_hom.hom)
  let i0 : K0 ⟶ projMod ws0 := ModuleCat.ofHom (LinearMap.ker π_hom.hom).subtype
  have hi0_π : i0 ≫ π_hom = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => x.2)
  let S0 : ShortComplex (ModuleCat.{0} B_alg) := ShortComplex.mk i0 π_hom hi0_π
  have hS0 : S0.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff S0).mpr fun x hx => ⟨⟨x, hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective i0).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective π_hom).mpr hπ_surj }
  let q1 : projMod ws1 ⟶ K0 := ModuleCat.ofHom
    { toFun := fun y => ⟨d1_hom y, congrArg (fun g : projMod ws1 ⟶ subsetMod maskM hM => g y) hd1_π⟩
      map_add' := fun a b => Subtype.ext (map_add d1_hom.hom a b)
      map_smul' := fun r a => Subtype.ext (map_smul d1_hom.hom r a) }
  have hq1_i0 : q1 ≫ i0 = d1_hom := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hq1_surj : Function.Surjective q1 := fun ⟨x, hx⟩ => by
    obtain ⟨y, hy⟩ := hexact0 x hx; exact ⟨y, Subtype.ext hy⟩
  have hd2_q1 : d2_hom ≫ q1 = 0 := ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (by
    exact congrArg (fun g : projMod ws2 ⟶ projMod ws0 => g z) hd2_d1))
  have hExt0 : ¬ Nontrivial (Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 0) := by
    intro hnt
    obtain ⟨e, he⟩ := exists_ne (0 : Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 0)
    let f : subsetMod maskM hM ⟶ ModuleCat.of B_alg B_alg := Abelian.Ext.linearEquiv₀ (R := F2) e
    have hdf : d1_hom ≫ (π_hom ≫ f) = 0 := by rw [← Category.assoc, hd1_π, Limits.zero_comp]
    have hH1f : (toMat (hDim ws1) (hDim ws0) H1).mulVec (homEquivProj ws0 (π_hom ≫ f)) = 0 := by
      rw [← homEquivProj_pullback hg_d1 hH1 (π_hom ≫ f), hdf, map_zero]
    have hπf0 : π_hom ≫ f = 0 := (homEquivProj ws0).injective (by
      rw [map_zero]; exact mulVec_inj_of_left_inv (toMat_mul_eq_one hL_H1) (by rw [hH1f, Matrix.mulVec_zero]))
    have hf0 : f = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      obtain ⟨x, rfl⟩ := hπ_surj y
      exact congrArg (fun g : projMod ws0 ⟶ ModuleCat.of B_alg B_alg => g x) hπf0
    exact he ((Abelian.Ext.linearEquiv₀ (R := F2)).injective (by rwa [map_zero]))
  let δ : (K0 ⟶ ModuleCat.of B_alg B_alg) →ₗ[F2]
      Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 1 :=
    { toFun := fun h => hS0.extClass.comp (Abelian.Ext.mk₀ h) (add_zero 1)
      map_add' := fun h1 h2 => by rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
      map_smul' := fun c h => by
        fin_cases c
        · change hS0.extClass.comp (Abelian.Ext.mk₀ ((0 : F2) • h)) (add_zero 1) = (0 : F2) • _
          rw [zero_smul, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero, zero_smul]
        · change hS0.extClass.comp (Abelian.Ext.mk₀ ((1 : F2) • h)) (add_zero 1) = (1 : F2) • _
          rw [one_smul, one_smul] }
  have hδ_surj : Function.Surjective δ := by
    intro e
    have h0 : (Abelian.Ext.mk₀ S0.g).comp e (zero_add 1) = 0 := Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x1, hx1⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS0 (ModuleCat.of B_alg B_alg) e h0 (add_zero 1)
    exact ⟨Abelian.Ext.linearEquiv₀ (R := F2) x1, by
      change hS0.extClass.comp (Abelian.Ext.mk₀ (Abelian.Ext.linearEquiv₀ (R := F2) x1)) (add_zero 1) = e
      rwa [Abelian.Ext.mk₀_linearEquiv₀_apply]⟩
  have hδ_ker : ∀ h, δ h = 0 ↔ ∃ f : projMod ws0 ⟶ ModuleCat.of B_alg B_alg, i0 ≫ f = h := by
    intro h; constructor
    · intro h0
      obtain ⟨x2, hx2⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS0 (ModuleCat.of B_alg B_alg)
        (Abelian.Ext.mk₀ h) (add_zero 1) h0
      refine ⟨Abelian.Ext.linearEquiv₀ (R := F2) x2, ?_⟩
      apply (Abelian.Ext.linearEquiv₀ (R := F2)).symm.injective
      change Abelian.Ext.mk₀ (i0 ≫ Abelian.Ext.linearEquiv₀ (R := F2) x2) = Abelian.Ext.mk₀ h
      rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_linearEquiv₀_apply]; exact hx2
    · rintro ⟨f, rfl⟩
      change hS0.extClass.comp (Abelian.Ext.mk₀ (S0.f ≫ f)) (add_zero 1) = 0
      rw [← Abelian.Ext.mk₀_comp_mk₀]
      exact ShortComplex.ShortExact.extClass_comp_assoc hS0 (Abelian.Ext.mk₀ f)
  let Ψ : (K0 ⟶ ModuleCat.of B_alg B_alg) →ₗ[F2] Module.Dual F2 (Fin (maskDim maskN) → F2) :=
    { toFun := fun h => psiOfBM (maskDim maskN) (hDim ws1) Psi (homEquivProj ws1 (q1 ≫ h))
      map_add' := fun h1 h2 => by rw [Preadditive.comp_add, map_add, map_add]
      map_smul' := fun c h => by
        fin_cases c
        · change psiOfBM _ _ _ (homEquivProj ws1 (q1 ≫ ((0 : F2) • h))) = (0 : F2) • _
          rw [zero_smul, Limits.comp_zero, map_zero, map_zero, zero_smul]
        · change psiOfBM _ _ _ (homEquivProj ws1 (q1 ≫ ((1 : F2) • h))) = (1 : F2) • _
          rw [one_smul, one_smul] }
  have hΨ_surj : Function.Surjective Ψ := by
    intro α
    let target : Fin (maskDim maskN) → F2 := fun i => α (Pi.single (M := fun _ => F2) i 1)
    let y : Fin (hDim ws1) → F2 := (toMat (hDim ws1) (maskDim maskN) Sec).mulVec target
    have hy_psi : (toMat (maskDim maskN) (hDim ws1) Psi).mulVec y = target := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, toMat_mul_eq_one hPsiSec, Matrix.one_mulVec]
    have hy_H2 : (toMat (hDim ws2) (hDim ws1) H2).mulVec y = 0 := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, toMat_mul_eq_zero hH2Sec, Matrix.zero_mulVec]
    obtain ⟨g, hg_eq⟩ : ∃ g : projMod ws1 ⟶ ModuleCat.of B_alg B_alg, homEquivProj ws1 g = y :=
      ⟨(homEquivProj ws1).symm y, LinearEquiv.apply_symm_apply _ y⟩
    have hd2g : d2_hom ≫ g = 0 := (homEquivProj ws2).injective (by
      rw [map_zero, homEquivProj_pullback hg_d2 hH2 g, hg_eq, hy_H2])
    have hker_q1 : ∀ u v : projMod ws1, q1 u = q1 v → g u = g v := by
      intro u v huv
      have h0 : d1_hom (u - v) = 0 := by
        have := congrArg Subtype.val huv
        change d1_hom u = d1_hom v at this
        rw [map_sub, this, sub_self]
      obtain ⟨z, hz⟩ := hexact1 (u - v) h0
      have hg0 : g (u - v) = 0 := by
        rw [← hz]; exact congrArg (fun f : projMod ws2 ⟶ ModuleCat.of B_alg B_alg => f z) hd2g
      rw [map_sub, sub_eq_zero] at hg0; exact hg0
    let h : K0 ⟶ ModuleCat.of B_alg B_alg := ModuleCat.ofHom
      { toFun := fun k => g (Classical.choose (hq1_surj k))
        map_add' := fun k1 k2 => by
          have h1 := Classical.choose_spec (hq1_surj k1)
          have h2 := Classical.choose_spec (hq1_surj k2)
          have h12 := Classical.choose_spec (hq1_surj (k1 + k2))
          exact (hker_q1 _ _ (h12.trans (by rw [map_add, h1, h2]))).trans (map_add _ _ _)
        map_smul' := fun b k => by
          have hk := Classical.choose_spec (hq1_surj k)
          have hbk := Classical.choose_spec (hq1_surj (b • k))
          exact (hker_q1 _ _ (hbk.trans (by rw [LinearMap.map_smul, hk]; rfl))).trans (LinearMap.map_smul g.hom _ _) }
    have hq1h : q1 ≫ h = g := ModuleCat.hom_ext (LinearMap.ext fun u =>
      hker_q1 _ u (Classical.choose_spec (hq1_surj (q1 u))))
    refine ⟨h, ?_⟩
    change psiOfBM (maskDim maskN) (hDim ws1) Psi (homEquivProj ws1 (q1 ≫ h)) = α
    rw [hq1h, hg_eq]
    apply LinearMap.ext; intro v; rw [psiOfBM_apply_vec, hy_psi]
    conv_rhs => rw [show v = ∑ i : Fin (maskDim maskN), v i • Pi.single (M := fun _ => F2) i 1 by
      funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
      · simp
      · intro i _ hi; change v i * Pi.single (M := fun _ => F2) i 1 r = 0
        rw [Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have hker_eq : ∀ h, δ h = 0 ↔ Ψ h = 0 := by
    intro h; rw [hδ_ker]; constructor
    · rintro ⟨f, rfl⟩
      change psiOfBM (maskDim maskN) (hDim ws1) Psi (homEquivProj ws1 (q1 ≫ (i0 ≫ f))) = 0
      rw [← Category.assoc, hq1_i0, psiOfBM_eq_zero_iff, homEquivProj_pullback hg_d1 hH1 f,
        Matrix.mulVec_mulVec, toMat_mul_eq_zero hPsiH1, Matrix.zero_mulVec]
    · intro hΨ0
      have hPsi_vec : (toMat (maskDim maskN) (hDim ws1) Psi).mulVec (homEquivProj ws1 (q1 ≫ h)) = 0 :=
        psiOfBM_eq_zero_iff.mp hΨ0
      have hH2_vec : (toMat (hDim ws2) (hDim ws1) H2).mulVec (homEquivProj ws1 (q1 ≫ h)) = 0 := by
        rw [← homEquivProj_pullback hg_d2 hH2 (q1 ≫ h), ← Category.assoc, hd2_q1, Limits.zero_comp, map_zero]
      obtain ⟨u, hu⟩ := mulVec_exact_of_homotopy3 (toMat_homotopy3 hHomH) hH2_vec hPsi_vec
      let f : projMod ws0 ⟶ ModuleCat.of B_alg B_alg := (homEquivProj ws0).symm u
      have hd1f : d1_hom ≫ f = q1 ≫ h := (homEquivProj ws1).injective (by
        rw [homEquivProj_pullback hg_d1 hH1, LinearEquiv.apply_symm_apply, hu])
      refine ⟨f, ModuleCat.hom_ext (LinearMap.ext fun k => ?_)⟩
      obtain ⟨y, rfl⟩ := hq1_surj k
      have := congrArg (fun m : projMod ws1 ⟶ ModuleCat.of B_alg B_alg => m y) hd1f
      simpa [← hq1_i0] using this
  let Φ : Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 1 ≃ₗ[F2]
      Module.Dual F2 (Fin (maskDim maskN) → F2) :=
    linearEquivOfSameKer δ Ψ hδ_surj hΨ_surj hker_eq
  have hgrade : OMA.S_mo_372270.grade (subsetMod maskM hM) = 1 := by
    obtain ⟨a, b, hab⟩ := nontrivial_dual_fin hdN
    have h1 : 1 ∈ {i : ℕ | Nontrivial (Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) i)} :=
      ⟨⟨Φ.symm a, Φ.symm b, fun h => hab (Φ.symm.injective h)⟩⟩
    apply le_antisymm (Nat.sInf_le h1)
    apply le_csInf ⟨1, h1⟩
    intro i hi
    cases i with
    | zero => exact (hExt0 hi).elim
    | succ _ => omega
  exact W_iso_of_dual_ext hN hgrade Φ fun b e v => by
    obtain ⟨h, rfl⟩ := hδ_surj e
    have hδb : (δ h).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 1) =
        δ (h ≫ rightMulHom B_alg b) := by
      change (hS0.extClass.comp (Abelian.Ext.mk₀ h) (add_zero 1)).comp
          (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 1) =
        hS0.extClass.comp (Abelian.Ext.mk₀ (h ≫ rightMulHom B_alg b)) (add_zero 1)
      rw [← Abelian.Ext.mk₀_comp_mk₀]
      exact Abelian.Ext.comp_assoc hS0.extClass (Abelian.Ext.mk₀ h)
        (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 1) (zero_add 0) (add_zero 1)
    rw [hδb, linearEquivOfSameKer_apply, linearEquivOfSameKer_apply]
    change psiOfBM (maskDim maskN) (hDim ws1) Psi (homEquivProj ws1 (q1 ≫ (h ≫ rightMulHom B_alg b))) v.vec =
      psiOfBM (maskDim maskN) (hDim ws1) Psi (homEquivProj ws1 (q1 ≫ h)) (eB b • v).vec
    rw [← Category.assoc, homEquivProj_rightMul]
    have hH2_vec : (toMat (hDim ws2) (hDim ws1) H2).mulVec (homEquivProj ws1 (q1 ≫ h)) = 0 := by
      rw [← homEquivProj_pullback hg_d2 hH2 (q1 ≫ h), ← Category.assoc, hd2_q1, Limits.zero_comp, map_zero]
    obtain ⟨z, hz⟩ := mulVec_exact_of_homotopy2 (toMat_homotopy2 hHomK) hH2_vec
    rw [← hz]
    exact psiOfBM_equiv_ker hN hPsi_eq b z v

/-- Grade 2 step (`0 → P₂ →[d₂] P₁ →[d₁] P₀ →[π] M → 0`, Steps 4, 6, 8). -/
noncomputable def W_iso_grade2
    {maskM maskN : ℕ} (hM : isConvex maskM = true) (hN : isConvex maskN = true)
    (ws0 ws1 ws2 : List (Fin 16))
    (g_pi PiM R_pi g_d1 D1 S0 T0 g_d2 D2 S1 T1 L_d2 H1 L_H1 H2 U1 V1 Psi U2 V2 Sec : List ℕ)
    (hdN : 0 < maskDim maskN)
    (hg_pi : checkGens ws0 (subsetMono maskM hM) g_pi = true)
    (hPi : checkLiftMat ws0 (subsetMono maskM hM) g_pi PiM = true)
    (hR_pi : bmMulOne (maskDim maskM) (pDim ws0) PiM R_pi = true)
    (hg_d1 : checkGens ws1 (projMono ws0) g_d1 = true)
    (hD1 : checkLiftMat ws1 (projMono ws0) g_d1 D1 = true)
    (hPid1 : bmMulZero (maskDim maskM) (pDim ws0) (pDim ws1) PiM D1 = true)
    (hHom0 : bmHomotopy2 (pDim ws0) (pDim ws1) (maskDim maskM) D1 S0 T0 PiM = true)
    (hg_d2 : checkGens ws2 (projMono ws1) g_d2 = true)
    (hD2 : checkLiftMat ws2 (projMono ws1) g_d2 D2 = true)
    (hd1d2 : bmMulZero (pDim ws0) (pDim ws1) (pDim ws2) D1 D2 = true)
    (hHom1 : bmHomotopy2 (pDim ws1) (pDim ws2) (pDim ws0) D2 S1 T1 D1 = true)
    (hLd2 : bmMulOne (pDim ws2) (pDim ws1) L_d2 D2 = true)
    (hH1 : checkPullMat ws1 ws0 g_d1 H1 = true)
    (hL_H1 : bmMulOne (hDim ws0) (hDim ws1) L_H1 H1 = true)
    (hH2 : checkPullMat ws2 ws1 g_d2 H2 = true)
    (hHomH1 : bmHomotopy2 (hDim ws1) (hDim ws0) (hDim ws2) H1 U1 V1 H2 = true)
    (hPsiH2 : bmMulZero (maskDim maskN) (hDim ws2) (hDim ws1) Psi H2 = true)
    (hHomH2 : bmHomotopy2 (hDim ws2) (hDim ws1) (maskDim maskN) H2 U2 V2 Psi = true)
    (hPsiSec : bmMulOne (maskDim maskN) (hDim ws2) Psi Sec = true)
    (hPsi_eq : checkPsiEquivFull ws2 maskN Psi = true) :
    W (k := F2) (subsetMod maskM hM) ≅ subsetMod maskN hN := by
  haveI : Projective (projMod ws0) := projective_projMod ws0
  haveI : Projective (projMod ws1) := projective_projMod ws1
  let π_lin := liftProj ws0 (subsetMono maskM hM) (gensOfBM ws0 (subsetMono maskM hM) g_pi)
    (gensOfBM_fixed ws0 (subsetMono maskM hM) g_pi hg_pi)
  let d1_lin := liftProj ws1 (projMono ws0) (gensOfBM ws1 (projMono ws0) g_d1)
    (gensOfBM_fixed ws1 (projMono ws0) g_d1 hg_d1)
  let d2_lin := liftProj ws2 (projMono ws1) (gensOfBM ws2 (projMono ws1) g_d2)
    (gensOfBM_fixed ws2 (projMono ws1) g_d2 hg_d2)
  have hπ_vec : ∀ v, (π_lin v).vec = (toMat (maskDim maskM) (pDim ws0) PiM).mulVec v.vec :=
    liftProj_gensOfBM_eq_mulVec ws0 (subsetMono maskM hM) g_pi PiM hg_pi hPi
  have hd1_vec : ∀ v, (d1_lin v).vec = (toMat (pDim ws0) (pDim ws1) D1).mulVec v.vec :=
    liftProj_gensOfBM_eq_mulVec ws1 (projMono ws0) g_d1 D1 hg_d1 hD1
  have hd2_vec : ∀ v, (d2_lin v).vec = (toMat (pDim ws1) (pDim ws2) D2).mulVec v.vec :=
    liftProj_gensOfBM_eq_mulVec ws2 (projMono ws1) g_d2 D2 hg_d2 hD2
  let π_hom : projMod ws0 ⟶ subsetMod maskM hM := monoHom π_lin
  let d1_hom : projMod ws1 ⟶ projMod ws0 := monoHom d1_lin
  let d2_hom : projMod ws2 ⟶ projMod ws1 := monoHom d2_lin
  have hd1_π : d1_hom ≫ π_hom = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; apply MonoCarrier.ext_vec
    change (π_lin (d1_lin v)).vec = 0
    rw [hπ_vec, hd1_vec, Matrix.mulVec_mulVec, toMat_mul_eq_zero hPid1, Matrix.zero_mulVec]
  have hd2_d1 : d2_hom ≫ d1_hom = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; apply MonoCarrier.ext_vec
    change (d1_lin (d2_lin v)).vec = 0
    rw [hd1_vec, hd2_vec, Matrix.mulVec_mulVec, toMat_mul_eq_zero hd1d2, Matrix.zero_mulVec]
  have hπ_surj : Function.Surjective π_hom := by
    intro y; obtain ⟨v, hv⟩ := mulVec_surj_of_right_inv (toMat_mul_eq_one hR_pi) y.vec
    exact ⟨⟨v⟩, MonoCarrier.ext_vec (by change (π_lin ⟨v⟩).vec = y.vec; rw [hπ_vec, hv])⟩
  have hd2_inj : Function.Injective d2_hom := by
    intro u v huv; apply MonoCarrier.ext_vec
    apply mulVec_inj_of_left_inv (toMat_mul_eq_one hLd2)
    rw [← hd2_vec u, ← hd2_vec v]; exact congrArg MonoCarrier.vec huv
  have hexact0 : ∀ x : projMod ws0, π_hom x = 0 → ∃ y : projMod ws1, d1_hom y = x := by
    intro x hx
    have hx0 : (toMat (maskDim maskM) (pDim ws0) PiM).mulVec x.vec = 0 := by
      rw [← hπ_vec x]; exact congrArg MonoCarrier.vec hx
    obtain ⟨y, hy⟩ := mulVec_exact_of_homotopy2 (toMat_homotopy2 hHom0) hx0
    exact ⟨⟨y⟩, MonoCarrier.ext_vec (by change (d1_lin ⟨y⟩).vec = x.vec; rw [hd1_vec, hy])⟩
  have hexact1 : ∀ x : projMod ws1, d1_hom x = 0 → ∃ y : projMod ws2, d2_hom y = x := by
    intro x hx
    have hx0 : (toMat (pDim ws0) (pDim ws1) D1).mulVec x.vec = 0 := by
      rw [← hd1_vec x]; exact congrArg MonoCarrier.vec hx
    obtain ⟨y, hy⟩ := mulVec_exact_of_homotopy2 (toMat_homotopy2 hHom1) hx0
    exact ⟨⟨y⟩, MonoCarrier.ext_vec (by change (d2_lin ⟨y⟩).vec = x.vec; rw [hd2_vec, hy])⟩
  let K0 : ModuleCat.{0} B_alg := ModuleCat.of B_alg (LinearMap.ker π_hom.hom)
  let i0 : K0 ⟶ projMod ws0 := ModuleCat.ofHom (LinearMap.ker π_hom.hom).subtype
  have hi0_π : i0 ≫ π_hom = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => x.2)
  let S0 : ShortComplex (ModuleCat.{0} B_alg) := ShortComplex.mk i0 π_hom hi0_π
  have hS0 : S0.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff S0).mpr fun x hx => ⟨⟨x, hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective i0).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective π_hom).mpr hπ_surj }
  let q1 : projMod ws1 ⟶ K0 := ModuleCat.ofHom
    { toFun := fun y => ⟨d1_hom y, congrArg (fun g : projMod ws1 ⟶ subsetMod maskM hM => g y) hd1_π⟩
      map_add' := fun a b => Subtype.ext (map_add d1_hom.hom a b)
      map_smul' := fun r a => Subtype.ext (map_smul d1_hom.hom r a) }
  have hq1_i0 : q1 ≫ i0 = d1_hom := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hq1_surj : Function.Surjective q1 := fun ⟨x, hx⟩ => by
    obtain ⟨y, hy⟩ := hexact0 x hx; exact ⟨y, Subtype.ext hy⟩
  have hd2_q1 : d2_hom ≫ q1 = 0 := ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (by
    exact congrArg (fun g : projMod ws2 ⟶ projMod ws0 => g z) hd2_d1))
  let S1 : ShortComplex (ModuleCat.{0} B_alg) := ShortComplex.mk d2_hom q1 hd2_q1
  have hS1 : S1.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff S1).mpr fun x hx => hexact1 x (congrArg Subtype.val hx)
      mono_f := (ModuleCat.mono_iff_injective d2_hom).mpr hd2_inj
      epi_g := (ModuleCat.epi_iff_surjective q1).mpr hq1_surj }
  have hExt0 : ¬ Nontrivial (Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 0) := by
    intro hnt
    obtain ⟨e, he⟩ := exists_ne (0 : Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 0)
    let f : subsetMod maskM hM ⟶ ModuleCat.of B_alg B_alg := Abelian.Ext.linearEquiv₀ (R := F2) e
    have hdf : d1_hom ≫ (π_hom ≫ f) = 0 := by rw [← Category.assoc, hd1_π, Limits.zero_comp]
    have hH1f : (toMat (hDim ws1) (hDim ws0) H1).mulVec (homEquivProj ws0 (π_hom ≫ f)) = 0 := by
      rw [← homEquivProj_pullback hg_d1 hH1 (π_hom ≫ f), hdf, map_zero]
    have hπf0 : π_hom ≫ f = 0 := (homEquivProj ws0).injective (by
      rw [map_zero]; exact mulVec_inj_of_left_inv (toMat_mul_eq_one hL_H1) (by rw [hH1f, Matrix.mulVec_zero]))
    have hf0 : f = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      obtain ⟨x, rfl⟩ := hπ_surj y
      exact congrArg (fun g : projMod ws0 ⟶ ModuleCat.of B_alg B_alg => g x) hπf0
    exact he ((Abelian.Ext.linearEquiv₀ (R := F2)).injective (by rwa [map_zero]))
  have hExt1 : ¬ Nontrivial (Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 1) := by
    intro hnt
    obtain ⟨e, he⟩ := exists_ne (0 : Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 1)
    have h0 : (Abelian.Ext.mk₀ S0.g).comp e (zero_add 1) = 0 := Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x1, hx1⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS0 (ModuleCat.of B_alg B_alg) e h0 (add_zero 1)
    let h : K0 ⟶ ModuleCat.of B_alg B_alg := Abelian.Ext.linearEquiv₀ (R := F2) x1
    have hH2_vec : (toMat (hDim ws2) (hDim ws1) H2).mulVec (homEquivProj ws1 (q1 ≫ h)) = 0 := by
      rw [← homEquivProj_pullback hg_d2 hH2 (q1 ≫ h), ← Category.assoc, hd2_q1, Limits.zero_comp, map_zero]
    obtain ⟨u, hu⟩ := mulVec_exact_of_homotopy2 (toMat_homotopy2 hHomH1) hH2_vec
    let f : projMod ws0 ⟶ ModuleCat.of B_alg B_alg := (homEquivProj ws0).symm u
    have hd1f : d1_hom ≫ f = q1 ≫ h := (homEquivProj ws1).injective (by
      rw [homEquivProj_pullback hg_d1 hH1, LinearEquiv.apply_symm_apply, hu])
    have hi0f : i0 ≫ f = h := ModuleCat.hom_ext (LinearMap.ext fun k => by
      obtain ⟨y, rfl⟩ := hq1_surj k
      have := congrArg (fun m : projMod ws1 ⟶ ModuleCat.of B_alg B_alg => m y) hd1f
      simpa [← hq1_i0] using this)
    apply he
    rw [← hx1, ← Abelian.Ext.mk₀_linearEquiv₀_apply (R := F2) x1]
    change hS0.extClass.comp (Abelian.Ext.mk₀ h) (add_zero 1) = 0
    rw [← hi0f, ← Abelian.Ext.mk₀_comp_mk₀]
    exact ShortComplex.ShortExact.extClass_comp_assoc hS0 (Abelian.Ext.mk₀ f)
  let Δ : (projMod ws2 ⟶ ModuleCat.of B_alg B_alg) →ₗ[F2]
      Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 2 :=
    { toFun := fun h => hS0.extClass.comp (hS1.extClass.comp (Abelian.Ext.mk₀ h) (add_zero 1)) rfl
      map_add' := fun h1 h2 => by rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add, Abelian.Ext.comp_add]
      map_smul' := fun c h => by
        fin_cases c
        · change hS0.extClass.comp (hS1.extClass.comp (Abelian.Ext.mk₀ ((0 : F2) • h)) (add_zero 1)) rfl = (0 : F2) • _
          rw [zero_smul, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero, Abelian.Ext.comp_zero, zero_smul]
        · change hS0.extClass.comp (hS1.extClass.comp (Abelian.Ext.mk₀ ((1 : F2) • h)) (add_zero 1)) rfl = (1 : F2) • _
          rw [one_smul, one_smul] }
  have hδ0_inj : ∀ x : Abelian.Ext.{0} K0 (ModuleCat.of B_alg B_alg) 1,
      hS0.extClass.comp x rfl = 0 → x = 0 := by
    intro x hx
    obtain ⟨x2, hx2⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS0 (ModuleCat.of B_alg B_alg) x rfl hx
    have hx2_0 : x2 = 0 := Abelian.Ext.eq_zero_of_projective x2
    rw [hx2_0, Abelian.Ext.comp_zero] at hx2; exact hx2.symm
  have hΔ_surj : Function.Surjective Δ := by
    intro e
    have h0 : (Abelian.Ext.mk₀ S0.g).comp e (zero_add 2) = 0 := Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x1, hx1⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS0 (ModuleCat.of B_alg B_alg) e h0
      (show 1 + 1 = 2 from rfl)
    have h1 : (Abelian.Ext.mk₀ S1.g).comp x1 (zero_add 1) = 0 := Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x2, hx2⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS1 (ModuleCat.of B_alg B_alg) x1 h1 (add_zero 1)
    refine ⟨Abelian.Ext.linearEquiv₀ (R := F2) x2, ?_⟩
    change hS0.extClass.comp (hS1.extClass.comp (Abelian.Ext.mk₀ (Abelian.Ext.linearEquiv₀ (R := F2) x2)) (add_zero 1)) rfl = e
    rw [Abelian.Ext.mk₀_linearEquiv₀_apply, hx2, hx1]
  have hΔ_ker : ∀ h, Δ h = 0 ↔ ∃ g : projMod ws1 ⟶ ModuleCat.of B_alg B_alg, d2_hom ≫ g = h := by
    intro h; constructor
    · intro h0
      have h1 : hS1.extClass.comp (Abelian.Ext.mk₀ h) (add_zero 1) = 0 := hδ0_inj _ h0
      obtain ⟨x2, hx2⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS1 (ModuleCat.of B_alg B_alg)
        (Abelian.Ext.mk₀ h) (add_zero 1) h1
      refine ⟨Abelian.Ext.linearEquiv₀ (R := F2) x2, ?_⟩
      apply (Abelian.Ext.linearEquiv₀ (R := F2)).symm.injective
      change Abelian.Ext.mk₀ (d2_hom ≫ Abelian.Ext.linearEquiv₀ (R := F2) x2) = Abelian.Ext.mk₀ h
      rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_linearEquiv₀_apply]; exact hx2
    · rintro ⟨g, rfl⟩
      change hS0.extClass.comp (hS1.extClass.comp (Abelian.Ext.mk₀ (S1.f ≫ g)) (add_zero 1)) rfl = 0
      rw [← Abelian.Ext.mk₀_comp_mk₀, ShortComplex.ShortExact.extClass_comp_assoc hS1, Abelian.Ext.comp_zero]
  let Ψ : (projMod ws2 ⟶ ModuleCat.of B_alg B_alg) →ₗ[F2] Module.Dual F2 (Fin (maskDim maskN) → F2) :=
    (psiOfBM (maskDim maskN) (hDim ws2) Psi).comp (homEquivProj ws2).toLinearMap
  have hΨ_surj : Function.Surjective Ψ := by
    intro α
    let target : Fin (maskDim maskN) → F2 := fun i => α (Pi.single (M := fun _ => F2) i 1)
    obtain ⟨y, hy⟩ := mulVec_surj_of_right_inv (toMat_mul_eq_one hPsiSec) target
    refine ⟨(homEquivProj ws2).symm y, ?_⟩
    change psiOfBM (maskDim maskN) (hDim ws2) Psi (homEquivProj ws2 ((homEquivProj ws2).symm y)) = α
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext; intro v; rw [psiOfBM_apply_vec, hy]
    conv_rhs => rw [show v = ∑ i : Fin (maskDim maskN), v i • Pi.single (M := fun _ => F2) i 1 by
      funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
      · simp
      · intro i _ hi; change v i * Pi.single (M := fun _ => F2) i 1 r = 0
        rw [Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have hker_eq : ∀ h, Δ h = 0 ↔ Ψ h = 0 := by
    intro h; rw [hΔ_ker]; constructor
    · rintro ⟨g, rfl⟩
      change psiOfBM (maskDim maskN) (hDim ws2) Psi (homEquivProj ws2 (d2_hom ≫ g)) = 0
      rw [psiOfBM_eq_zero_iff, homEquivProj_pullback hg_d2 hH2 g, Matrix.mulVec_mulVec,
        toMat_mul_eq_zero hPsiH2, Matrix.zero_mulVec]
    · intro hΨ0
      have hPsi_vec : (toMat (maskDim maskN) (hDim ws2) Psi).mulVec (homEquivProj ws2 h) = 0 :=
        psiOfBM_eq_zero_iff.mp hΨ0
      obtain ⟨u, hu⟩ := mulVec_exact_of_homotopy2 (toMat_homotopy2 hHomH2) hPsi_vec
      refine ⟨(homEquivProj ws1).symm u, (homEquivProj ws2).injective ?_⟩
      rw [homEquivProj_pullback hg_d2 hH2, LinearEquiv.apply_symm_apply, hu]
  let Φ : Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) 2 ≃ₗ[F2]
      Module.Dual F2 (Fin (maskDim maskN) → F2) :=
    linearEquivOfSameKer Δ Ψ hΔ_surj hΨ_surj hker_eq
  have hgrade : OMA.S_mo_372270.grade (subsetMod maskM hM) = 2 := by
    obtain ⟨a, b, hab⟩ := nontrivial_dual_fin hdN
    have h2 : 2 ∈ {i : ℕ | Nontrivial (Abelian.Ext.{0} (subsetMod maskM hM) (ModuleCat.of B_alg B_alg) i)} :=
      ⟨⟨Φ.symm a, Φ.symm b, fun h => hab (Φ.symm.injective h)⟩⟩
    apply le_antisymm (Nat.sInf_le h2)
    apply le_csInf ⟨2, h2⟩
    intro i hi
    match i with
    | 0 => exact (hExt0 hi).elim
    | 1 => exact (hExt1 hi).elim
    | _ + 2 => omega
  exact W_iso_of_dual_ext hN hgrade Φ fun b e v => by
    obtain ⟨h, rfl⟩ := hΔ_surj e
    have hΔb : (Δ h).comp (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 2) =
        Δ (h ≫ rightMulHom B_alg b) := by
      change (hS0.extClass.comp (hS1.extClass.comp (Abelian.Ext.mk₀ h) (add_zero 1)) rfl).comp
          (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 2) =
        hS0.extClass.comp (hS1.extClass.comp (Abelian.Ext.mk₀ (h ≫ rightMulHom B_alg b)) (add_zero 1)) rfl
      rw [Abelian.Ext.comp_assoc hS0.extClass (hS1.extClass.comp (Abelian.Ext.mk₀ h) (add_zero 1))
          (Abelian.Ext.mk₀ (rightMulHom B_alg b)) rfl (add_zero 1) (add_zero 2),
        Abelian.Ext.comp_assoc hS1.extClass (Abelian.Ext.mk₀ h)
          (Abelian.Ext.mk₀ (rightMulHom B_alg b)) (add_zero 1) (zero_add 0) (add_zero 1),
        Abelian.Ext.mk₀_comp_mk₀]
    rw [hΔb, linearEquivOfSameKer_apply, linearEquivOfSameKer_apply]
    change psiOfBM (maskDim maskN) (hDim ws2) Psi (homEquivProj ws2 (h ≫ rightMulHom B_alg b)) v.vec = _
    rw [homEquivProj_rightMul]
    exact psiOfBM_equiv_full hN hPsi_eq b _ v

/-! ## Part 4: The 11 Explicit Steps of the Orbit `W^0(A), ..., W^{11}(A)` -/

lemma hmask_0 : isConvex 36657 = true := rfl
lemma hmask_1 : isConvex 12024 = true := rfl
lemma hmask_2 : isConvex 30434 = true := rfl
lemma hmask_3 : isConvex 50279 = true := rfl
lemma hmask_4 : isConvex 76 = true := rfl
lemma hmask_5 : isConvex 60960 = true := rfl
lemma hmask_6 : isConvex 8192 = true := rfl
lemma hmask_7 : isConvex 273 = true := rfl
lemma hmask_8 : isConvex 7 = true := rfl
lemma hmask_9 : isConvex 128 = true := rfl
lemma hmask_10 : isConvex 52224 = true := rfl

noncomputable def step_0 : W (k := F2) (subsetMod 36657 hmask_0) ≅ subsetMod 12024 hmask_1 :=
  W_iso_grade1_short hmask_0 hmask_1
    [(0 : Fin 16), (5 : Fin 16), (10 : Fin 16), (15 : Fin 16)] [(4 : Fin 16), (9 : Fin 16), (11 : Fin 16)]
    [1, 4, 32, 128] [1, 18, 8, 1092, 288, 128, 4608, 2048] [1, 2, 8, 4, 0, 16, 0, 32, 0, 64, 0, 128, 0]
    [18, 288, 4608] [0, 1, 2, 0, 1, 4, 10, 0, 4, 16, 8, 0, 16] [2, 4, 32, 68, 512] [1, 0, 0, 4, 2, 0, 0, 32, 16, 0, 8, 128, 64] [2, 4, 32, 68, 512]
    [0, 8, 16, 1, 34, 68, 0, 128, 8, 272, 0, 512, 32, 1088, 0, 128, 0, 256, 2048, 4608, 0, 1024] [8, 4112, 2105376, 2, 4, 4096, 2105344, 128, 516, 2048, 2097152, 262144, 526336]
    [1048576, 1, 258, 131588, 65536, 64, 32896, 16384, 1024] [8, 4112, 2105376, 2, 4, 4096, 2105344, 128, 516, 2048, 2097152, 262144, 526336] [2, 0, 0, 0, 0, 0, 32, 0, 4, 0, 256, 0, 0, 0, 128, 64, 16, 8, 0, 0, 1, 0] [2, 4, 8, 0, 0, 0, 32, 64, 0, 0, 256, 0, 0, 0, 128, 0, 16, 0, 0, 0, 1, 0]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_1 : W (k := F2) (subsetMod 12024 hmask_1) ≅ subsetMod 30434 hmask_2 :=
  W_iso_grade1_short hmask_1 hmask_2
    [(3 : Fin 16), (6 : Fin 16), (13 : Fin 16)] [(7 : Fin 16), (9 : Fin 16), (12 : Fin 16)]
    [1, 8, 256] [1, 64, 16, 8, 34, 8448, 128, 516, 2048] [1, 16, 128, 8, 4, 0, 2, 64, 32, 0, 0, 256, 0, 0, 0]
    [34, 8448, 4096] [0, 1, 2, 0, 0, 1, 0, 0, 4, 2, 8, 0, 16, 4, 40] [2, 4, 256, 1024, 4096, 17408] [1, 0, 0, 8, 4, 16, 2, 64, 0, 128, 0, 256, 0, 32, 0] [2, 4, 256, 1024, 4096, 17408]
    [0, 4, 1, 10, 0, 0, 0, 4, 16, 32, 0, 8, 0, 16, 32] [4, 2056, 2, 2048, 256, 512]
    [1024, 64, 130, 1, 16, 32, 4096, 8448, 16896] [4, 2056, 2, 2048, 256, 512] [8, 0, 0, 0, 16, 32, 2, 4, 0, 0, 1, 0, 64, 128, 256] [8, 4, 0, 0, 16, 32, 2, 0, 128, 256, 1, 0, 64, 0, 0]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_2 : W (k := F2) (subsetMod 30434 hmask_2) ≅ subsetMod 50279 hmask_3 :=
  W_iso_grade1_short hmask_2 hmask_3
    [(1 : Fin 16), (6 : Fin 16), (14 : Fin 16)] [(0 : Fin 16), (5 : Fin 16), (10 : Fin 16), (15 : Fin 16)]
    [1, 4, 256] [1, 132, 64, 256, 526352, 263168, 131072, 32768, 16384] [1, 0, 2, 0, 16, 0, 4, 0, 8, 0, 32, 0, 0, 0, 256, 128, 0, 64, 0, 0, 0, 0]
    [2, 132, 263168, 65536] [0, 1, 8, 18, 32, 68, 0, 8, 0, 16, 128, 288, 512, 1088, 0, 0, 2048, 0, 128, 256, 4608, 1024] [2, 520, 2105376, 4, 512, 16, 2105344, 1024, 2064, 4096, 2097152, 65536, 1052672] [1, 0, 0, 0, 0, 0, 4, 2, 8, 0, 0, 0, 0, 0, 256, 128, 0, 64, 32, 16, 0, 0] [2, 520, 2105376, 4, 512, 16, 2105344, 1024, 2064, 4096, 2097152, 65536, 1052672]
    [0, 1, 2, 0, 4, 1, 10, 0, 4, 16, 8, 0, 16] [2, 4, 16, 68, 512]
    [1, 34, 1092, 8, 272, 128, 4608, 2048] [2, 4, 16, 68, 512] [1, 0, 0, 8, 0, 2, 0, 32, 16, 0, 4, 128, 64] [1, 2, 4, 8, 16, 0, 0, 32, 0, 64, 0, 128, 0]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_3 : W (k := F2) (subsetMod 50279 hmask_3) ≅ subsetMod 76 hmask_4 :=
  W_iso_grade1_long hmask_3 hmask_4
    [(2 : Fin 16), (14 : Fin 16)] [(3 : Fin 16), (4 : Fin 16), (10 : Fin 16), (13 : Fin 16)] [(8 : Fin 16)] 5
    [4, 64] [8, 2, 1, 32, 16, 65792, 4096, 16384] [4, 2, 0, 1, 16, 8, 0, 0, 32, 0, 0, 0, 64, 0, 128, 0, 0, 0, 0, 0]
    [4, 128, 65792, 8192] [0, 0, 1, 0, 0, 0, 2, 8, 32, 64, 132, 272, 0, 512, 0, 1024, 32, 2112, 128, 4352] [4, 64, 263168, 128, 526336, 256, 512, 262144, 524288, 8192, 32768, 131584, 0] [4, 2, 0, 1, 16, 8, 0, 0, 0, 0, 0, 0, 64, 0, 128, 0, 32, 0, 0, 0]
    [4368] [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] [16] [4, 64, 263168, 128, 0, 256, 512, 262144, 2048, 8192, 32768, 131584, 526336]
    [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 2] [2, 1024] [0, 0, 256, 4, 8, 528, 0, 4096, 9216, 32, 64, 2176]
    [130, 1, 16] [2, 1024] [0, 0, 8, 16, 0, 512, 1024, 0, 4, 32, 0, 2048, 128, 256] [2, 0, 0, 0, 4, 0, 0, 1, 0, 4, 0, 1, 0, 0] [2, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0]
    [1, 2, 0, 0, 4, 0, 0, 8, 0, 4, 16, 8, 0, 16] [1, 2, 16, 128, 1024] [0, 0, 8, 16, 0, 512, 1024, 0, 4, 32, 0, 2048, 128, 256]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_4 : W (k := F2) (subsetMod 76 hmask_4) ≅ subsetMod 60960 hmask_5 :=
  W_iso_grade2 hmask_4 hmask_5
    [(2 : Fin 16)] [(1 : Fin 16), (7 : Fin 16), (10 : Fin 16)] [(9 : Fin 16), (11 : Fin 16)]
    [1] [1, 4, 16] [1, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0]
    [2, 64, 256] [0, 1, 0, 2, 0, 4, 64, 8, 256, 528, 1152, 2080] [2, 8, 32, 128, 512, 2048, 64, 1024, 256, 0, 0, 0] [1, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0]
    [528, 1152] [0, 0, 0, 0, 1, 2, 0, 4, 0, 1, 4, 2] [16, 32, 128] [2, 8, 32, 128, 0, 0, 64, 0, 256, 512, 1024, 2048] [16, 32, 128]
    [0, 1, 0, 0, 0, 1, 0, 0, 0, 1] [2] [0, 64, 0, 128, 0, 256, 1, 514, 0, 64, 4, 136, 0, 256, 16, 544] [2] [64, 0, 1024, 2056, 16384, 32896, 2, 8, 32, 128]
    [4, 1, 514, 256, 16, 8224, 4096] [64, 128, 1024, 2056, 16384, 32768, 2, 8, 32, 0] [2, 0, 1, 0, 16, 0, 0, 0, 8, 4, 0, 0, 64, 32, 0, 0] [2, 4, 1, 0, 16, 32, 0, 0, 8, 0, 0, 0, 64, 0, 0, 0]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_5 : W (k := F2) (subsetMod 60960 hmask_5) ≅ subsetMod 8192 hmask_6 :=
  W_iso_grade1_long hmask_5 hmask_6
    [(5 : Fin 16), (14 : Fin 16)] [(4 : Fin 16), (9 : Fin 16), (12 : Fin 16)] [(8 : Fin 16)] 6
    [1, 32] [1, 516, 256, 1024, 32, 16, 64] [1, 0, 2, 0, 32, 16, 64, 0, 4, 0, 8, 0]
    [2, 516, 128] [0, 1, 4, 10, 0, 0, 0, 16, 0, 4, 0, 40] [2, 2056, 4, 2048, 128, 0] [1, 0, 0, 0, 32, 16, 64, 0, 4, 2, 8, 0]
    [42] [0, 1, 0, 1, 0, 1] [2] [2, 0, 4, 8, 128, 2056]
    [0, 1, 2, 0, 4, 8, 0, 0, 1, 2, 0, 16, 4, 8, 0, 0, 16] [2, 4, 16, 32, 2048] [0, 64, 128, 1, 258, 516, 16384, 33792, 67584, 8, 4112, 8224]
    [1024] [2, 4, 16, 32, 2048] [8, 0, 0, 512, 0, 0, 2, 4, 16, 32, 0, 0, 1024, 2048, 64, 128, 256] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
    [0, 1, 2, 0, 4, 8, 0, 0, 1, 2, 16, 32, 4, 8, 0, 16, 32] [2, 4, 16, 32, 1024, 2048] [8, 0, 0, 512, 0, 0, 2, 4, 16, 32, 0, 0, 1024, 2048, 64, 128, 256]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_6 : W (k := F2) (subsetMod 8192 hmask_6) ≅ subsetMod 273 hmask_7 :=
  W_iso_grade2 hmask_6 hmask_7
    [(13 : Fin 16)] [(9 : Fin 16), (12 : Fin 16)] [(8 : Fin 16)]
    [1] [1] [1, 0, 0, 0]
    [4, 2] [0, 4, 1, 10] [4, 8, 2, 0] [1, 0, 0, 0]
    [10] [0, 1, 0, 1] [2] [4, 0, 2, 8] [2]
    [0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 2] [16, 32] [0, 1, 2, 0, 4, 8, 256, 528, 1056, 0, 64, 128] [16, 32] [2, 4, 16, 32, 0, 0, 1024, 2048, 64, 128, 256]
    [512, 8, 1] [2, 4, 16, 32, 128, 256, 1024, 2048, 64, 0, 0] [4, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0] [4, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_7 : W (k := F2) (subsetMod 273 hmask_7) ≅ subsetMod 7 hmask_8 :=
  W_iso_grade0 hmask_7 hmask_8
    [(0 : Fin 16)]
    [1] [1, 2, 4] [1, 2, 4]
    [1, 2, 4] [1, 2, 4]
    (by decide) rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_8 : W (k := F2) (subsetMod 7 hmask_8) ≅ subsetMod 128 hmask_9 :=
  W_iso_grade2 hmask_8 hmask_9
    [(2 : Fin 16)] [(3 : Fin 16), (6 : Fin 16)] [(7 : Fin 16)]
    [4] [8, 2, 1] [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    [4, 16] [0, 0, 1, 0, 8, 16, 34, 64, 128, 256, 516, 1024] [4, 64, 1024, 16, 32, 0, 128, 256, 512, 0, 2048] [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    [34] [0, 1, 2, 0, 0, 1, 0, 0, 0, 2, 0] [2, 4] [4, 0, 0, 16, 32, 64, 128, 256, 512, 1024, 2048] [2, 4]
    [0, 1, 0, 1] [2] [0, 4, 1, 10] [2] [4, 0, 2, 8]
    [1] [4, 8, 2, 0] [1, 0, 0, 0] [1, 0, 0, 0]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_9 : W (k := F2) (subsetMod 128 hmask_9) ≅ subsetMod 52224 hmask_10 :=
  W_iso_grade1_short hmask_9 hmask_10
    [(7 : Fin 16)] [(11 : Fin 16)]
    [1] [1] [1, 0]
    [2] [0, 1] [2] [1, 0] [2]
    [0, 0, 1, 2, 0, 0, 4, 8] [4, 8, 64, 128]
    [2, 1, 32, 16] [4, 8, 64, 128] [2, 1, 0, 0, 8, 4, 0, 0] [2, 1, 0, 0, 8, 4, 0, 0]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def step_10 : W (k := F2) (subsetMod 52224 hmask_10) ≅ subsetMod 8192 hmask_6 :=
  W_iso_grade1_short hmask_10 hmask_6
    [(14 : Fin 16)] [(13 : Fin 16)]
    [4] [16, 64, 1, 4] [4, 0, 8, 0, 1, 0, 2, 0]
    [2] [0, 1, 0, 2, 0, 4, 0, 8] [2, 8, 32, 128] [4, 0, 8, 0, 1, 0, 2, 0] [2, 8, 32, 128]
    [0, 1] [2]
    [1] [2] [1, 0] [1, 0]
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## Part 5: Orbit Periodicity and Refutation of `W^1(A) ≅ W^m(A)` -/

noncomputable def witer_iso_0 : WIter F2 ourA4 0 ≅ subsetMod 36657 hmask_0 := bimodA_iso_M0
noncomputable def witer_iso_1 : WIter F2 ourA4 1 ≅ subsetMod 12024 hmask_1 :=
  (W_iso_of_iso witer_iso_0).trans step_0
noncomputable def witer_iso_2 : WIter F2 ourA4 2 ≅ subsetMod 30434 hmask_2 :=
  (W_iso_of_iso witer_iso_1).trans step_1
noncomputable def witer_iso_3 : WIter F2 ourA4 3 ≅ subsetMod 50279 hmask_3 :=
  (W_iso_of_iso witer_iso_2).trans step_2
noncomputable def witer_iso_4 : WIter F2 ourA4 4 ≅ subsetMod 76 hmask_4 :=
  (W_iso_of_iso witer_iso_3).trans step_3
noncomputable def witer_iso_5 : WIter F2 ourA4 5 ≅ subsetMod 60960 hmask_5 :=
  (W_iso_of_iso witer_iso_4).trans step_4
noncomputable def witer_iso_6 : WIter F2 ourA4 6 ≅ subsetMod 8192 hmask_6 :=
  (W_iso_of_iso witer_iso_5).trans step_5
noncomputable def witer_iso_7 : WIter F2 ourA4 7 ≅ subsetMod 273 hmask_7 :=
  (W_iso_of_iso witer_iso_6).trans step_6
noncomputable def witer_iso_8 : WIter F2 ourA4 8 ≅ subsetMod 7 hmask_8 :=
  (W_iso_of_iso witer_iso_7).trans step_7
noncomputable def witer_iso_9 : WIter F2 ourA4 9 ≅ subsetMod 128 hmask_9 :=
  (W_iso_of_iso witer_iso_8).trans step_8
noncomputable def witer_iso_10 : WIter F2 ourA4 10 ≅ subsetMod 52224 hmask_10 :=
  (W_iso_of_iso witer_iso_9).trans step_9
noncomputable def witer_iso_11 : WIter F2 ourA4 11 ≅ subsetMod 8192 hmask_6 :=
  (W_iso_of_iso witer_iso_10).trans step_10

lemma witer_period_5 : ∀ n : ℕ, 6 ≤ n → Nonempty (WIter F2 ourA4 n ≅ WIter F2 ourA4 (n + 5)) := by
  intro n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction t with
  | zero =>
    exact ⟨witer_iso_6.trans witer_iso_11.symm⟩
  | succ t ih =>
    obtain ⟨e⟩ := ih
    have h1 : 6 + (t + 1) = (6 + t) + 1 := by omega
    have h2 : (6 + t) + 1 + 5 = (6 + t + 5) + 1 := by omega
    rw [h1, h2]
    exact ⟨W_iso_of_iso e⟩

lemma witer_reduce_tail : ∀ t : ℕ, Nonempty (WIter F2 ourA4 (6 + t) ≅ WIter F2 ourA4 (6 + t % 5)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 5
    · rw [Nat.mod_eq_of_lt ht]; exact ⟨Iso.refl _⟩
    · obtain ⟨e1⟩ := witer_period_5 (6 + (t - 5)) (by omega)
      have h_eq : 6 + (t - 5) + 5 = 6 + t := by omega
      rw [h_eq] at e1
      obtain ⟨e2⟩ := ih (t - 5) (by omega)
      have hmod : (t - 5) % 5 = t % 5 := by omega
      rw [hmod] at e2
      exact ⟨e1.symm.trans e2⟩

lemma card_eq_of_subsetMod_iso {mask1 mask2 : ℕ} {h1 : isConvex mask1 = true} {h2 : isConvex mask2 = true}
    (e : subsetMod mask1 h1 ≅ subsetMod mask2 h2) :
    2 ^ maskDim mask1 = 2 ^ maskDim mask2 := by
  let eq1 : (Fin (maskDim mask1) → F2) ≃ MonoCarrier (subsetMono mask1 h1) :=
    { toFun := MonoCarrier.mk, invFun := MonoCarrier.vec,
      left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl }
  let eq2 : MonoCarrier (subsetMono mask2 h2) ≃ (Fin (maskDim mask2) → F2) :=
    { toFun := MonoCarrier.vec, invFun := MonoCarrier.mk,
      left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl }
  let eqM : MonoCarrier (subsetMono mask1 h1) ≃ MonoCarrier (subsetMono mask2 h2) :=
    { toFun := e.hom
      invFun := e.inv
      left_inv := fun x => congrArg (fun f : subsetMod mask1 h1 ⟶ subsetMod mask1 h1 => f x) e.hom_inv_id
      right_inv := fun y => congrArg (fun f : subsetMod mask2 h2 ⟶ subsetMod mask2 h2 => f y) e.inv_hom_id }
  have hc := Fintype.card_congr ((eq1.trans eqM).trans eq2)
  simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hc

lemma not_iso_M1_M2 : ¬ Nonempty (subsetMod 12024 hmask_1 ≅ subsetMod 30434 hmask_2) := by
  rintro ⟨e⟩
  let b3 : B_alg := eB.symm (B0.single (id64 (3 : Fin 16)) 1)
  let v0 : MonoCarrier (subsetMono 12024 hmask_1) := MonoCarrier.basis ⟨0, by decide⟩
  have hact1 : subsetAct 12024 (id64 (3 : Fin 16)) ⟨0, by decide⟩ = some ⟨0, by decide⟩ := by decide
  have hact2 : ∀ c : Fin (maskDim 30434), subsetAct 30434 (id64 (3 : Fin 16)) c = none := by decide
  have hv0_fix : b3 • v0 = v0 := by
    rw [MonoCarrier.smul_B_alg, AlgEquiv.apply_symm_apply]
    dsimp only [v0]; rw [MonoCarrier.single_smul_basis]
    dsimp only [subsetMono]; rw [hact1]; rfl
  have hzero2 : ∀ y : MonoCarrier (subsetMono 30434 hmask_2), b3 • y = 0 := by
    intro y; apply MonoCarrier.ext; intro r
    rw [MonoCarrier.smul_B_alg, AlgEquiv.apply_symm_apply, MonoCarrier.smul_vec_single]
    apply Finset.sum_eq_zero; intro c _
    rw [if_neg (by rw [show (subsetMono 30434 hmask_2).act (id64 (3 : Fin 16)) c = none from hact2 c]; simp)]
  have hfv0 : e.hom v0 = 0 := by
    have h1 : e.hom (b3 • v0) = b3 • e.hom v0 := map_smul e.hom.hom b3 v0
    rw [hv0_fix, hzero2] at h1; exact h1
  have hv0_zero : v0 = 0 := by
    have h1 : e.inv (e.hom v0) = v0 :=
      congrArg (fun f : subsetMod 12024 hmask_1 ⟶ subsetMod 12024 hmask_1 => f v0) e.hom_inv_id
    rw [hfv0, map_zero e.inv.hom] at h1; exact h1.symm
  have h01 : (1 : F2) = 0 := by
    have h1 := congrArg (fun x : MonoCarrier (subsetMono 12024 hmask_1) => x.vec ⟨0, by decide⟩) hv0_zero
    change Pi.single (M := fun _ => F2) (⟨0, by decide⟩ : Fin (maskDim 12024)) 1 ⟨0, by decide⟩ = 0 at h1
    rwa [Pi.single_eq_same] at h1
  exact one_ne_zero h01

lemma not_W1_iso_Wm (m : ℕ) (hm : 2 ≤ m) :
    ¬ Nonempty (WIter F2 ourA4 1 ≅ WIter F2 ourA4 m) := by
  rintro ⟨e⟩
  have e1 : subsetMod 12024 hmask_1 ≅ WIter F2 ourA4 m := witer_iso_1.symm.trans e
  have hcase : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m := by omega
  rcases hcase with rfl | rfl | rfl | rfl | h6
  · exact not_iso_M1_M2 ⟨e1.trans witer_iso_2⟩
  · have hc := card_eq_of_subsetMod_iso (e1.trans witer_iso_3)
    exact absurd hc (by decide)
  · have hc := card_eq_of_subsetMod_iso (e1.trans witer_iso_4)
    exact absurd hc (by decide)
  · have hc := card_eq_of_subsetMod_iso (e1.trans witer_iso_5)
    exact absurd hc (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h6
    obtain ⟨ered⟩ := witer_reduce_tail t
    have hrem : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    rcases hrem with hr | hr | hr | hr | hr
    · rw [hr] at ered
      have hc := card_eq_of_subsetMod_iso ((e1.trans ered).trans witer_iso_6)
      exact absurd hc (by decide)
    · rw [hr] at ered
      have hc := card_eq_of_subsetMod_iso ((e1.trans ered).trans witer_iso_7)
      exact absurd hc (by decide)
    · rw [hr] at ered
      have hc := card_eq_of_subsetMod_iso ((e1.trans ered).trans witer_iso_8)
      exact absurd hc (by decide)
    · rw [hr] at ered
      have hc := card_eq_of_subsetMod_iso ((e1.trans ered).trans witer_iso_9)
      exact absurd hc (by decide)
    · rw [hr] at ered
      have hc := card_eq_of_subsetMod_iso ((e1.trans ered).trans witer_iso_10)
      exact absurd hc (by decide)

end MO372270Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372270.main) := by
  intro h
  obtain ⟨m, hm, hiso⟩ := h.2 (ZMod 2) MO372270Proof.ourA4
  exact MO372270Proof.not_W1_iso_Wm m hm hiso



