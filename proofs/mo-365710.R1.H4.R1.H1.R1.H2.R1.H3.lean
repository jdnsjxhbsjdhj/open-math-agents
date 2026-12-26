import OMAReductions.R_mo_365710_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped TensorProduct Matrix

namespace OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1

local instance assocLie (A : Type) [Ring A] : LieRing A := LieRing.ofAssociativeRing

private abbrev Env (K : Type) [Field K] (G : Type) [LieRing G] [LieAlgebra K G] :=
  UniversalEnvelopingAlgebra K G

private def inclusion {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) : Env K N →ₐ[K] Env K G :=
  UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp N.incl)

@[simp] theorem inclusion_gen {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) (a : N) :
    inclusion N (UniversalEnvelopingAlgebra.ι K a) = UniversalEnvelopingAlgebra.ι K (a : G) := by
  simp [inclusion]

private def product {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) : Env K N ⊗[K] Env K B →ₗ[K] Env K G :=
  (LinearMap.mul' K (Env K G)).comp
    (TensorProduct.map (inclusion N).toLinearMap (inclusion B).toLinearMap)

@[simp] theorem product_tmul {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) (a : Env K N) (b : Env K B) :
    product N B (a ⊗ₜ[K] b) = inclusion N a * inclusion B b := rfl

def H2 : Prop :=
  ∀ (K G : Type) [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G), N.toSubmodule ⊔ B.toSubmodule = ⊤ →
      Function.Surjective (product N B)

section Matrices

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

private def Supported (w : I → ℤ) (d : ℤ) (A : Matrix I I K) : Prop :=
  ∀ i j, w i - w j < d → A i j = 0

omit [DecidableEq I] in
theorem supported_mul {w : I → ℤ} {d e : ℤ} {A B : Matrix I I K}
    (ha : Supported w d A) (hb : Supported w e B) : Supported w (d + e) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : w i - w l < d
  · rw [ha i l hl, zero_mul]
  · rw [hb l j (by omega), mul_zero]

private def triangular (w : I → ℤ) (d : ℤ) (hd : 0 ≤ d) : LieSubalgebra K (Matrix I I K) where
  carrier := { A | Supported w d A }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a i j + b i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c a ha i j hij
    change c * a i j = 0
    rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro a b ha hb i j hij
    change (a * b) i j - (b * a) i j = 0
    rw [supported_mul ha hb i j (by omega), supported_mul hb ha i j (by omega), sub_zero]

private abbrev Lower (w : I → ℤ) : LieSubalgebra K (Matrix I I K) := triangular w 1 (by omega)
private abbrev Upper (w : I → ℤ) : LieSubalgebra K (Matrix I I K) := triangular (-w) 0 (by omega)

theorem triangular_disjoint (w : I → ℤ) :
    Disjoint (Lower (K := K) w).toSubmodule (Upper (K := K) w).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro a ha hb
  change Supported w 1 a at ha
  change Supported (-w) 0 a at hb
  ext i j
  change a i j = 0
  by_cases h : w i ≤ w j
  · exact ha i j (by omega)
  · apply hb
    simp only [Pi.neg_apply]
    omega

theorem triangular_sup (w : I → ℤ) :
    (Lower (K := K) w).toSubmodule ⊔ (Upper (K := K) w).toSubmodule = ⊤ := by
  apply top_unique
  intro a _
  let l : Matrix I I K := fun i j => if w j < w i then a i j else 0
  rw [Submodule.mem_sup]
  refine ⟨l, ?_, a - l, ?_, add_sub_cancel _ _⟩
  · change Supported w 1 l
    intro i j h
    exact if_neg (by omega)
  · change Supported (-w) 0 (a - l)
    intro i j h
    simp only [Pi.neg_apply] at h
    change a i j - l i j = 0
    simp [l, show w j < w i by omega]

private def lowerEntry (w : I → ℤ) (i j : I) (h : w i - w j = 1) :
    Lower (K := K) w →ₗ⁅K⁆ K where
  toFun a := a.val i j
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  map_lie' := by
    intro a b
    change (a.val * b.val) i j - (b.val * a.val) i j =
      a.val i j * b.val i j - b.val i j * a.val i j
    have ha : Supported w 1 a.val := a.property
    have hb : Supported w 1 b.val := b.property
    rw [supported_mul ha hb i j (by omega), supported_mul hb ha i j (by omega), mul_comm, sub_self, sub_self]

theorem upper_diag_mul (w : I → ℤ) (hw : Function.Injective w)
    (a b : Upper (K := K) w) (i : I) :
    (a.val * b.val) i i = a.val i i * b.val i i := by
  have ha : Supported (-w) 0 a.val := a.property
  have hb : Supported (-w) 0 b.val := b.property
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    have hj' : w j ≠ w i := fun he => hj (hw he)
    by_cases h : w j < w i
    · rw [ha i j (by simp only [Pi.neg_apply]; omega), zero_mul]
    · rw [hb j i (by simp only [Pi.neg_apply]; omega), mul_zero]
  · simp

private def upperDiag (w : I → ℤ) (hw : Function.Injective w) {F : Type} [Fintype F]
    (idx : F → I) (c : F → K) : Upper (K := K) w →ₗ⁅K⁆ K where
  toFun a := ∑ j, c j * a.val (idx j) (idx j)
  map_add' := by
    intro a b
    change (∑ j, c j * (a.val (idx j) (idx j) + b.val (idx j) (idx j))) = _
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro s a
    change (∑ j, c j * (s * a.val (idx j) (idx j))) = s * ∑ j, c j * a.val (idx j) (idx j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  map_lie' := by
    intro a b
    change (∑ j, c j * ((a.val * b.val) (idx j) (idx j) - (b.val * a.val) (idx j) (idx j))) = _
    simp only [upper_diag_mul w hw, mul_comm (b.val _ _) (a.val _ _), sub_self, mul_zero,
      Finset.sum_const_zero, LieRing.of_associative_ring_bracket, mul_comm (_ : K), sub_self]

end Matrices

/-- The injective part of ordered triangular factorization for matrices. -/
def H1 : Prop :=
  ∀ (K I : Type) [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (w : I → ℤ), Function.Injective w →
      Function.Injective (product (Lower (K := K) w) (Upper w))

section Test

variable {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
variable (N B : LieSubalgebra K G)

private def testTensor (ψ : Env K N →ₐ[K] K) (χ : Env K B →ₐ[K] K) :
    Env K N ⊗[K] Env K B →ₗ[K] K :=
  (LinearMap.mul' K K).comp (TensorProduct.map ψ.toLinearMap χ.toLinearMap)

theorem testTensor_tmul (ψ : Env K N →ₐ[K] K) (χ : Env K B →ₐ[K] K)
    (a : Env K N) (b : Env K B) : testTensor N B ψ χ (a ⊗ₜ[K] b) = ψ a * χ b := rfl

theorem exists_test (h : Function.Bijective (product N B))
    (ψ : Env K N →ₐ[K] K) (χ : Env K B →ₐ[K] K) :
    ∃ E : Env K G →ₗ[K] K, (∀ a, E (inclusion N a) = ψ a) ∧
      ∀ z b, E (z * inclusion B b) = E z * χ b := by
  let e := LinearEquiv.ofBijective (product N B) h
  let E := (testTensor N B ψ χ).comp e.symm.toLinearMap
  have eval_prod (t : Env K N ⊗[K] Env K B) : E (product N B t) = testTensor N B ψ χ t := by
    change testTensor N B ψ χ (e.symm (e t)) = _
    rw [e.symm_apply_apply]
  refine ⟨E, fun a => ?_, fun z b => ?_⟩
  · have hk := eval_prod (a ⊗ₜ[K] (1 : Env K B))
    simpa only [product_tmul, map_one, mul_one, testTensor_tmul] using hk
  · obtain ⟨t, rfl⟩ := h.2 z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      rw [product_tmul, mul_assoc, ← map_mul, ← product_tmul, eval_prod, testTensor_tmul,
        ← product_tmul, eval_prod, testTensor_tmul, map_mul, mul_assoc]
    | add a c ha hc => simp only [map_add, add_mul] at *; rw [ha, hc]

end Test

open MvPolynomial

private abbrev Ind (n : ℕ) := Fin n ⊕ Fin n
private abbrev Symp (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K

private def height {n : ℕ} : Ind n → ℤ :=
  Sum.elim (fun i => (i.val : ℤ)) (fun i => 2 * (n : ℤ) - 1 - i.val)

theorem height_injective (n : ℕ) : Function.Injective (@height n) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (Fin.ext (by change (i.val : ℤ) = j.val at h; omega))
  · change (i.val : ℤ) = 2 * (n : ℤ) - 1 - j.val at h
    omega
  · change 2 * (n : ℤ) - 1 - i.val = (j.val : ℤ) at h
    omega
  · exact congrArg Sum.inr (Fin.ext (by
      change 2 * (n : ℤ) - 1 - i.val = 2 * (n : ℤ) - 1 - j.val at h
      omega))

section Symplectic

variable {K : Type} [Field K] {n : ℕ}

private def pos (a : Symp K n) : Prop :=
  (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
  (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

private def shifted (e : MvPolynomial (Fin n) K →ₐ[K] Env K (Symp K n)) : Prop :=
  ∀ i, ∃ h : Symp K n, h.val = Matrix.diagonal
    (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
    e (X i) = UniversalEnvelopingAlgebra.ι K h +
      algebraMap K (Env K (Symp K n)) ((n : K) - i.val)

private def verma (e : MvPolynomial (Fin n) K →ₐ[K] Env K (Symp K n)) (x : Fin n → K) :
    Ideal (Env K (Symp K n)) :=
  Ideal.span
    ({a | ∃ b : Symp K n, pos b ∧ a = UniversalEnvelopingAlgebra.ι K b} ∪
      Set.range (fun i => e (X i) - algebraMap K _ (x i)))

theorem pos_upper (a : Symp K n) (ha : pos a) : Supported (-height) 0 a.val := by
  have hblocks : a.val.toBlocks₂₂ = -a.val.toBlocks₁₁ᵀ := by
    have hb := (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mp
      (show Matrix.fromBlocks a.val.toBlocks₁₁ a.val.toBlocks₁₂ a.val.toBlocks₂₁
        a.val.toBlocks₂₂ ∈ Symp K n by rw [Matrix.fromBlocks_toBlocks]; exact a.property)
    exact hb.2.2
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · change -(i.val : ℤ) - -(j.val : ℤ) < 0 at hij
    exact ha.1 i j (by change j.val ≤ i.val; omega)
  · change -(i.val : ℤ) - -(2 * (n : ℤ) - 1 - j.val) < 0 at hij
    omega
  · exact ha.2 i j
  · change -(2 * (n : ℤ) - 1 - i.val) - -(2 * (n : ℤ) - 1 - j.val) < 0 at hij
    change a.val.toBlocks₂₂ i j = 0
    rw [hblocks]
    change -a.val (.inl j) (.inl i) = 0
    rw [ha.1 j i (by change i.val ≤ j.val; omega), neg_zero]

theorem diagonal_upper (c : Ind n → K) :
    Supported (-height) 0 (Matrix.diagonal c) := by
  intro i j hij
  apply Matrix.diagonal_apply_ne
  intro h
  subst j
  exact (lt_irrefl (0 : ℤ)) (by simpa only [sub_self] using hij)

private def ambient (K : Type) [Field K] (n : ℕ) :
    Env K (Symp K n) →ₐ[K] Env K (Matrix (Ind n) (Ind n) K) :=
  inclusion (Symp K n)

theorem separate [CharZero K] (inj : H1) (surj : H2)
    (e : MvPolynomial (Fin n) K →ₐ[K] Env K (Symp K n)) (he : shifted e)
    (x : Fin n → K) (r : Symp K n) (hr : Supported height 1 r.val)
    (i j : Ind n) (hgap : height i - height j = 1) (hentry : r.val i j = 1) (p : ℕ) :
    UniversalEnvelopingAlgebra.ι K r ^ p ∉ verma e x := by
  let N : LieSubalgebra K (Matrix (Ind n) (Ind n) K) := Lower height
  let B : LieSubalgebra K (Matrix (Ind n) (Ind n) K) := Upper height
  let ψ := UniversalEnvelopingAlgebra.lift K (lowerEntry (K := K) height i j hgap)
  let χ : Env K B →ₐ[K] K := UniversalEnvelopingAlgebra.lift K
    (upperDiag height (height_injective n) Sum.inl (fun t : Fin n => x t - ((n : K) - t.val)))
  have hp : Function.Bijective (product N B) :=
    ⟨inj K _ height (height_injective n), surj K _ N B (triangular_sup height)⟩
  obtain ⟨E, hN, hB⟩ := exists_test N B hp ψ χ
  let F := ambient K n
  let J₀ : Ideal (Env K (Symp K n)) :=
    { carrier := {a | ∀ z, E (F z * F a) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb z
        rw [map_add, mul_add, map_add, ha z, hb z, add_zero]
      smul_mem' := by
        intro z a ha u
        change E (F u * F (z * a)) = 0
        rw [map_mul F z a, ← mul_assoc, ← map_mul F u z]
        exact ha (u * z) }
  have hJ : verma e x ≤ J₀ := by
    apply Ideal.span_le.mpr
    rintro _ (⟨a, ha, rfl⟩ | ⟨t, rfl⟩)
    · let b : B := ⟨a.val, pos_upper a ha⟩
      have hrel : F (UniversalEnvelopingAlgebra.ι K a) =
          inclusion B (UniversalEnvelopingAlgebra.ι K b) := by
        simp only [F, ambient, inclusion_gen]; rfl
      have hchi : χ (UniversalEnvelopingAlgebra.ι K b) = 0 := by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        change (∑ l : Fin n, (x l - ((n : K) - l.val)) * a.val (.inl l) (.inl l)) = 0
        simp [ha.1 _ _ le_rfl]
      intro z
      rw [hrel, hB, hchi, mul_zero]
    · obtain ⟨a, ha, hshift⟩ := he t
      let b : B := ⟨a.val, ha ▸ diagonal_upper _⟩
      have hrel : F (UniversalEnvelopingAlgebra.ι K a) =
          inclusion B (UniversalEnvelopingAlgebra.ι K b) := by
        simp only [F, ambient, inclusion_gen]; rfl
      have hchi : χ (UniversalEnvelopingAlgebra.ι K b) = x t - ((n : K) - t.val) := by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        change (∑ l : Fin n, (x l - ((n : K) - l.val)) * a.val (.inl l) (.inl l)) = _
        simp [ha, Matrix.diagonal_apply_eq, mul_ite]
      let b' := UniversalEnvelopingAlgebra.ι K b +
        algebraMap K (Env K B) ((n : K) - t.val) - algebraMap K (Env K B) (x t)
      have hb' : χ b' = 0 := by
        have hscalar (c : K) : χ (algebraMap K (Env K B) c) = c := χ.commutes c
        dsimp only [b']
        rw [map_sub, map_add, hchi, hscalar, hscalar, sub_add_cancel, sub_self]
      have hrel' : F (e (X t) - algebraMap K _ (x t)) = inclusion B b' := by
        simp only [hshift, b', map_sub, map_add, AlgHom.commutes, hrel]
      intro z
      rw [hrel', hB, hb', mul_zero]
  let a : N := ⟨r.val, hr⟩
  have hrel : F (UniversalEnvelopingAlgebra.ι K r) =
      inclusion N (UniversalEnvelopingAlgebra.ι K a) := by
    simp only [F, ambient, inclusion_gen]; rfl
  intro hmem
  have hzero : E (F 1 * F (UniversalEnvelopingAlgebra.ι K r ^ p)) = 0 := hJ hmem 1
  rw [map_one, one_mul, map_pow, hrel, ← map_pow, hN, map_pow,
    UniversalEnvelopingAlgebra.lift_ι_apply] at hzero
  change (r.val i j) ^ p = 0 at hzero
  rw [hentry, one_pow] at hzero
  exact one_ne_zero hzero

end Symplectic

theorem main : H1 → H2 → OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 K _ _ _ k _
  dsimp only
  intro e he x m
  constructor
  · intro i _
    let a : Symp K (k + 1) :=
      ⟨Matrix.fromBlocks (Matrix.single i.succ i.castSucc 1) 0 0
        (-Matrix.single i.castSucc i.succ 1),
        (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).2
          (by simp [Matrix.transpose_single])⟩
    have hgap : height (.inl i.succ) - height (.inl i.castSucc) = 1 := by
      change ((i.val + 1 : ℕ) : ℤ) - (i.val : ℤ) = 1
      omega
    have ha : Supported height 1 a.val := by
      intro p q hp
      rcases p with p | p <;> rcases q with q | q
      · change Matrix.single i.succ i.castSucc (1 : K) p q = 0
        apply Matrix.single_apply_of_ne
        rintro ⟨rfl, rfl⟩
        omega
      · rfl
      · rfl
      · change -Matrix.single i.castSucc i.succ (1 : K) p q = 0
        rw [Matrix.single_apply_of_ne, neg_zero]
        rintro ⟨rfl, rfl⟩
        change (2 * ((k + 1 : ℕ) : ℤ) - 1 - i.val) -
          (2 * ((k + 1 : ℕ) : ℤ) - 1 - ((i.val + 1 : ℕ) : ℤ)) < 1 at hp
        omega
    exact separate h1 h2 e he x a ha (.inl i.succ) (.inl i.castSucc) hgap
      (Matrix.single_apply_same ..) (m + 1)
  · intro _
    let j := Fin.last k
    let a : Symp K (k + 1) :=
      ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0,
        (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).2
          (by simp [Matrix.transpose_single])⟩
    have hgap : height (.inr j) - height (.inl j) = 1 := by
      change (2 * ((k + 1 : ℕ) : ℤ) - 1 - (k : ℤ)) - (k : ℤ) = 1
      omega
    have ha : Supported height 1 a.val := by
      intro p q hp
      rcases p with p | p <;> rcases q with q | q
      · rfl
      · rfl
      · change Matrix.single j j (1 : K) p q = 0
        apply Matrix.single_apply_of_ne
        rintro ⟨rfl, rfl⟩
        omega
      · rfl
    exact separate h1 h2 e he x a ha (.inr j) (.inl j) hgap
      (Matrix.single_apply_same ..) (m + 1)

end OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1


-- Credit: @bigdegenenergy

open scoped TensorProduct Matrix
namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1

local instance assocLie (A : Type) [Ring A] : LieRing A := LieRing.ofAssociativeRing

abbrev Env (K : Type) [Field K] (G : Type) [LieRing G] [LieAlgebra K G] :=
  UniversalEnvelopingAlgebra K G

def inclusion {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) : Env K N →ₐ[K] Env K G :=
  UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp N.incl)

@[simp] theorem inclusion_gen {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) (a : N) :
    inclusion N (UniversalEnvelopingAlgebra.ι K a) = UniversalEnvelopingAlgebra.ι K (a : G) := by
  simp [inclusion]

def product {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) : Env K N ⊗[K] Env K B →ₗ[K] Env K G :=
  (LinearMap.mul' K (Env K G)).comp
    (TensorProduct.map (inclusion N).toLinearMap (inclusion B).toLinearMap)

@[simp] theorem product_tmul {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) (a : Env K N) (b : Env K B) :
    product N B (a ⊗ₜ[K] b) = inclusion N a * inclusion B b := rfl

section Matrices

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

def Supported (w : I → ℤ) (d : ℤ) (A : Matrix I I K) : Prop :=
  ∀ i j, w i - w j < d → A i j = 0

theorem supported_mul {w : I → ℤ} {d e : ℤ} {A B : Matrix I I K}
    (ha : Supported w d A) (hb : Supported w e B) : Supported w (d + e) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : w i - w l < d
  · rw [ha i l hl, zero_mul]
  · rw [hb l j (by omega), mul_zero]

def triangular (w : I → ℤ) (d : ℤ) (hd : 0 ≤ d) : LieSubalgebra K (Matrix I I K) where
  carrier := { A | Supported w d A }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a i j + b i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c a ha i j hij
    change c * a i j = 0
    rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro a b ha hb i j hij
    change (a * b) i j - (b * a) i j = 0
    rw [supported_mul ha hb i j (by omega), supported_mul hb ha i j (by omega), sub_zero]

abbrev Lower (w : I → ℤ) : LieSubalgebra K (Matrix I I K) := triangular w 1 (by omega)
abbrev Upper (w : I → ℤ) : LieSubalgebra K (Matrix I I K) := triangular (-w) 0 (by omega)

end Matrices
theorem env_word_induction {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (P : Env K G → Prop)
    (h1 : P 1) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (s : K) a, P a → P (s • a))
    (hstep : ∀ (x : G) a, P a → P (UniversalEnvelopingAlgebra.ι K x * a)) :
    ∀ a, P a := by
  let mk := UniversalEnvelopingAlgebra.mkAlgHom K G
  have hs (a : TensorAlgebra K G) : ∀ b, P b → P (mk a * b) := by
    induction a using TensorAlgebra.induction with
    | algebraMap s =>
      intro b hb
      rw [mk.commutes, ← Algebra.smul_def]
      exact hsmul s b hb
    | ι x => exact hstep x
    | mul a b ha hb =>
      intro c hc
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hc)
    | add a b ha hb =>
      intro c hc
      rw [map_add, add_mul]
      exact hadd _ _ (ha _ hc) (hb _ hc)
  intro a
  have hmk : Function.Surjective mk :=
    RingCon.mkₐ_surjective (α := K) (UniversalEnvelopingAlgebra.ringCon K G)
  obtain ⟨t, ht⟩ := hmk a
  have h := hs t 1 h1
  rw [mul_one, ht] at h
  exact h

section Ordered

variable {K G A : Type} [Field K] [LieRing G] [LieAlgebra K G]

def word (b : A → G) (l : List A) : Env K G :=
  (l.map fun a => UniversalEnvelopingAlgebra.ι K (b a)).prod

@[simp] theorem word_nil (b : A → G) : word (K := K) b [] = 1 := rfl

@[simp] theorem word_cons (b : A → G) (a : A) (l : List A) :
    word (K := K) b (a :: l) = UniversalEnvelopingAlgebra.ι K (b a) * word b l := rfl

@[simp] theorem word_append (b : A → G) (l l' : List A) :
    word (K := K) b (l ++ l') = word b l * word b l' := by
  simp [word]

def shorter (b : A → G) (d : ℕ) : Submodule K (Env K G) :=
  Submodule.span K {u | ∃ l : List A, l.length < d ∧ u = word b l}

theorem shorter_mono (b : A → G) {d e : ℕ} (hle : d ≤ e) :
    shorter (K := K) b d ≤ shorter b e := by
  apply Submodule.span_mono
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, lt_of_lt_of_le hl hle, rfl⟩

theorem left_shorter (b : A → G) (a : A) {u : Env K G} {d : ℕ}
    (hu : u ∈ shorter b d) : word b [a] * u ∈ shorter b (d + 1) := by
  apply Submodule.span_induction (p := fun u _ => word b [a] * u ∈ shorter b (d + 1)) _ _ _ _ hu
  · rintro _ ⟨l, hl, rfl⟩
    rw [← word_append]
    exact Submodule.subset_span ⟨a :: l, by simp only [List.length_cons]; omega, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact (shorter b (d + 1)).add_mem hx hy
  · intro s y _ hy
    rw [mul_smul_comm]
    exact (shorter b (d + 1)).smul_mem s hy

theorem prepend_spanned (b : A → G) (l : List A) {v : G}
    (hv : v ∈ Submodule.span K (Set.range b)) :
    UniversalEnvelopingAlgebra.ι K v * word b l ∈ shorter b (l.length + 2) := by
  apply Submodule.span_induction
    (p := fun v _ => UniversalEnvelopingAlgebra.ι K v * word b l ∈ shorter b (l.length + 2)) _ _ _ _ hv
  · rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a :: l, by simp only [List.length_cons]; omega, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add, add_mul]
    exact (shorter b _).add_mem hx hy
  · intro s y _ hy
    rw [map_smul, smul_mul_assoc]
    exact (shorter b _).smul_mem s hy

theorem word_perm_shorter (b : A → G) (hb : Submodule.span K (Set.range b) = ⊤)
    {l l' : List A} (hp : l.Perm l') :
    word (K := K) b l - word b l' ∈ shorter b l.length := by
  induction hp with
  | nil => simp
  | cons a h ih =>
    simpa only [List.length_cons, word_cons, word_nil, mul_one, mul_sub] using left_shorter b a ih
  | swap a c l =>
    simp only [word_cons, List.length_cons, ← mul_assoc, ← sub_mul]
    have he := (UniversalEnvelopingAlgebra.ι K (L := G)).map_lie (x := b c) (y := b a)
    change UniversalEnvelopingAlgebra.ι K ⁅b c, b a⁆ =
      UniversalEnvelopingAlgebra.ι K (b c) * UniversalEnvelopingAlgebra.ι K (b a) -
      UniversalEnvelopingAlgebra.ι K (b a) * UniversalEnvelopingAlgebra.ι K (b c) at he
    rw [← he]
    exact prepend_spanned b l (hb.symm ▸ Submodule.mem_top)
  | trans h g ih ig =>
    rw [← h.length_eq] at ig
    simpa only [sub_add_sub_cancel] using (shorter b _).add_mem ih ig

abbrev Ordered (A : Type) [LE A] := {l : List A // l.Pairwise (· ≤ ·)}

theorem ordered_span (b : A → G) [LinearOrder A]
    (hb : Submodule.span K (Set.range b) = ⊤) :
    Submodule.span K (Set.range (fun a : Ordered A => word (K := K) b a.val)) = ⊤ := by
  let R := Submodule.span K (Set.range (fun a : Ordered A => word (K := K) b a.val))
  have mem_word (d : ℕ) (l : List A) (hlen : l.length = d) : word b l ∈ R := by
    induction d using Nat.strong_induction_on generalizing l with
    | h d ih =>
      let t := l.mergeSort (fun a c => a ≤ c)
      have ht : t.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
      have hm : word b t ∈ R := Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩
      have hsub : shorter b d ≤ R := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u, hu, rfl⟩
        exact ih u.length hu u rfl
      have hp : l.Perm t := (List.mergeSort_perm _ _).symm
      have hδ := word_perm_shorter b hb hp
      rw [hlen] at hδ
      simpa only [sub_add_cancel] using R.add_mem (hsub hδ) hm
  have hstep (x : G) (u : Env K G) (hu : u ∈ R) :
      UniversalEnvelopingAlgebra.ι K x * u ∈ R := by
    have hx : x ∈ Submodule.span K (Set.range b) := hb.symm ▸ Submodule.mem_top
    apply Submodule.span_induction
      (p := fun x _ => UniversalEnvelopingAlgebra.ι K x * u ∈ R) _ _ _ _ hx
    · rintro _ ⟨a, rfl⟩
      apply Submodule.span_induction
        (p := fun u _ => UniversalEnvelopingAlgebra.ι K (b a) * u ∈ R) _ _ _ _ hu
      · rintro _ ⟨l, rfl⟩
        exact mem_word _ (a :: l.val) rfl
      · simp
      · intro y z _ _ hy hz
        rw [mul_add]
        exact R.add_mem hy hz
      · intro s y _ hy
        rw [mul_smul_comm]
        exact R.smul_mem s hy
    · simp
    · intro y z _ _ hy hz
      rw [map_add, add_mul]
      exact R.add_mem hy hz
    · intro s y _ hy
      rw [map_smul, smul_mul_assoc]
      exact R.smul_mem s hy
  apply top_unique
  intro u _
  exact env_word_induction (fun u => u ∈ R) (mem_word 0 [] rfl)
    (fun _ _ => R.add_mem) (fun s _ => R.smul_mem s) hstep u

end Ordered
namespace Symbol

open MvPolynomial

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {A : Type}

abbrev Label (I : Type) := I × I
abbrev Q (K I : Type) [Field K] := MvPolynomial (Label I ⊕ Label I) K
abbrev P (K I : Type) [Field K] := MvPolynomial (Label I) K

noncomputable def coordinates : Matrix I I (Q K I) := fun i j => X (.inl (i, j))

noncomputable def deriv (a : Matrix I I K) : Derivation K (Q K I) (Q K I) :=
  mkDerivation K (Sum.elim (fun ij => ((coordinates : Matrix I I (Q K I)) * a.map (C : K →+* Q K I)) ij.1 ij.2) 0)

@[simp] theorem deriv_matrix (a : Matrix I I K) (i j : I) :
    deriv a (X (.inl (i,j))) = ((coordinates : Matrix I I (Q K I)) * a.map (C : K →+* Q K I)) i j :=
  mkDerivation_X _ _ _

@[simp] theorem deriv_symbol (a : Matrix I I K) (ij : Label I) :
    deriv a (X (.inr ij)) = 0 := mkDerivation_X _ _ _

theorem deriv_matrix_mul (a b : Matrix I I K) (i j : I) :
    deriv a (((coordinates : Matrix I I (Q K I)) * b.map (C : K →+* Q K I)) i j) =
      (((coordinates : Matrix I I (Q K I)) * a.map (C : K →+* Q K I) * b.map (C : K →+* Q K I))) i j := by
  simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, zero_mul, mul_zero, add_zero,
    zero_add, coordinates, deriv_matrix, Matrix.mul_apply, mul_comm]

noncomputable def matrixEnd : Matrix I I K →ₗ⁅K⁆ Module.End K (Q K I) where
  toFun a := (deriv a).toLinearMap
  map_add' a b := by
    have h : deriv (a + b) = deriv a + deriv b := by
      apply MvPolynomial.derivation_ext
      intro x
      rcases x with ⟨i,j⟩ | ij
      · simp only [deriv_matrix, Derivation.add_apply, Matrix.map_add _ (map_add C),
          Matrix.mul_add, Matrix.add_apply]
      · simp only [deriv_symbol, Derivation.add_apply, add_zero]
    exact congrArg Derivation.toLinearMap h
  map_smul' c a := by
    have h : deriv (c • a) = c • deriv a := by
      apply MvPolynomial.derivation_ext
      intro x
      rcases x with ⟨i,j⟩ | ij
      · rw [deriv_matrix, Derivation.smul_apply, deriv_matrix, Matrix.mul_apply, Matrix.mul_apply]
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
        simp only [Algebra.smul_def, ← algebraMap_eq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      · simp only [deriv_symbol, Derivation.smul_apply, smul_zero]
    exact congrArg Derivation.toLinearMap h
  map_lie' {a b} := by
    have h : ⁅deriv a, deriv b⁆ = deriv (a * b - b * a) := by
      apply MvPolynomial.derivation_ext
      intro x
      rcases x with ⟨i,j⟩ | ij
      · rw [Derivation.commutator_apply, deriv_matrix, deriv_matrix_mul,
          deriv_matrix, deriv_matrix_mul, deriv_matrix, Matrix.map_sub, Matrix.map_mul,
          Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.sub_apply]
        exact map_sub C
      · simp only [Derivation.commutator_apply, deriv_symbol, map_zero, sub_zero]
    exact (congrArg Derivation.toLinearMap h).symm.trans Derivation.commutator_coe_linear_map

noncomputable def representation : Env K (Matrix I I K) →ₐ[K] Module.End K (Q K I) :=
  UniversalEnvelopingAlgebra.lift K matrixEnd

theorem representation_gen (a : Matrix I I K) (f : Q K I) :
    representation (UniversalEnvelopingAlgebra.ι K a) f = deriv a f := by
  rw [representation, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

noncomputable def ev : Q K I →ₐ[K] P K I :=
  aeval (Sum.elim (fun ij => if ij.1 = ij.2 then 1 else 0) X)

noncomputable def testPoly : Q K I :=
  ∑ ij : Label I, (X (.inl ij) - C (if ij.1 = ij.2 then 1 else 0)) * X (.inr ij)

theorem ev_test : ev (testPoly : Q K I) = 0 := by
  simp [ev, testPoly]

theorem ev_deriv_test (a : Matrix I I K) :
    ev (deriv a testPoly) = ∑ ij : Label I, C (a ij.1 ij.2) * X ij := by
  rw [testPoly, map_sum, map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [Derivation.leibniz, smul_eq_mul, deriv_symbol, mul_zero, zero_add, add_zero,
    map_sub, ← algebraMap_eq, Derivation.map_algebraMap, sub_zero, deriv_matrix, map_mul,
    ev, aeval_X, Sum.elim_inr]
  rw [mul_comm (X (i,j))]
  congr 1
  rw [Matrix.mul_apply, map_sum]
  simp [coordinates, Matrix.map_apply, Matrix.one_apply]

theorem ev_deriv_single (i j : I) :
    ev (deriv (Matrix.single i j (1 : K)) testPoly) = X (i,j) := by
  rw [ev_deriv_test, Finset.sum_eq_single (i,j)]
  · simp
  · rintro ⟨k,l⟩ _ h
    rw [Matrix.single_apply_of_ne, map_zero, zero_mul]
    rintro ⟨rfl, rfl⟩
    exact h rfl
  · simp

theorem power_remainder (b : A → Matrix I I K) (l : List A) (d : ℕ) (f : Q K I) :
    ∃ r : Q K I, representation (word b l) (f ^ (d + l.length)) =
      (((d + l.length).descFactorial l.length : ℕ) : Q K I) *
        f ^ d * (l.map (fun a => deriv (b a) f)).prod + f ^ (d + 1) * r := by
  induction l generalizing d with
  | nil => exact ⟨0, by simp [Module.End.one_apply]⟩
  | cons a l ih =>
    obtain ⟨r, hr⟩ := ih (d + 1)
    have hn : d + (a :: l).length = d + 1 + l.length := by simp only [List.length_cons]; omega
    let c : ℕ := (d + 1 + l.length).descFactorial l.length
    let s : Q K I := (l.map fun a => deriv (b a) f).prod
    let D := deriv (b a)
    change representation (word b l) (f ^ (d + 1 + l.length)) =
      (c : Q K I) * f ^ (d + 1) * s + f ^ (d + 2) * r at hr
    have hd1 : D (f ^ (d + 1)) = (d + 1 : Q K I) * f ^ d * D f := by
      simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]
    have hd2 : D (f ^ (d + 2)) = (d + 2 : Q K I) * f ^ (d + 1) * D f := by
      simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]
    have hc : D (c : Q K I) = 0 := by
      rw [← map_natCast (algebraMap K (Q K I)), D.map_algebraMap]
    refine ⟨(c : Q K I) * D s + f * D r + (d + 2 : Q K I) * D f * r, ?_⟩
    rw [hn, word_cons, map_mul, Module.End.mul_apply, representation_gen, hr]
    change D _ = _
    rw [map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hd1, hd2, hc]
    simp only [List.length_cons, List.map_cons, List.prod_cons, smul_eq_mul, zero_mul, mul_zero,
      add_zero, Nat.descFactorial_succ, show d + 1 + l.length - l.length = d + 1 by omega,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ _ (d + 1)]
    refold_let c s D
    ring

def term (ij : Label I) : Matrix I I K := Matrix.single ij.1 ij.2 1

theorem eval_word {l : List (Label I)} {d : ℕ} (h : l.length ≤ d) :
    ev (representation (word (term (K := K)) l) (testPoly ^ d)) =
      if l.length = d then ((d.factorial : ℕ) : P K I) * (l.map X).prod else 0 := by
  let k := d - l.length
  have hd : d = k + l.length := by omega
  obtain ⟨r, hr⟩ := power_remainder (K := K) term l k testPoly
  rw [← hd] at hr
  rw [hr, map_add, map_mul, map_mul, map_mul, map_natCast, map_pow, map_pow,
    ev_test, zero_pow (by omega : k + 1 ≠ 0), zero_mul, add_zero, map_list_prod]
  simp only [List.map_map, Function.comp_def, term, ev_deriv_single]
  split_ifs with he
  · have hk : k = 0 := by omega
    simp [hk, he, Nat.descFactorial_self]
  · simp [zero_pow (by omega : k ≠ 0)]

end Symbol
section Independent

open MvPolynomial

variable {K I T : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

noncomputable def exponent (l : List (I × I)) : (I × I) →₀ ℕ :=
  Multiset.toFinsupp (l : Multiset (I × I))

theorem prod_X_eq (l : List (I × I)) :
    (l.map (X : I × I → Symbol.P K I)).prod = monomial (exponent l) 1 := by
  induction l with
  | nil => simp [exponent, List.prod_nil, ← C_apply]
  | cons a l ih =>
    have ht : exponent (a :: l) = exponent l + Finsupp.single a 1 := by
      change Multiset.toFinsupp (a ::ₘ (l : Multiset (I × I))) = _
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_comm]
      rfl
    simp only [List.map_cons, List.prod_cons, ht, monomial_add_single, pow_one, ih, mul_comm]

theorem word_independent (w : T → List (I × I)) (hw : Function.Injective (exponent ∘ w)) :
    LinearIndependent K (fun t => word (K := K) (Symbol.term (K := K)) (w t)) := by
  classical
  rw [linearIndependent_iff']
  intro s c he t ht
  by_contra hct
  let s' := s.filter (fun i => c i ≠ 0)
  have hs' : s'.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hct⟩⟩
  obtain ⟨q, hq, hmax⟩ := s'.exists_max_image (fun i => (w i).length) hs'
  let d := (w q).length
  let E : Env K (Matrix I I K) →ₗ[K] K :=
    (lcoeff K (exponent (w q))).comp
      (Symbol.ev.toLinearMap.comp ((LinearMap.applyₗ (R := K) (Symbol.testPoly ^ d)).comp
        Symbol.representation.toLinearMap))
  have eval (i : T) (hi : i ∈ s') :
      E (word (K := K) (Symbol.term (K := K)) (w i)) = if i = q then (d.factorial : K) else 0 := by
    change coeff (exponent (w q)) (Symbol.ev
      (Symbol.representation (word Symbol.term (w i)) (Symbol.testPoly ^ d))) = _
    rw [Symbol.eval_word (hmax i hi)]
    by_cases h : i = q
    · subst i
      rw [if_pos rfl, if_pos rfl, prod_X_eq, ← map_natCast C, coeff_C_mul,
        coeff_monomial, if_pos rfl, mul_one]
    · rw [if_neg h]
      split_ifs
      · have hh : exponent (w q) ≠ exponent (w i) := fun he => h (hw he.symm)
        rw [prod_X_eq, ← map_natCast C, coeff_C_mul, coeff_monomial, if_neg (Ne.symm hh), mul_zero]
      · exact coeff_zero _
  have hsum : ∑ i ∈ s', c i • word (K := K) (Symbol.term (K := K)) (w i) = 0 := by
    rw [← he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hs
    have hz : c i = 0 := Classical.not_not.mp (fun h => hs (Finset.mem_filter.mpr ⟨hi, h⟩))
    rw [hz, zero_smul]
  have hz := congrArg E hsum
  simp only [map_sum, map_zero, map_smul, smul_eq_mul] at hz
  have hsum' : ∑ i ∈ s', c i * E (word (K := K) (Symbol.term (K := K)) (w i)) =
      c q * (d.factorial : K) := by
    rw [Finset.sum_eq_single_of_mem q hq]
    · rw [eval q hq, if_pos rfl]
    · intro i hi hne
      rw [eval i hi, if_neg hne, mul_zero]
  rw [hsum'] at hz
  exact (Finset.mem_filter.mp hq).2
    ((mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr d.factorial_ne_zero))

end Independent

section TensorSpan

variable {K U V A B : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

theorem span_pairs (u : A → U) (v : B → V) (hu : Submodule.span K (Set.range u) = ⊤)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    Submodule.span K (Set.range (fun p : A × B => u p.1 ⊗ₜ[K] v p.2)) = ⊤ := by
  let R := Submodule.span K (Set.range (fun p : A × B => u p.1 ⊗ₜ[K] v p.2))
  have htmul (a : U) (b : V) : a ⊗ₜ[K] b ∈ R := by
    have ha : a ∈ Submodule.span K (Set.range u) := hu.symm ▸ Submodule.mem_top
    have hb : b ∈ Submodule.span K (Set.range v) := hv.symm ▸ Submodule.mem_top
    apply Submodule.span_induction (p := fun a _ => a ⊗ₜ[K] b ∈ R) _ _ _ _ ha
    · rintro _ ⟨i, rfl⟩
      apply Submodule.span_induction (p := fun b _ => u i ⊗ₜ[K] b ∈ R) _ _ _ _ hb
      · rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨(i, j), rfl⟩
      · simp
      · intro x y _ _ hx hy
        rw [TensorProduct.tmul_add]
        exact R.add_mem hx hy
      · intro z x _ hx
        rw [TensorProduct.tmul_smul]
        exact R.smul_mem z hx
    · simp
    · intro x y _ _ hx hy
      rw [TensorProduct.add_tmul]
      exact R.add_mem hx hy
    · intro z x _ hx
      rw [← TensorProduct.smul_tmul']
      exact R.smul_mem z hx
  apply top_unique
  rw [← TensorProduct.span_tmul_eq_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, rfl⟩
  exact htmul a b

end TensorSpan

section MatrixBasis

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

abbrev IndL (w : I → ℤ) := {p : I × I // w p.2 < w p.1}
abbrev IndU (w : I → ℤ) := {p : I × I // ¬ w p.2 < w p.1}

def basisL (w : I → ℤ) (p : IndL w) : Lower (K := K) w :=
  ⟨Symbol.term p.val, by
    intro i j h
    apply Matrix.single_apply_of_ne
    intro he
    have hp := p.property
    rw [he.1, he.2] at hp
    omega⟩

def basisU (w : I → ℤ) (p : IndU w) : Upper (K := K) w :=
  ⟨Symbol.term p.val, by
    intro i j h
    apply Matrix.single_apply_of_ne
    intro he
    have hp := p.property
    rw [he.1, he.2] at hp
    simp only [Pi.neg_apply] at h
    omega⟩

theorem span_singles (S : LieSubalgebra K (Matrix I I K)) (p : I × I → Prop)
    [DecidablePred p] (b : {q // p q} → S)
    (hb : ∀ q, (b q).val = Symbol.term q.val)
    (hs : ∀ (a : S) i j, ¬ p (i,j) → a.val i j = 0) :
    Submodule.span K (Set.range b) = ⊤ := by
  apply top_unique
  intro a _
  let u : I × I → S := fun q => if h : p q then a.val q.1 q.2 • b ⟨q,h⟩ else 0
  have hu : ∀ q, u q ∈ Submodule.span K (Set.range b) := by
    intro q
    by_cases h : p q
    · dsimp only [u]
      rw [dif_pos h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · simp [u, h]
  have he : a = ∑ q, u q := by
    apply Subtype.ext
    ext i j
    change a.val i j = S.incl (∑ q, u q) i j
    rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single_of_mem (i,j) (Finset.mem_univ _)]
    · change a.val i j = (u (i,j)).val i j
      by_cases h : p (i,j)
      · dsimp only [u]
        rw [dif_pos h]
        change a.val i j = a.val i j * (b ⟨(i,j),h⟩).val i j
        rw [hb, Symbol.term, Matrix.single_apply_same, mul_one]
      · simp [u, h, hs a i j h]
    · rintro ⟨l,k⟩ _ hne
      by_cases h : p (l,k)
      · dsimp only [u]
        rw [dif_pos h]
        change a.val l k * ((b ⟨(l,k), h⟩).val i j) = 0
        rw [hb, Symbol.term, Matrix.single_apply_of_ne, mul_zero]
        exact fun he => hne (Prod.ext he.1 he.2)
      · simp [u, h]
  rw [he]
  exact Submodule.sum_mem _ (fun q _ => hu q)

theorem span_basisL (w : I → ℤ) : Submodule.span K (Set.range (basisL (K := K) w)) = ⊤ :=
  span_singles _ _ (basisL w) (fun _ => rfl) (by
    intro a i j h
    change ¬ w j < w i at h
    exact a.property i j (by omega))

theorem span_basisU (w : I → ℤ) : Submodule.span K (Set.range (basisU (K := K) w)) = ⊤ :=
  span_singles _ _ (basisU w) (fun _ => rfl) (by
    intro a i j h
    change ¬ ¬ w j < w i at h
    exact a.property i j (by simp only [Pi.neg_apply]; omega))

theorem inclusion_word {G A : Type} [LieRing G] [LieAlgebra K G] (S : LieSubalgebra K G)
    (b : A → S) (labels : A → I × I) (f : I × I → G)
    (hb : ∀ a, (b a : G) = f (labels a)) (l : List A) :
    inclusion S (word b l) = word f (l.map labels) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [word_cons, map_mul, inclusion_gen, List.map_cons, hb, ih]

theorem split_exponent_injective (w : I → ℤ) [LinearOrder (IndL w)] [LinearOrder (IndU w)] :
    Function.Injective (fun p : Ordered (IndL w) × Ordered (IndU w) =>
      exponent (p.1.val.map Subtype.val ++ p.2.val.map Subtype.val)) := by
  intro p q h
  have hm := Multiset.toFinsupp.injective h
  have hp : (p.1.val.map Subtype.val ++ p.2.val.map Subtype.val).Perm
      (q.1.val.map Subtype.val ++ q.2.val.map Subtype.val) :=
    Multiset.coe_eq_coe.mp hm
  let lower : I × I → Bool := fun a => decide (w a.2 < w a.1)
  have hl (l : List (IndL w)) :
      (l.map Subtype.val).filter lower = l.map Subtype.val := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact decide_eq_true b.property
  have hu (l : List (IndU w)) :
      (l.map Subtype.val).filter lower = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simpa only [lower, decide_eq_true_eq] using b.property
  have hl' (l : List (IndL w)) :
      (l.map Subtype.val).filter (fun a => !lower a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simp [lower, b.property]
  have hu' (l : List (IndU w)) :
      (l.map Subtype.val).filter (fun a => !lower a) = l.map Subtype.val := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simp [lower, b.property]
  apply Prod.ext <;> apply Subtype.ext
  · apply List.Perm.eq_of_pairwise' p.1.property q.1.property
    apply (List.map_perm_map_iff Subtype.val_injective).mp
    simpa only [List.filter_append, hl, hu, List.append_nil] using hp.filter lower
  · apply List.Perm.eq_of_pairwise' p.2.property q.2.property
    apply (List.map_perm_map_iff Subtype.val_injective).mp
    simpa only [List.filter_append, hl', hu', List.nil_append] using hp.filter (fun a => !lower a)

theorem triangular_injective_ordered [CharZero K] (w : I → ℤ)
    [LinearOrder (IndL w)] [LinearOrder (IndU w)] :
    Function.Injective (product (Lower (K := K) w) (Upper w)) := by
  classical
  let u (v : Ordered (IndL w)) := word (K := K) (basisL (K := K) w) v.val
  let v (v : Ordered (IndU w)) := word (K := K) (basisU (K := K) w) v.val
  let p (q : Ordered (IndL w) × Ordered (IndU w)) := u q.1 ⊗ₜ[K] v q.2
  let M := product (Lower (K := K) w) (Upper w)
  have hu : Submodule.span K (Set.range u) = ⊤ := ordered_span _ (span_basisL w)
  have hv : Submodule.span K (Set.range v) = ⊤ := ordered_span _ (span_basisU w)
  have hp : Submodule.span K (Set.range p) = ⊤ := span_pairs u v hu hv
  let labels (q : Ordered (IndL w) × Ordered (IndU w)) :=
    q.1.val.map Subtype.val ++ q.2.val.map Subtype.val
  have hlabels : Function.Injective (exponent ∘ labels) := split_exponent_injective w
  have he : M ∘ p = (fun q => word (K := K) Symbol.term (labels q)) := by
    funext q
    dsimp only [Function.comp_apply, M, p, u, v, labels]
    rw [product_tmul, inclusion_word _ _ Subtype.val Symbol.term (fun _ => rfl),
      inclusion_word _ _ Subtype.val Symbol.term (fun _ => rfl), word_append]
  have hi : LinearIndependent K (M ∘ p) := he.symm ▸ word_independent labels hlabels
  change Function.Injective M
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hpre : Function.Surjective (Finsupp.linearCombination K p) :=
    LinearMap.range_eq_top.mp ((Finsupp.range_linearCombination K (v := p)).trans hp)
  obtain ⟨c, hc⟩ := hpre z
  have hz' : Finsupp.linearCombination K (M ∘ p) c = 0 := by
    rw [← Finsupp.apply_linearCombination K, hc]
    exact hz
  rw [← hc, linearIndependent_iff.mp hi c hz', map_zero]

theorem triangular_injective : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro K I _ _ _ _ w _
  classical
  letI : LinearOrder (IndL w) := LinearOrder.lift'
    (Fintype.equivFin (IndL w)) (Fintype.equivFin (IndL w)).injective
  letI : LinearOrder (IndU w) := LinearOrder.lift'
    (Fintype.equivFin (IndU w)) (Fintype.equivFin (IndU w)).injective
  exact triangular_injective_ordered w

end MatrixBasis
end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1


-- Credit: @bigdegenenergy

open scoped TensorProduct
namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

local instance assocLie (A : Type) [Ring A] : LieRing A := LieRing.ofAssociativeRing

abbrev Env (K : Type) [Field K] (G : Type) [LieRing G] [LieAlgebra K G] :=
  UniversalEnvelopingAlgebra K G

def inclusion {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) : Env K N →ₐ[K] Env K G :=
  UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp N.incl)

@[simp] theorem inclusion_gen {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) (a : N) :
    inclusion N (UniversalEnvelopingAlgebra.ι K a) = UniversalEnvelopingAlgebra.ι K (a : G) := by
  simp [inclusion]

def product {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) : Env K N ⊗[K] Env K B →ₗ[K] Env K G :=
  (LinearMap.mul' K (Env K G)).comp
    (TensorProduct.map (inclusion N).toLinearMap (inclusion B).toLinearMap)

@[simp] theorem product_tmul {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) (a : Env K N) (b : Env K B) :
    product N B (a ⊗ₜ[K] b) = inclusion N a * inclusion B b := rfl

theorem env_word_induction {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (P : Env K G → Prop)
    (h1 : P 1) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (s : K) a, P a → P (s • a))
    (hstep : ∀ (x : G) a, P a → P (UniversalEnvelopingAlgebra.ι K x * a)) :
    ∀ a, P a := by
  let mk := UniversalEnvelopingAlgebra.mkAlgHom K G
  have hs (a : TensorAlgebra K G) : ∀ b, P b → P (mk a * b) := by
    induction a using TensorAlgebra.induction with
    | algebraMap s =>
      intro b hb
      rw [mk.commutes, ← Algebra.smul_def]
      exact hsmul s b hb
    | ι x => exact hstep x
    | mul a b ha hb =>
      intro c hc
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hc)
    | add a b ha hb =>
      intro c hc
      rw [map_add, add_mul]
      exact hadd _ _ (ha _ hc) (hb _ hc)
  intro a
  have hmk : Function.Surjective mk :=
    RingCon.mkₐ_surjective (α := K) (UniversalEnvelopingAlgebra.ringCon K G)
  obtain ⟨t, ht⟩ := hmk a
  have h := hs t 1 h1
  rw [mul_one, ht] at h
  exact h

theorem enveloping_surjective : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro K G _ _ _ N B hsum
  let R := (product N B).range
  have pure_mem (a : Env K N) (b : Env K B) : inclusion N a * inclusion B b ∈ R :=
    ⟨a ⊗ₜ[K] b, product_tmul N B a b⟩
  have n_left (a : Env K N) {z : Env K G} (hz : z ∈ R) : inclusion N a * z ∈ R := by
    obtain ⟨t, rfl⟩ := hz
    induction t using TensorProduct.induction_on with
    | zero => simp [R]
    | tmul c d =>
      rw [product_tmul, ← mul_assoc, ← map_mul]
      exact pure_mem _ _
    | add c d hc hd =>
      rw [map_add, mul_add]
      exact R.add_mem hc hd
  have decompose (y : G) : ∃ a : N, ∃ b : B, (a : G) + (b : G) = y := by
    have hy : y ∈ N.toSubmodule ⊔ B.toSubmodule := hsum.symm ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
  have b_pure (a : Env K N) : ∀ (y : B) (b : Env K B),
      UniversalEnvelopingAlgebra.ι K (y : G) * (inclusion N a * inclusion B b) ∈ R := by
    induction a using env_word_induction with
    | h1 =>
      intro y b
      simpa only [map_one, one_mul, inclusion_gen, map_mul] using
        pure_mem 1 (UniversalEnvelopingAlgebra.ι K y * b)
    | hadd a c ha hc =>
      intro y b
      rw [map_add, add_mul, mul_add]
      exact R.add_mem (ha y b) (hc y b)
    | hsmul s a ha =>
      intro y b
      rw [map_smul, smul_mul_assoc, mul_smul_comm]
      exact R.smul_mem s (ha y b)
    | hstep x a ha =>
      intro y b
      let i : G →ₗ⁅K⁆ Env K G := UniversalEnvelopingAlgebra.ι K
      obtain ⟨n, b₀, hbr⟩ := decompose ⁅(y : G), (x : G)⁆
      have hswap : i (y : G) * i (x : G) =
          i (x : G) * i (y : G) + (i (n : G) + i (b₀ : G)) := by
        rw [← map_add, hbr, i.map_lie]
        change _ = _ + (_ - _)
        abel
      rw [map_mul, inclusion_gen, mul_assoc (i (x : G)), ← mul_assoc (i (y : G)), hswap,
        add_mul, add_mul, mul_assoc (i (x : G)) (i (y : G))]
      refine R.add_mem ?_ (R.add_mem ?_ (ha b₀ b))
      · rw [← inclusion_gen N x]
        exact n_left _ (ha y b)
      · rw [← inclusion_gen N n]
        exact n_left _ (pure_mem a b)
  have b_left (y : B) {z : Env K G} (hz : z ∈ R) :
      UniversalEnvelopingAlgebra.ι K (y : G) * z ∈ R := by
    obtain ⟨t, rfl⟩ := hz
    induction t using TensorProduct.induction_on with
    | zero => simp [R]
    | tmul a b => simpa only [product_tmul] using b_pure a y b
    | add a b ha hb =>
      rw [map_add, mul_add]
      exact R.add_mem ha hb
  intro z
  apply env_word_induction (fun z => z ∈ R) _ _ _ _ z
  · simpa only [map_one, mul_one] using pure_mem 1 1
  · exact fun a b => R.add_mem
  · exact fun s a => R.smul_mem s
  · intro y a ha
    obtain ⟨n, b, rfl⟩ := decompose y
    simp only [map_add, add_mul]
    exact R.add_mem (inclusion_gen N n ▸ n_left _ ha) (b_left b ha)
end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H3 :=
  OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1.main
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1.triangular_injective
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2.enveloping_surjective
