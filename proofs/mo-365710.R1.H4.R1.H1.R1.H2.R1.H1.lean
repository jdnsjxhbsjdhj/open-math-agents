import OMAReductions.R_mo_365710_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_Core

open scoped Matrix

private abbrev Index (n : ℕ) := Fin n ⊕ Fin n

private def height {n : ℕ} : Index n → ℤ :=
  Sum.elim (fun i => (n : ℤ) - i.val) (fun i => (i.val : ℤ) - n)

theorem height_injective (n : ℕ) : Function.Injective (@height n) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl (Fin.ext _)
      change (n : ℤ) - i.val = (n : ℤ) - j.val at hij
      omega
    | inr j =>
      change (n : ℤ) - i.val = (j.val : ℤ) - n at hij
      omega
  | inr i =>
    cases j with
    | inl j =>
      change (i.val : ℤ) - n = (n : ℤ) - j.val at hij
      omega
    | inr j =>
      apply congrArg Sum.inr (Fin.ext _)
      change (i.val : ℤ) - n = (j.val : ℤ) - n at hij
      omega

private abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K

private abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)

private def supported {K : Type} [Field K] {n : ℕ} (d : ℤ)
    (A : Matrix (Index n) (Index n) K) : Prop :=
  ∀ i j, height i - height j < d → A i j = 0

theorem mul_supported {K : Type} [Field K] {n : ℕ} {d e : ℤ}
    {A B : Matrix (Index n) (Index n) K}
    (hA : supported d A) (hB : supported e B) : supported (d + e) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : height i - height k < d
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (by omega), mul_zero]

private def borel (K : Type) [Field K] (n : ℕ) : LieSubalgebra K (L K n) where
  carrier := { a | supported 0 a.val }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a.val i j + b.val i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c a ha i j hij
    change c * a.val i j = 0
    rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro a b ha hb i j hij
    change (a.val * b.val) i j - (b.val * a.val) i j = 0
    rw [mul_supported ha hb i j (by omega), mul_supported hb ha i j (by omega), sub_zero]

def H2 : Prop := ∀ (K : Type) [Field K] (n : ℕ), LieAlgebra.IsSolvable (borel K n)

open MvPolynomial

private def FiniteSimpleSeparates : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    ∀ t : U K n, t ≠ 0 →
      ∃ (m : ℕ) (ρ : U K n →ₐ[K] Module.End K (Fin m → K)),
        ρ t ≠ 0 ∧ ∀ v : Fin m → K, v ≠ 0 → ∀ w : Fin m → K, ∃ u, ρ u v = w

section

variable {K : Type} [Field K] {n : ℕ}

private abbrev ι : L K n → U K n := UniversalEnvelopingAlgebra.ι K

private def positive (a : L K n) : Prop :=
  (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
    (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

theorem block_entries (a : L K n) :
    a.val.toBlocks₁₂ᵀ = a.val.toBlocks₁₂ ∧
      a.val.toBlocks₂₁ᵀ = a.val.toBlocks₂₁ ∧
      a.val.toBlocks₂₂ = -a.val.toBlocks₁₁ᵀ := by
  apply (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mp
  simpa only [Matrix.fromBlocks_toBlocks] using a.property

theorem positive_supported (a : L K n) (ha : positive a) : supported 1 a.val := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply ha.1
      change (n : ℤ) - i.val - ((n : ℤ) - j.val) < 1 at hij
      exact_mod_cast (show (j.val : ℤ) ≤ i.val by omega)
    | inr j =>
      change (n : ℤ) - i.val - ((j.val : ℤ) - n) < 1 at hij
      omega
  | inr i =>
    cases j with
    | inl j => exact ha.2 i j
    | inr j =>
      have h := congrFun (congrFun (block_entries a).2.2 i) j
      change a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) at h
      change (i.val : ℤ) - n - ((j.val : ℤ) - n) < 1 at hij
      rw [h, ha.1 j i (by exact_mod_cast (show (i.val : ℤ) ≤ j.val by omega)), neg_zero]

theorem diag_supported (d : Index n → K) : supported 0 (Matrix.diagonal d) := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ (fun h => by subst j; omega)

private theorem divide_supported [CharZero K] (a : L K n) (ha : supported 1 a.val) :
    ∃ b c : borel K n, (⁅b, c⁆ : borel K n).val = a := by
  let d : Fin n → K := fun i => (height (.inl i : Index n) : K)
  let D : Matrix (Index n) (Index n) K := Matrix.diagonal (Sum.elim d fun i => -d i)
  have hDmem : D ∈ LieAlgebra.Symplectic.sp (Fin n) K := by
    rw [show D = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-(Matrix.diagonal d)) by
      ext i j
      cases i <;> cases j <;> simp [D, Matrix.diagonal_apply]]
    exact (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mpr (by simp)
  have hD : ∀ i : Index n, Sum.elim d (fun j => -d j) i = (height i : K) := by
    intro i
    cases i with
    | inl i => rfl
    | inr i =>
      change -((height (.inl i : Index n) : ℤ) : K) = (height (.inr i : Index n) : K)
      rw [← Int.cast_neg]
      congr 1
      simp only [height, Sum.elim_inl, Sum.elim_inr]
      omega
  let B : Matrix (Index n) (Index n) K :=
    fun i j => a.val i j / ((height i - height j : ℤ) : K)
  have hBmem : B ∈ LieAlgebra.Symplectic.sp (Fin n) K := by
    rw [← Matrix.fromBlocks_toBlocks B]
    apply (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mpr
    obtain ⟨hb, hc, hd⟩ := block_entries a
    refine ⟨?_, ?_, ?_⟩ <;> (apply Matrix.ext; intro i j)
    · have h := congrFun (congrFun hb i) j
      change a.val (.inl j) (.inr i) = a.val (.inl i) (.inr j) at h
      change (a.val (.inl j) (.inr i) / _) = a.val (.inl i) (.inr j) / _
      rw [h]
      congr 2
      simp only [height, Sum.elim_inl, Sum.elim_inr]
      omega
    · have h := congrFun (congrFun hc i) j
      change a.val (.inr j) (.inl i) = a.val (.inr i) (.inl j) at h
      change (a.val (.inr j) (.inl i) / _) = a.val (.inr i) (.inl j) / _
      rw [h]
      congr 2
      simp only [height, Sum.elim_inl, Sum.elim_inr]
      omega
    · have h := congrFun (congrFun hd i) j
      change a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) at h
      change a.val (.inr i) (.inr j) / _ = -(a.val (.inl j) (.inl i) / _)
      rw [h, neg_div]
      congr 3
      simp only [height, Sum.elim_inl, Sum.elim_inr]
      omega
  refine ⟨⟨⟨D, hDmem⟩, diag_supported _⟩, ⟨⟨B, hBmem⟩, ?_⟩, ?_⟩
  · intro i j hij
    change B i j = 0
    simp [B, ha i j (by omega)]
  · apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (Matrix.diagonal (Sum.elim d fun j => -d j) * B) i j -
      (B * Matrix.diagonal (Sum.elim d fun j => -d j)) i j = a.val i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hD, hD, mul_comm (B i j), ← sub_mul, ← Int.cast_sub]
    by_cases hij : height i - height j < 1
    · simp [B, ha i j hij]
    · have hz : height i - height j ≠ 0 := by omega
      have hK : ((height i - height j : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hz
      change ((height i - height j : ℤ) : K) *
        (a.val i j / ((height i - height j : ℤ) : K)) = a.val i j
      rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hK, mul_one]

end

theorem of_simple : FiniteSimpleSeparates → H2 → OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro detect solvable K _ _ _ n hn
  classical
  dsimp only
  intro e he t ht
  by_contra hne
  obtain ⟨m, ρ, hρ, cyclic⟩ := detect K n hn t hne
  let V := Fin m → K
  have hV : Nontrivial V := by
    by_contra h
    haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
    exact hρ (Subsingleton.elim _ _)
  letI : LieRing (U K n) := LieRing.ofAssociativeRing
  letI : LieRing (Module.End K V) := LieRing.ofAssociativeRing
  let action : borel K n →ₗ⁅K⁆ Module.End K V :=
    ρ.toLieHom.comp ((UniversalEnvelopingAlgebra.ι K).comp (borel K n).incl)
  letI : LieRingModule (borel K n) V := LieRingModule.compLieHom V action
  letI : LieModule K (borel K n) V := LieModule.compLieHom V action
  letI := solvable K n
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K (borel K n) V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  have hv' : v ≠ 0 := fun eq => hv0 (Subtype.ext eq)
  have hw (b : borel K n) : ρ (ι b.val) v = χ b • v :=
    (LieModule.mem_weightSpace χ v).mp hv b
  have hLie (b c : borel K n) : ρ (ι (⁅b, c⁆ : borel K n).val) v = 0 := by
    have heq := congrArg (fun f : Module.End K V => f v) (action.map_lie (x := b) (y := c))
    change ρ (ι (⁅b, c⁆ : borel K n).val) v =
      ρ (ι b.val) (ρ (ι c.val) v) - ρ (ι c.val) (ρ (ι b.val) v) at heq
    rw [heq, hw c, hw b, map_smul, map_smul, hw b, hw c, smul_smul, smul_smul, mul_comm, sub_self]
  choose h hdiag heval using he
  let hb (i : Fin n) : borel K n := ⟨h i, by
    change supported 0 (h i).val
    rw [hdiag i]
    exact diag_supported _⟩
  let x (i : Fin n) : K := χ (hb i) + ((n : K) - i.val)
  let J : Ideal (U K n) := Ideal.span
    ({a : U K n | ∃ b : L K n, positive b ∧ a = ι b} ∪
      Set.range (fun i => e (X i) - algebraMap K (U K n) (x i)))
  let I : Ideal (U K n) :=
    { carrier := {u | ρ u v = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change ρ a v = 0 at ha
        change ρ b v = 0 at hb
        change ρ (a + b) v = 0
        simp [ha, hb]
      smul_mem' := by
        intro a b hr
        change ρ b v = 0 at hr
        change ρ (a * b) v = 0
        simp [hr, Module.End.mul_apply] }
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro a (⟨b, hbpos, rfl⟩ | ⟨i, rfl⟩)
    · change ρ (ι b) v = 0
      obtain ⟨p, q, hpq⟩ := divide_supported b (positive_supported b hbpos)
      rw [← hpq]
      exact hLie p q
    · change ρ (e (X i) - algebraMap K (U K n) (x i)) v = 0
      rw [map_sub, LinearMap.sub_apply, heval i, map_add, LinearMap.add_apply,
        ρ.commutes, ρ.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        show ρ (ι (h i)) v = χ (hb i) • v from hw (hb i), ← add_smul, sub_self]
  apply hρ
  apply LinearMap.ext
  intro w
  obtain ⟨u, hu⟩ := cyclic v hv' w
  rw [← hu, LinearMap.zero_apply]
  have htu : t * u ∈ I := hJI (ht x u)
  change ρ (t * u) v = 0 at htu
  simpa only [map_mul, Module.End.mul_apply] using htu


namespace VectorFields

open MvPolynomial

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

private abbrev Coord (K I : Type) [Field K] := MvPolynomial (I × I) K

private noncomputable def coordMatrix : Matrix I I (Coord K I) := fun i j => X (i,j)

private noncomputable def right (A : Matrix I I K) : Derivation K (Coord K I) (Coord K I) :=
  mkDerivation K fun ij => ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) ij.1 ij.2

theorem right_X (A : Matrix I I K) (i j : I) :
    right A (X (i, j)) = ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) i j := mkDerivation_X _ _ _

theorem right_matrix (A B : Matrix I I K) (M : Matrix I I (Coord K I))
    (hM : ∀ i j, M i j = X (i, j)) (i j : I) :
    right A ((M * B.map (C : K →+* Coord K I)) i j) =
      (((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) * B.map (C : K →+* Coord K I)) i j := by
  simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, zero_mul, mul_zero, add_zero,
    zero_add, hM, right_X, Matrix.mul_apply, mul_comm]

theorem right_commutator (A B : Matrix I I K) :
    ⁅right A, right B⁆ = right (A * B - B * A) := by
  apply MvPolynomial.derivation_ext
  rintro ⟨i,j⟩
  rw [Derivation.commutator_apply, right_X, right_matrix A B coordMatrix (fun _ _ => rfl),
    right_X, right_matrix B A coordMatrix (fun _ _ => rfl), right_X,
    Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.sub_apply]
  exact map_sub C

variable {G : Type} [LieRing G] [LieAlgebra K G]

private noncomputable def rightEnd :
    letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
    (G →ₗ⁅K⁆ Matrix I I K) → G →ₗ⁅K⁆ Module.End K (Coord K I) := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  intro incl
  refine
    { toFun := fun x => (right (incl x)).toLinearMap
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro x y
    rw [map_add]
    have h : right (incl x + incl y) = right (incl x) + right (incl y) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      simp only [right_X, Derivation.add_apply, Matrix.map_add _ (map_add C),
        Matrix.mul_add, Matrix.add_apply]
    exact congrArg Derivation.toLinearMap h
  · intro c x
    rw [map_smul]
    have h : right (c • incl x) = c • right (incl x) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      have hentry (a b : I) : (c • incl x : Matrix I I K) a b = c * incl x a b := rfl
      rw [right_X, Derivation.smul_apply, right_X, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, hentry, map_mul]
      simp only [Algebra.smul_def, ← algebraMap_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact congrArg Derivation.toLinearMap h
  · intro x y
    have h : incl ⁅x, y⁆ = incl x * incl y - incl y * incl x := incl.map_lie x y
    rw [h]
    exact (congrArg Derivation.toLinearMap (right_commutator (incl x) (incl y))).symm.trans
      Derivation.commutator_coe_linear_map

private noncomputable def rep (incl : G →ₗ⁅K⁆ Matrix I I K) :
    UniversalEnvelopingAlgebra K G →ₐ[K] Module.End K (Coord K I) :=
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift K (rightEnd incl)

theorem rep_inc (incl : G →ₗ⁅K⁆ Matrix I I K) (x : G) (p : Coord K I) :
    rep incl (UniversalEnvelopingAlgebra.ι K x) p = right (incl x) p := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  change UniversalEnvelopingAlgebra.lift K (rightEnd incl) _ p = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

end VectorFields

private noncomputable def polyAction (K : Type) [Field K] (n : ℕ) :
    U K n →ₐ[K] Module.End K (VectorFields.Coord K (Index n)) :=
  letI : LieRing (Matrix (Index n) (Index n) K) := LieRing.ofAssociativeRing
  VectorFields.rep (LieAlgebra.Symplectic.sp (Fin n) K).incl

/-- The right action on the matrix coordinate ring is faithful. -/
def H1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ),
  Function.Injective (polyAction K n)

/-- Polynomials in finite-dimensional simple subrepresentations of the right action. -/
private def simpleVectors (K : Type) [Field K] (n : ℕ) : Set (VectorFields.Coord K (Index n)) :=
  {p | ∃ (m : ℕ) (ρ : U K n →ₐ[K] Module.End K (Fin m → K))
      (f : (Fin m → K) →ₗ[K] VectorFields.Coord K (Index n)) (v : Fin m → K),
    (∀ a w, f (ρ a w) = polyAction K n a (f w)) ∧
    (∀ w : Fin m → K, w ≠ 0 → ∀ z : Fin m → K, ∃ a, ρ a w = z) ∧ f v = p}

/-- The polynomial representation is a sum of finite-dimensional simple representations. -/
def H3 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
  Submodule.span K (simpleVectors K n) = ⊤

theorem finiteSimpleSeparates (faithful : H1) (decomposition : H3) : FiniteSimpleSeparates := by
  intro K _ _ _ n hn t ht
  by_contra! h
  apply ht
  apply faithful K n
  rw [map_zero]
  apply LinearMap.ext
  intro p
  have hp : p ∈ Submodule.span K (simpleVectors K n) := by
    rw [decomposition K n hn]
    exact Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, ρ, f, v, hf, hcyclic, rfl⟩ := hp
    have hz : ρ t = 0 := by
      by_contra hz
      obtain ⟨w, hw, z, hz'⟩ := h m ρ hz
      obtain ⟨a, ha⟩ := hcyclic w hw z
      exact hz' a ha
    rw [← hf, hz, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq, add_zero]
  | smul c p _ hp => simp only [map_smul, hp, smul_zero]

theorem main : H1 → H2 → H3 → OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H1 :=
  fun h1 h2 h3 => of_simple (finiteSimpleSeparates h1 h3) h2

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_Core

open MvPolynomial

namespace TypeCJets

section Words

variable {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
variable {N : ℕ} (b : Module.Basis (Fin N) K G)

abbrev U := UniversalEnvelopingAlgebra K G

abbrev inc := UniversalEnvelopingAlgebra.ι (R := K) (L := G)

noncomputable def word (w : List (Fin N)) : U (K := K) (G := G) :=
  (w.map (fun i => inc (b i))).prod

theorem word_cons (i : Fin N) (w : List (Fin N)) :
    word b (i :: w) = inc (b i) * word b w := rfl

theorem word_append (v w : List (Fin N)) :
    word b (v ++ w) = word b v * word b w := by simp [word]

theorem inc_bracket (x y : G) :
    inc (K := K) ⁅x, y⁆ = inc x * inc y - inc y * inc x := by
  let : LieRing (U (K := K) (G := G)) := LieRing.ofAssociativeRing
  exact (UniversalEnvelopingAlgebra.ι K).map_lie x y

noncomputable def words (d : ℕ) : Submodule K (U (K := K) (G := G)) :=
  Submodule.span K { z | ∃ w : List (Fin N), w.length ≤ d ∧ word b w = z }

theorem word_mem (w : List (Fin N)) {d : ℕ} (hw : w.length ≤ d) :
    word b w ∈ words b d := Submodule.subset_span ⟨w, hw, rfl⟩

theorem word_mul_mem {p q : ℕ} {u v : U (K := K) (G := G)}
    (hu : u ∈ words b p) (hv : v ∈ words b q) : u * v ∈ words b (p + q) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      rw [← word_append]
      exact word_mem b _ (by simp only [List.length_append]; omega)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact (words b _).add_mem hx hy
    | smul c x _ hx => rw [Algebra.mul_smul_comm]; exact (words b _).smul_mem c hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact (words b _).add_mem hx hy
  | smul c x _ hx => rw [Algebra.smul_mul_assoc]; exact (words b _).smul_mem c hx

theorem inc_mem (x : G) : inc x ∈ words b 1 := by
  rw [← b.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  simpa only [word_cons, show word b [] = 1 from rfl, mul_one] using
    word_mem b [i] (d := 1) (by simp)

theorem exists_words (u : U (K := K) (G := G)) : ∃ d, u ∈ words b d := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep u
  change ∃ d, UniversalEnvelopingAlgebra.mkAlgHom K G t ∈ words b d
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    refine ⟨0, ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact (words b 0).smul_mem c (word_mem b [] (by simp))
  | ι x => exact ⟨1, inc_mem b x⟩
  | mul u v hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p+q, by rw [map_mul]; exact word_mul_mem b hp hq⟩
  | add u v hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    have mono : Monotone (words b) := by
      intro p q hpq
      apply Submodule.span_mono
      rintro x ⟨w, hw, rfl⟩
      exact ⟨w, hw.trans hpq, rfl⟩
    exact ⟨max p q, by
      rw [map_add]
      exact (words b _).add_mem (mono (le_max_left _ _) hp) (mono (le_max_right _ _) hq)⟩

theorem words_perm {x y : List (Fin N)} (h : x.Perm y) {d : ℕ} (hd : x.length ≤ d + 1) :
    word b x - word b y ∈ words b d := by
  induction h generalizing d with
  | nil => simp
  | cons i h ih =>
    cases d with
    | zero =>
      have hx : _ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hd)
      have hy := h.length_eq
      rw [hx] at hy
      have h' := List.length_eq_zero_iff.mp hx
      have h'' := List.length_eq_zero_iff.mp hy.symm
      simp [h', h'']
    | succ d =>
      rw [word_cons, word_cons, ← mul_sub]
      have hgen := word_mem b [i] (d := 1) (by simp)
      have ha := word_mul_mem b hgen (ih (d := d) (Nat.le_of_succ_le_succ hd))
      simpa only [word_cons, show word b [] = 1 from rfl, mul_one, Nat.add_comm 1] using ha
  | swap x y w =>
    simp only [word_cons, ← mul_assoc, ← sub_mul]
    rw [← inc_bracket]
    have ha := word_mul_mem b (inc_mem b ⁅b y, b x⁆)
      (word_mem b w (d := d - 1) (by simp at hd; omega))
    have hlen : 1 + (d - 1) = d := by simp at hd; omega
    rwa [hlen] at ha
  | trans hxy hyz ihx ihy =>
    have hx := ihx hd
    have hy := ihy (hxy.length_eq ▸ hd)
    simpa only [sub_add_sub_cancel] using (words b d).add_mem hx hy

noncomputable def ordered (e : Fin N →₀ ℕ) : U (K := K) (G := G) :=
  word b (e.toMultiset.sort (· ≤ ·))

noncomputable def degree (e : Fin N →₀ ℕ) : ℕ := e.toMultiset.card

noncomputable def orderedSpace (d : ℕ) : Submodule K (U (K := K) (G := G)) :=
  Submodule.span K { z | ∃ e : Fin N →₀ ℕ, degree e ≤ d ∧ ordered b e = z }

theorem words_ordered (d : ℕ) : words b d ≤ orderedSpace b d := by
  induction d with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have h : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    apply Submodule.subset_span
    exact ⟨0, by simp [degree], by simp [ordered]⟩
  | succ d ih =>
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    let e := (↑w : Multiset (Fin N)).toFinsupp
    have hms : e.toMultiset = (↑w : Multiset (Fin N)) := Multiset.toFinsupp_toMultiset _
    have hperm : w.Perm (e.toMultiset.sort (· ≤ ·)) :=
      Quotient.exact ((Multiset.sort_eq _ _).trans hms).symm
    have hd : degree e ≤ d + 1 := by simpa [degree, hms] using hw
    have hmono : orderedSpace b d ≤ orderedSpace b (d + 1) := by
      apply Submodule.span_mono
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hf.trans (Nat.le_succ _), rfl⟩
    have hshort := hmono (ih (words_perm b hperm hw))
    have hmem : ordered b e ∈ orderedSpace b (d+1) :=
      Submodule.subset_span ⟨e, hd, rfl⟩
    change word b w ∈ orderedSpace b (d + 1)
    simpa only [ordered, sub_add_cancel] using (orderedSpace b (d+1)).add_mem hshort hmem

theorem coeffs (u : U (K := K) (G := G)) :
    ∃ c : (Fin N →₀ ℕ) →₀ K, c.sum (fun e k => k • ordered b e) = u := by
  obtain ⟨d, hd⟩ := exists_words b u
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  apply (Submodule.span_mono ?_) (words_ordered b d hd)
  rintro _ ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

end Words

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

section VectorFields

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

abbrev Coord (K I : Type) [Field K] := MvPolynomial (I × I) K

noncomputable def coordMatrix : Matrix I I (Coord K I) := fun i j => X (i,j)

noncomputable def right (A : Matrix I I K) : Derivation K (Coord K I) (Coord K I) :=
  mkDerivation K fun ij => ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) ij.1 ij.2

theorem right_X (A : Matrix I I K) (i j : I) :
    right A (X (i, j)) = ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) i j := mkDerivation_X _ _ _

theorem right_matrix (A B : Matrix I I K) (M : Matrix I I (Coord K I))
    (hM : ∀ i j, M i j = X (i, j)) (i j : I) :
    right A ((M * B.map (C : K →+* Coord K I)) i j) =
      (((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) * B.map (C : K →+* Coord K I)) i j := by
  simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, zero_mul, mul_zero, add_zero,
    zero_add, hM, right_X, Matrix.mul_apply, mul_comm]

theorem right_commutator (A B : Matrix I I K) :
    ⁅right A, right B⁆ = right (A * B - B * A) := by
  apply MvPolynomial.derivation_ext
  rintro ⟨i,j⟩
  rw [Derivation.commutator_apply, right_X, right_matrix A B coordMatrix (fun _ _ => rfl),
    right_X, right_matrix B A coordMatrix (fun _ _ => rfl), right_X,
    Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.sub_apply]
  exact map_sub C

noncomputable def atOne : Coord K I →+* K := eval (fun ij => (1 : Matrix I I K) ij.1 ij.2)

noncomputable def centered (f : Matrix I I K →ₗ[K] K) : Coord K I :=
  ∑ i : I, ∑ j : I, C (f (Matrix.single i j 1)) * (X (i,j) - C ((1 : Matrix I I K) i j))

theorem eval_centered (f : Matrix I I K →ₗ[K] K) : atOne (centered f) = 0 := by
  simp [centered, atOne]

theorem eval_right_X (A : Matrix I I K) (i j : I) :
    atOne (right A (X (i,j))) = A i j := by
  simp [atOne, right_X, Matrix.mul_apply, coordMatrix, Matrix.one_apply, ite_mul]

theorem eval_right_centered (f : Matrix I I K →ₗ[K] K) (A : Matrix I I K) :
    atOne (right A (centered f)) = f A := by
  classical
  simp only [centered, map_sum, Derivation.leibniz, smul_eq_mul, map_sub,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, sub_zero, zero_mul, add_zero,
    mul_zero, zero_add, map_mul, eval_right_X]
  have H : (∑ i : I, ∑ j : I, A i j • Matrix.single i j 1) = A := by
    ext i j
    simp [Matrix.single_apply, Matrix.sum_apply, ite_and, mul_ite]
  conv_rhs => rw [← H]
  have hC (c : K) : atOne (algebraMap K (Coord K I) c) = c := by
    simp [atOne, MvPolynomial.algebraMap_eq]
  simp only [map_sum, map_smul, smul_eq_mul, hC, mul_comm]

variable {G : Type} [LieRing G] [LieAlgebra K G]

noncomputable def rightEnd :
    letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
    (G →ₗ⁅K⁆ Matrix I I K) → G →ₗ⁅K⁆ Module.End K (Coord K I) := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  intro incl
  refine
    { toFun := fun x => (right (incl x)).toLinearMap
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro x y
    rw [map_add]
    have h : right (incl x + incl y) = right (incl x) + right (incl y) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      simp only [right_X, Derivation.add_apply, Matrix.map_add _ (map_add C),
        Matrix.mul_add, Matrix.add_apply]
    exact congrArg Derivation.toLinearMap h
  · intro c x
    rw [map_smul]
    have h : right (c • incl x) = c • right (incl x) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      have hentry (a b : I) : (c • incl x : Matrix I I K) a b = c * incl x a b := rfl
      rw [right_X, Derivation.smul_apply, right_X, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, hentry, map_mul]
      simp only [Algebra.smul_def, ← algebraMap_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact congrArg Derivation.toLinearMap h
  · intro x y
    have h : incl ⁅x, y⁆ = incl x * incl y - incl y * incl x := incl.map_lie x y
    rw [h]
    exact (congrArg Derivation.toLinearMap (right_commutator (incl x) (incl y))).symm.trans
      Derivation.commutator_coe_linear_map

noncomputable def rep (incl : G →ₗ⁅K⁆ Matrix I I K) :
    U (K := K) (G := G) →ₐ[K] Module.End K (Coord K I) :=
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift K (rightEnd incl)

theorem rep_inc (incl : G →ₗ⁅K⁆ Matrix I I K) (x : G) (p : Coord K I) :
    rep incl (inc x) p = right (incl x) p := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  change UniversalEnvelopingAlgebra.lift K (rightEnd incl) _ p = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

end VectorFields


section Jets

variable {K I G : Type} [Field K] [Fintype I] [DecidableEq I]
variable [LieRing G] [LieAlgebra K G]
variable {N : ℕ} (b : Module.Basis (Fin N) K G) (incl : G →ₗ⁅K⁆ Matrix I I K)

theorem word_jet (ell : Coord K I) (he : atOne ell = 0)
    (w : List (Fin N)) (d : ℕ) (hd : w.length ≤ d) :
    ∃ p : Coord K I, rep incl (word b w) (ell ^ d) = ell ^ (d - w.length) * p ∧
      atOne p = (d.descFactorial w.length : K) *
        (w.map fun i => atOne (right (incl (b i)) ell)).prod := by
  induction w with
  | nil =>
    exact ⟨1, by simp [word], by simp [atOne]⟩
  | cons i w ih =>
    obtain ⟨p, hp, hpe⟩ := ih (by simpa using Nat.le_of_succ_le hd)
    let D := right (incl (b i))
    let r := d - w.length
    have hr : r = (r - 1) + 1 := by simp only [r, List.length_cons] at hd ⊢; omega
    have hr' : d - (i :: w).length = r - 1 := by simp only [r, List.length_cons]; omega
    refine ⟨ell * D p + (r : Coord K I) * D ell * p, ?_, ?_⟩
    · rw [word_cons, map_mul, Module.End.mul_apply, hp, rep_inc, hr']
      change D (ell ^ r * p) = _
      rw [D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hpow : ell ^ r = ell ^ (r - 1) * ell := by
        conv_lhs => rw [hr, pow_succ]
      rw [hpow]
      ring
    · simp only [map_add, map_mul, he, zero_mul, zero_add, map_natCast, hpe,
        List.length_cons, List.map_cons, List.prod_cons, Nat.descFactorial_succ, Nat.cast_mul]
      ring

theorem multiset_eval (l : Fin N → K) (e : Fin N →₀ ℕ) :
    (e.toMultiset.map l).prod = eval l (monomial e 1) := by
  induction e using Finsupp.induction with
  | zero => simp
  | single_add i n f _ _ ih =>
    rw [add_comm (Finsupp.single i n), Finsupp.toMultiset_add, Multiset.map_add,
      Multiset.prod_add, monomial_add_single, map_mul, map_pow, eval_X, ← ih,
      Finsupp.toMultiset_single]
    have hmap : (Multiset.map l (n • ({i} : Multiset (Fin N)))) =
        n • Multiset.map l {i} :=
      (Multiset.mapAddMonoidHom l).map_nsmul _ _
    rw [hmap, Multiset.prod_nsmul]
    simp

theorem eval_ordered_jet (f : Matrix I I K →ₗ[K] K) (l : Fin N → K)
    (hl : ∀ i, f (incl (b i)) = l i) (e : Fin N →₀ ℕ) (d : ℕ) (hd : degree e ≤ d) :
    atOne (rep incl (ordered b e) ((centered f) ^ d)) =
      if degree e = d then (d.factorial : K) * eval l (monomial e 1) else 0 := by
  classical
  let w := e.toMultiset.sort (· ≤ ·)
  have hlen : w.length = degree e := by
    change w.length = e.toMultiset.card
    rw [← Multiset.coe_card, Multiset.sort_eq]
  obtain ⟨p, hp, hpe⟩ := word_jet b incl (centered f) (eval_centered f) w d (hlen ▸ hd)
  change atOne (rep incl (word b w) ((centered f) ^ d)) = _
  rw [hp, map_mul, map_pow, eval_centered, hlen]
  by_cases he : degree e = d
  · rw [if_pos he, he, Nat.sub_self, pow_zero, one_mul, hpe, hlen, he, Nat.descFactorial_self]
    congr 1
    simp only [eval_right_centered, hl]
    have hm : (w.map l).prod = (e.toMultiset.map l).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]
    rw [hm, multiset_eval]
  · have hz : d - degree e ≠ 0 := by omega
    rw [if_neg he, zero_pow hz, zero_mul]

include b in
theorem rep_injective [CharZero K] (hincl : Function.Injective incl) :
    Function.Injective (rep incl) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨c, hc⟩ := coeffs b u
  by_contra hne
  have hcs : c.support.Nonempty := by
    by_contra h
    have hz : c = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    exact hne (by simpa [hz] using hc.symm)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image c.support degree hcs
  let d := degree a
  let p : MvPolynomial (Fin N) K := ∑ f ∈ c.support.filter (fun f => degree f = d),
    monomial f (c f)
  obtain ⟨retract, hretract⟩ :=
    incl.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hincl)
  have hp : p = 0 := by
    apply MvPolynomial.funext
    intro l
    let f : Matrix I I K →ₗ[K] K := (Finsupp.linearCombination K l).comp
      (b.repr.toLinearMap.comp retract)
    have hf (i : Fin N) : f (incl (b i)) = l i := by
      have hl : retract (incl (b i)) = b i :=
        LinearMap.congr_fun hretract (b i)
      change Finsupp.linearCombination K l (b.repr (retract (incl (b i)))) = l i
      rw [hl, b.repr_self]
      simp
    have hz : atOne (rep incl u ((centered f)^d)) = 0 := by simp [hu, atOne]
    rw [← hc, Finsupp.sum] at hz
    have hC (a : K) (q : Coord K I) : atOne (a • q) = a * atOne q := by
      simp [atOne, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hC] at hz
    have hsum : (d.factorial : K) * eval l p = 0 := by
      rw [← hz]
      simp only [p, map_sum, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      rw [eval_ordered_jet b incl f l hf e d (hmax e he)]
      split_ifs <;> simp [eval_monomial] <;> ring
    simpa only [map_zero] using (mul_eq_zero.mp hsum).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hpa : p.coeff a = c a := by
    simp [p, coeff_sum, d, ha]
  exact (Finsupp.mem_support_iff.mp ha) (by rw [← hpa, hp, coeff_zero])

end Jets


theorem faithful : OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_Core.H1 := by
  intro K _ _ n
  let L := LieAlgebra.Symplectic.sp (Fin n) K
  exact rep_injective (Module.finBasis K L) L.incl Subtype.val_injective

end TypeCJets

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

open scoped Matrix

abbrev Index (n : ℕ) := Fin n ⊕ Fin n

def height {n : ℕ} : Index n → ℤ :=
  Sum.elim (fun i => (n : ℤ) - i.val) (fun i => (i.val : ℤ) - n)

theorem height_injective (n : ℕ) : Function.Injective (@height n) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl (Fin.ext _)
      change (n : ℤ) - i.val = (n : ℤ) - j.val at hij
      omega
    | inr j =>
      change (n : ℤ) - i.val = (j.val : ℤ) - n at hij
      omega
  | inr i =>
    cases j with
    | inl j =>
      change (i.val : ℤ) - n = (n : ℤ) - j.val at hij
      omega
    | inr j =>
      apply congrArg Sum.inr (Fin.ext _)
      change (i.val : ℤ) - n = (j.val : ℤ) - n at hij
      omega

abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K

abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)

def supported {K : Type} [Field K] {n : ℕ} (d : ℤ)
    (A : Matrix (Index n) (Index n) K) : Prop :=
  ∀ i j, height i - height j < d → A i j = 0

theorem mul_supported {K : Type} [Field K] {n : ℕ} {d e : ℤ}
    {A B : Matrix (Index n) (Index n) K}
    (hA : supported d A) (hB : supported e B) : supported (d + e) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : height i - height k < d
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (by omega), mul_zero]

def borel (K : Type) [Field K] (n : ℕ) : LieSubalgebra K (L K n) where
  carrier := { a | supported 0 a.val }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a.val i j + b.val i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c a ha i j hij
    change c * a.val i j = 0
    rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro a b ha hb i j hij
    change (a.val * b.val) i j - (b.val * a.val) i j = 0
    rw [mul_supported ha hb i j (by omega), mul_supported hb ha i j (by omega), sub_zero]

def H2 : Prop := ∀ (K : Type) [Field K] (n : ℕ), LieAlgebra.IsSolvable (borel K n)

private theorem derived_support {K : Type} [Field K] {n : ℕ}
    (d : ℕ) (a : borel K n) (ha : a ∈ LieAlgebra.derivedSeries K (borel K n) d) :
    supported (d : ℤ) a.val.val := by
  induction d generalizing a with
  | zero => exact a.property
  | succ d ih =>
    change a ∈ LieAlgebra.derivedSeriesOfIdeal K (borel K n) (d + 1) ⊤ at ha
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      intro i j hij
      have hX := ih x hx
      have hY := ih y hy
      change (x.val.val * y.val.val) i j - (y.val.val * x.val.val) i j = 0
      by_cases hd : d = 0
      · subst d
        by_cases hij' : height i - height j < 0
        · rw [mul_supported hX hY i j (by omega), mul_supported hY hX i j (by omega), sub_zero]
        have hEq : i = j := height_injective n (by omega)
        subst j
        have diag (A B : Matrix (Index n) (Index n) K)
            (hA : supported 0 A) (hB : supported 0 B) :
            (A * B) i i = A i i * B i i := by
          rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · intro k _ hki
            by_cases hk : height i < height k
            · rw [hA i k (by omega), zero_mul]
            · have hne : height k ≠ height i := fun hm => hki (height_injective n hm)
              rw [hB k i (by omega), mul_zero]
          · simp
        rw [diag _ _ hX hY, diag _ _ hY hX, mul_comm, sub_self]
      · rw [mul_supported hX hY i j (by omega), mul_supported hY hX i j (by omega), sub_zero]
    | zero => intro i j _; rfl
    | add x y _ _ hx hy =>
      intro i j hij
      change x.val.val i j + y.val.val i j = 0
      rw [hx i j hij, hy i j hij, add_zero]
    | smul c x _ hx =>
      intro i j hij
      change c * x.val.val i j = 0
      rw [hx i j hij, mul_zero]

theorem prove_H2 : H2 := by
  intro K _ n
  apply LieAlgebra.IsSolvable.mk (R := K) (k := 2 * n + 1)
  apply le_antisymm _ bot_le
  intro a ha
  have hs := derived_support (2 * n + 1) a ha
  change a = 0
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply hs
  cases i <;> cases j <;> change _ at * <;> simp only [height, Sum.elim_inl, Sum.elim_inr] <;> omega

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

abbrev Index (n : ℕ) := Fin n ⊕ Fin n
abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)

namespace VectorFields

open MvPolynomial

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

abbrev Coord (K I : Type) [Field K] := MvPolynomial (I × I) K

noncomputable def coordMatrix : Matrix I I (Coord K I) := fun i j => X (i,j)

noncomputable def right (A : Matrix I I K) : Derivation K (Coord K I) (Coord K I) :=
  mkDerivation K fun ij => ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) ij.1 ij.2

theorem right_X (A : Matrix I I K) (i j : I) :
    right A (X (i, j)) = ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) i j := mkDerivation_X _ _ _

theorem right_matrix (A B : Matrix I I K) (M : Matrix I I (Coord K I))
    (hM : ∀ i j, M i j = X (i, j)) (i j : I) :
    right A ((M * B.map (C : K →+* Coord K I)) i j) =
      (((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) * B.map (C : K →+* Coord K I)) i j := by
  simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, zero_mul, mul_zero, add_zero,
    zero_add, hM, right_X, Matrix.mul_apply, mul_comm]

theorem right_commutator (A B : Matrix I I K) :
    ⁅right A, right B⁆ = right (A * B - B * A) := by
  apply MvPolynomial.derivation_ext
  rintro ⟨i,j⟩
  rw [Derivation.commutator_apply, right_X, right_matrix A B coordMatrix (fun _ _ => rfl),
    right_X, right_matrix B A coordMatrix (fun _ _ => rfl), right_X,
    Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.sub_apply]
  exact map_sub C

variable {G : Type} [LieRing G] [LieAlgebra K G]

noncomputable def rightEnd :
    letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
    (G →ₗ⁅K⁆ Matrix I I K) → G →ₗ⁅K⁆ Module.End K (Coord K I) := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  intro incl
  refine
    { toFun := fun x => (right (incl x)).toLinearMap
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro x y
    rw [map_add]
    have h : right (incl x + incl y) = right (incl x) + right (incl y) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      simp only [right_X, Derivation.add_apply, Matrix.map_add _ (map_add C),
        Matrix.mul_add, Matrix.add_apply]
    exact congrArg Derivation.toLinearMap h
  · intro c x
    rw [map_smul]
    have h : right (c • incl x) = c • right (incl x) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      have hentry (a b : I) : (c • incl x : Matrix I I K) a b = c * incl x a b := rfl
      rw [right_X, Derivation.smul_apply, right_X, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, hentry, map_mul]
      simp only [Algebra.smul_def, ← algebraMap_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact congrArg Derivation.toLinearMap h
  · intro x y
    have h : incl ⁅x, y⁆ = incl x * incl y - incl y * incl x := incl.map_lie x y
    rw [h]
    exact (congrArg Derivation.toLinearMap (right_commutator (incl x) (incl y))).symm.trans
      Derivation.commutator_coe_linear_map

noncomputable def rep (incl : G →ₗ⁅K⁆ Matrix I I K) :
    UniversalEnvelopingAlgebra K G →ₐ[K] Module.End K (Coord K I) :=
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift K (rightEnd incl)

theorem rep_inc (incl : G →ₗ⁅K⁆ Matrix I I K) (x : G) (p : Coord K I) :
    rep incl (UniversalEnvelopingAlgebra.ι K x) p = right (incl x) p := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  change UniversalEnvelopingAlgebra.lift K (rightEnd incl) _ p = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

end VectorFields

noncomputable def polyAction (K : Type) [Field K] (n : ℕ) :
    U K n →ₐ[K] Module.End K (VectorFields.Coord K (Index n)) :=
  letI : LieRing (Matrix (Index n) (Index n) K) := LieRing.ofAssociativeRing
  VectorFields.rep (LieAlgebra.Symplectic.sp (Fin n) K).incl

/-- The right action on the matrix coordinate ring is faithful. -/
def H1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ),
  Function.Injective (polyAction K n)

/-- Polynomials in finite-dimensional simple subrepresentations of the right action. -/
def simpleVectors (K : Type) [Field K] (n : ℕ) : Set (VectorFields.Coord K (Index n)) :=
  {p | ∃ (m : ℕ) (ρ : U K n →ₐ[K] Module.End K (Fin m → K))
      (f : (Fin m → K) →ₗ[K] VectorFields.Coord K (Index n)) (v : Fin m → K),
    (∀ a w, f (ρ a w) = polyAction K n a (f w)) ∧
    (∀ w : Fin m → K, w ≠ 0 → ∀ z : Fin m → K, ∃ a, ρ a w = z) ∧ f v = p}

/-- The polynomial representation is a sum of finite-dimensional simple representations. -/
def H3 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
  Submodule.span K (simpleVectors K n) = ⊤


end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

namespace TensorModels

open scoped Matrix Kronecker
open MvPolynomial

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

abbrev Words (I : Type) : ℕ → Type
  | 0 => Unit
  | d + 1 => (I × I) × Words I d

instance (d : ℕ) : Fintype (Words I d) := by
  induction d with
  | zero => exact (inferInstance : Fintype Unit)
  | succ d ih =>
    letI := ih
    exact (inferInstance : Fintype ((I × I) × Words I d))

instance (d : ℕ) : DecidableEq (Words I d) := by
  induction d with
  | zero => exact (inferInstance : DecidableEq Unit)
  | succ d ih =>
    letI := ih
    exact (inferInstance : DecidableEq ((I × I) × Words I d))

def actionMatrix (A : Matrix I I K) (d : ℕ) : Matrix (Words I d) (Words I d) K :=
  match d with
  | 0 => 0
  | d + 1 =>
    ((1 : Matrix I I K) ⊗ₖ A) ⊗ₖ (1 : Matrix (Words I d) (Words I d) K) +
      (1 : Matrix (I × I) (I × I) K) ⊗ₖ actionMatrix A d

theorem action_succ (A : Matrix I I K) (d : ℕ) :
    actionMatrix A (d+1) =
      ((1 : Matrix I I K) ⊗ₖ A) ⊗ₖ (1 : Matrix (Words I d) (Words I d) K) +
        (1 : Matrix (I × I) (I × I) K) ⊗ₖ actionMatrix A d := rfl

theorem action_add (A B : Matrix I I K) (d : ℕ) :
    actionMatrix (A + B) d = actionMatrix A d + actionMatrix B d := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    simp only [action_succ, ih, Matrix.kronecker_add, Matrix.add_kronecker]
    abel

theorem action_smul (c : K) (A : Matrix I I K) (d : ℕ) :
    actionMatrix (c • A) d = c • actionMatrix A d := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    rw [action_succ, action_succ, ih, Matrix.kronecker_smul, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_add]

theorem action_bracket (A B : Matrix I I K) (d : ℕ) :
    actionMatrix (A * B - B * A) d =
      actionMatrix A d * actionMatrix B d - actionMatrix B d * actionMatrix A d := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    have kl {J J' : Type} (X Y : Matrix J J K) (Z : Matrix J' J' K) :
        (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
      ext i j
      simp [Matrix.kronecker_apply, sub_mul]
    have kr {J J' : Type} (X : Matrix J J K) (Y Z : Matrix J' J' K) :
        X ⊗ₖ (Y - Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
      ext i j
      simp [Matrix.kronecker_apply, mul_sub]
    simp only [action_succ, ih, kl, kr, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    abel

theorem action_transpose (A : Matrix I I K) (d : ℕ) :
    actionMatrix Aᵀ d = (actionMatrix A d)ᵀ := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    simp only [action_succ, ih, Matrix.transpose_add, Matrix.kronecker,
      ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

theorem action_map {F : Type} [Field F] (f : K →+* F) (A : Matrix I I K) (d : ℕ) :
    actionMatrix (A.map f) d = (actionMatrix A d).map f := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    have kmap {J J' : Type} (A : Matrix J J K) (B : Matrix J' J' K) :
        (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
      ext i j
      simp [Matrix.kronecker_apply]
    simp only [action_succ, ih, Matrix.map_add _ (map_add f), kmap,
      Matrix.map_one _ (map_zero f) (map_one f)]

local instance matrixLieRing {R J : Type} [Field R] [Fintype J] [DecidableEq J] :
    LieRing (Matrix J J R) := LieRing.ofAssociativeRing

variable {G : Type} [LieRing G] [LieAlgebra K G]

def tensorLie (incl : G →ₗ⁅K⁆ Matrix I I K) (d : ℕ) :
    G →ₗ⁅K⁆ Matrix (Words I d) (Words I d) K where
  toFun x := actionMatrix (incl x) d
  map_add' x y := by rw [map_add, action_add]
  map_smul' c x := by rw [map_smul, action_smul]; rfl
  map_lie' {x y} := by
    change actionMatrix (incl ⁅x, y⁆) d = _
    rw [show incl ⁅x, y⁆ = incl x * incl y - incl y * incl x from incl.map_lie x y]
    exact action_bracket _ _ _

noncomputable def tensorRep (incl : G →ₗ⁅K⁆ Matrix I I K) (d : ℕ) :
    UniversalEnvelopingAlgebra K G →ₐ[K] Matrix (Words I d) (Words I d) K :=
  UniversalEnvelopingAlgebra.lift K (tensorLie incl d)

theorem tensorRep_inc (incl : G →ₗ⁅K⁆ Matrix I I K) (d : ℕ) (x : G) :
    tensorRep incl d (UniversalEnvelopingAlgebra.ι K x) = actionMatrix (incl x) d := by
  unfold tensorRep
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

noncomputable def wordPoly : (d : ℕ) → Words I d → OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.Coord K I
  | 0, _ => 1
  | d + 1, w => X w.1 * wordPoly d w.2

noncomputable def toPoly (d : ℕ) : (Words I d → K) →ₗ[K] OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.Coord K I :=
  Fintype.linearCombination K (wordPoly d)

theorem toPoly_single (d : ℕ) (w : Words I d) :
    toPoly d (Pi.single w 1) = (wordPoly d w : OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.Coord K I) := by
  simp [toPoly, Fintype.linearCombination_apply_single]

def WordRule (K I : Type) [Field K] [Fintype I] [DecidableEq I] : Prop :=
  ∀ (A : Matrix I I K) (d : ℕ) (w : Words I d),
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right A (wordPoly d w) = toPoly d (fun r => actionMatrix A d r w)

theorem tensor_intertwine (hword : WordRule K I) (incl : G →ₗ⁅K⁆ Matrix I I K) (d : ℕ)
    (a : UniversalEnvelopingAlgebra K G) (v : Words I d → K) :
    toPoly d ((tensorRep incl d a) *ᵥ v) = OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.rep incl a (toPoly d v) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  change toPoly d (tensorRep incl d (UniversalEnvelopingAlgebra.mkAlgHom K G a) *ᵥ v) =
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.rep incl (UniversalEnvelopingAlgebra.mkAlgHom K G a) (toPoly d v)
  induction a using TensorAlgebra.induction generalizing v with
  | algebraMap c =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]
  | ι x =>
    rw [show UniversalEnvelopingAlgebra.mkAlgHom K G (TensorAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K x from rfl, tensorRep_inc, OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.rep_inc]
    have heq :
        (toPoly (K := K) d).comp (actionMatrix (incl x) d).mulVecLin =
          (OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right (incl x)).toLinearMap.comp (toPoly d) := by
      apply (Pi.basisFun K (Words I d)).ext
      intro w
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, toPoly_single,
        Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      change toPoly d (fun i => actionMatrix (incl x) d i w) =
        OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right (incl x) (wordPoly d w)
      exact (hword (incl x) d w).symm
    exact LinearMap.congr_fun heq v
  | mul a b ha hb =>
    simp only [map_mul, ← Matrix.mulVec_mulVec, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    simp only [map_add, Matrix.add_mulVec, LinearMap.add_apply, ha, hb]

end TensorModels



namespace RationalMatrixActions

open scoped Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

theorem trace_smul_mul {F : Type} [Field F] (c : F) (A B : Matrix I I F) :
    Matrix.trace ((c • A) * B) = c * Matrix.trace (A * B) := by
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem trace_mul_smul {F : Type} [Field F] (c : F) (A B : Matrix I I F) :
    Matrix.trace (A * (c • B)) = c * Matrix.trace (A * B) := by
  rw [Matrix.trace_mul_comm, trace_smul_mul, Matrix.trace_mul_comm]

theorem trace_map {F E : Type} [Field F] [Field E] (f : F →+* E) (M : Matrix I I F) :
    Matrix.trace (M.map f) = f (Matrix.trace M) := by simp [Matrix.trace]

theorem semisimple_of_rational_form (A : Subalgebra K (Matrix I I K))
    (B : Subalgebra ℚ (Matrix I I ℚ))
    (hB : ∀ b : B, (∀ c : B, Matrix.trace (b.val * c.val) = 0) → b = 0)
    (hinc : ∀ b : B, b.val.map (algebraMap ℚ K) ∈ A)
    (hspan : A.toSubmodule ≤ Submodule.span K (Set.range fun b : B =>
      b.val.map (algebraMap ℚ K))) : IsSemisimpleRing A := by
  classical
  let N := Fin (Module.finrank ℚ B)
  let b : Module.Basis N ℚ B := Module.finBasis ℚ B
  let g : Matrix N N ℚ := fun i j => Matrix.trace ((b i).val * (b j).val)
  have hg : g.det ≠ 0 := by
    apply Matrix.separatingLeft_iff_det_ne_zero.mp
    apply Matrix.separatingLeft_iff_forall_vecMul_eq_zero.mpr
    intro v hv
    let t : B := ∑ i, v i • b i
    have htrace (j : N) : Matrix.trace (t.val * (b j).val) = 0 := by
      have hh := congrFun hv j
      change ∑ i, v i * Matrix.trace ((b i).val * (b j).val) = 0 at hh
      change Matrix.trace ((B.val (∑ i, v i • b i)) * (b j).val) = 0
      rw [map_sum, Matrix.sum_mul, Matrix.trace_sum]
      simpa only [map_smul, Subalgebra.val_apply, trace_smul_mul] using hh
    have ht : t = 0 := by
      apply hB
      intro c
      rw [← b.sum_repr c]
      change Matrix.trace (t.val * B.val (∑ i, b.repr c i • b i)) = 0
      rw [map_sum, Matrix.mul_sum, Matrix.trace_sum]
      simp only [map_smul, Subalgebra.val_apply, trace_mul_smul, htrace, mul_zero,
        Finset.sum_const_zero]
    apply b.equivFun.symm.injective
    rw [map_zero, b.equivFun_symm_apply]
    exact ht
  have hgK : (g.map (algebraMap ℚ K)).det ≠ 0 := by
    change ((algebraMap ℚ K).mapMatrix g).det ≠ 0
    rw [← RingHom.map_det]
    simpa only [map_zero] using (algebraMap ℚ K).injective.ne hg
  let v (i : N) : Matrix I I K := (b i).val.map (algebraMap ℚ K)
  have hbspan : A.toSubmodule ≤ Submodule.span K (Set.range v) := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    have hx : x.val.map (algebraMap ℚ K) = ∑ i, (algebraMap ℚ K (b.repr x i)) • v i := by
      conv_lhs => rw [← b.sum_repr x]
      ext i j
      change algebraMap ℚ K ((B.val (∑ k, b.repr x k • b k)) i j) = _
      simp only [map_sum, Subalgebra.val_apply, Subalgebra.coe_smul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, map_mul, v, Matrix.map_apply]
    change x.val.map (algebraMap ℚ K) ∈ Submodule.span K (Set.range v)
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  letI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨x, hx⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hbspan a.property)
  let z : N → K := x
  have hre : ∑ i, z i • v i = a.val := by
    rw [Finsupp.sum_fintype x (fun i z => z • v i) (fun i => zero_smul K (v i))] at hx
    exact hx
  have hn (j : N) : IsNilpotent (a.val * v j) := by
    let c : A := ⟨v j, hinc (b j)⟩
    have hac : a * c ∈ Ring.jacobson A := Ideal.mul_mem_right _ _ ha
    obtain ⟨d, hd⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    have hh := Ideal.pow_mem_pow hac d
    rw [Ideal.jacobson_bot] at hd
    rw [hd] at hh
    have ha0 : (a * c) ^ d = 0 := hh
    exact ⟨d, by
      have eq := congrArg (fun a : A => a.val) ha0
      simpa [c, Subalgebra.coe_pow] using eq⟩
  have hvec : z ᵥ* (g.map (algebraMap ℚ K)) = 0 := by
    apply _root_.funext
    intro j
    have hz := (Matrix.isNilpotent_trace_of_isNilpotent (hn j)).eq_zero
    rw [← hre, Matrix.sum_mul, Matrix.trace_sum] at hz
    have he (i : N) : Matrix.trace (v i * v j) = algebraMap ℚ K (g i j) := by
      change Matrix.trace ((b i).val.map (algebraMap ℚ K) *
        (b j).val.map (algebraMap ℚ K)) = _
      rw [← Matrix.map_mul, trace_map]
      try rfl
    simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.map_apply,
      trace_smul_mul, he] using hz
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hgK hvec
  have hza : a.val = 0 := by rw [← hre, hz]; simp
  exact Subtype.ext hza

end RationalMatrixActions

namespace SymplecticTensorForms

open scoped Matrix Kronecker
open TensorModels RationalMatrixActions

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

variable {K : Type} [Field K] [CharZero K] {n : ℕ}
abbrev S (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
abbrev J (n : ℕ) := Fin n ⊕ Fin n

theorem block_symplectic {F : Type} [Field F] (a : Matrix (J n) (J n) F) :
    a ∈ S F n ↔ a.toBlocks₁₂ᵀ = a.toBlocks₁₂ ∧
      a.toBlocks₂₁ᵀ = a.toBlocks₂₁ ∧ a.toBlocks₂₂ = -a.toBlocks₁₁ᵀ := by
  simpa only [Matrix.fromBlocks_toBlocks] using
    (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks
      a.toBlocks₁₁ a.toBlocks₁₂ a.toBlocks₂₁ a.toBlocks₂₂)

def flip (a : S K n) : S K n := ⟨a.valᵀ, by
  obtain ⟨h₁₂, h₂₁, h₂₂⟩ := (block_symplectic a.val).mp a.property
  apply (block_symplectic _).mpr
  refine ⟨?_, ?_, ?_⟩
  · change a.val.toBlocks₂₁ᵀᵀ = a.val.toBlocks₂₁ᵀ
    rw [Matrix.transpose_transpose, h₂₁]
  · change a.val.toBlocks₁₂ᵀᵀ = a.val.toBlocks₁₂ᵀ
    rw [Matrix.transpose_transpose, h₁₂]
  · change a.val.toBlocks₂₂ᵀ = -a.val.toBlocks₁₁ᵀᵀ
    rw [h₂₂, Matrix.transpose_neg]⟩

def castLie (a : S ℚ n) : S K n := ⟨a.val.map (algebraMap ℚ K), by
  obtain ⟨h₁₂, h₂₁, h₂₂⟩ := (block_symplectic a.val).mp a.property
  apply (block_symplectic _).mpr
  refine ⟨?_, ?_, ?_⟩
  · change (a.val.toBlocks₁₂ᵀ).map (algebraMap ℚ K) = _
    exact congrArg (fun M => M.map (algebraMap ℚ K)) h₁₂
  · change (a.val.toBlocks₂₁ᵀ).map (algebraMap ℚ K) = _
    exact congrArg (fun M => M.map (algebraMap ℚ K)) h₂₁
  · change a.val.toBlocks₂₂.map (algebraMap ℚ K) = -a.val.toBlocks₁₁ᵀ.map (algebraMap ℚ K)
    rw [h₂₂, Matrix.map_neg _ (map_neg _) ]⟩

def symPart {F : Type} [Field F] (B : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F := fun i j => if i ≤ j then B i j else B j i

theorem symPart_transpose {F : Type} [Field F] (B : Matrix (Fin n) (Fin n) F) :
    (symPart B)ᵀ = symPart B := by
  ext i j
  change (if j ≤ i then B j i else B i j) = (if i ≤ j then B i j else B j i)
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, not_le_of_gt h]
  · rfl
  · simp [h.le, not_le_of_gt h]

def project {F : Type} [Field F] (A : Matrix (J n) (J n) F) : S F n :=
  ⟨Matrix.fromBlocks A.toBlocks₁₁ (symPart A.toBlocks₁₂) (symPart A.toBlocks₂₁)
    (-A.toBlocks₁₁ᵀ),
    (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mpr
      ⟨symPart_transpose _, symPart_transpose _, rfl⟩⟩

def projectLinear {F : Type} [Field F] :
    Matrix (J n) (J n) F →ₗ[F] S F n where
  toFun := project
  map_add' A B := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp [project, symPart, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁] <;> (first | (split <;> rfl) | abel)
  map_smul' c A := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp [project, symPart, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, smul_neg] <;> split <;> rfl

theorem project_self (a : S K n) : projectLinear a.val = a := by
  obtain ⟨h₁₂, h₂₁, h₂₂⟩ := (block_symplectic a.val).mp a.property
  apply Subtype.ext
  have hs (B : Matrix (Fin n) (Fin n) K) (hB : Bᵀ = B) : symPart B = B := by
    ext i j
    change (if i ≤ j then B i j else B j i) = B i j
    split
    · rfl
    · exact congrFun (congrFun hB i) j
  change Matrix.fromBlocks _ (symPart _) (symPart _) _ = a.val
  rw [hs _ h₁₂, hs _ h₂₁, ← h₂₂, Matrix.fromBlocks_toBlocks]

theorem project_map (A : Matrix (J n) (J n) ℚ) :
    project (A.map (algebraMap ℚ K)) = castLie (project A) := by
  apply Subtype.ext
  ext i j
  cases i <;> cases j <;> simp [project, castLie, symPart, Matrix.toBlocks₁₁,
    Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, map_neg] <;> split <;> rfl

theorem span_cast (a : S K n) : a ∈ Submodule.span K (Set.range (castLie : S ℚ n → S K n)) := by
  classical
  have hsum : (∑ i : J n, ∑ j : J n, a.val i j • Matrix.single i j 1) = a.val := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.single_apply, Matrix.sum_apply, ite_and]
  rw [← project_self a, ← hsum, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨project (Matrix.single i j 1), ?_⟩
  rw [← project_map]
  congr 1
  ext k l
  simp [Matrix.single_apply, apply_ite]

noncomputable def rho (K : Type) [Field K] (n d : ℕ) :
    UniversalEnvelopingAlgebra K (S K n) →ₐ[K] Matrix (Words (J n) d) (Words (J n) d) K :=
  tensorRep (S K n).incl d

theorem transpose_range (d : ℕ) (x : UniversalEnvelopingAlgebra K (S K n)) :
    (rho K n d x)ᵀ ∈ (rho K n d).range := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  change (rho K n d (UniversalEnvelopingAlgebra.mkAlgHom K (S K n) x))ᵀ ∈ _
  induction x using TensorAlgebra.induction with
  | algebraMap c =>
    simp only [AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ c
  | ι x =>
    change (rho K n d (UniversalEnvelopingAlgebra.ι K x))ᵀ ∈ _
    rw [rho, tensorRep_inc, ← action_transpose]
    refine ⟨UniversalEnvelopingAlgebra.ι K (flip x), ?_⟩
    change tensorRep (S K n).incl d (UniversalEnvelopingAlgebra.ι K (flip x)) = _
    rw [tensorRep_inc]
    rfl
  | mul a b ha hb =>
    rw [map_mul, map_mul, Matrix.transpose_mul]
    exact Subalgebra.mul_mem _ hb ha
  | add a b ha hb =>
    rw [map_add, map_add, Matrix.transpose_add]
    exact Subalgebra.add_mem _ ha hb

theorem rat_trace_self {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ)
    (h : Matrix.trace (A * Aᵀ) = 0) : A = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] at h
  ext i j
  change A i j = 0
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => mul_self_nonneg (A i j)))).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (A i j))).mp hi j (Finset.mem_univ j))

theorem cast_rho (d : ℕ) (u : UniversalEnvelopingAlgebra ℚ (S ℚ n)) :
    (rho ℚ n d u).map (algebraMap ℚ K) ∈ (rho K n d).range := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep u
  change (rho ℚ n d (UniversalEnvelopingAlgebra.mkAlgHom ℚ (S ℚ n) u)).map _ ∈ _
  induction u using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [show (c • (1 : Matrix (Words (J n) d) (Words (J n) d) ℚ)).map
          (algebraMap ℚ K) = algebraMap ℚ K c • 1 by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | ι x =>
    refine ⟨UniversalEnvelopingAlgebra.ι K (castLie x), ?_⟩
    change rho K n d (UniversalEnvelopingAlgebra.ι K (castLie x)) =
      (rho ℚ n d (UniversalEnvelopingAlgebra.ι ℚ x)).map (algebraMap ℚ K)
    simp only [rho, tensorRep_inc]
    change actionMatrix (x.val.map (algebraMap ℚ K)) d =
      (actionMatrix x.val d).map (algebraMap ℚ K)
    exact action_map _ _ _
  | mul a b ha hb =>
    rw [map_mul, map_mul, Matrix.map_mul]
    exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    rw [map_add, map_add, Matrix.map_add _ (map_add _)]
    exact Subalgebra.add_mem _ ha hb

set_option maxHeartbeats 800000 in
theorem semisimple_rho (d : ℕ) : IsSemisimpleRing (rho K n d).range := by
  classical
  let A := (rho K n d).range
  let B := (rho ℚ n d).range
  apply semisimple_of_rational_form A B
  · intro b hb
    have ht : b.valᵀ ∈ B := by
      obtain ⟨u, hu⟩ := b.property
      rw [← hu]
      exact transpose_range d u
    exact Subtype.ext (rat_trace_self _ (hb ⟨b.valᵀ, ht⟩))
  · intro b
    obtain ⟨u, hu⟩ := b.property
    rw [← hu]
    exact cast_rho d u
  · let M : Submonoid (Matrix (Words (J n) d) (Words (J n) d) K) :=
      B.toSubmonoid.map (algebraMap ℚ K).mapMatrix
    have hM : (M : Set _) = Set.range fun b : B => b.val.map (algebraMap ℚ K) := by
      ext z
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b, hb⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨b.val, b.property, rfl⟩
    rw [← hM, ← M.closure_eq, ← Algebra.adjoin_eq_span]
    intro a ha
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨u, rfl⟩ := Quotient.exists_rep u
    change rho K n d (UniversalEnvelopingAlgebra.mkAlgHom K (S K n) u) ∈ Algebra.adjoin K (M : Set _)
    induction u using TensorAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
    | add a b ha hb => rw [map_add, map_add]; exact Subalgebra.add_mem _ ha hb
    | mul a b ha hb => rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ ha hb
    | ι x =>
      let f : S K n →ₗ[K] Matrix (Words (J n) d) (Words (J n) d) K :=
        (tensorLie (S K n).incl d).toLinearMap
      have hfx : rho K n d (UniversalEnvelopingAlgebra.mkAlgHom K (S K n)
          (TensorAlgebra.ι K x)) = f x := by
        rw [show UniversalEnvelopingAlgebra.mkAlgHom K (S K n) (TensorAlgebra.ι K x) =
          UniversalEnvelopingAlgebra.ι K x from rfl, rho, tensorRep_inc]
        rfl
      rw [hfx]
      have hle : Submodule.span K (Set.range (castLie : S ℚ n → S K n)) ≤
          (Algebra.adjoin K (M : Set _)).toSubmodule.comap f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨y, rfl⟩
        change f (castLie y) ∈ Algebra.adjoin K (M : Set _)
        apply Algebra.subset_adjoin
        refine ⟨rho ℚ n d (UniversalEnvelopingAlgebra.ι ℚ y), ⟨_, rfl⟩, ?_⟩
        rw [rho, tensorRep_inc]
        change (actionMatrix y.val d).map (algebraMap ℚ K) = _
        rw [← action_map]
        rfl
      exact hle (span_cast x)

end SymplecticTensorForms


namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

open scoped Matrix
open TensorModels SymplecticTensorForms

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

theorem simple_span_stable {K : Type} [Field K] {n : ℕ} (u : U K n)
    {p : VectorFields.Coord K (Index n)} (hp : p ∈ Submodule.span K (simpleVectors K n)) :
    polyAction K n u p ∈ Submodule.span K (simpleVectors K n) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, ρ, f, v, hf, hcyc, rfl⟩ := hp
    apply Submodule.subset_span
    exact ⟨m, ρ, f, ρ u v, hf, hcyc, hf u v⟩
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact (Submodule.span K (simpleVectors K n)).add_mem hp hq
  | smul c p _ hp => rw [map_smul]; exact (Submodule.span K (simpleVectors K n)).smul_mem c hp

theorem toPoly_mem_simple_span {K : Type} [Field K] [CharZero K] {n : ℕ}
    (hword : WordRule K (Index n)) (d : ℕ) (v : Words (Index n) d → K) :
    toPoly d v ∈ Submodule.span K (simpleVectors K n) := by
  classical
  let A := (rho K n d).range
  let V := Words (Index n) d → K
  let ψ : A →ₐ[K] Module.End K V := Matrix.toLinAlgEquiv'.toAlgHom.comp A.val
  letI : Module A V := Module.compHom V ψ.toRingHom
  have hsmul (a : A) (w : V) : a • w = a.val *ᵥ w :=
    Matrix.toLinAlgEquiv'_apply a.val w
  have hscalar (c : K) (w : V) : algebraMap K A c • w = c • w := by
    change ψ (algebraMap K A c) w = c • w
    rw [ψ.commutes, Module.algebraMap_end_apply]
  letI : IsSemisimpleRing A := semisimple_rho d
  let Q : Submodule A V :=
    { carrier := {w | toPoly d w ∈ Submodule.span K (simpleVectors K n)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change toPoly d (x+y) ∈ Submodule.span K (simpleVectors K n)
        rw [map_add]
        exact (Submodule.span K (simpleVectors K n)).add_mem hx hy
      smul_mem' := by
        intro a w hw
        change toPoly d (a • w) ∈ Submodule.span K (simpleVectors K n)
        obtain ⟨u, hu⟩ := (rho K n d).rangeRestrict_surjective a
        rw [← hu, hsmul]
        change toPoly d (rho K n d u *ᵥ w) ∈ Submodule.span K (simpleVectors K n)
        rw [rho, tensor_intertwine hword]
        exact simple_span_stable u hw }
  change v ∈ Q
  have hQ : (⊤ : Submodule A V) ≤ Q := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top A V]
    apply sSup_le
    intro M hM
    letI : IsSimpleModule A M := hM
    intro w hw
    letI : Module K M := Module.compHom M (algebraMap K A)
    letI : IsScalarTower K A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    letI : SMulCommClass A K M := ⟨fun a c z => by
      change a • ((algebraMap K A c) • z) = (algebraMap K A c) • (a • z)
      rw [← mul_smul, ← mul_smul, Algebra.commutes c a]⟩
    let j : M →ₗ[K] V :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun c z => hscalar c z.val }
    letI : Module.Finite K M := Module.Finite.of_injective j Subtype.val_injective
    letI : Module.Free K M := Module.Free.of_divisionRing K M
    let m := Module.finrank K M
    let e : M ≃ₗ[K] (Fin m → K) := (Module.finBasis K M).equivFun
    let π : A →ₐ[K] Module.End K M := Algebra.lsmul K K M
    let θ : Module.End K M ≃ₐ[K] Module.End K (Fin m → K) := e.conjAlgEquiv K
    let g : U K n →ₐ[K] A := (rho K n d).rangeRestrict
    have hg : Function.Surjective g := (rho K n d).rangeRestrict_surjective
    let ρ := θ.toAlgHom.comp (π.comp g)
    let f : (Fin m → K) →ₗ[K] VectorFields.Coord K (Index n) :=
      (toPoly d).comp (j.comp e.symm.toLinearMap)
    let w' : M := ⟨w, hw⟩
    change toPoly d w ∈ Submodule.span K (simpleVectors K n)
    apply Submodule.subset_span
    refine ⟨m, ρ, f, e w', ?_, ?_, ?_⟩
    · intro a z
      have hρ : e.symm (ρ a z) = π (g a) (e.symm z) := by
        simp [ρ, θ]
      change toPoly d ((e.symm (ρ a z) : M).val) = polyAction K n a (toPoly d ((e.symm z : M).val))
      rw [hρ]
      change toPoly d (g a • (e.symm z : M).val) = _
      rw [hsmul]
      exact tensor_intertwine hword (LieAlgebra.Symplectic.sp (Fin n) K).incl d a _
    · intro z hz y
      have hz' : e.symm z ≠ 0 := by simpa using hz
      obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective (R := A) (M := M)
        hz' (e.symm y)
      obtain ⟨u, hu⟩ := hg a
      refine ⟨u, ?_⟩
      have hact : ρ u z = e (LinearMap.toSpanSingleton A M (e.symm z) (g u)) := rfl
      rw [hact, hu, ha, e.apply_symm_apply]
    · rw [show f (e w') = toPoly d (j (e.symm (e w'))) from rfl, e.symm_apply_apply]
      rfl
  exact hQ Submodule.mem_top

theorem prove_H3
    (wordRule : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), WordRule K (Index n)) : H3 := by
  intro K _ _ _ n _
  apply top_unique
  let T : Set (VectorFields.Coord K (Index n)) :=
    {p | ∃ (d : ℕ) (w : Words (Index n) d), wordPoly d w = p}
  have hT : T ⊆ Submodule.span K (simpleVectors K n) := by
    rintro _ ⟨d, w, rfl⟩
    rw [← toPoly_single]
    exact toPoly_mem_simple_span (wordRule K n) d _
  apply le_trans _ (Submodule.span_le.mpr hT)
  have mem (p : VectorFields.Coord K (Index n)) : p ∈ Submodule.span K T := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨0, (), rfl⟩
    | add a b ha hb => exact (Submodule.span K T).add_mem ha hb
    | mul_X a i ha =>
      induction ha using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨d, w, rfl⟩ := hp
        exact Submodule.subset_span ⟨d+1, (i,w), mul_comm _ _⟩
      | zero => simp
      | add p q _ _ hp hq => rw [add_mul]; exact (Submodule.span K T).add_mem hp hq
      | smul c p _ hp => rw [smul_mul_assoc]; exact (Submodule.span K T).smul_mem c hp
  intro p _
  exact mem p

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

namespace TensorModels

open scoped Matrix Kronecker
open MvPolynomial

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

theorem right_word (A : Matrix I I K) (d : ℕ) (w : Words I d) :
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right A (wordPoly d w) = toPoly d (fun r => actionMatrix A d r w) := by
  induction d with
  | zero =>
    change OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right A 1 = toPoly 0 0
    simp
  | succ d ih =>
    change OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right A (X w.1 * wordPoly d w.2) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih w.2, OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right_X]
    simp only [toPoly, Fintype.linearCombination_apply, Matrix.mul_apply]
    have hm (r : Words I (d+1)) : actionMatrix A (d+1) r w =
        ((1 : Matrix I I K) ⊗ₖ A) r.1 w.1 *
          (1 : Matrix (Words I d) (Words I d) K) r.2 w.2 +
        (1 : Matrix (I × I) (I × I) K) r.1 w.1 * actionMatrix A d r.2 w.2 := rfl
    simp_rw [hm]
    rw [Fintype.sum_prod_type]
    simp only [wordPoly, add_smul, Finset.sum_add_distrib, Matrix.kronecker_apply,
      Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      ite_smul, zero_smul, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_pos, Matrix.map_apply, OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.coordMatrix]
    simp only [Fintype.linearCombination_apply, Finset.mul_sum, Finset.sum_mul,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [add_comm]
    congr 1
    · conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      have hentry (i : I) :
          Matrix.kroneckerMap (fun a b : K => a * b) 1 A (i,r) w.1 =
            if i = w.1.1 then A r w.1.2 else 0 := by
        change (1 : Matrix I I K) i w.1.1 * A r w.1.2 = _
        rw [Matrix.one_apply]
        split <;> simp
      simp only [hentry, apply_ite, map_zero, mul_ite, ite_mul, mul_zero, zero_mul,
        Fintype.sum_ite_eq']
      ring
    · have collapse (i j : I) (f : I → I → Words I d → OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.Coord K I) :
          (∑ a : I, ∑ b : I, ∑ r : Words I d, if (a,b) = (i,j) then f a b r else 0) =
            ∑ r : Words I d, f i j r := by
        classical
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb
            apply Finset.sum_eq_zero
            intro r _
            exact if_neg (fun h => hb (congrArg Prod.snd h))
          · simp
        · intro a _ ha
          apply Finset.sum_eq_zero
          intro b _
          apply Finset.sum_eq_zero
          intro r _
          exact if_neg (fun h => ha (congrArg Prod.fst h))
        · simp
      rcases w with ⟨⟨i,j⟩,w⟩
      change (∑ r : Words I d, X (i,j) *
        (C (actionMatrix A d r w) * wordPoly d r)) =
        ∑ a : I, ∑ b : I, ∑ r : Words I d,
          if (a,b) = (i,j) then C (actionMatrix A d r w) *
            (X (a,b) * wordPoly d r) else 0
      rw [collapse]
      apply Finset.sum_congr rfl
      intro r _
      ring

end TensorModels

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H1 :=
  OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_Core.main TypeCJets.faithful OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2.prove_H2
    (OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.prove_H3 (fun _ _ _ _ => TensorModels.right_word))
