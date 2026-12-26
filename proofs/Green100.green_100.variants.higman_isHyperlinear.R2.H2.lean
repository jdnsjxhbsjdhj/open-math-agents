import OMAReductions.R_Green100_green_100_variants_higman_isHyperlinear_R2
import Mathlib

-- Credit: @PythonProgrammer77

/-!
# Positive character products for the Higman reduction
A representation plus its complex conjugate and two trivial copies has
normalized trace in the real interval [0,1]. Tensor powers and products
then realize the specified formula for the squared distance.
-/
namespace HigmanTest

open Green100 Matrix
open scoped Kronecker ComplexConjugate
noncomputable section

abbrev J := ZMod 4
abbrev W := FreeGroup J
abbrev U (I : Type) [Fintype I] [DecidableEq I] := Matrix.unitaryGroup I ℂ
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def tr (u : U I) : ℂ := (u.val).trace
def loss (u : U I) : ℝ := (Fintype.card I : ℝ) - (tr u).re

lemma unitary_right (u : U I) : u.val * u.valᴴ = 1 := u.prop.2
lemma unitary_left (u : U I) : u.valᴴ * u.val = 1 := u.prop.1
lemma oneTr : tr (1 : U I) = (Fintype.card I : ℂ) := trace_one

def rename (e : K ≃ I) : U I →* U K where
  toFun u := ⟨u.val.submatrix e e, mem_unitaryGroup_iff.mpr (by
    change _ * (_ : Matrix K K ℂ)ᴴ = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv, unitary_right, submatrix_one_equiv])⟩
  map_one' := Subtype.ext (submatrix_one_equiv e)
  map_mul' u v := Subtype.ext (submatrix_mul_equiv u.val v.val e e e).symm

lemma tr_rename (e : K ≃ I) (u : U I) : tr (rename e u) = tr u :=
  e.sum_comp (fun i => u.val i i)

def blocks : (K → U I) →* U (I × K) where
  toFun u := ⟨blockDiagonal (fun i => (u i).val), mem_unitaryGroup_iff.mpr (by
    change _ * (_ : Matrix (I × K) (I × K) ℂ)ᴴ = 1
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp_rw [unitary_right]
    exact blockDiagonal_one)⟩
  map_one' := Subtype.ext blockDiagonal_one
  map_mul' u v := Subtype.ext (blockDiagonal_mul (fun i => (u i).val) (fun i => (v i).val))

lemma tr_blocks (u : K → U I) : tr (blocks u) = ∑ i, tr (u i) :=
  trace_blockDiagonal (fun i => (u i).val)

lemma loss_bounds (u : U I) : 0 ≤ loss u ∧ loss u ≤ 2 * Fintype.card I := by
  exact OMA.R_Green100_green_100_variants_higman_isHyperlinear_R2.bounds u

lemma hs_sq {n : ℕ} (u : U (Fin n)) :
    hsDist u 1 ^ 2 = 2 * loss u / n := by
  unfold hsDist
  rw [Real.sq_sqrt (by positivity)]
  congr 1
  change (∑ i, ∑ j, ‖(u.val - 1) i j‖ ^ 2 : ℝ) = _
  rw [OMA.R_Green100_green_100_variants_higman_isHyperlinear_R2.Distances.sumsq_eq]
  simp only [loss, tr, conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, unitary_left,
    Matrix.one_mul, Matrix.mul_one, trace_sub, trace_one, trace_conjTranspose,
    Complex.star_def, Complex.sub_re, Complex.conj_re, Complex.natCast_re, Fintype.card_fin]
  ring1

/- Positive real characters and tensor amplification. -/

def conjugate : U I →* U I where
  toFun u := ⟨u.valᴴᵀ, mem_unitaryGroup_iff.mpr (by
    change u.valᴴᵀ * (u.valᴴᵀ)ᴴ = 1
    rw [transpose_conjTranspose, ← conjTranspose_transpose, conjTranspose_conjTranspose,
      ← transpose_mul, unitary_right, transpose_one])⟩
  map_one' := Subtype.ext (by change (1 : Matrix I I ℂ)ᴴᵀ = 1; simp)
  map_mul' u v := Subtype.ext (by
    change (u.val * v.val)ᴴᵀ = u.valᴴᵀ * v.valᴴᵀ
    rw [conjTranspose_mul, transpose_mul])

lemma tr_conjugate (u : U I) : tr (conjugate u) = conj (tr u) := by
  change u.valᴴᵀ.trace = _
  rw [trace_transpose, trace_conjTranspose]
  rfl

def tensor (a : W →* U I) (b : W →* U K) : W →* U (I × K) where
  toFun w := ⟨(a w).val ⊗ₖ (b w).val, mem_unitaryGroup_iff.mpr (by
    change _ * (_ : Matrix (I × K) (I × K) ℂ)ᴴ = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, unitary_right, unitary_right,
      one_kronecker_one])⟩
  map_one' := by
    apply Subtype.ext
    change (a 1).val ⊗ₖ (b 1).val = 1
    rw [map_one, map_one]
    exact one_kronecker_one
  map_mul' x y := by
    apply Subtype.ext
    change (a (x*y)).val ⊗ₖ (b (x*y)).val =
      ((a x).val ⊗ₖ (b x).val) * ((a y).val ⊗ₖ (b y).val)
    rw [map_mul, map_mul]
    exact mul_kronecker_mul _ _ _ _

lemma tr_tensor (a : W →* U I) (b : W →* U K) (w : W) :
    tr (tensor a b w) = tr (a w) * tr (b w) := trace_kronecker _ _

def PosChar (f : W → ℝ) : Prop :=
  (∀ w, 0 ≤ f w ∧ f w ≤ 1) ∧
  ∃ (n : ℕ), 0 < n ∧ ∃ a : W →* U (Fin n), ∀ w, tr (a w) = n * (f w : ℂ)

lemma make_char {f : W → ℝ} (a : W →* U I) (hp : 0 < Fintype.card I)
    (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1)
    (ha : ∀ w, tr (a w) = Fintype.card I * (f w : ℂ)) : PosChar f := by
  refine ⟨hf, Fintype.card I, hp, (rename (Fintype.equivFin I).symm).comp a, ?_⟩
  intro w
  rw [MonoidHom.comp_apply, tr_rename, ha]

lemma trivial_char : PosChar (fun _ => 1) := by
  refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, 1, Nat.one_pos, 1, ?_⟩
  intro w
  change tr (1 : U (Fin 1)) = _
  simp [oneTr]

lemma mul_char {f h : W → ℝ} (hf : PosChar f) (hh : PosChar h) :
    PosChar (fun w => f w * h w) := by
  obtain ⟨fb,n,hn,a,ha⟩ := hf
  obtain ⟨hb,m,hm,b,hb'⟩ := hh
  apply make_char (tensor a b)
  · simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hn hm
  · intro w
    exact ⟨mul_nonneg (fb w).1 (hb w).1,
      mul_le_one₀ (fb w).2 (hb w).1 (hb w).2⟩
  · intro w
    rw [tr_tensor, ha, hb', Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Complex.ofReal_mul]
    ring1

lemma pow_char {f : W → ℝ} (hf : PosChar f) (k : ℕ) :
    PosChar (fun w => f w ^ k) := by
  induction k with
  | zero => simpa using trivial_char
  | succ k ih => simp_rw [pow_succ]; exact mul_char ih hf

def makeReal (a : W →* U I) : W →* U (I × Fin 4) :=
  blocks.comp (MonoidHom.pi ![a, conjugate.comp a, 1, 1])

lemma tr_makeReal (a : W →* U I) (w : W) :
    tr (makeReal a w) = tr (a w) + conj (tr (a w)) + Fintype.card I + Fintype.card I := by
  unfold makeReal
  rw [MonoidHom.comp_apply, tr_blocks, Fin.sum_univ_four]
  change tr (a w) + tr (conjugate (a w)) + tr (1 : U I) + tr (1 : U I) = _
  rw [tr_conjugate, oneTr]

lemma real_char (a : W →* U I) (hp : 0 < Fintype.card I) :
    PosChar (fun w => 1 - loss (a w) / (2 * Fintype.card I)) := by
  have hp' : (0 : ℝ) < Fintype.card I := by exact_mod_cast hp
  apply make_char (makeReal a)
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hp (by decide)
  · intro w
    obtain ⟨h₀,h₁⟩ := loss_bounds (a w)
    constructor
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h₁)
    · exact sub_le_self _ (by positivity)
  · intro w
    rw [tr_makeReal, Fintype.card_prod, Fintype.card_fin]
    have hp'' : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold loss
    rw [← Complex.re_add_im (tr (a w))] -- expand the character into its coordinates
    push_cast
    simp only [Complex.conj_ofReal, map_add, map_mul, Complex.conj_I, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    field_simp
    ring1



lemma product_char (S : Finset W) (f : W → W → ℝ) (hf : ∀ w ∈ S, PosChar (f w)) :
    PosChar (fun v => ∏ w ∈ S, f w v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using trivial_char
  | @insert w S hw ih =>
    simp_rw [Finset.prod_insert hw]
    exact mul_char (hf _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hf _ (Finset.mem_insert_of_mem hi))

end
end HigmanTest

open HigmanTest

theorem OMA.solution : OMA.R_Green100_green_100_variants_higman_isHyperlinear_R2.H2 := by
  intro S f hf
  have h (w : W) (hw : w ∈ S) : PosChar (f w) := by
    obtain ⟨n, hn, a, k, hk⟩ := hf w hw
    have hp : 0 < Fintype.card (Fin n × ZMod 4) := by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
      exact Nat.mul_pos hn (by decide)
    rw [funext hk]
    exact pow_char (real_char a hp) k
  obtain ⟨_, m, hm, b, hb⟩ := product_char S f h
  refine ⟨m, b, ?_⟩
  intro v
  rw [hs_sq, loss, hb, Fintype.card_fin, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring
